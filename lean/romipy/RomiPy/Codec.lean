import PyLean.Bytecode.Exec
import PyLean.Bytecode.LawfulBuiltin
import PyLean.Core

/-!
`RomiPy.Codec` — Layer A of Tier 1 zero-hybrid Python verification.

Provides:
- `trampolineCode` and `initCleanupCode` (matching `PyLean/Bytecode/Diff.lean:109-119`)
- `liftPy : Py α → RM α` (lifting pure `PyLean` model results/exceptions into `RM`)
- `ToPyVal` / `FromPyVal` typeclasses for `Int`, `Nat`, `Bool`, `String`, `Option α`,
  `List α`, `List UInt8`, `Binary64.F64`
- Tagged `Obj.inst` heap-state helpers (`allocTagged`, `readTagged`, `writeTaggedSlots`,
  `isTagged`, `getTaggedSlot`) that store arbitrary stateful `PyLean` objects inside
  `PyLean.Bytecode.Rt.heap` with zero edits to `PyLean/Bytecode/State.lean`.
-/

namespace RomiPy

open PyLean.Bytecode

/-- `_Py_INTERPRETER_TRAMPOLINE_INSTRUCTIONS`, `Python/ceval.c:1047-1056`. -/
def trampolineCode : Code :=
  { name := "<trampoline>", instrs := #[
      { op := .NOP, arg := 0 }, { op := .INTERPRETER_EXIT, arg := 0 },
      { op := .NOP, arg := 0 }, { op := .INTERPRETER_EXIT, arg := 0 },
      { op := .RESUME, arg := 8 }, { op := .CACHE, arg := 0 }] }

/-- `_Py_InitCleanup`, `Python/specialize.c:3085-3109`. -/
def initCleanupCode : Code :=
  { name := "__init__", flags := coOptimized, stacksize := 2, instrs := #[
      { op := .EXIT_INIT_CHECK, arg := 0 }, { op := .RETURN_VALUE, arg := 0 },
      { op := .RESUME, arg := 0 }, { op := .CACHE, arg := 0 }] }

/-- Convert a `PyLean.PyExc` into its CPython exception class name and message. -/
def pyExcToClsMsg (e : PyLean.PyExc) : String × String :=
  (e.className, e.message)

/-- Lift a `PyLean.Py α` computation into `PyLean.Bytecode.RM α`. -/
def liftPy {α : Type} : PyLean.Py α → RM α
  | .ok v => pure v
  | .error .modelFuel => throw .fuel
  | .error e =>
    let (cls, msg) := pyExcToClsMsg e
    raiseS cls msg

/-- Lift `Option α` into `RM α`, raising `cls: msg` on `none`. -/
def liftOpt {α : Type} (cls msg : String) : Option α → RM α
  | some v => pure v
  | none => raiseS cls msg

/-- Encode a pure Lean value into a `PyLean.Bytecode.Val` (possibly allocating on `Rt.heap`). -/
class ToPyVal (α : Type) where
  toPyVal : α → RM Val

/-- Decode a `PyLean.Bytecode.Val` into a pure Lean value (reading `Rt.heap` when needed). -/
class FromPyVal (α : Type) where
  fromPyVal : Val → RM α

instance : ToPyVal Val where
  toPyVal v := pure v

instance : FromPyVal Val where
  fromPyVal v := pure v

instance : ToPyVal Unit where
  toPyVal _ := pure .none

instance : FromPyVal Unit where
  fromPyVal _ := pure ()

instance : ToPyVal Bool where
  toPyVal b := pure (.bool b)

instance : FromPyVal Bool where
  fromPyVal
    | .bool b => pure b
    | .int i => pure (i != 0)
    | .none => pure false
    | v => typeError s!"expected bool, got {repr v}"

instance : ToPyVal Int where
  toPyVal i := pure (.int i)

instance : FromPyVal Int where
  fromPyVal
    | .int i => pure i
    | .bool b => pure (if b then 1 else 0)
    | _ => typeError "expected int"

instance : ToPyVal Nat where
  toPyVal n := pure (.int (Int.ofNat n))

instance : FromPyVal Nat where
  fromPyVal
    | .int i => if i < 0 then valueError "expected non-negative int" else pure i.toNat
    | .bool b => pure (if b then 1 else 0)
    | _ => typeError "expected non-negative int"

instance : ToPyVal String where
  toPyVal s := pure (.str s)

instance : FromPyVal String where
  fromPyVal
    | .str s => pure s
    | _ => typeError "expected str"

instance : ToPyVal (List UInt8) where
  toPyVal bs := pure (.bytes bs)

instance : FromPyVal (List UInt8) where
  fromPyVal
    | .bytes bs => pure bs
    | _ => typeError "expected bytes"

instance : ToPyVal PyLean.Binary64.F64 where
  toPyVal f := pure (.float f.bits.toUInt64)

instance : FromPyVal PyLean.Binary64.F64 where
  fromPyVal
    | .float b => pure (PyLean.Binary64.F64.ofBits b.toNat)
    | .int i => pure (PyLean.Binary64.F64.ofBits (PyLean.Bytecode.Num.ofInt i).toNat)
    | .bool b => pure (PyLean.Binary64.F64.ofBits (PyLean.Bytecode.Num.ofInt (if b then 1 else 0)).toNat)
    | _ => typeError "expected float"

instance [ToPyVal α] : ToPyVal (Option α) where
  toPyVal
    | none => pure .none
    | some x => ToPyVal.toPyVal x

instance [FromPyVal α] : FromPyVal (Option α) where
  fromPyVal
    | .none => pure none
    | v => some <$> FromPyVal.fromPyVal v

instance [ToPyVal α] : ToPyVal (List α) where
  toPyVal xs := do
    let vs ← xs.mapM ToPyVal.toPyVal
    mkList vs

instance [FromPyVal α] : FromPyVal (List α) where
  fromPyVal
    | .ref a => do
      match ← getObj a with
      | .list arr | .tuple arr => arr.toList.mapM FromPyVal.fromPyVal
      | _ => typeError "expected list or tuple"
    | _ => typeError "expected list or tuple"

instance [ToPyVal α] [ToPyVal β] : ToPyVal (α × β) where
  toPyVal p := do
    let v1 ← ToPyVal.toPyVal p.1
    let v2 ← ToPyVal.toPyVal p.2
    mkTuple [v1, v2]

instance [FromPyVal α] [FromPyVal β] : FromPyVal (α × β) where
  fromPyVal
    | .ref a => do
      match ← getObj a with
      | .tuple arr =>
        if arr.size = 2 then
          pure (← FromPyVal.fromPyVal arr[0]!, ← FromPyVal.fromPyVal arr[1]!)
        else valueError "expected 2-tuple"
      | _ => typeError "expected 2-tuple"
    | _ => typeError "expected 2-tuple"

/-! ### Tagged `Obj.inst` heap-state helpers (zero edits to `PyLean/Bytecode/State.lean`) -/

/-- Allocate a tagged instance object on `Rt.heap` with `cls = .cls tag` and payload `slots`. -/
def allocTagged (tag : String) (slots : Array Val) (base : Val := .null) : RM Val :=
  alloc (.inst { cls := .cls tag, dict := .null, slots := slots, base := base, exc := .none })

/-- Check whether `v` is an instance tagged with `.cls tag`, returning its address and `InstObj`. -/
def readTagged? (tag : String) (v : Val) : RM (Option (Addr × InstObj)) :=
  match v with
  | .ref a => do
    match ← getObj a with
    | .inst i => if i.cls == .cls tag then pure (some (a, i)) else pure none
    | _ => pure none
  | _ => pure none

/-- Require `v` to be an instance tagged with `.cls tag`. -/
def readTagged (tag : String) (v : Val) : RM (Addr × InstObj) := do
  match ← readTagged? tag v with
  | some p => pure p
  | none => typeError s!"expected {tag} object"

/-- Replace the `slots` array of a tagged instance at `a`. -/
def writeTaggedSlots (a : Addr) (slots : Array Val) : RM Unit := do
  match ← getObj a with
  | .inst i => setObj a (.inst { i with slots := slots })
  | _ => fault "writeTaggedSlots: not an instance"

/-- Pure heap read checking whether `v` is a tagged instance with class name `tag`. -/
def isTaggedPure (rt : Rt) (tag : String) (v : Val) : Bool :=
  match v with
  | .ref a =>
    match rt.heap[a]? with
    | some (.inst i) => i.cls == .cls tag
    | _ => false
  | _ => false

/-- Return the tag class name if `v` is a tagged `.cls name` instance, else `none`. -/
def taggedNamePure (rt : Rt) (v : Val) : Option String :=
  match v with
  | .ref a =>
    match rt.heap[a]? with
    | some (.inst i) =>
      match i.cls with
      | .cls n => some n
      | _ => none
    | _ => none
  | _ => none

/-- Read slot `idx` from a tagged instance, returning `.none` if out of bounds. -/
def getTaggedSlot (i : InstObj) (idx : Nat) : Val :=
  i.slots.getD idx .none

/-- Allocate a `frozenset` object from a list of `Val`s. -/
def mkFrozenSet (vs : List Val) : RM Val :=
  alloc (.set true (vs.toArray.map fun v =>
    (match v with
     | .int i => PyLean.Bytecode.Proto.hashInt i
     | .str s => hashStr s
     | _ => 0, v)))

/-- Extract raw string list from a `Val.ref` pointing to a `.list` of `.str`s, or any `.list`. -/
def getListItems? (v : Val) : RM (Option (Array Val)) :=
  match v with
  | .ref a => do
    match ← getObj a with
    | .list xs => pure (some xs)
    | _ => pure none
  | _ => pure none

/-! ### Simple `alloc` / `setObj` heap-framing lemmas -/

theorem alloc_eq (o : Obj) (rt : Rt) :
    alloc o rt = .ok (.ref rt.heap.size) { rt with heap := rt.heap.push o } := rfl

theorem getObj_alloc_eq (o : Obj) (rt : Rt) :
    (rt.heap.push o)[rt.heap.size]? = some o := by
  simp

theorem getObj_alloc_ne (o : Obj) (rt : Rt) (b : Addr) (h : b ≠ rt.heap.size) :
    (rt.heap.push o)[b]? = rt.heap[b]? := by
  simp [Array.getElem?_push, h]

theorem getObj_set_eq (rt : Rt) (a : Addr) (o : Obj) (h : a < rt.heap.size) :
    (rt.heap.setIfInBounds a o)[a]? = some o := by
  simp [h]

theorem getObj_set_ne (rt : Rt) (a b : Addr) (o : Obj) (h : b ≠ a) :
    (rt.heap.setIfInBounds a o)[b]? = rt.heap[b]? := by
  simp [Ne.symm h]

theorem heap_size_push (rt : Rt) (o : Obj) :
    (rt.heap.push o).size = rt.heap.size + 1 := by simp

theorem heap_size_set (rt : Rt) (a : Addr) (o : Obj) :
    (rt.heap.setIfInBounds a o).size = rt.heap.size := by simp

end RomiPy
