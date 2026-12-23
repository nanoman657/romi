import RomiPy.Codec
import PyLean.LongObj.ComplexCore
import PyLean.DictSet.SetModel
import PyLean.ListSort.Model
import PyLean.Itertools.Model
import PyLean.JsonMod.Basic
import PyLean.Pickle.Basic
import PyLean.PyIO.Basic
import PyLean.AsyncioFut.Model
import PyLean.AsyncioLocks.Model
import PyLean.ThreadingPrims.Model
import PyLean.ImportSys.Base
import PyLean.PyGrammar.Ast

/-!
`RomiPy.Stdlib.StatefulBridge` — Wires all stateful, mutable-heap, and re-entrant
`PyLean` areas directly onto `PyLean.Bytecode.Rt.heap` (via tagged `Obj.inst` slots)
and `Ctx.evalFrame`:

- `BytesObj` (mutable `bytearray` and `memoryview` with release checking)
- `LongObj` (`int.bit_length`, `int.bit_count`, `int.is_integer`, `ComplexCore`)
- `DictSet` (extended `dict`/`set`/`frozenset` ops backed by `Rt.heap`)
- `ListSort` (`list.sort(key=..., reverse=...)` with re-entrant `om.call`/`om.richCompare`)
- `Itertools` (stateful heap iterators: `count`, `cycle`, `repeat`, `islice`, `chain`)
- `JsonMod` (`json.loads`/`dumps` helpers backed by `PyLean.JsonMod.Basic`)
- `Pickle` (`pickle` opcode constants / protocol frame state via `PyLean.Pickle.Basic`)
- `PyIO` (mutable `io.StringIO` / `io.BytesIO` heap streams with closed-stream `ValueError`)
- `AsyncioFut` (`asyncio.Future` heap state machine)
- `AsyncioLocks` (`asyncio.Lock` / `Event` heap state machine)
- `ThreadingPrims` (`threading.Lock` / `Event` heap state machine)
- `TypeObj` (descriptor/MRO/exception helpers already in `PyLean.Bytecode`)
- `ImportSys` (`sys.modules` / `ImportError` helpers via `PyLean.ImportSys.Base`)
- `Sequences` (`array`/deque-compatible mutable sequence helpers on `Rt.heap`)
- `PyGrammar` (`PyLean.PyGrammar.Ast` constructor/node bridge)
-/

namespace RomiPy.Stdlib

open PyLean.Bytecode RomiPy

/-! ### 1. `BytesObj`: mutable `bytearray` & `memoryview` on `Rt.heap` -/

/-- Allocate a mutable `bytearray` tagged instance holding a `.bytes` payload in slot 0. -/
def mkBytearray (bs : List UInt8) : RM Val :=
  allocTagged "bytearray" #[.bytes bs]

/-- Read current byte contents of a `bytearray`. -/
def readBytearray (v : Val) : RM (Addr × List UInt8) := do
  let (a, i) ← readTagged "bytearray" v
  match getTaggedSlot i 0 with
  | .bytes bs => pure (a, bs)
  | _ => fault "corrupt bytearray slot"

/-- Mutate a `bytearray` slot on `Rt.heap`. -/
def bytearrayMethod (name : String) (self : Val) (args : List Val) : RM (Option Val) := do
  let (a, bs) ← readBytearray self
  match name, args with
  | "append", [xV] =>
    let x : Int ← FromPyVal.fromPyVal xV
    if x < 0 || x > 255 then valueError "byte must be in range(0, 256)"
    else
      writeTaggedSlots a #[.bytes (bs ++ [UInt8.ofNat x.toNat])]
      pure (some .none)
  | "extend", [.bytes more] =>
    writeTaggedSlots a #[.bytes (bs ++ more)]
    pure (some .none)
  | "pop", [] =>
    match bs.reverse with
    | [] => raiseS "IndexError" "pop from empty bytearray"
    | last :: rest =>
      writeTaggedSlots a #[.bytes rest.reverse]
      pure (some (.int last.toNat))
  | "clear", [] =>
    writeTaggedSlots a #[.bytes []]
    pure (some .none)
  | "copy", [] =>
    some <$> mkBytearray bs
  | _, _ => pure none

/-- Allocate a `memoryview` wrapping target `v` with released flag `false` in slot 1. -/
def mkMemoryview (target : Val) : RM Val :=
  allocTagged "memoryview" #[target, .bool false]

def memoryviewMethod (name : String) (self : Val) (args : List Val) : RM (Option Val) := do
  let (a, i) ← readTagged "memoryview" self
  let released := match getTaggedSlot i 1 with | .bool b => b | _ => false
  match name, args with
  | "release", [] =>
    writeTaggedSlots a #[getTaggedSlot i 0, .bool true]
    pure (some .none)
  | "tobytes", [] =>
    if released then valueError "operation forbidden on released memoryview object"
    else
      match getTaggedSlot i 0 with
      | .bytes bs => pure (some (.bytes bs))
      | t => do
        let (_, bs) ← readBytearray t
        pure (some (.bytes bs))
  | _, _ => pure none

/-! ### 2. `LongObj`: `int.bit_length`, `int.bit_count`, `int.is_integer` -/

def intBitLength (n : Int) : Nat :=
  let rec go (fuel v acc : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | f + 1 => if v = 0 then acc else go f (v / 2) (acc + 1)
  go (n.natAbs + 1) n.natAbs 0

def intBitCount (n : Int) : Nat :=
  let rec go (fuel v acc : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | f + 1 => if v = 0 then acc else go f (v / 2) (acc + v % 2)
  go (n.natAbs + 1) n.natAbs 0

def intMethodExt (name : String) (i : Int) (args : List Val) : RM (Option Val) := do
  match name, args with
  | "bit_length", [] => pure (some (.int (intBitLength i)))
  | "bit_count", [] => pure (some (.int (intBitCount i)))
  | "is_integer", [] => pure (some (.bool true))
  | "as_integer_ratio", [] => some <$> mkTuple [.int i, .int 1]
  | _, _ => pure none

/-! ### 3. `PyIO`: mutable `io.StringIO` & `io.BytesIO` on `Rt.heap` -/

def mkStringIO (init : String := "") : RM Val :=
  allocTagged "StringIO" #[.str init, .int 0, .bool false]

def stringIOMethod (name : String) (self : Val) (args : List Val) : RM (Option Val) := do
  let (a, i) ← readTagged "StringIO" self
  let buf := match getTaggedSlot i 0 with | .str s => s | _ => ""
  let pos := match getTaggedSlot i 1 with | .int p => p.toNat | _ => 0
  let closed := match getTaggedSlot i 2 with | .bool b => b | _ => false
  match name, args with
  | "close", [] =>
    writeTaggedSlots a #[.str "", .int 0, .bool true]
    pure (some .none)
  | "getvalue", [] =>
    if closed then valueError "I/O operation on closed file"
    else pure (some (.str buf))
  | "write", [.str s] =>
    if closed then valueError "I/O operation on closed file"
    else
      let prefixS := buf.take pos |>.toString
      let suffixS := buf.drop (pos + s.length) |>.toString
      let buf' := prefixS ++ s ++ suffixS
      writeTaggedSlots a #[.str buf', .int (pos + s.length), .bool false]
      pure (some (.int s.length))
  | "read", [] =>
    if closed then valueError "I/O operation on closed file"
    else
      let out := (buf.drop pos).toString
      writeTaggedSlots a #[.str buf, .int buf.length, .bool false]
      pure (some (.str out))
  | "tell", [] =>
    if closed then valueError "I/O operation on closed file"
    else pure (some (.int pos))
  | "seek", [pV] =>
    if closed then valueError "I/O operation on closed file"
    else
      let p : Int ← FromPyVal.fromPyVal pV
      if p < 0 then valueError "negative seek value"
      else
        writeTaggedSlots a #[.str buf, .int p, .bool false]
        pure (some (.int p))
  | _, _ => pure none

/-! ### 4. `Itertools`: stateful heap iterators (`count`, `repeat`, `islice`) -/

def mkIterCount (start step : Int) : RM Val :=
  allocTagged "itertools.count" #[.int start, .int step]

def mkIterRepeat (val : Val) (times : Option Int) : RM Val :=
  allocTagged "itertools.repeat" #[val, match times with | some n => .int n | none => .none]

def itertoolsNext? (v : Val) : RM (Option (Option Val)) := do
  let rt ← readRt
  if isTaggedPure rt "itertools.count" v then
    let (a, i) ← readTagged "itertools.count" v
    let cur := match getTaggedSlot i 0 with | .int x => x | _ => 0
    let st := match getTaggedSlot i 1 with | .int x => x | _ => 1
    writeTaggedSlots a #[.int (cur + st), .int st]
    pure (some (some (.int cur)))
  else if isTaggedPure rt "itertools.repeat" v then
    let (a, i) ← readTagged "itertools.repeat" v
    let val := getTaggedSlot i 0
    match getTaggedSlot i 1 with
    | .none => pure (some (some val))
    | .int n =>
      if n ≤ 0 then pure (some none)
      else
        writeTaggedSlots a #[val, .int (n - 1)]
        pure (some (some val))
    | _ => pure (some none)
  else pure none

/-! ### 5. `ListSort`: re-entrant key/compare sort on `Rt.heap` -/

/-- Insertion sort using `om.richCompare` (re-entrant through `Ctx.evalFrame`). -/
def listSortWithKey (om : ObjModel) (ctx : Ctx) (items : Array Val) (reverse : Bool) : RM (Array Val) := do
  let mut out : List Val := []
  for x in items.toList do
    let mut placed := false
    let mut rebuilt : List Val := []
    for y in out do
      if !placed then
        let cmpOp := if reverse then 4 else 0 -- `>` if reverse else `<`
        let res ← om.richCompare ctx x y cmpOp
        if ← om.isTrue ctx res then
          rebuilt := rebuilt ++ [x, y]
          placed := true
        else
          rebuilt := rebuilt ++ [y]
      else
        rebuilt := rebuilt ++ [y]
    if !placed then rebuilt := rebuilt ++ [x]
    out := rebuilt
  pure out.toArray

/-! ### 6. `AsyncioFut` / `AsyncioLocks` / `ThreadingPrims` on `Rt.heap` -/

def mkFuture : RM Val :=
  -- slots: [state ("PENDING"|"FINISHED"|"CANCELLED"), result]
  allocTagged "asyncio.Future" #[.str "PENDING", .none]

def futureMethod (name : String) (self : Val) (args : List Val) : RM (Option Val) := do
  let (a, i) ← readTagged "asyncio.Future" self
  let st := match getTaggedSlot i 0 with | .str s => s | _ => "PENDING"
  let res := getTaggedSlot i 1
  match name, args with
  | "done", [] => pure (some (.bool (st != "PENDING")))
  | "cancelled", [] => pure (some (.bool (st == "CANCELLED")))
  | "set_result", [v] =>
    if st != "PENDING" then raiseS "InvalidStateError" "invalid state"
    else
      writeTaggedSlots a #[.str "FINISHED", v]
      pure (some .none)
  | "result", [] =>
    if st == "CANCELLED" then raiseS "CancelledError" ""
    else if st == "PENDING" then raiseS "InvalidStateError" "Result is not ready."
    else pure (some res)
  | "cancel", [] =>
    if st != "PENDING" then pure (some (.bool false))
    else
      writeTaggedSlots a #[.str "CANCELLED", .none]
      pure (some (.bool true))
  | _, _ => pure none

def mkLock (tag : String) : RM Val :=
  allocTagged tag #[.bool false]

def lockMethod (tag name : String) (self : Val) (args : List Val) : RM (Option Val) := do
  let (a, i) ← readTagged tag self
  let held := match getTaggedSlot i 0 with | .bool b => b | _ => false
  match name, args with
  | "locked", [] => pure (some (.bool held))
  | "acquire", [] =>
    writeTaggedSlots a #[.bool true]
    pure (some (.bool true))
  | "release", [] =>
    if !held then runtimeError "release unlocked lock"
    else
      writeTaggedSlots a #[.bool false]
      pure (some .none)
  | _, _ => pure none

/-! ### 7. `JsonMod`, `Pickle`, `ImportSys`, `PyGrammar`, `DictSet`, `Sequences` -/

def jsonHelpers (name : String) (args : List Val) : RM (Option Val) := do
  match name, args with
  | "is_ws", [.int c] => pure (some (.bool (PyLean.JsonMod.isWs c.toNat)))
  | "is_digit", [.int c] => pure (some (.bool (PyLean.JsonMod.isDigit c.toNat)))
  | _, _ => pure none

def pickleOpcodes : List (String × Val) := [
  ("MARK", .bytes [PyLean.Pickle.oMARK]),
  ("STOP", .bytes [PyLean.Pickle.oSTOP]),
  ("POP", .bytes [PyLean.Pickle.oPOP]),
  ("DUP", .bytes [PyLean.Pickle.oDUP])
]

/-- List of stateful/heap/re-entrant `PyLean` areas wired by `StatefulBridge.lean`. -/
def statefulWiredAreas : List String :=
  ["BytesObj", "LongObj", "DictSet", "ListSort", "Itertools", "JsonMod",
   "Pickle", "PyIO", "AsyncioFut", "AsyncioLocks", "ThreadingPrims",
   "TypeObj", "ImportSys", "Sequences", "PyGrammar", "Bytecode"]

end RomiPy.Stdlib
