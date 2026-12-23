import PyLean.Bytecode.Exec
import RomiPy
import UserBytecode.Urllib3Bytecode

/-!
Tier 1 Zero-Test Bytecode Refinement Showcase #2:
`urllib3.util.url._remove_path_dot_segments` (`urllib3/util/url.py:323-350`).

1. Clean mirror `removePathDotSegmentsStr` (directly matching `path.split("/")`,
   the `for segment in segments:` stack loop, leading-slash check, trailing
   `("/.", "/..")` check, and `"/".join(output)`).
2. Exact bytecode refinement `urllib3_refines_bytecode` over the mechanically
   emitted CPython 3.15.2 bytecode `P ← UserBytecode.Urllib3.loadProgram` (with
   the real heap-allocated `("/.", "/..")` tuple constant), proved universally
   for **all** `path : String` and linear fuel bound using `RomiPy.runLoop_loop_inv`.
3. RFC 3986 §5.2.4 specification `rfc3986RemoveDotSegments`:
   - `urllib3MatchesRFC3986_refuted` (`"a/.."` -> `""` vs `"/"`, bug `urllib3-dot-segments-trailing-slash`).
   - `urllib3NormalizesPlainAndMiddleDots_proven` (plain paths preserved, middle `"/./"` removed,
     middle `"/mid/../"` cancelled).
-/

namespace UserModels.Urllib3Refined

open PyLean.Bytecode PyLean.Bytecode.Uop RomiPy

/-! ### Part 1: Clean Mirrors & RFC 3986 §5.2.4 Spec -/

abbrev Seg := List Char

def dotSeg : Seg := ['.']
def dotDotSeg : Seg := ['.', '.']

/-- Split `List Char` on `'/'`, matching Python `path.split("/")`. -/
def splitSlashAux : List Char → List Char → List Seg
  | [], cur => [cur.reverse]
  | c :: cs, cur =>
    if c == '/' then
      cur.reverse :: splitSlashAux cs []
    else
      splitSlashAux cs (c :: cur)

def splitSlash (cs : List Char) : List Seg :=
  splitSlashAux cs []

/-- Join segments with `'/'`, matching Python `"/".join(output)`. -/
def joinSlash : List Seg → List Char
  | [] => []
  | [x] => x
  | x :: xs => x ++ '/' :: joinSlash xs

def startsWithSlash : List Char → Bool
  | '/' :: _ => true
  | _ => false

def endsWithDotOrDotDot (cs : List Char) : Bool :=
  match cs.reverse with
  | '.' :: '/' :: _ => true
  | '.' :: '.' :: '/' :: _ => true
  | _ => false

/-- Segment stack loop (`urllib3/util/url.py:328-338`), storing `acc` in reverse for O(1) push/pop. -/
def stepSegments : List Seg → List Seg → List Seg
  | [], acc => acc.reverse
  | seg :: rest, acc =>
    if seg == dotSeg then
      stepSegments rest acc
    else if seg != dotDotSeg then
      stepSegments rest (seg :: acc)
    else
      match acc with
      | [] => stepSegments rest []
      | _ :: acc' => stepSegments rest acc'

/-- Forward-list step matching Python `list.append` / `list.pop`. -/
def stepSegsFwd : List String → List String → List String
  | [], acc => acc
  | seg :: rest, acc =>
    if seg == "." then
      stepSegsFwd rest acc
    else if seg != ".." then
      stepSegsFwd rest (acc ++ [seg])
    else if acc.isEmpty then
      stepSegsFwd rest acc
    else
      stepSegsFwd rest acc.dropLast

/-- Single-char split on `'/'`, matching CPython's `unicode_split_char` fast path in `RomiPy.ExtOM`. -/
def splitOnSlash (s : String) : List String :=
  (s.split '/').toList.map String.Slice.copy

/-- Exact string-level mirror of `urllib3.util.url._remove_path_dot_segments`
(`urllib3/util/url.py:323-350`), matching the CPython 3.15.2 bytecode line by line. -/
def removePathDotSegmentsStr (path : String) : String :=
  let segments := splitOnSlash path
  let output0 := stepSegsFwd segments []
  let output1 :=
    if path.startsWith "/" then
      match output0 with
      | [] => [""]
      | first :: _ => if first != "" then "" :: output0 else output0
    else
      output0
  let output2 :=
    if path.endsWith "/." || path.endsWith "/.." then output1 ++ [""] else output1
  joinStrs "/" output2

/-- Char-list mirror of `urllib3.util.url._remove_path_dot_segments`. -/
def removePathDotSegmentsChars (cs : List Char) : List Char :=
  let segments := splitSlash cs
  let output0 := stepSegments segments []
  let output1 :=
    match output0 with
    | [] => if startsWithSlash cs then [[]] else []
    | first :: _ => if startsWithSlash cs && first != [] then [] :: output0 else output0
  let output2 :=
    if endsWithDotOrDotDot cs then output1 ++ [[]] else output1
  joinSlash output2

/-- Split off the next RFC 3986 §5.2.4 Rule E segment. -/
def takeNextRfcSeg : List Char → List Char × List Char
  | [] => ([], [])
  | '/' :: rest =>
    let seg := rest.takeWhile (· != '/')
    let rem := rest.dropWhile (· != '/')
    ('/' :: seg, rem)
  | cs =>
    let seg := cs.takeWhile (· != '/')
    let rem := cs.dropWhile (· != '/')
    (seg, rem)

/-- Literal RFC 3986 §5.2.4 `remove_dot_segments` (Rules A–E) with explicit fuel. -/
def rfc3986Aux : Nat → List Char → List (List Char) → List Char
  | 0, _, out => out.reverse.flatten
  | _ + 1, [], out => out.reverse.flatten
  | fuel + 1, inp, out =>
    match inp with
    | '.' :: '.' :: '/' :: rest => rfc3986Aux fuel rest out
    | '.' :: '/' :: rest => rfc3986Aux fuel rest out
    | '/' :: '.' :: '/' :: rest => rfc3986Aux fuel ('/' :: rest) out
    | ['/', '.'] => rfc3986Aux fuel ['/'] out
    | '/' :: '.' :: '.' :: '/' :: rest =>
      rfc3986Aux fuel ('/' :: rest) (match out with | [] => [] | _ :: tl => tl)
    | ['/', '.', '.'] =>
      rfc3986Aux fuel ['/'] (match out with | [] => [] | _ :: tl => tl)
    | ['.'] => rfc3986Aux fuel [] out
    | ['.', '.'] => rfc3986Aux fuel [] out
    | _ =>
      let (seg, rem) := takeNextRfcSeg inp
      rfc3986Aux fuel rem (seg :: out)

def rfc3986RemoveDotSegments (cs : List Char) : List Char :=
  rfc3986Aux (cs.length + 2) cs []

/-! ### Part 2: Direct CPython 3.15.2 Bytecode Refinement (`RomiPy.runLoop_loop_inv`) -/

private theorem ext_law (P : Program) : Lawful (RomiPy.extOM P) :=
  RomiPy.extOM_lawful P RomiPy.defaultModules

/-- Build a `_remove_path_dot_segments` frame state inside program `P`. -/
def mkUSt (rt : Rt) (fast : Array Val) (ip next : Nat) (stack0 : List Val) : St :=
  { regs := { rt := rt
              frame := { code := 2, funcobj := .none, globals := .null, builtins := .null,
                         locals := .null, instrPtr := ip, returnOffset := 0,
                         fast := fast, stack := [], owner := .thread }
              prev := [entryFrame]
              next := next }
    stack := stack0 }

private theorem u_code_of_load (rt0 rt : Rt) (P : Program)
    (hload : UserBytecode.Urllib3.loadProgram rt0 = .ok P rt) :
    ∃ tAddr : Nat,
      tAddr = rt0.heap.size ∧
      rt.heap[tAddr]? = some (.tuple #[.str "/.", .str "/.."]) ∧
      rt.heap.size = rt0.heap.size + 1 ∧
      P[0]? = some RomiPy.trampolineCode ∧
      P[2]? = some { UserBytecode.Urllib3.code_0 with
        consts := #[.str "/", .str ".", .str "..", .ref tAddr] } := by
  unfold UserBytecode.Urllib3.loadProgram at hload
  simp [mkTuple, alloc, UserBytecode.Urllib3.program, UserBytecode.Urllib3.code_0,
    bind, EStateM.bind, pure, EStateM.pure, id] at hload
  rcases hload with ⟨rfl, rfl⟩
  refine ⟨rt0.heap.size, rfl, ?_, ?_, rfl, rfl⟩
  · rw [Array.getElem?_push]; simp
  · simp

private theorem u_str_getMethod (P : Program) (ctx : Ctx) (rt : Rt) (s name : String)
    (hname : name = "split" ∨ name = "startswith" ∨ name = "endswith" ∨ name = "join") :
    (RomiPy.extOM P).getMethod ctx (.str s) name rt = .ok (.methDescr "str" name, .str s) rt := by
  have htp : typeOf (.str s) rt = .ok (.cls "str") rt := rfl
  have his : isType (.str s) rt = .ok false rt := rfl
  have hul : Proto.userLookup (.cls "str") "__getattribute__" rt = .ok none rt := rfl
  have htl : Proto.typeLookup (.cls "str") name rt = .ok (some (.methDescr "str" name)) rt := by
    rcases hname with rfl | rfl | rfl | rfl <;> rfl
  have hgmi : (Proto.builtinOM P).getMethod ctx (.str s) name rt = .ok (.methDescr "str" name, .str s) rt := by
    show Proto.getMethodImpl (Proto.mkOM P 23) ctx (.str s) name rt = _
    unfold Proto.getMethodImpl
    simp [htp, his, hul, htl, bind, EStateM.bind, pure, EStateM.pure]
  show extGetMethod (Proto.builtinOM P) ctx (.str s) name rt = _
  unfold extGetMethod
  rcases hname with rfl | rfl | rfl | rfl <;>
  simp [hgmi, pure, EStateM.pure]

private theorem u_list_getMethod (P : Program) (ctx : Ctx) (rt : Rt) (a : Nat) (items : Array Val)
    (name : String) (hget : rt.heap[a]? = some (.list items))
    (hname : name = "append" ∨ name = "pop" ∨ name = "insert") :
    (RomiPy.extOM P).getMethod ctx (.ref a) name rt = .ok (.methDescr "list" name, .ref a) rt := by
  have hobj : getObj a rt = .ok (.list items) rt := by simp [getObj, hget]
  have htp : typeOf (.ref a) rt = .ok (.cls "list") rt := by
    simp [typeOf, hobj, bind, EStateM.bind, pure, EStateM.pure]
  have his : isType (.ref a) rt = .ok false rt := by
    simp [isType, hobj, bind, EStateM.bind, pure, EStateM.pure]
  have hul : Proto.userLookup (.cls "list") "__getattribute__" rt = .ok none rt := rfl
  have htl : Proto.typeLookup (.cls "list") name rt = .ok (some (.methDescr "list" name)) rt := by
    rcases hname with rfl | rfl | rfl <;> rfl
  have hgmi : (Proto.builtinOM P).getMethod ctx (.ref a) name rt = .ok (.methDescr "list" name, .ref a) rt := by
    show Proto.getMethodImpl (Proto.mkOM P 23) ctx (.ref a) name rt = _
    unfold Proto.getMethodImpl
    simp [htp, his, hul, htl, hobj, bind, EStateM.bind, pure, EStateM.pure]
  show extGetMethod (Proto.builtinOM P) ctx (.ref a) name rt = _
  unfold extGetMethod
  simp [hobj, hgmi, bind, EStateM.bind]

private theorem u_cmp_str (P : Program) (ctx : Ctx) (rt : Rt) (a b : String) (op : Nat)
    (hop : op = 2 ∨ op = 3) :
    (RomiPy.extOM P).richCompare ctx (.str a) (.str b) op rt =
      .ok (.bool (if op = 2 then a == b else a != b)) rt := by
  have huEq : Proto.userLookup (.cls "str") "__eq__" rt = .ok none rt := rfl
  have huNe : Proto.userLookup (.cls "str") "__ne__" rt = .ok none rt := rfl
  have hbeq : (compare a b == .eq) = (a == b) := by
    by_cases hab : a = b
    · subst hab; simp [Std.LawfulEqOrd.compare_eq_iff_eq]
    · have hne : compare a b ≠ .eq := by
        intro h; exact hab ((Std.LawfulEqOrd.compare_eq_iff_eq (a := a) (b := b)).mp h)
      rw [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr hab]
  have hbne : (compare a b != .eq) = (a != b) := by
    by_cases hab : a = b
    · subst hab; simp [Std.LawfulEqOrd.compare_eq_iff_eq]
    · have hne : compare a b ≠ .eq := by
        intro h; exact hab ((Std.LawfulEqOrd.compare_eq_iff_eq (a := a) (b := b)).mp h)
      simp only [bne]
      rw [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr hab]
  show Proto.richCompareImpl (Proto.mkOM P 23) ctx (.str a) (.str b) op rt = _
  rcases hop with rfl | rfl
  · unfold Proto.richCompareImpl
    simp [typeOf, immType, Proto.cmpDunder, Proto.opSwap, huEq, isSubtype, mroOf, Proto.payload,
      Proto.builtinCompare, Proto.ordResult, hbeq, bind, EStateM.bind, pure, EStateM.pure]
  · unfold Proto.richCompareImpl
    simp [typeOf, immType, Proto.cmpDunder, Proto.opSwap, huNe, isSubtype, mroOf, Proto.payload,
      Proto.builtinCompare, Proto.ordResult, hbne, bind, EStateM.bind, pure, EStateM.pure]

private theorem u_str_split_call (P : Program) (ctx : Ctx) (rt : Rt) (s : String) :
    (RomiPy.extOM P).call ctx (.methDescr "str" "split") [.str s, .str "/"] [] rt =
      .ok (.ref rt.heap.size)
        { rt with heap := rt.heap.push (.list ((splitOnSlash s).map Val.str).toArray) } := by
  show extCall (Proto.builtinOM P) ctx (.methDescr "str" "split") [.str s, .str "/"] [] rt = _
  unfold extCall
  simp [splitOnSlash, mkList, alloc, bind, EStateM.bind, pure, EStateM.pure]

private theorem u_str_startswith_call (P : Program) (ctx : Ctx) (rt : Rt) (s : String) :
    (RomiPy.extOM P).call ctx (.methDescr "str" "startswith") [.str s, .str "/"] [] rt =
      .ok (.bool (s.startsWith "/")) rt := by
  show extCall (Proto.builtinOM P) ctx (.methDescr "str" "startswith") [.str s, .str "/"] [] rt = _
  unfold extCall
  simp [bind, EStateM.bind, pure, EStateM.pure]

private theorem u_str_endswith_tup_call (P : Program) (ctx : Ctx) (rt : Rt) (s : String) (tAddr : Nat)
    (ht : rt.heap[tAddr]? = some (.tuple #[.str "/.", .str "/.."])) :
    (RomiPy.extOM P).call ctx (.methDescr "str" "endswith") [.str s, .ref tAddr] [] rt =
      .ok (.bool (s.endsWith "/." || s.endsWith "/..")) rt := by
  show extCall (Proto.builtinOM P) ctx (.methDescr "str" "endswith") [.str s, .ref tAddr] [] rt = _
  unfold extCall
  have hget : getObj tAddr rt = .ok (.tuple #[.str "/.", .str "/.."]) rt := by simp [getObj, ht]
  simp [hget, bind, EStateM.bind, pure, EStateM.pure]

private theorem u_str_join_call (P : Program) (ctx : Ctx) (rt : Rt) (outAddr : Nat) (acc : List String)
    (ho : rt.heap[outAddr]? = some (.list (acc.map Val.str).toArray)) :
    (RomiPy.extOM P).call ctx (.methDescr "str" "join") [.str "/", .ref outAddr] [] rt =
      .ok (.str (joinStrs "/" acc)) rt := by
  have hget : getObj outAddr rt = .ok (.list (acc.map Val.str).toArray) rt := by simp [getObj, ho]
  have hmap : ∀ (f : Val × Nat → RM String)
      (hf : ∀ s i rt', f (.str s, i) rt' = .ok s rt')
      (xs : List String) (i : Nat),
      List.mapM (m := RM) f ((xs.map Val.str).zipIdx i) rt = .ok xs rt := by
    intro f hf xs
    induction xs with
    | nil => intro i; rfl
    | cons x xs ih =>
      intro i
      rw [List.map_cons, List.zipIdx_cons, List.mapM_cons]
      simp only [bind, EStateM.bind, pure, EStateM.pure, hf x i rt, ih (i + 1)]
  show extCall (Proto.builtinOM P) ctx (.methDescr "str" "join") [.str "/", .ref outAddr] [] rt = _
  unfold extCall
  simp only [hget, bind, EStateM.bind, List.isEmpty_nil, ↓reduceIte]
  rw [hmap _ (fun s i rt' => rfl) acc 0]
  rfl

private theorem u_list_append_call (P : Program) (ctx : Ctx) (rt : Rt) (outAddr : Nat)
    (acc : List String) (x : String)
    (ho : rt.heap[outAddr]? = some (.list (acc.map Val.str).toArray)) :
    (RomiPy.extOM P).call ctx (.methDescr "list" "append") [.ref outAddr, .str x] [] rt =
      .ok .none { rt with heap := rt.heap.setIfInBounds outAddr (.list ((acc ++ [x]).map Val.str).toArray) } := by
  have hget : getObj outAddr rt = .ok (.list (acc.map Val.str).toArray) rt := by simp [getObj, ho]
  show extCall (Proto.builtinOM P) ctx (.methDescr "list" "append") [.ref outAddr, .str x] [] rt = _
  unfold extCall
  show Proto.callImpl P (Proto.mkOM P 23) ctx (.methDescr "list" "append") [.ref outAddr, .str x] [] rt = _
  unfold Proto.callImpl
  simp [Proto.callMethod, Proto.payload, typeOf, isSubtype, mroOf, builtinMro, excBase, isBuiltinExcName,
    listAppend, hget, setObj, List.map_append, bind, EStateM.bind, pure, EStateM.pure]

private theorem u_list_pop_call (P : Program) (ctx : Ctx) (rt : Rt) (outAddr : Nat)
    (acc : List String) (hne : acc ≠ [])
    (ho : rt.heap[outAddr]? = some (.list (acc.map Val.str).toArray)) :
    (RomiPy.extOM P).call ctx (.methDescr "list" "pop") [.ref outAddr] [] rt =
      .ok ((acc.map Val.str).toArray.getD (acc.length - 1) .null)
        { rt with heap := rt.heap.setIfInBounds outAddr (.list (acc.dropLast.map Val.str).toArray) } := by
  have hlen : 0 < acc.length := by cases acc with | nil => contradiction | cons _ _ => simp
  have hget : getObj outAddr rt = .ok (.list (acc.map Val.str).toArray) rt := by simp [getObj, ho]
  have herase_list : ∀ (xs : List String), xs ≠ [] →
      (xs.map Val.str).eraseIdx (xs.length - 1) = xs.dropLast.map Val.str := by
    intro xs
    induction xs with
    | nil => intro h; contradiction
    | cons a as ih =>
      intro _
      cases as with
      | nil => simp
      | cons b bs =>
        have : (a :: b :: bs).length - 1 = (b :: bs).length := by simp
        rw [this]
        have ih' := ih (List.cons_ne_nil b bs)
        simp only [List.map_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil b bs)]
        change Val.str a :: (List.map Val.str (b :: bs)).eraseIdx ((b :: bs).length - 1) = _
        rw [ih']
  have herase : (acc.map Val.str).toArray.eraseIdxIfInBounds (acc.length - 1) = (acc.dropLast.map Val.str).toArray := by
    apply Array.ext'
    simp [herase_list acc hne]
  have hne_arr : (acc.map Val.str).toArray ≠ #[] := by
    intro h
    have : (acc.map Val.str).toArray.size = 0 := by rw [h]; rfl
    simp at this
    exact hne this
  have hnb : ¬((acc.length : Int) - 1 < 0 ∨ (acc.length : Int) ≤ (acc.length : Int) - 1) := by omega
  show extCall (Proto.builtinOM P) ctx (.methDescr "list" "pop") [.ref outAddr] [] rt = _
  unfold extCall
  show Proto.callImpl P (Proto.mkOM P 23) ctx (.methDescr "list" "pop") [.ref outAddr] [] rt = _
  unfold Proto.callImpl
  simp [Proto.callMethod, Proto.payload, typeOf, isSubtype, mroOf, builtinMro, excBase, isBuiltinExcName,
    getObj, ho, setObj, hne_arr, hnb, herase, bind, EStateM.bind, pure, EStateM.pure, Array.getD]

private theorem u_list_insert0_call (P : Program) (ctx : Ctx) (rt : Rt) (outAddr : Nat)
    (acc : List String)
    (ho : rt.heap[outAddr]? = some (.list (acc.map Val.str).toArray)) :
    (RomiPy.extOM P).call ctx (.methDescr "list" "insert") [.ref outAddr, .int 0, .str ""] [] rt =
      .ok .none { rt with heap := rt.heap.setIfInBounds outAddr (.list (("" :: acc).map Val.str).toArray) } := by
  have hget : getObj outAddr rt = .ok (.list (acc.map Val.str).toArray) rt := by simp [getObj, ho]
  show extCall (Proto.builtinOM P) ctx (.methDescr "list" "insert") [.ref outAddr, .int 0, .str ""] [] rt = _
  unfold extCall
  show Proto.callImpl P (Proto.mkOM P 23) ctx (.methDescr "list" "insert") [.ref outAddr, .int 0, .str ""] [] rt = _
  unfold Proto.callImpl
  simp [Proto.callMethod, Proto.payload, typeOf, isSubtype, mroOf, builtinMro, excBase, isBuiltinExcName,
    hget, setObj, show min (0 : Int) (acc.length : Int) = 0 by omega,
    bind, EStateM.bind, pure, EStateM.pure]

private theorem u_list_bool (P : Program) (ctx : Ctx) (rt : Rt) (outAddr : Nat)
    (acc : List String)
    (ho : rt.heap[outAddr]? = some (.list (acc.map Val.str).toArray)) :
    (RomiPy.extOM P).isTrue ctx (.ref outAddr) rt = .ok (!acc.isEmpty) rt := by
  have hget : getObj outAddr rt = .ok (.list (acc.map Val.str).toArray) rt := by simp [getObj, ho]
  show Proto.isTrueImpl (Proto.mkOM P 23) ctx (.ref outAddr) rt = _
  unfold Proto.isTrueImpl
  have hbl : (Proto.mkOM P 23).length ctx (.ref outAddr) rt = .ok (Int.ofNat acc.length) rt := by
    show Proto.lengthImpl (Proto.mkOM P 22) ctx (.ref outAddr) rt = _
    unfold Proto.lengthImpl
    simp [hget, bind, EStateM.bind, pure, EStateM.pure]
  have hul : Proto.userLookup (.cls "list") "__bool__" rt = .ok none rt := rfl
  have hul2 : Proto.userLookup (.cls "list") "__len__" rt = .ok none rt := rfl
  simp [typeOf, hget, hul, hul2, hbl, bind, EStateM.bind, pure, EStateM.pure]
  cases acc <;> simp

private theorem u_list_get0 (P : Program) (ctx : Ctx) (rt : Rt) (outAddr : Nat)
    (first : String) (rest : List String)
    (ho : rt.heap[outAddr]? = some (.list ((first :: rest).map Val.str).toArray)) :
    (RomiPy.extOM P).binaryOp ctx 26 (.ref outAddr) (.int 0) rt = .ok (.str first) rt := by
  have hget : getObj outAddr rt = .ok (.list ((first :: rest).map Val.str).toArray) rt := by simp [getObj, ho]
  have hu1 : Proto.userLookup (.cls "list") "__getitem__" rt = .ok none rt := rfl
  have hs0 : ¬(PyLean.ssizeMax < 0 ∨ 0 < PyLean.ssizeMin) := by decide
  show Proto.binaryOpImpl (Proto.mkOM P 23) ctx 26 (.ref outAddr) (.int 0) rt = _
  unfold Proto.binaryOpImpl
  simp only [show ((26 : Nat) == 26) = true from rfl, ↓reduceIte]
  unfold Proto.getItemImpl
  simp [typeOf, hget, hu1, Proto.payload, Proto.asIndex, Proto.indexSsize, hs0,
    show ¬((rest.length : Int) + 1 ≤ 0) by omega,
    bind, EStateM.bind, pure, EStateM.pure]

private theorem u_step_pjif (P : Program) (co : Code) (hco : P[2]? = some co)
    (rt : Rt) (fast : Array Val) (b : Bool) (arg ip next : Nat) (rest : List Val)
    (hfetch : co.instrs[next]? = some { op := .POP_JUMP_IF_FALSE, arg := arg })
    (hnt : co.instrs[next + 2]?.map (·.op) = some .NOT_TAKEN) :
    StepsTo P (RomiPy.extOM P) 1
      (mkUSt rt fast ip next (.bool b :: rest))
      (mkUSt rt fast next (if !b then next + 2 + arg else next + 3) rest) := by
  have hc : (uninstr Op.POP_JUMP_IF_FALSE).deopt.caches = 1 := rfl
  have hf : (P[2]?).bind (·.instrs[next]?) = some { op := .POP_JUMP_IF_FALSE, arg := arg } := by
    rw [hco]; exact hfetch
  refine StepsTo.single P (RomiPy.extOM P) _ _ fun ctx => ?_
  rw [RomiPy.stepInstr_fetch P (RomiPy.extOM P) ctx (mkUSt rt fast ip next (.bool b :: rest)) { op := .POP_JUMP_IF_FALSE, arg := arg } hf rfl]
  cases b <;>
  simp [mkUSt, execOp, POP_JUMP_IF_FALSE, _POP_JUMP_IF_FALSE, jumpIf, nextIsNotTaken, jumpBy,
    getCode, getNext, beginInstr, hco, hc, Nat.add_assoc, hnt,
    PyLean.Bytecode.stk, popN, pushAll, BM.lift,
    afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.POP_JUMP_IF_FALSE = 2 from rfl] <;> omega

private theorem u_step_pjit (P : Program) (co : Code) (hco : P[2]? = some co)
    (rt : Rt) (fast : Array Val) (b : Bool) (arg ip next : Nat) (rest : List Val)
    (hfetch : co.instrs[next]? = some { op := .POP_JUMP_IF_TRUE, arg := arg })
    (hnt : co.instrs[next + 2]?.map (·.op) = some .NOT_TAKEN) :
    StepsTo P (RomiPy.extOM P) 1
      (mkUSt rt fast ip next (.bool b :: rest))
      (mkUSt rt fast next (if b then next + 2 + arg else next + 3) rest) := by
  have hc : (uninstr Op.POP_JUMP_IF_TRUE).deopt.caches = 1 := rfl
  have hf : (P[2]?).bind (·.instrs[next]?) = some { op := .POP_JUMP_IF_TRUE, arg := arg } := by
    rw [hco]; exact hfetch
  refine StepsTo.single P (RomiPy.extOM P) _ _ fun ctx => ?_
  rw [RomiPy.stepInstr_fetch P (RomiPy.extOM P) ctx (mkUSt rt fast ip next (.bool b :: rest)) { op := .POP_JUMP_IF_TRUE, arg := arg } hf rfl]
  cases b <;>
  simp [mkUSt, execOp, POP_JUMP_IF_TRUE, _POP_JUMP_IF_TRUE, jumpIf, nextIsNotTaken, jumpBy,
    getCode, getNext, beginInstr, hco, hc, Nat.add_assoc, hnt,
    PyLean.Bytecode.stk, popN, pushAll, BM.lift,
    afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.POP_JUMP_IF_TRUE = 2 from rfl] <;> omega

private theorem u_step_jb (P : Program) (co : Code) (hco : P[2]? = some co)
    (rt : Rt) (fast : Array Val) (arg ip next : Nat) (stack0 : List Val)
    (hpend : rt.pendingExc = .null)
    (hfetch : co.instrs[next]? = some { op := .JUMP_BACKWARD, arg := arg }) :
    StepsTo P (RomiPy.extOM P) 1
      (mkUSt rt fast ip next stack0)
      (mkUSt rt fast next (next + 2 - arg) stack0) := by
  have hc : (uninstr Op.JUMP_BACKWARD).deopt.caches = 1 := rfl
  have hf : (P[2]?).bind (·.instrs[next]?) = some { op := .JUMP_BACKWARD, arg := arg } := by
    rw [hco]; exact hfetch
  refine StepsTo.single P (RomiPy.extOM P) _ _ fun ctx => ?_
  rw [RomiPy.stepInstr_fetch P (RomiPy.extOM P) ctx (mkUSt rt fast ip next stack0) { op := .JUMP_BACKWARD, arg := arg } hf rfl]
  simp [mkUSt, execOp, JUMP_BACKWARD, _SPECIALIZE_JUMP_BACKWARD, _CHECK_PERIODIC, checkPeriodics,
    JUMP_BACKWARD_NO_INTERRUPT, hpend, jumpBy, beginInstr, hc,
    BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
    afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.JUMP_BACKWARD = 2 from rfl]
  omega

private theorem u_step_load_attr_meth (P : Program) (co : Code) (hco : P[2]? = some co)
    (rt : Rt) (fast : Array Val) (recv : Val) (name : String) (arg ip next : Nat) (rest : List Val)
    (hfetch : co.instrs[next]? = some { op := .LOAD_ATTR, arg := arg })
    (hodd : arg &&& 1 = 1)
    (hname : co.names[arg >>> 1]? = some name)
    (hgm : ∀ ctx, (RomiPy.extOM P).getMethod ctx recv name rt = .ok (.methDescr (match recv with | .str _ => "str" | _ => "list") name, recv) rt) :
    StepsTo P (RomiPy.extOM P) 1
      (mkUSt rt fast ip next (recv :: rest))
      (mkUSt rt fast next (next + 10)
        (recv :: .methDescr (match recv with | .str _ => "str" | _ => "list") name :: rest)) := by
  have hc : (uninstr Op.LOAD_ATTR).deopt.caches = 9 := rfl
  have hf : (P[2]?).bind (·.instrs[next]?) = some { op := .LOAD_ATTR, arg := arg } := by
    rw [hco]; exact hfetch
  refine StepsTo.single P (RomiPy.extOM P) _ _ fun ctx => ?_
  rw [RomiPy.stepInstr_fetch P (RomiPy.extOM P) ctx (mkUSt rt fast ip next (recv :: rest)) { op := .LOAD_ATTR, arg := arg } hf rfl]
  cases recv <;>
  simp [mkUSt, execOp, LOAD_ATTR, _SPECIALIZE_LOAD_ATTR, _LOAD_ATTR, getName, getCode, hco,
    hc, hodd, hname, hgm ctx, beginInstr,
    PyLean.Bytecode.stk, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
    afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.LOAD_ATTR = 10 from rfl]

private theorem u_step_call (P : Program) (co : Code) (hco : P[2]? = some co)
    (rt rt' : Rt) (fast : Array Val) (m : String) (cls : String) (self : Val)
    (args : List Val) (res : Val) (ip next : Nat) (rest : List Val)
    (hpend : rt'.pendingExc = .null)
    (hfetch : co.instrs[next]? = some { op := .CALL, arg := args.length })
    (hcall : ∀ ctx, (RomiPy.extOM P).call ctx (.methDescr cls m) (self :: args) [] rt = .ok res rt')
    (hself_ne : self ≠ .null := by simp) :
    StepsTo P (RomiPy.extOM P) 1
      (mkUSt rt fast ip next (args.reverse ++ self :: .methDescr cls m :: rest))
      (mkUSt rt' fast next (next + 4) (res :: rest)) := by
  have hc : (uninstr Op.CALL).deopt.caches = 3 := rfl
  have hf : (P[2]?).bind (·.instrs[next]?) = some { op := .CALL, arg := args.length } := by
    rw [hco]; exact hfetch
  have htake : (args.reverse ++ self :: .methDescr cls m :: rest).take (args.length + 2) =
      args.reverse ++ [self, .methDescr cls m] := by
    rw [show args.reverse ++ self :: .methDescr cls m :: rest = (args.reverse ++ [self, .methDescr cls m]) ++ rest by simp [List.append_assoc]]
    have hlen : (args.reverse ++ [self, .methDescr cls m]).length = args.length + 2 := by simp
    rw [← hlen, List.take_left]
  have hdrop : (args.reverse ++ self :: .methDescr cls m :: rest).drop (args.length + 2) = rest := by
    rw [show args.reverse ++ self :: .methDescr cls m :: rest = (args.reverse ++ [self, .methDescr cls m]) ++ rest by simp [List.append_assoc]]
    have hlen : (args.reverse ++ [self, .methDescr cls m]).length = args.length + 2 := by simp
    rw [← hlen, List.drop_left]
  refine StepsTo.single P (RomiPy.extOM P) _ _ fun ctx => ?_
  rw [RomiPy.stepInstr_fetch P (RomiPy.extOM P) ctx _ { op := .CALL, arg := args.length } hf rfl]
  simp [mkUSt, execOp, CALL, _SPECIALIZE_CALL, _MAYBE_EXPAND_METHOD, _DO_CALL,
    _CHECK_PERIODIC_AT_END, checkPeriodicsAtEnd, checkPeriodics, hpend, hself_ne,
    methodParts, isFunction, withSelf, hcall ctx, beginInstr, hc,
    PyLean.Bytecode.stk, peekN, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
    htake, hdrop, List.length_append, List.length_reverse, List.reverse_append, List.reverse_reverse,
    afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.CALL = 4 from rfl]

private theorem u_step_pop_top (P : Program) (co : Code) (hco : P[2]? = some co)
    (rt : Rt) (fast : Array Val) (x : Val) (ip next : Nat) (rest : List Val)
    (hfetch : co.instrs[next]? = some { op := .POP_TOP, arg := 0 }) :
    StepsTo P (RomiPy.extOM P) 1
      (mkUSt rt fast ip next (x :: rest))
      (mkUSt rt fast next (next + 1) rest) := by
  have hc : (uninstr Op.POP_TOP).deopt.caches = 0 := rfl
  have hf : (P[2]?).bind (·.instrs[next]?) = some { op := .POP_TOP, arg := 0 } := by
    rw [hco]; exact hfetch
  refine StepsTo.single P (RomiPy.extOM P) _ _ fun ctx => ?_
  rw [RomiPy.stepInstr_fetch P (RomiPy.extOM P) ctx (mkUSt rt fast ip next (x :: rest)) { op := .POP_TOP, arg := 0 } hf rfl]
  simp [mkUSt, execOp, POP_TOP, beginInstr, hc,
    PyLean.Bytecode.stk, popN, pushAll, BM.lift,
    afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.POP_TOP = 1 from rfl]

private theorem u_step_to_bool_val (P : Program) (co : Code) (hco : P[2]? = some co)
    (rt : Rt) (fast : Array Val) (v : Val) (b : Bool) (ip next : Nat) (rest : List Val)
    (hfetch : co.instrs[next]? = some { op := .TO_BOOL, arg := 0 })
    (htr : ∀ ctx, (RomiPy.extOM P).isTrue ctx v rt = .ok b rt) :
    StepsTo P (RomiPy.extOM P) 1
      (mkUSt rt fast ip next (v :: rest))
      (mkUSt rt fast next (next + 4) (.bool b :: rest)) := by
  have hc : (uninstr Op.TO_BOOL).deopt.caches = 3 := rfl
  have hf : (P[2]?).bind (·.instrs[next]?) = some { op := .TO_BOOL, arg := 0 } := by
    rw [hco]; exact hfetch
  refine StepsTo.single P (RomiPy.extOM P) _ _ fun ctx => ?_
  rw [RomiPy.stepInstr_fetch P (RomiPy.extOM P) ctx (mkUSt rt fast ip next (v :: rest)) { op := .TO_BOOL, arg := 0 } hf rfl]
  simp [mkUSt, execOp, TO_BOOL, _SPECIALIZE_TO_BOOL, _TO_BOOL, htr ctx, beginInstr, hc,
    PyLean.Bytecode.stk, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
    afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.TO_BOOL = 4 from rfl]

/-- Bytecode refinement statement for `urllib3.util.url._remove_path_dot_segments`:
for **all** `path : String`, any `P ← UserBytecode.Urllib3.loadProgram` (with the real
heap-allocated `("/.", "/..")` tuple), any clean runtime `rt` with recursion headroom,
and any fuel `25 * (splitOnSlash path).length + 80 ≤ fuel`, executing the real CPython
3.15.2 bytecode via `RomiPy.evalFunc` under `RomiPy.extOM` returns
`.ok (.str (removePathDotSegmentsStr path)) rt'` for some final runtime `rt'`. -/
def Urllib3Refines : Prop :=
  ∀ (path : String) (fuel : Nat) (P : Program) (rt0 rt : Rt),
    UserBytecode.Urllib3.loadProgram rt0 = .ok P rt →
    rt.pendingExc = .null →
    0 < rt.pyRecursionRemaining →
    25 * (splitOnSlash path).length + 80 ≤ fuel →
    ∃ rt',
      RomiPy.evalFunc P (RomiPy.extOM P) fuel
        UserBytecode.Urllib3.codeIdx_remove_path_dot_segments
        [.str path] .null .null rt =
      .ok (.str (removePathDotSegmentsStr path)) rt'

private theorem u_rt_set_out (rtSeg : Rt) (segAddr outAddr : Nat) (hsz : rtSeg.heap.size = outAddr)
    (acc acc' : List String) :
    { ({ rtSeg with heap := rtSeg.heap.push (.list (acc.map Val.str).toArray) } : Rt) with
        heap := (rtSeg.heap.push (.list (acc.map Val.str).toArray)).setIfInBounds outAddr (.list (acc'.map Val.str).toArray) } =
      { rtSeg with heap := rtSeg.heap.push (.list (acc'.map Val.str).toArray) } := by
  dsimp only
  congr 1
  apply Array.ext
  · simp [Array.size_setIfInBounds, Array.size_push]
  · intro i hi1 hi2
    apply Option.some.inj
    rw [← Array.getElem?_eq_getElem hi1, ← Array.getElem?_eq_getElem hi2]
    rw [Array.getElem?_setIfInBounds]
    by_cases heq : i = outAddr
    · subst heq
      rw [if_pos (by simp [Array.size_push, hsz])]
      simp [Array.getElem?_push, hsz.symm]
    · rw [if_neg (by omega)]
      simp only [Array.getElem?_push, show i ≠ rtSeg.heap.size by omega, ↓reduceIte]

set_option maxRecDepth 2048 in
private theorem u_prefix_steps (P : Program) (co : Code) (tAddr : Nat)
    (hco : P[2]? = some co)
    (hco_eq : co = { UserBytecode.Urllib3.code_0 with consts := #[.str "/", .str ".", .str "..", .ref tAddr] })
    (path : String) (rtBase : Rt) (hpendB : rtBase.pendingExc = .null) :
    let segs := splitOnSlash path
    let segAddr := rtBase.heap.size
    let outAddr := segAddr + 1
    let rtSeg : Rt := { rtBase with heap := rtBase.heap.push (.list (segs.map Val.str).toArray) }
    let rtOut0 : Rt := { rtSeg with heap := rtSeg.heap.push (.list #[]) }
    StepsTo P (RomiPy.extOM P) 10
      (mkUSt rtBase #[.str path, .null, .null, .null] 0 0 [])
      (mkUSt rtOut0 #[.str path, .ref segAddr, .ref outAddr, .null] 22 24 [.tagged 0, .ref segAddr]) := by
  intro segs segAddr outAddr rtSeg rtOut0
  subst hco_eq
  have hf : ∀ {idx : Nat} {ins : Instr},
      ({ UserBytecode.Urllib3.code_0 with consts := #[.str "/", .str ".", .str "..", .ref tAddr] } : Code).instrs[idx]? = some ins →
      (P[2]?).bind (·.instrs[idx]?) = some ins := by intro idx ins hi; rw [hco]; exact hi
  have hrt_seg0 : rtOut0.heap[segAddr]? = some (.list (segs.map Val.str).toArray) := by
    have hsz : rtSeg.heap.size = segAddr + 1 := by simp [rtSeg, segAddr]
    show (rtSeg.heap.push _)[segAddr]? = _
    rw [Array.getElem?_push, if_neg (by omega)]
    change (rtBase.heap.push _)[segAddr]? = _
    rw [Array.getElem?_push]; simp [segAddr]
  have p0 : StepsTo P (RomiPy.extOM P) 1
      (mkUSt rtBase #[.str path, .null, .null, .null] 0 0 [])
      (mkUSt rtBase #[.str path, .null, .null, .null] 0 2 []) :=
    StepsTo.single _ _ _ _ fun ctx => RomiPy.resume_step P (RomiPy.extOM P) _ { op := .RESUME, arg := 0 } (hf rfl) rfl hpendB ctx
  have p2 : StepsTo P (RomiPy.extOM P) 1
      (mkUSt rtBase #[.str path, .null, .null, .null] 0 2 [])
      (mkUSt rtBase #[.str path, .null, .null, .null] 2 3 [.str path]) :=
    StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step P (RomiPy.extOM P) _ { op := .LOAD_FAST_BORROW, arg := 0 } (.str path) (hf rfl) (Or.inr rfl) rfl rfl ctx
  have p3 := u_step_load_attr_meth P _ hco rtBase #[.str path, .null, .null, .null] (.str path) "split" 1 2 3 [] rfl rfl rfl
    (fun ctx => u_str_getMethod P ctx rtBase path "split" (Or.inl rfl))
  have p13 : StepsTo P (RomiPy.extOM P) 1
      (mkUSt rtBase #[.str path, .null, .null, .null] 3 13 [.str path, .methDescr "str" "split"])
      (mkUSt rtBase #[.str path, .null, .null, .null] 13 14 [.str "/", .str path, .methDescr "str" "split"]) :=
    StepsTo.single _ _ _ _ fun ctx => by simpa [mkUSt, show instrSize Op.LOAD_CONST = 1 from rfl] using RomiPy.load_const_step P (RomiPy.extOM P) _ { op := .LOAD_CONST, arg := 0 } _ (.str "/") (hf rfl) rfl hco rfl ctx
  have p14 := u_step_call P _ hco rtBase rtSeg #[.str path, .null, .null, .null] "split" "str" (.str path) [.str "/"] (.ref segAddr) 13 14 [] hpendB rfl
    (fun ctx => u_str_split_call P ctx rtBase path)
  have p18 : StepsTo P (RomiPy.extOM P) 1
      (mkUSt rtSeg #[.str path, .null, .null, .null] 14 18 [.ref segAddr])
      (mkUSt rtSeg #[.str path, .ref segAddr, .null, .null] 18 19 []) :=
    StepsTo.single _ _ _ _ fun ctx => by
      have hset : (#[.str path, .null, .null, .null] : Array Val).setIfInBounds 1 (.ref segAddr) =
          #[.str path, .ref segAddr, .null, .null] := rfl
      have hstep := RomiPy.store_fast_step P (RomiPy.extOM P) (mkUSt rtSeg #[.str path, .null, .null, .null] 14 18 [.ref segAddr]) { op := .STORE_FAST, arg := 1 } (.ref segAddr) [] (hf rfl) rfl rfl (by simp [mkUSt]) ctx
      simp only [mkUSt, show instrSize Op.STORE_FAST = 1 from rfl] at hstep
      rw [hset] at hstep; exact hstep
  have p19 : StepsTo P (RomiPy.extOM P) 1
      (mkUSt rtSeg #[.str path, .ref segAddr, .null, .null] 18 19 [])
      (mkUSt rtOut0 #[.str path, .ref segAddr, .null, .null] 19 20 [.ref outAddr]) :=
    StepsTo.single _ _ _ _ fun ctx => by
      rw [RomiPy.stepInstr_fetch P (RomiPy.extOM P) ctx _ { op := .BUILD_LIST, arg := 0 } (hf rfl) rfl]
      simp [mkUSt, execOp, BUILD_LIST, mkList, alloc, beginInstr,
        rtOut0, rtSeg, segAddr, outAddr,
        PyLean.Bytecode.stk, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
        afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.BUILD_LIST = 1 from rfl]
  have p20 : StepsTo P (RomiPy.extOM P) 1
      (mkUSt rtOut0 #[.str path, .ref segAddr, .null, .null] 19 20 [.ref outAddr])
      (mkUSt rtOut0 #[.str path, .ref segAddr, .ref outAddr, .null] 20 21 []) :=
    StepsTo.single _ _ _ _ fun ctx => by
      have hset : (#[.str path, .ref segAddr, .null, .null] : Array Val).setIfInBounds 2 (.ref outAddr) =
          #[.str path, .ref segAddr, .ref outAddr, .null] := rfl
      have hstep := RomiPy.store_fast_step P (RomiPy.extOM P) (mkUSt rtOut0 #[.str path, .ref segAddr, .null, .null] 19 20 [.ref outAddr]) { op := .STORE_FAST, arg := 2 } (.ref outAddr) [] (hf rfl) rfl rfl (by simp [mkUSt]) ctx
      simp only [mkUSt, show instrSize Op.STORE_FAST = 1 from rfl] at hstep
      rw [hset] at hstep; exact hstep
  have p21 : StepsTo P (RomiPy.extOM P) 1
      (mkUSt rtOut0 #[.str path, .ref segAddr, .ref outAddr, .null] 20 21 [])
      (mkUSt rtOut0 #[.str path, .ref segAddr, .ref outAddr, .null] 21 22 [.ref segAddr]) :=
    StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step P (RomiPy.extOM P) _ { op := .LOAD_FAST, arg := 1 } (.ref segAddr) (hf rfl) (Or.inl rfl) rfl rfl ctx
  have p22 : StepsTo P (RomiPy.extOM P) 1
      (mkUSt rtOut0 #[.str path, .ref segAddr, .ref outAddr, .null] 21 22 [.ref segAddr])
      (mkUSt rtOut0 #[.str path, .ref segAddr, .ref outAddr, .null] 22 24 [.tagged 0, .ref segAddr]) :=
    StepsTo.single _ _ _ _ fun ctx => by
      rw [RomiPy.stepInstr_fetch P (RomiPy.extOM P) ctx _ { op := .GET_ITER, arg := 0 } (hf rfl) rfl]
      have hhi : hasIterItem (.ref segAddr) rtOut0 = .ok true rtOut0 := by
        simp [hasIterItem, getObj, hrt_seg0, bind, EStateM.bind, pure, EStateM.pure]
      have hc : (uninstr Op.GET_ITER).deopt.caches = 1 := rfl
      simp [mkUSt, execOp, GET_ITER, _SPECIALIZE_GET_ITER, _GET_ITER, getIterStack, hhi, getCode, hco, beginInstr, hc,
        PyLean.Bytecode.stk, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
        afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.GET_ITER = 2 from rfl]
  exact p0.trans (p2.trans (p3.trans (p13.trans (p14.trans (p18.trans (p19.trans (p20.trans (p21.trans p22))))))))

set_option maxRecDepth 2048 in
private theorem u_tail_from196 (P : Program) (co : Code) (tAddr segAddr outAddr : Nat)
    (htramp : P[0]? = some RomiPy.trampolineCode)
    (hco : P[2]? = some co)
    (hco_eq : co = { UserBytecode.Urllib3.code_0 with consts := #[.str "/", .str ".", .str "..", .ref tAddr] })
    (path : String) (rtSeg : Rt) (hsz : rtSeg.heap.size = outAddr)
    (hpend : rtSeg.pendingExc = .null) (out2 : List String) (lastSeg : Val) (ip2 k2 : Nat) (hk2 : 7 ≤ k2) :
    let rtO := { rtSeg with heap := rtSeg.heap.push (.list (out2.map Val.str).toArray) }
    runLoop P (RomiPy.extOM P) k2
      (mkUSt rtO #[.str path, .ref segAddr, .ref outAddr, lastSeg] ip2 196 []) =
    .ok (.str (joinStrs "/" out2)) { rtO with pyRecursionRemaining := rtO.pyRecursionRemaining + 1 } := by
  intro rtO
  subst hco_eq
  have hf : ∀ {idx : Nat} {ins : Instr},
      ({ UserBytecode.Urllib3.code_0 with consts := #[.str "/", .str ".", .str "..", .ref tAddr] } : Code).instrs[idx]? = some ins →
      (P[2]?).bind (·.instrs[idx]?) = some ins := by intro idx ins hi; rw [hco]; exact hi
  have hrt_out : rtO.heap[outAddr]? = some (.list (out2.map Val.str).toArray) := by
    show (rtSeg.heap.push _)[outAddr]? = _; rw [Array.getElem?_push]; simp [hsz]
  have j196 : StepsTo P (RomiPy.extOM P) 1
      (mkUSt rtO #[.str path, .ref segAddr, .ref outAddr, lastSeg] ip2 196 [])
      (mkUSt rtO #[.str path, .ref segAddr, .ref outAddr, lastSeg] 196 197 [.str "/"]) :=
    StepsTo.single _ _ _ _ fun ctx => by simpa [mkUSt, show instrSize Op.LOAD_CONST = 1 from rfl] using RomiPy.load_const_step P (RomiPy.extOM P) _ { op := .LOAD_CONST, arg := 0 } _ (.str "/") (hf rfl) rfl hco rfl ctx
  have j197 := u_step_load_attr_meth P _ hco rtO #[.str path, .ref segAddr, .ref outAddr, lastSeg] (.str "/") "join" 13 196 197 [] rfl rfl rfl
    (fun ctx => u_str_getMethod P ctx rtO "/" "join" (Or.inr (Or.inr (Or.inr rfl))))
  have j207 : StepsTo P (RomiPy.extOM P) 1
      (mkUSt rtO #[.str path, .ref segAddr, .ref outAddr, lastSeg] 197 207 [.str "/", .methDescr "str" "join"])
      (mkUSt rtO #[.str path, .ref segAddr, .ref outAddr, lastSeg] 207 208 [.ref outAddr, .str "/", .methDescr "str" "join"]) :=
    StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step P (RomiPy.extOM P) _ { op := .LOAD_FAST_BORROW, arg := 2 } (.ref outAddr) (hf rfl) (Or.inr rfl) rfl rfl ctx
  have j208 := u_step_call P _ hco rtO rtO #[.str path, .ref segAddr, .ref outAddr, lastSeg] "join" "str" (.str "/") [.ref outAddr] (.str (joinStrs "/" out2)) 207 208 [] hpend rfl
    (fun ctx => u_str_join_call P ctx rtO outAddr out2 hrt_out)
  have hj := j196.trans (j197.trans (j207.trans j208))
  obtain ⟨kr, rfl⟩ : ∃ kr, k2 = 4 + (kr + 2) := ⟨k2 - 6, by omega⟩
  rw [hj (kr + 2)]
  exact RomiPy.return_value_top P (RomiPy.extOM P) kr _ (.str (joinStrs "/" out2)) [] _
    { op := .RETURN_VALUE, arg := 0 } htramp (hf rfl) rfl rfl rfl rfl rfl

set_option maxRecDepth 2048 in
private theorem u_tail_from156 (P : Program) (co : Code) (tAddr segAddr outAddr : Nat)
    (htramp : P[0]? = some RomiPy.trampolineCode)
    (hco : P[2]? = some co)
    (hco_eq : co = { UserBytecode.Urllib3.code_0 with consts := #[.str "/", .str ".", .str "..", .ref tAddr] })
    (path : String) (rtSeg : Rt) (hsz : rtSeg.heap.size = outAddr)
    (hpend : rtSeg.pendingExc = .null)
    (ht_t : rtSeg.heap[tAddr]? = some (.tuple #[.str "/.", .str "/.."]))
    (ht_lt : tAddr < outAddr)
    (out1 : List String) (lastSeg : Val) (ip1 k1 : Nat) (hk1 : 20 ≤ k1) :
    let out2 := if path.endsWith "/." || path.endsWith "/.." then out1 ++ [""] else out1
    let rtO1 : Rt := { rtSeg with heap := rtSeg.heap.push (.list (out1.map Val.str).toArray) }
    let rtO2 : Rt := { rtSeg with heap := rtSeg.heap.push (.list (out2.map Val.str).toArray) }
    runLoop P (RomiPy.extOM P) k1
      (mkUSt rtO1 #[.str path, .ref segAddr, .ref outAddr, lastSeg] ip1 156 []) =
    .ok (.str (joinStrs "/" out2)) { rtO2 with pyRecursionRemaining := rtO2.pyRecursionRemaining + 1 } := by
  intro out2 rtO1 rtO2
  subst hco_eq
  have hf : ∀ {idx : Nat} {ins : Instr},
      ({ UserBytecode.Urllib3.code_0 with consts := #[.str "/", .str ".", .str "..", .ref tAddr] } : Code).instrs[idx]? = some ins →
      (P[2]?).bind (·.instrs[idx]?) = some ins := by intro idx ins hi; rw [hco]; exact hi
  have hrt_t : rtO1.heap[tAddr]? = some (.tuple #[.str "/.", .str "/.."]) := by
    show (rtSeg.heap.push _)[tAddr]? = _; rw [Array.getElem?_push, if_neg (by omega)]; exact ht_t
  have hrt_out : rtO1.heap[outAddr]? = some (.list (out1.map Val.str).toArray) := by
    show (rtSeg.heap.push _)[outAddr]? = _; rw [Array.getElem?_push]; simp [hsz]
  have e156 : StepsTo P (RomiPy.extOM P) 1
      (mkUSt rtO1 #[.str path, .ref segAddr, .ref outAddr, lastSeg] ip1 156 [])
      (mkUSt rtO1 #[.str path, .ref segAddr, .ref outAddr, lastSeg] 156 157 [.str path]) :=
    StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step P (RomiPy.extOM P) _ { op := .LOAD_FAST_BORROW, arg := 0 } (.str path) (hf rfl) (Or.inr rfl) rfl rfl ctx
  have e157 := u_step_load_attr_meth P _ hco rtO1 #[.str path, .ref segAddr, .ref outAddr, lastSeg] (.str path) "endswith" 11 156 157 [] rfl rfl rfl
    (fun ctx => u_str_getMethod P ctx rtO1 path "endswith" (Or.inr (Or.inr (Or.inl rfl))))
  have e167 : StepsTo P (RomiPy.extOM P) 1
      (mkUSt rtO1 #[.str path, .ref segAddr, .ref outAddr, lastSeg] 157 167 [.str path, .methDescr "str" "endswith"])
      (mkUSt rtO1 #[.str path, .ref segAddr, .ref outAddr, lastSeg] 167 168 [.ref tAddr, .str path, .methDescr "str" "endswith"]) :=
    StepsTo.single _ _ _ _ fun ctx => RomiPy.load_const_step P (RomiPy.extOM P) _ { op := .LOAD_CONST, arg := 3 } _ (.ref tAddr) (hf rfl) rfl hco rfl ctx
  have e168 := u_step_call P _ hco rtO1 rtO1 #[.str path, .ref segAddr, .ref outAddr, lastSeg] "endswith" "str" (.str path) [.ref tAddr] (.bool (path.endsWith "/." || path.endsWith "/..")) 167 168 [] hpend rfl
    (fun ctx => u_str_endswith_tup_call P ctx rtO1 path tAddr hrt_t)
  have e172 := u_step_to_bool_val P _ hco rtO1 #[.str path, .ref segAddr, .ref outAddr, lastSeg] (.bool (path.endsWith "/." || path.endsWith "/..")) (path.endsWith "/." || path.endsWith "/..") 168 172 [] rfl
    (fun ctx => (ext_law P).true_bool ctx _ rtO1)
  have e176 := u_step_pjif P _ hco rtO1 #[.str path, .ref segAddr, .ref outAddr, lastSeg] (path.endsWith "/." || path.endsWith "/..") 18 172 176 [] rfl rfl
  have hpre_ew : StepsTo P (RomiPy.extOM P) 6
      (mkUSt rtO1 #[.str path, .ref segAddr, .ref outAddr, lastSeg] ip1 156 [])
      (mkUSt rtO1 #[.str path, .ref segAddr, .ref outAddr, lastSeg] 176 (if !(path.endsWith "/." || path.endsWith "/..") then 196 else 179) []) := by
    simpa using e156.trans (e157.trans (e167.trans (e168.trans (e172.trans e176))))
  cases hew : (path.endsWith "/." || path.endsWith "/..")
  · have ho2 : out2 = out1 := by simp [out2, hew]
    obtain ⟨k2, rfl⟩ : ∃ k2, k1 = 6 + k2 := ⟨k1 - 6, by omega⟩
    rw [hpre_ew k2]; simp [hew]
    simpa [rtO1, rtO2, ho2] using u_tail_from196 P _ tAddr segAddr outAddr htramp hco rfl path rtSeg hsz hpend out1 lastSeg 176 k2 (by omega)
  · have ho2 : out2 = out1 ++ [""] := by simp [out2, hew]
    have a179 : StepsTo P (RomiPy.extOM P) 1
        (mkUSt rtO1 #[.str path, .ref segAddr, .ref outAddr, lastSeg] 176 179 [])
        (mkUSt rtO1 #[.str path, .ref segAddr, .ref outAddr, lastSeg] 179 180 [.ref outAddr]) :=
      StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step P (RomiPy.extOM P) _ { op := .LOAD_FAST_BORROW, arg := 2 } (.ref outAddr) (hf rfl) (Or.inr rfl) rfl rfl ctx
    have a180 := u_step_load_attr_meth P _ hco rtO1 #[.str path, .ref segAddr, .ref outAddr, lastSeg] (.ref outAddr) "append" 3 179 180 [] rfl rfl rfl
      (fun ctx => u_list_getMethod P ctx rtO1 outAddr _ "append" hrt_out (Or.inl rfl))
    have a190 : StepsTo P (RomiPy.extOM P) 1
        (mkUSt rtO1 #[.str path, .ref segAddr, .ref outAddr, lastSeg] 180 190 [.ref outAddr, .methDescr "list" "append"])
        (mkUSt rtO1 #[.str path, .ref segAddr, .ref outAddr, lastSeg] 190 191 [.str "", .ref outAddr, .methDescr "list" "append"]) :=
      StepsTo.single _ _ _ _ fun ctx => by
        rw [RomiPy.stepInstr_fetch P (RomiPy.extOM P) ctx _ { op := .LOAD_COMMON_CONSTANT, arg := 8 } (hf rfl) rfl]
        simp [mkUSt, execOp, LOAD_COMMON_CONSTANT, beginInstr,
          PyLean.Bytecode.stk, popN, pushAll, BM.lift,
          afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.LOAD_COMMON_CONSTANT = 1 from rfl]
    have a191 := u_step_call P _ hco rtO1 rtO2 #[.str path, .ref segAddr, .ref outAddr, lastSeg] "append" "list" (.ref outAddr) [.str ""] .none 190 191 [] hpend rfl
      (fun ctx => by
        have h := u_list_append_call P ctx rtO1 outAddr out1 "" hrt_out
        have hrt_eq : ({ rtO1 with heap := rtO1.heap.setIfInBounds outAddr (.list ((out1 ++ [""]).map Val.str).toArray) } : Rt) = rtO2 := by
          dsimp only [rtO1, rtO2]
          rw [ho2]
          exact u_rt_set_out rtSeg segAddr outAddr hsz out1 (out1 ++ [""])
        rw [hrt_eq] at h
        exact h)
    have a195 := u_step_pop_top P _ hco rtO2 #[.str path, .ref segAddr, .ref outAddr, lastSeg] .none 191 195 [] rfl
    have happ : StepsTo P (RomiPy.extOM P) 5
        (mkUSt rtO1 #[.str path, .ref segAddr, .ref outAddr, lastSeg] 176 179 [])
        (mkUSt rtO2 #[.str path, .ref segAddr, .ref outAddr, lastSeg] 195 196 []) := by
      simpa using a179.trans (a180.trans (a190.trans (a191.trans a195)))
    obtain ⟨k2, rfl⟩ : ∃ k2, k1 = 6 + (5 + k2) := ⟨k1 - 11, by omega⟩
    rw [hpre_ew (5 + k2)]; simp [hew]
    rw [happ k2]
    exact u_tail_from196 P _ tAddr segAddr outAddr htramp hco rfl path rtSeg hsz hpend out2 lastSeg 195 k2 (by omega)

set_option maxRecDepth 2048 in
private theorem u_tail_from138 (P : Program) (co : Code) (tAddr segAddr outAddr : Nat)
    (htramp : P[0]? = some RomiPy.trampolineCode)
    (hco : P[2]? = some co)
    (hco_eq : co = { UserBytecode.Urllib3.code_0 with consts := #[.str "/", .str ".", .str "..", .ref tAddr] })
    (path : String) (rtSeg : Rt) (hsz : rtSeg.heap.size = outAddr)
    (hpend : rtSeg.pendingExc = .null)
    (ht_t : rtSeg.heap[tAddr]? = some (.tuple #[.str "/.", .str "/.."]))
    (ht_lt : tAddr < outAddr)
    (out0 : List String) (lastSeg : Val) (ip1 k1 : Nat) (hk1 : 26 ≤ k1) :
    let out1 := "" :: out0
    let out2 := if path.endsWith "/." || path.endsWith "/.." then out1 ++ [""] else out1
    let rtO0 : Rt := { rtSeg with heap := rtSeg.heap.push (.list (out0.map Val.str).toArray) }
    let rtO2 : Rt := { rtSeg with heap := rtSeg.heap.push (.list (out2.map Val.str).toArray) }
    runLoop P (RomiPy.extOM P) k1
      (mkUSt rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] ip1 138 []) =
    .ok (.str (joinStrs "/" out2)) { rtO2 with pyRecursionRemaining := rtO2.pyRecursionRemaining + 1 } := by
  intro out1 out2 rtO0 rtO2
  subst hco_eq
  have hf : ∀ {idx : Nat} {ins : Instr},
      ({ UserBytecode.Urllib3.code_0 with consts := #[.str "/", .str ".", .str "..", .ref tAddr] } : Code).instrs[idx]? = some ins →
      (P[2]?).bind (·.instrs[idx]?) = some ins := by intro idx ins hi; rw [hco]; exact hi
  let rtO1 : Rt := { rtSeg with heap := rtSeg.heap.push (.list (out1.map Val.str).toArray) }
  have hrt_out : rtO0.heap[outAddr]? = some (.list (out0.map Val.str).toArray) := by
    show (rtSeg.heap.push _)[outAddr]? = _; rw [Array.getElem?_push]; simp [hsz]
  have i138 : StepsTo P (RomiPy.extOM P) 1
      (mkUSt rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] ip1 138 [])
      (mkUSt rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] 138 139 [.ref outAddr]) :=
    StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step P (RomiPy.extOM P) _ { op := .LOAD_FAST_BORROW, arg := 2 } (.ref outAddr) (hf rfl) (Or.inr rfl) rfl rfl ctx
  have i139 := u_step_load_attr_meth P _ hco rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] (.ref outAddr) "insert" 9 138 139 [] rfl rfl rfl
    (fun ctx => u_list_getMethod P ctx rtO0 outAddr _ "insert" hrt_out (Or.inr (Or.inr rfl)))
  have i149 : StepsTo P (RomiPy.extOM P) 1
      (mkUSt rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] 139 149 [.ref outAddr, .methDescr "list" "insert"])
      (mkUSt rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] 149 150 [.int 0, .ref outAddr, .methDescr "list" "insert"]) :=
    StepsTo.single _ _ _ _ fun ctx => by simpa [mkUSt, show instrSize Op.LOAD_SMALL_INT = 1 from rfl] using RomiPy.load_small_int_step P (RomiPy.extOM P) _ { op := .LOAD_SMALL_INT, arg := 0 } (hf rfl) rfl ctx
  have i150 : StepsTo P (RomiPy.extOM P) 1
      (mkUSt rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] 149 150 [.int 0, .ref outAddr, .methDescr "list" "insert"])
      (mkUSt rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] 150 151 [.str "", .int 0, .ref outAddr, .methDescr "list" "insert"]) :=
    StepsTo.single _ _ _ _ fun ctx => by
      rw [RomiPy.stepInstr_fetch P (RomiPy.extOM P) ctx _ { op := .LOAD_COMMON_CONSTANT, arg := 8 } (hf rfl) rfl]
      simp [mkUSt, execOp, LOAD_COMMON_CONSTANT, beginInstr,
        PyLean.Bytecode.stk, popN, pushAll, BM.lift,
        afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.LOAD_COMMON_CONSTANT = 1 from rfl]
  have i151 := u_step_call P _ hco rtO0 rtO1 #[.str path, .ref segAddr, .ref outAddr, lastSeg] "insert" "list" (.ref outAddr) [.int 0, .str ""] .none 150 151 [] hpend rfl
    (fun ctx => by
      have h := u_list_insert0_call P ctx rtO0 outAddr out0 hrt_out
      rw [show ({ rtO0 with heap := rtO0.heap.setIfInBounds outAddr (.list (("" :: out0).map Val.str).toArray) } : Rt) = rtO1 from
        u_rt_set_out rtSeg segAddr outAddr hsz out0 ("" :: out0)] at h
      exact h)
  have i155 := u_step_pop_top P _ hco rtO1 #[.str path, .ref segAddr, .ref outAddr, lastSeg] .none 151 155 [] rfl
  have hins : StepsTo P (RomiPy.extOM P) 6
      (mkUSt rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] ip1 138 [])
      (mkUSt rtO1 #[.str path, .ref segAddr, .ref outAddr, lastSeg] 155 156 []) := by
    simpa using i138.trans (i139.trans (i149.trans (i150.trans (i151.trans i155))))
  obtain ⟨k1', rfl⟩ : ∃ k1', k1 = 6 + k1' := ⟨k1 - 6, by omega⟩
  rw [hins k1']
  exact u_tail_from156 P _ tAddr segAddr outAddr htramp hco rfl path rtSeg hsz hpend ht_t ht_lt out1 lastSeg 155 k1' (by omega)

set_option maxRecDepth 2048 in
private theorem u_tail_run (P : Program) (co : Code) (tAddr segAddr outAddr : Nat)
    (htramp : P[0]? = some RomiPy.trampolineCode)
    (hco : P[2]? = some co)
    (hco_eq : co = { UserBytecode.Urllib3.code_0 with consts := #[.str "/", .str ".", .str "..", .ref tAddr] })
    (path : String) (rtSeg : Rt) (hsz : rtSeg.heap.size = outAddr)
    (hpend : rtSeg.pendingExc = .null)
    (ht_t : rtSeg.heap[tAddr]? = some (.tuple #[.str "/.", .str "/.."]))
    (ht_lt : tAddr < outAddr)
    (out0 : List String) (ip idx : Nat) (lastSeg : Val) (k : Nat) (hk : 41 ≤ k) :
    let out1 :=
      if path.startsWith "/" then
        match out0 with
        | [] => [""]
        | first :: _ => if first != "" then "" :: out0 else out0
      else out0
    let out2 := if path.endsWith "/." || path.endsWith "/.." then out1 ++ [""] else out1
    let rtO0 : Rt := { rtSeg with heap := rtSeg.heap.push (.list (out0.map Val.str).toArray) }
    let rtO2 : Rt := { rtSeg with heap := rtSeg.heap.push (.list (out2.map Val.str).toArray) }
    runLoop P (RomiPy.extOM P) k
      (mkUSt rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] ip 91 [.tagged idx, .ref segAddr]) =
    .ok (.str (joinStrs "/" out2)) { rtO2 with pyRecursionRemaining := rtO2.pyRecursionRemaining + 1 } := by
  intro out1 out2 rtO0 rtO2
  subst hco_eq
  have hf : ∀ {idx : Nat} {ins : Instr},
      ({ UserBytecode.Urllib3.code_0 with consts := #[.str "/", .str ".", .str "..", .ref tAddr] } : Code).instrs[idx]? = some ins →
      (P[2]?).bind (·.instrs[idx]?) = some ins := by intro idx ins hi; rw [hco]; exact hi
  have hrt_out : rtO0.heap[outAddr]? = some (.list (out0.map Val.str).toArray) := by
    show (rtSeg.heap.push _)[outAddr]? = _; rw [Array.getElem?_push]; simp [hsz]
  have t91 : StepsTo P (RomiPy.extOM P) 1
      (mkUSt rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] ip 91 [.tagged idx, .ref segAddr])
      (mkUSt rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] 91 92 []) :=
    StepsTo.single _ _ _ _ fun ctx => by
      rw [RomiPy.stepInstr_fetch P (RomiPy.extOM P) ctx _ { op := .POP_ITER, arg := 0 } (hf rfl) rfl]
      simp [mkUSt, execOp, POP_ITER, beginInstr,
        PyLean.Bytecode.stk, popN, pushAll, BM.lift,
        afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.POP_ITER = 1 from rfl]
  have t92 : StepsTo P (RomiPy.extOM P) 1
      (mkUSt rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] 91 92 [])
      (mkUSt rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] 92 93 [.str path]) :=
    StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step P (RomiPy.extOM P) _ { op := .LOAD_FAST_BORROW, arg := 0 } (.str path) (hf rfl) (Or.inr rfl) rfl rfl ctx
  have t93 := u_step_load_attr_meth P _ hco rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] (.str path) "startswith" 7 92 93 [] rfl rfl rfl
    (fun ctx => u_str_getMethod P ctx rtO0 path "startswith" (Or.inr (Or.inl rfl)))
  have t103 : StepsTo P (RomiPy.extOM P) 1
      (mkUSt rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] 93 103 [.str path, .methDescr "str" "startswith"])
      (mkUSt rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] 103 104 [.str "/", .str path, .methDescr "str" "startswith"]) :=
    StepsTo.single _ _ _ _ fun ctx => by simpa [mkUSt, show instrSize Op.LOAD_CONST = 1 from rfl] using RomiPy.load_const_step P (RomiPy.extOM P) _ { op := .LOAD_CONST, arg := 0 } _ (.str "/") (hf rfl) rfl hco rfl ctx
  have t104 := u_step_call P _ hco rtO0 rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] "startswith" "str" (.str path) [.str "/"] (.bool (path.startsWith "/")) 103 104 [] hpend rfl
    (fun ctx => u_str_startswith_call P ctx rtO0 path)
  have t108 := u_step_to_bool_val P _ hco rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] (.bool (path.startsWith "/")) (path.startsWith "/") 104 108 [] rfl
    (fun ctx => (ext_law P).true_bool ctx (path.startsWith "/") rtO0)
  have t112 := u_step_pjif P _ hco rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] (path.startsWith "/") 42 108 112 [] rfl rfl
  have hpre_sw : StepsTo P (RomiPy.extOM P) 7
      (mkUSt rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] ip 91 [.tagged idx, .ref segAddr])
      (mkUSt rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] 112 (if !(path.startsWith "/") then 156 else 115) []) := by
    simpa using t91.trans (t92.trans (t93.trans (t103.trans (t104.trans (t108.trans t112)))))
  cases hsw : path.startsWith "/"
  · have ho1 : out1 = out0 := by simp [out1, hsw]
    obtain ⟨k1, rfl⟩ : ∃ k1, k = 7 + k1 := ⟨k - 7, by omega⟩
    rw [hpre_sw k1]; simp [hsw]
    simpa [out2, rtO0, rtO2, ho1] using u_tail_from156 P _ tAddr segAddr outAddr htramp hco rfl path rtSeg hsz hpend ht_t ht_lt out0 lastSeg 112 k1 (by omega)
  · have s115 : StepsTo P (RomiPy.extOM P) 1
        (mkUSt rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] 112 115 [])
        (mkUSt rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] 115 116 [.ref outAddr]) :=
      StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step P (RomiPy.extOM P) _ { op := .LOAD_FAST_BORROW, arg := 2 } (.ref outAddr) (hf rfl) (Or.inr rfl) rfl rfl ctx
    have s116 := u_step_to_bool_val P _ hco rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] (.ref outAddr) (!out0.isEmpty) 115 116 [] rfl
      (fun ctx => u_list_bool P ctx rtO0 outAddr out0 hrt_out)
    have s120 := u_step_pjif P _ hco rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] (!out0.isEmpty) 16 116 120 [] rfl rfl
    have hpre_emp : StepsTo P (RomiPy.extOM P) 3
        (mkUSt rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] 112 115 [])
        (mkUSt rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] 120 (if out0.isEmpty then 138 else 123) []) := by
      simpa using s115.trans (s116.trans s120)
    cases ho0 : out0 with
    | nil =>
      have ho1 : out1 = [""] := by simp [out1, hsw, ho0]
      obtain ⟨k1, rfl⟩ : ∃ k1, k = 7 + (3 + k1) := ⟨k - 10, by omega⟩
      rw [hpre_sw (3 + k1)]; simp [hsw]
      rw [hpre_emp k1]; simp [ho0]
      simpa [out2, rtO0, rtO2, ho1, ho0] using u_tail_from138 P _ tAddr segAddr outAddr htramp hco rfl path rtSeg hsz hpend ht_t ht_lt [] lastSeg 120 k1 (by omega)
    | cons first rest =>
      have s123 : StepsTo P (RomiPy.extOM P) 1
          (mkUSt rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] 120 123 [])
          (mkUSt rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] 123 124 [.ref outAddr]) :=
        StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step P (RomiPy.extOM P) _ { op := .LOAD_FAST_BORROW, arg := 2 } (.ref outAddr) (hf rfl) (Or.inr rfl) rfl rfl ctx
      have s124 : StepsTo P (RomiPy.extOM P) 1
          (mkUSt rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] 123 124 [.ref outAddr])
          (mkUSt rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] 124 125 [.int 0, .ref outAddr]) :=
        StepsTo.single _ _ _ _ fun ctx => by simpa [mkUSt, show instrSize Op.LOAD_SMALL_INT = 1 from rfl] using RomiPy.load_small_int_step P (RomiPy.extOM P) _ { op := .LOAD_SMALL_INT, arg := 0 } (hf rfl) rfl ctx
      have s125 : StepsTo P (RomiPy.extOM P) 1
          (mkUSt rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] 124 125 [.int 0, .ref outAddr])
          (mkUSt rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] 125 131 [.str first]) :=
        StepsTo.single _ _ _ _ fun ctx => by
          rw [RomiPy.stepInstr_fetch P (RomiPy.extOM P) ctx _ { op := .BINARY_OP, arg := 26 } (hf rfl) rfl]
          have hg0 := u_list_get0 P ctx rtO0 outAddr first rest (by simpa [ho0] using hrt_out)
          simp [mkUSt, execOp, BINARY_OP, _SPECIALIZE_BINARY_OP, _BINARY_OP, hg0, beginInstr,
            PyLean.Bytecode.stkK, peekN, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
            afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.BINARY_OP = 6 from rfl]
      have s131 := u_step_to_bool_val P _ hco rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] (.str first) (first != "") 125 131 [] rfl
        (fun ctx => by
          show Proto.isTrueImpl (Proto.mkOM P 23) ctx (.str first) rtO0 = _
          unfold Proto.isTrueImpl
          have hln : (Proto.mkOM P 23).length ctx (.str first) rtO0 = .ok (Int.ofNat first.length) rtO0 := by
            show Proto.lengthImpl (Proto.mkOM P 22) ctx (.str first) rtO0 = _
            unfold Proto.lengthImpl
            simp [bind, EStateM.bind, pure, EStateM.pure]
          simp [hln, bind, EStateM.bind, pure, EStateM.pure])
      have s135 := u_step_pjif P _ hco rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] (first != "") 19 131 135 [] rfl rfl
      have hpre_fne : StepsTo P (RomiPy.extOM P) 5
          (mkUSt rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] 120 123 [])
          (mkUSt rtO0 #[.str path, .ref segAddr, .ref outAddr, lastSeg] 135 (if !(first != "") then 156 else 138) []) := by
        simpa using s123.trans (s124.trans (s125.trans (s131.trans s135)))
      cases hfne : (first != "")
      · have ho1 : out1 = first :: rest := by simp [out1, hsw, ho0, hfne]
        obtain ⟨k1, rfl⟩ : ∃ k1, k = 7 + (3 + (5 + k1)) := ⟨k - 15, by omega⟩
        rw [hpre_sw (3 + (5 + k1))]; simp [hsw]
        rw [hpre_emp (5 + k1)]; simp [ho0]
        rw [hpre_fne k1]; simp [hfne]
        simpa [out2, rtO0, rtO2, ho1, ho0] using u_tail_from156 P _ tAddr segAddr outAddr htramp hco rfl path rtSeg hsz hpend ht_t ht_lt (first :: rest) lastSeg 135 k1 (by omega)
      · have ho1 : out1 = "" :: first :: rest := by simp [out1, hsw, ho0, hfne]
        obtain ⟨k1, rfl⟩ : ∃ k1, k = 7 + (3 + (5 + k1)) := ⟨k - 15, by omega⟩
        rw [hpre_sw (3 + (5 + k1))]; simp [hsw]
        rw [hpre_emp (5 + k1)]; simp [ho0]
        rw [hpre_fne k1]; simp [hfne]
        simpa [out2, rtO0, rtO2, ho1, ho0] using u_tail_from138 P _ tAddr segAddr outAddr htramp hco rfl path rtSeg hsz hpend ht_t ht_lt (first :: rest) lastSeg 135 k1 (by omega)

set_option maxRecDepth 2048 in
private theorem u_loop_step_body (P : Program) (co : Code) (tAddr segAddr outAddr : Nat)
    (hco : P[2]? = some co)
    (hco_eq : co = { UserBytecode.Urllib3.code_0 with consts := #[.str "/", .str ".", .str "..", .ref tAddr] })
    (path : String) (rtSeg : Rt) (hsz : rtSeg.heap.size = outAddr)
    (hpend : rtSeg.pendingExc = .null)
    (hseg_h : rtSeg.heap[segAddr]? = some (.list ((splitOnSlash path).map Val.str).toArray))
    (hseg_lt : segAddr < outAddr)
    (i : Nat) (acc : List String) (ip : Nat) (lv : Val) (kk : Nat)
    (hd : i < (splitOnSlash path).length)
    (hkk : 25 * ((splitOnSlash path).length - i) + 45 ≤ kk) :
    let segs := splitOnSlash path
    let seg := segs.getD i ""
    let acc' :=
      if seg == "." then acc
      else if seg != ".." then acc ++ [seg]
      else if acc.isEmpty then acc
      else acc.dropLast
    let ip' :=
      if seg == "." then 34
      else if seg != ".." then 60
      else if acc.isEmpty then 70
      else 88
    let mkRt : List String → Rt := fun a => { rtSeg with heap := rtSeg.heap.push (.list (a.map Val.str).toArray) }
    ∃ j, j ≤ kk ∧ 25 * (segs.length - (i + 1)) + 45 ≤ kk - j ∧
      runLoop P (RomiPy.extOM P) kk
        (mkUSt (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, lv] ip 24 [.tagged i, .ref segAddr]) =
      runLoop P (RomiPy.extOM P) (kk - j)
        (mkUSt (mkRt acc') #[.str path, .ref segAddr, .ref outAddr, .str seg] ip' 24 [.tagged (i + 1), .ref segAddr]) := by
  intro segs seg acc' ip' mkRt
  subst hco_eq
  have hf : ∀ {idx : Nat} {ins : Instr},
      ({ UserBytecode.Urllib3.code_0 with consts := #[.str "/", .str ".", .str "..", .ref tAddr] } : Code).instrs[idx]? = some ins →
      (P[2]?).bind (·.instrs[idx]?) = some ins := by intro idx ins hi; rw [hco]; exact hi
  have hrt_seg : ∀ a, (mkRt a).heap[segAddr]? = some (.list (segs.map Val.str).toArray) := by
    intro a; show (rtSeg.heap.push _)[segAddr]? = _; rw [Array.getElem?_push, if_neg (by omega)]; exact hseg_h
  have hrt_out : ∀ a, (mkRt a).heap[outAddr]? = some (.list (a.map Val.str).toArray) := by
    intro a; show (rtSeg.heap.push _)[outAddr]? = _; rw [Array.getElem?_push]; simp [hsz]
  have hseg_eq : segs[i]? = some seg := by
    dsimp only [seg]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd]
    rfl
  have hsegs_len : segs.length = (splitOnSlash path).length := rfl
  have fi : StepsTo P (RomiPy.extOM P) 1
      (mkUSt (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, lv] ip 24 [.tagged i, .ref segAddr])
      (mkUSt (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, lv] 24 26 [.str seg, .tagged (i + 1), .ref segAddr]) :=
    StepsTo.single _ _ _ _ fun ctx => by
      rw [RomiPy.stepInstr_fetch P (RomiPy.extOM P) ctx _ { op := .FOR_ITER, arg := 64 } (hf rfl) rfl]
      have hvn : virtualNext { P := P, om := RomiPy.extOM P, ctx := ctx, opcode := .FOR_ITER, oparg := 64, this := 24, cache := [] }
          (.ref segAddr) (.tagged i) (mkRt acc) = .ok (some (.str seg, .tagged (i + 1))) (mkRt acc) := by
        simp only [virtualNext, iterItem, getObj, hrt_seg, bind, EStateM.bind, pure, EStateM.pure]
        simp [hseg_eq]
        rfl
      simp [mkUSt, execOp, FOR_ITER, _SPECIALIZE_FOR_ITER, _FOR_ITER, hvn, beginInstr,
        PyLean.Bytecode.stk, peekN, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
        afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.FOR_ITER = 2 from rfl]
  have sf : StepsTo P (RomiPy.extOM P) 1
      (mkUSt (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, lv] 24 26 [.str seg, .tagged (i + 1), .ref segAddr])
      (mkUSt (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] 26 27 [.tagged (i + 1), .ref segAddr]) :=
    StepsTo.single _ _ _ _ fun ctx => by
      have hset : (#[.str path, .ref segAddr, .ref outAddr, lv] : Array Val).setIfInBounds 3 (.str seg) =
          #[.str path, .ref segAddr, .ref outAddr, .str seg] := rfl
      have hstep := RomiPy.store_fast_step P (RomiPy.extOM P) (mkUSt (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, lv] 24 26 [.str seg, .tagged (i + 1), .ref segAddr]) { op := .STORE_FAST, arg := 3 } (.str seg) [.tagged (i + 1), .ref segAddr] (hf rfl) rfl rfl (by simp [mkUSt]) ctx
      simp only [mkUSt, show instrSize Op.STORE_FAST = 1 from rfl] at hstep
      rw [hset] at hstep; exact hstep
  have l27 : StepsTo P (RomiPy.extOM P) 1
      (mkUSt (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] 26 27 [.tagged (i + 1), .ref segAddr])
      (mkUSt (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] 27 28 [.str seg, .tagged (i + 1), .ref segAddr]) :=
    StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step P (RomiPy.extOM P) _ { op := .LOAD_FAST_BORROW, arg := 3 } (.str seg) (hf rfl) (Or.inr rfl) rfl rfl ctx
  have l28 : StepsTo P (RomiPy.extOM P) 1
      (mkUSt (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] 27 28 [.str seg, .tagged (i + 1), .ref segAddr])
      (mkUSt (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] 28 29 [.str ".", .str seg, .tagged (i + 1), .ref segAddr]) :=
    StepsTo.single _ _ _ _ fun ctx => by simpa [mkUSt, show instrSize Op.LOAD_CONST = 1 from rfl] using RomiPy.load_const_step P (RomiPy.extOM P) _ { op := .LOAD_CONST, arg := 1 } _ (.str ".") (hf rfl) rfl hco rfl ctx
  have c29 : StepsTo P (RomiPy.extOM P) 1
      (mkUSt (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] 28 29 [.str ".", .str seg, .tagged (i + 1), .ref segAddr])
      (mkUSt (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] 29 31 [.bool (seg == "."), .tagged (i + 1), .ref segAddr]) :=
    StepsTo.single _ _ _ _ fun ctx => by
      rw [RomiPy.stepInstr_fetch P (RomiPy.extOM P) ctx _ { op := .COMPARE_OP, arg := 88 } (hf rfl) rfl]
      have hc := u_cmp_str P ctx (mkRt acc) seg "." 2 (Or.inl rfl)
      simp [mkUSt, execOp, COMPARE_OP, _SPECIALIZE_COMPARE_OP, _COMPARE_OP, hc, (ext_law P).true_bool, beginInstr,
        PyLean.Bytecode.stk, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
        afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.COMPARE_OP = 2 from rfl]
  have j31 := u_step_pjif P _ hco (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] (seg == ".") 3 29 31 [.tagged (i + 1), .ref segAddr] rfl rfl
  have hbody0 : StepsTo P (RomiPy.extOM P) 6
      (mkUSt (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, lv] ip 24 [.tagged i, .ref segAddr])
      (mkUSt (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] 31 (if !(seg == ".") then 36 else 34) [.tagged (i + 1), .ref segAddr]) := by
    simpa using fi.trans (sf.trans (l27.trans (l28.trans (c29.trans j31))))
  by_cases hdot : (seg == ".") = true
  · have jb34 := u_step_jb P _ hco (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] 12 31 34 [.tagged (i + 1), .ref segAddr] hpend rfl
    refine ⟨7, by omega, by rw [hsegs_len]; omega, ?_⟩
    obtain ⟨rem, rfl⟩ : ∃ rem, kk = 7 + rem := ⟨kk - 7, by omega⟩
    rw [show 7 + rem - 7 = rem by omega, show 7 + rem = 6 + (1 + rem) by omega]
    simp only [acc', ip', hdot, ↓reduceIte]
    rw [hbody0 (1 + rem)]; simp only [hdot, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact jb34 rem
  · have hdotF : (seg == ".") = false := by simp [hdot]
    have l36 : StepsTo P (RomiPy.extOM P) 1
        (mkUSt (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] 31 36 [.tagged (i + 1), .ref segAddr])
        (mkUSt (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] 36 37 [.str seg, .tagged (i + 1), .ref segAddr]) :=
      StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step P (RomiPy.extOM P) _ { op := .LOAD_FAST_BORROW, arg := 3 } (.str seg) (hf rfl) (Or.inr rfl) rfl rfl ctx
    have l37 : StepsTo P (RomiPy.extOM P) 1
        (mkUSt (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] 36 37 [.str seg, .tagged (i + 1), .ref segAddr])
        (mkUSt (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] 37 38 [.str "..", .str seg, .tagged (i + 1), .ref segAddr]) :=
      StepsTo.single _ _ _ _ fun ctx => by simpa [mkUSt, show instrSize Op.LOAD_CONST = 1 from rfl] using RomiPy.load_const_step P (RomiPy.extOM P) _ { op := .LOAD_CONST, arg := 2 } _ (.str "..") (hf rfl) rfl hco rfl ctx
    have c38 : StepsTo P (RomiPy.extOM P) 1
        (mkUSt (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] 37 38 [.str "..", .str seg, .tagged (i + 1), .ref segAddr])
        (mkUSt (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] 38 40 [.bool (seg != ".."), .tagged (i + 1), .ref segAddr]) :=
      StepsTo.single _ _ _ _ fun ctx => by
        rw [RomiPy.stepInstr_fetch P (RomiPy.extOM P) ctx _ { op := .COMPARE_OP, arg := 119 } (hf rfl) rfl]
        have hc := u_cmp_str P ctx (mkRt acc) seg ".." 3 (Or.inr rfl)
        simp [mkUSt, execOp, COMPARE_OP, _SPECIALIZE_COMPARE_OP, _COMPARE_OP, hc, (ext_law P).true_bool, beginInstr,
          PyLean.Bytecode.stk, popN, pushAll, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
          afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.COMPARE_OP = 2 from rfl]
    have j40 := u_step_pjif P _ hco (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] (seg != "..") 20 38 40 [.tagged (i + 1), .ref segAddr] rfl rfl
    have hbody1 : StepsTo P (RomiPy.extOM P) 4
        (mkUSt (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] 31 36 [.tagged (i + 1), .ref segAddr])
        (mkUSt (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] 40 (if !(seg != "..") then 62 else 43) [.tagged (i + 1), .ref segAddr]) := by
      simpa using l36.trans (l37.trans (c38.trans j40))
    by_cases hdd : (seg != "..") = true
    · have a43 : StepsTo P (RomiPy.extOM P) 1
          (mkUSt (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] 40 43 [.tagged (i + 1), .ref segAddr])
          (mkUSt (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] 43 44 [.ref outAddr, .tagged (i + 1), .ref segAddr]) :=
        StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step P (RomiPy.extOM P) _ { op := .LOAD_FAST_BORROW, arg := 2 } (.ref outAddr) (hf rfl) (Or.inr rfl) rfl rfl ctx
      have a44 := u_step_load_attr_meth P _ hco (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] (.ref outAddr) "append" 3 43 44 [.tagged (i + 1), .ref segAddr] rfl rfl rfl
        (fun ctx => u_list_getMethod P ctx (mkRt acc) outAddr _ "append" (hrt_out acc) (Or.inl rfl))
      have a54 : StepsTo P (RomiPy.extOM P) 1
          (mkUSt (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] 44 54 [.ref outAddr, .methDescr "list" "append", .tagged (i + 1), .ref segAddr])
          (mkUSt (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] 54 55 [.str seg, .ref outAddr, .methDescr "list" "append", .tagged (i + 1), .ref segAddr]) :=
        StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step P (RomiPy.extOM P) _ { op := .LOAD_FAST_BORROW, arg := 3 } (.str seg) (hf rfl) (Or.inr rfl) rfl rfl ctx
      have a55 := u_step_call P _ hco (mkRt acc) (mkRt (acc ++ [seg])) #[.str path, .ref segAddr, .ref outAddr, .str seg] "append" "list" (.ref outAddr) [.str seg] .none 54 55 [.tagged (i + 1), .ref segAddr] hpend rfl
        (fun ctx => by
          have h := u_list_append_call P ctx (mkRt acc) outAddr acc seg (hrt_out acc)
          rw [show ({ mkRt acc with heap := (mkRt acc).heap.setIfInBounds outAddr (.list ((acc ++ [seg]).map Val.str).toArray) } : Rt) = mkRt (acc ++ [seg]) from
            u_rt_set_out rtSeg segAddr outAddr hsz acc (acc ++ [seg])] at h
          exact h)
      have a59 := u_step_pop_top P _ hco (mkRt (acc ++ [seg])) #[.str path, .ref segAddr, .ref outAddr, .str seg] .none 55 59 [.tagged (i + 1), .ref segAddr] rfl
      have jb60 := u_step_jb P _ hco (mkRt (acc ++ [seg])) #[.str path, .ref segAddr, .ref outAddr, .str seg] 38 59 60 [.tagged (i + 1), .ref segAddr] hpend rfl
      have happ : StepsTo P (RomiPy.extOM P) 6
          (mkUSt (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] 40 43 [.tagged (i + 1), .ref segAddr])
          (mkUSt (mkRt (acc ++ [seg])) #[.str path, .ref segAddr, .ref outAddr, .str seg] 60 24 [.tagged (i + 1), .ref segAddr]) := by
        simpa using a43.trans (a44.trans (a54.trans (a55.trans (a59.trans jb60))))
      refine ⟨16, by omega, by rw [hsegs_len]; omega, ?_⟩
      obtain ⟨rem, rfl⟩ : ∃ rem, kk = 16 + rem := ⟨kk - 16, by omega⟩
      rw [show 16 + rem - 16 = rem by omega, show 16 + rem = 6 + (4 + (6 + rem)) by omega]
      simp only [acc', ip', hdotF, hdd, Bool.false_eq_true, ↓reduceIte]
      rw [hbody0 (4 + (6 + rem))]; simp only [hdotF, Bool.not_false, ↓reduceIte]
      rw [hbody1 (6 + rem)]; simp only [hdd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact happ rem
    · have hddF : (seg != "..") = false := by simp [hdd]
      have b62 : StepsTo P (RomiPy.extOM P) 1
          (mkUSt (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] 40 62 [.tagged (i + 1), .ref segAddr])
          (mkUSt (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] 62 63 [.ref outAddr, .tagged (i + 1), .ref segAddr]) :=
        StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step P (RomiPy.extOM P) _ { op := .LOAD_FAST_BORROW, arg := 2 } (.ref outAddr) (hf rfl) (Or.inr rfl) rfl rfl ctx
      have b63 := u_step_to_bool_val P _ hco (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] (.ref outAddr) (!acc.isEmpty) 62 63 [.tagged (i + 1), .ref segAddr] rfl
        (fun ctx => u_list_bool P ctx (mkRt acc) outAddr acc (hrt_out acc))
      have b67 := u_step_pjit P _ hco (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] (!acc.isEmpty) 3 63 67 [.tagged (i + 1), .ref segAddr] rfl rfl
      have hbody2 : StepsTo P (RomiPy.extOM P) 3
          (mkUSt (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] 40 62 [.tagged (i + 1), .ref segAddr])
          (mkUSt (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] 67 (if !acc.isEmpty then 72 else 70) [.tagged (i + 1), .ref segAddr]) := by
        simpa using b62.trans (b63.trans b67)
      cases hempty : acc.isEmpty
      · have hne : acc ≠ [] := by intro h; simp [h] at hempty
        let popped : Val := (acc.map Val.str).toArray.getD (acc.length - 1) .null
        have pp72 : StepsTo P (RomiPy.extOM P) 1
            (mkUSt (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] 67 72 [.tagged (i + 1), .ref segAddr])
            (mkUSt (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] 72 73 [.ref outAddr, .tagged (i + 1), .ref segAddr]) :=
          StepsTo.single _ _ _ _ fun ctx => RomiPy.load_fast_step P (RomiPy.extOM P) _ { op := .LOAD_FAST_BORROW, arg := 2 } (.ref outAddr) (hf rfl) (Or.inr rfl) rfl rfl ctx
        have pp73 := u_step_load_attr_meth P _ hco (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] (.ref outAddr) "pop" 5 72 73 [.tagged (i + 1), .ref segAddr] rfl rfl rfl
          (fun ctx => u_list_getMethod P ctx (mkRt acc) outAddr _ "pop" (hrt_out acc) (Or.inr (Or.inl rfl)))
        have pp83 := u_step_call P _ hco (mkRt acc) (mkRt acc.dropLast) #[.str path, .ref segAddr, .ref outAddr, .str seg] "pop" "list" (.ref outAddr) [] popped 73 83 [.tagged (i + 1), .ref segAddr] hpend rfl
          (fun ctx => by
            have h := u_list_pop_call P ctx (mkRt acc) outAddr acc hne (hrt_out acc)
            rw [show ({ mkRt acc with heap := (mkRt acc).heap.setIfInBounds outAddr (.list (acc.dropLast.map Val.str).toArray) } : Rt) = mkRt acc.dropLast from
              u_rt_set_out rtSeg segAddr outAddr hsz acc acc.dropLast] at h
            exact h)
        have pp87 := u_step_pop_top P _ hco (mkRt acc.dropLast) #[.str path, .ref segAddr, .ref outAddr, .str seg] popped 83 87 [.tagged (i + 1), .ref segAddr] rfl
        have jb88 := u_step_jb P _ hco (mkRt acc.dropLast) #[.str path, .ref segAddr, .ref outAddr, .str seg] 66 87 88 [.tagged (i + 1), .ref segAddr] hpend rfl
        have hpop : StepsTo P (RomiPy.extOM P) 5
            (mkUSt (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] 67 72 [.tagged (i + 1), .ref segAddr])
            (mkUSt (mkRt acc.dropLast) #[.str path, .ref segAddr, .ref outAddr, .str seg] 88 24 [.tagged (i + 1), .ref segAddr]) := by
          simpa using pp72.trans (pp73.trans (pp83.trans (pp87.trans jb88)))
        refine ⟨18, by omega, by rw [hsegs_len]; omega, ?_⟩
        obtain ⟨rem, rfl⟩ : ∃ rem, kk = 18 + rem := ⟨kk - 18, by omega⟩
        rw [show 18 + rem - 18 = rem by omega, show 18 + rem = 6 + (4 + (3 + (5 + rem))) by omega]
        simp only [acc', ip', hdotF, hddF, hempty, Bool.false_eq_true, ↓reduceIte]
        rw [hbody0 (4 + (3 + (5 + rem)))]; simp only [hdotF, Bool.not_false, ↓reduceIte]
        rw [hbody1 (3 + (5 + rem))]; simp only [hddF, Bool.not_false, ↓reduceIte]
        rw [hbody2 (5 + rem)]; simp only [hempty, Bool.not_false, ↓reduceIte]
        exact hpop rem
      · have jb70 := u_step_jb P _ hco (mkRt acc) #[.str path, .ref segAddr, .ref outAddr, .str seg] 48 67 70 [.tagged (i + 1), .ref segAddr] hpend rfl
        refine ⟨14, by omega, by rw [hsegs_len]; omega, ?_⟩
        obtain ⟨rem, rfl⟩ : ∃ rem, kk = 14 + rem := ⟨kk - 14, by omega⟩
        rw [show 14 + rem - 14 = rem by omega, show 14 + rem = 6 + (4 + (3 + (1 + rem))) by omega]
        simp only [acc', ip', hdotF, hddF, hempty, Bool.false_eq_true, ↓reduceIte]
        rw [hbody0 (4 + (3 + (1 + rem)))]; simp only [hdotF, Bool.not_false, ↓reduceIte]
        rw [hbody1 (3 + (1 + rem))]; simp only [hddF, Bool.not_false, ↓reduceIte]
        rw [hbody2 (1 + rem)]; simp only [hempty, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact jb70 rem

set_option maxRecDepth 2048 in
private theorem u_loop_exit (P : Program) (co : Code) (tAddr segAddr outAddr : Nat)
    (hco : P[2]? = some co)
    (hco_eq : co = { UserBytecode.Urllib3.code_0 with consts := #[.str "/", .str ".", .str "..", .ref tAddr] })
    (path : String) (rtSeg : Rt)
    (hseg_h : rtSeg.heap[segAddr]? = some (.list ((splitOnSlash path).map Val.str).toArray))
    (hseg_lt : segAddr < outAddr) (hsz : rtSeg.heap.size = outAddr)
    (out0 : List String) (ip : Nat) (lv : Val) :
    let segs := splitOnSlash path
    let rtO0 : Rt := { rtSeg with heap := rtSeg.heap.push (.list (out0.map Val.str).toArray) }
    StepsTo P (RomiPy.extOM P) 1
      (mkUSt rtO0 #[.str path, .ref segAddr, .ref outAddr, lv] ip 24 [.tagged segs.length, .ref segAddr])
      (mkUSt rtO0 #[.str path, .ref segAddr, .ref outAddr, lv] 24 91 [.tagged segs.length, .ref segAddr]) := by
  intro segs rtO0
  subst hco_eq
  have hf : ∀ {idx : Nat} {ins : Instr},
      ({ UserBytecode.Urllib3.code_0 with consts := #[.str "/", .str ".", .str "..", .ref tAddr] } : Code).instrs[idx]? = some ins →
      (P[2]?).bind (·.instrs[idx]?) = some ins := by intro idx ins hi; rw [hco]; exact hi
  have hrt_seg : rtO0.heap[segAddr]? = some (.list (segs.map Val.str).toArray) := by
    show (rtSeg.heap.push _)[segAddr]? = _; rw [Array.getElem?_push, if_neg (by omega)]; exact hseg_h
  refine StepsTo.single _ _ _ _ fun ctx => ?_
  rw [RomiPy.stepInstr_fetch P (RomiPy.extOM P) ctx _ { op := .FOR_ITER, arg := 64 } (hf rfl) rfl]
  have hvn : virtualNext { P := P, om := RomiPy.extOM P, ctx := ctx, opcode := .FOR_ITER, oparg := 64, this := 24, cache := [] }
      (.ref segAddr) (.tagged segs.length) rtO0 = .ok none rtO0 := by
    simp [virtualNext, iterItem, getObj, hrt_seg, bind, EStateM.bind, pure, EStateM.pure]
  simp [mkUSt, execOp, FOR_ITER, _SPECIALIZE_FOR_ITER, _FOR_ITER, hvn, jumpBy, beginInstr,
    peekN, BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift,
    throw, throwThe, MonadExcept.throw, EStateM.throw, MonadExceptOf.throw,
    afterInstr, bind, EStateM.bind, pure, EStateM.pure, show instrSize Op.FOR_ITER = 2 from rfl]

theorem urllib3_refines_bytecode : Urllib3Refines := by
  intro path fuel P rt0 rt hload hpend hrec hfuel
  obtain ⟨tAddr, ht_eq, ht_tup, hsz_rt, htramp, hco⟩ := u_code_of_load rt0 rt P hload
  let co : Code := { UserBytecode.Urllib3.code_0 with
    consts := #[.str "/", .str ".", .str "..", .ref tAddr] }
  let segs : List String := splitOnSlash path
  have hsegs_len : segs.length = (splitOnSlash path).length := rfl
  let rtBase : Rt := { rt with pyRecursionRemaining := rt.pyRecursionRemaining - 1 }
  have hpendB : rtBase.pendingExc = .null := hpend
  let segAddr : Nat := rtBase.heap.size
  let outAddr : Nat := segAddr + 1
  let rtSeg : Rt := { rtBase with heap := rtBase.heap.push (.list (segs.map Val.str).toArray) }
  have hsz_seg : rtSeg.heap.size = outAddr := by simp [rtSeg, segAddr, outAddr]
  have ht_lt : tAddr < outAddr := by simp [segAddr, outAddr, rtBase]; omega
  have hseg_lt : segAddr < outAddr := by omega
  have ht_t : rtSeg.heap[tAddr]? = some (.tuple #[.str "/.", .str "/.."]) := by
    show (rtBase.heap.push _)[tAddr]? = _
    rw [Array.getElem?_push, if_neg (by simp [rtBase]; omega)]
    exact ht_tup
  have hseg_h : rtSeg.heap[segAddr]? = some (.list (segs.map Val.str).toArray) := by
    show (rtBase.heap.push _)[segAddr]? = _
    rw [Array.getElem?_push]; simp [segAddr]
  let mkRtOut : List String → Rt := fun acc =>
    { rtSeg with heap := rtSeg.heap.push (.list (acc.map Val.str).toArray) }
  let out0 := stepSegsFwd segs []
  let out1 :=
    if path.startsWith "/" then
      match out0 with
      | [] => [""]
      | first :: _ => if first != "" then "" :: out0 else out0
    else out0
  let out2 := if path.endsWith "/." || path.endsWith "/.." then out1 ++ [""] else out1
  let rtFinal : Rt := { mkRtOut out2 with pyRecursionRemaining := (mkRtOut out2).pyRecursionRemaining + 1 }
  refine ⟨rtFinal, ?_⟩
  unfold RomiPy.evalFunc UserBytecode.Urllib3.codeIdx_remove_path_dot_segments
  rw [RomiPy.evalFrame_entry P (RomiPy.extOM P) fuel _ rt hrec]
  have hst0 :
      ({ regs := { rt := rtBase
                   frame := RomiPy.mkCallFrame P 2 [.str path] .null .null
                   prev := [entryFrame]
                   next := (RomiPy.mkCallFrame P 2 [.str path] .null .null).instrPtr }
         stack := (RomiPy.mkCallFrame P 2 [.str path] .null .null).stack } : St) =
      mkUSt rtBase #[.str path, .null, .null, .null] 0 0 [] := by
    simp [RomiPy.mkCallFrame, mkUSt, hco, UserBytecode.Urllib3.code_0, List.range_succ]
  rw [hst0]
  have hpfx := u_prefix_steps P co tAddr hco rfl path rtBase hpendB
  let LoopSt := Nat × List String × Nat × Val
  have hloop := RomiPy.runLoop_loop_inv
    (P := P) (om := RomiPy.extOM P) (α := LoopSt)
    (measure := fun s => segs.length - s.1)
    (mkSt := fun s => mkUSt (mkRtOut s.2.1) #[.str path, .ref segAddr, .ref outAddr, s.2.2.2] s.2.2.1 24 [.tagged s.1, .ref segAddr])
    (done := fun s => decide (segs.length ≤ s.1))
    (next := fun s =>
      let seg := segs.getD s.1 ""
      let acc' :=
        if seg == "." then s.2.1
        else if seg != ".." then s.2.1 ++ [seg]
        else if s.2.1.isEmpty then s.2.1
        else s.2.1.dropLast
      let ip' :=
        if seg == "." then 34
        else if seg != ".." then 60
        else if s.2.1.isEmpty then 70
        else 88
      (s.1 + 1, acc', ip', .str seg))
    (inv := fun s => s.1 ≤ segs.length ∧ stepSegsFwd (segs.drop s.1) s.2.1 = out0)
    (fuelNeed := fun s => 25 * (segs.length - s.1) + 45)
    (res := fun _ => .ok (.str (joinStrs "/" out2)) rtFinal)
    (by intro ⟨i, _, _, _⟩ ⟨_, _⟩ hd; simp only [decide_eq_false_iff_not, Nat.not_le] at hd; dsimp; omega)
    (by
      intro ⟨i, acc, ip, lv⟩ ⟨hle, hstep⟩ hd
      simp only [decide_eq_false_iff_not, Nat.not_le] at hd
      dsimp only
      refine ⟨by omega, ?_⟩
      have hdrop : segs.drop i = segs.getD i "" :: segs.drop (i + 1) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd, Option.getD_some, List.drop_eq_getElem_cons hd]
      rw [hdrop] at hstep
      dsimp only [stepSegsFwd] at hstep ⊢
      split <;> simp_all
      split <;> simp_all
      split <;> simp_all)
    (by intro _ _ _; rfl)
    (by
      intro ⟨i, acc, ip, lv⟩ kk ⟨_, _⟩ hd hkk
      simp only [decide_eq_false_iff_not, Nat.not_le] at hd
      exact u_loop_step_body P co tAddr segAddr outAddr hco rfl path rtSeg hsz_seg hpendB hseg_h hseg_lt i acc ip lv kk hd hkk)
    (by
      intro ⟨i, acc, ip, lv⟩ k ⟨hle, hstep⟩ hd hk
      simp only [decide_eq_true_eq] at hd
      have hi : i = segs.length := by omega
      subst hi
      have hacc : acc = out0 := by simpa [stepSegsFwd] using hstep
      subst hacc
      have fexit := u_loop_exit P co tAddr segAddr outAddr hco rfl path rtSeg hseg_h hseg_lt hsz_seg out0 ip lv
      obtain ⟨k', rfl⟩ : ∃ k', k = 1 + k' := ⟨k - 1, by omega⟩
      rw [fexit k']
      exact u_tail_run P co tAddr segAddr outAddr htramp hco rfl path rtSeg hsz_seg hpendB ht_t ht_lt out0 24 segs.length lv k' (by omega))
    (0, [], 22, .null) (fuel - 10) ⟨Nat.zero_le _, rfl⟩ (by omega)
  obtain ⟨frem, rfl⟩ : ∃ frem, fuel = 10 + frem := ⟨fuel - 10, by omega⟩
  rw [hpfx frem]
  simpa [removePathDotSegmentsStr, out0, out1, out2, mkRtOut, rtSeg, segAddr, outAddr, rtBase] using hloop

/-! ### Part 2b: Exact Bridge `removePathDotSegmentsStr` ↔ `removePathDotSegmentsChars` -/

private theorem list_splitOnPPrepend_eq_splitSlashAux (p : Char → Bool) (cs cur : List Char) :
    (∀ c, p c = (c == '/')) →
    cs.splitOnPPrepend p cur = splitSlashAux cs cur := by
  intro hp
  induction cs generalizing cur with
  | nil => simp [List.splitOnPPrepend, splitSlashAux]
  | cons c rest ih =>
    simp only [List.splitOnPPrepend, splitSlashAux, hp]
    by_cases hc : c == '/'
    · simp only [hc, ↓reduceIte]
      have := ih []
      simpa using congrArg (cur.reverse :: ·) this
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact ih (c :: cur)

private theorem list_splitOn_eq_splitSlash (cs : List Char) :
    cs.splitOn '/' = splitSlash cs := by
  rw [List.splitOn_eq_splitOnP, List.splitOnP_eq_splitOnPPrepend]
  exact list_splitOnPPrepend_eq_splitSlashAux (· == '/') cs [] (fun _ => rfl)

private theorem splitOnSlash_map_toList (s : String) :
    (splitOnSlash s).map String.toList = splitSlash s.toList := by
  unfold splitOnSlash
  rw [String.toList_split_char, List.map_map]
  simp only [Function.comp_def, String.toList_ofList, List.map_id', list_splitOn_eq_splitSlash]

private theorem string_startsWith_slash_eq (s : String) :
    s.startsWith "/" = startsWithSlash s.toList := by
  cases h : s.startsWith "/"
  · have hn : ¬("/".toList <+: s.toList) := (String.startsWith_string_eq_false_iff).mp h
    cases hl : s.toList with
    | nil => simp [startsWithSlash]
    | cons c cs =>
      cases hc : c == '/'
      · have hne : c ≠ '/' := by intro heq; simp [heq] at hc
        simp [startsWithSlash, hne]
      · have heq : c = '/' := by simpa using hc
        subst heq
        have hp : "/".toList <+: s.toList := by rw [hl]; exact ⟨cs, rfl⟩
        exact absurd hp hn
  · have hp : "/".toList <+: s.toList := (String.startsWith_string_iff).mp h
    rcases hp with ⟨rest, hr⟩
    have : s.toList = '/' :: rest := by simpa using hr.symm
    simp [this, startsWithSlash]

private theorem endsWith_iff_list_suffix (s pat : String) :
    s.endsWith pat ↔ pat.toList <:+ s.toList := by
  rw [String.endsWith_eq_endsWith_toSlice, String.Slice.endsWith_string_iff]
  simp

private theorem string_endsWith_dot_eq (s : String) :
    (s.endsWith "/." || s.endsWith "/..") = endsWithDotOrDotDot s.toList := by
  have h1 : s.endsWith "/." = match s.toList.reverse with | '.' :: '/' :: _ => true | _ => false := by
    cases h : s.endsWith "/."
    · have hn : ¬(['/', '.'] <:+ s.toList) := by
        intro hs; exact absurd ((endsWith_iff_list_suffix s "/.").mpr hs) (by simp [h])
      cases hr : s.toList.reverse with
      | nil => rfl
      | cons a as =>
        cases as with
        | nil => simp
        | cons b bs =>
          by_cases hab : a = '.' ∧ b = '/'
          · rcases hab with ⟨rfl, rfl⟩
            have hrev : s.toList = bs.reverse ++ ['/', '.'] := by
              have := congrArg List.reverse hr
              simpa [List.reverse_cons, List.append_assoc] using this
            have hsuf : ['/', '.'] <:+ s.toList := ⟨bs.reverse, hrev.symm⟩
            exact absurd hsuf hn
          · simp only [Bool.false_eq]
            split <;> simp_all
    · have hs : ['/', '.'] <:+ s.toList := (endsWith_iff_list_suffix s "/.").mp h
      rcases hs with ⟨pfx, hp⟩
      have hr : s.toList.reverse = '.' :: '/' :: pfx.reverse := by
        have := congrArg List.reverse hp
        simpa [List.reverse_append] using this.symm
      simp [hr]
  have h2 : s.endsWith "/.." = match s.toList.reverse with | '.' :: '.' :: '/' :: _ => true | _ => false := by
    cases h : s.endsWith "/.."
    · have hn : ¬(['/', '.', '.'] <:+ s.toList) := by
        intro hs; exact absurd ((endsWith_iff_list_suffix s "/..").mpr hs) (by simp [h])
      cases hr : s.toList.reverse with
      | nil => rfl
      | cons a as =>
        cases as with
        | nil => simp
        | cons b bs =>
          cases bs with
          | nil => simp
          | cons c cs =>
            by_cases hcond : a = '.' ∧ b = '.' ∧ c = '/'
            · rcases hcond with ⟨rfl, rfl, rfl⟩
              have hrev : s.toList = cs.reverse ++ ['/', '.', '.'] := by
                have := congrArg List.reverse hr
                simpa [List.reverse_cons, List.append_assoc] using this
              have hsuf : ['/', '.', '.'] <:+ s.toList := ⟨cs.reverse, hrev.symm⟩
              exact absurd hsuf hn
            · simp only [Bool.false_eq]
              split <;> simp_all
    · have hs : ['/', '.', '.'] <:+ s.toList := (endsWith_iff_list_suffix s "/..").mp h
      rcases hs with ⟨pfx, hp⟩
      have hr : s.toList.reverse = '.' :: '.' :: '/' :: pfx.reverse := by
        have := congrArg List.reverse hp
        simpa [List.reverse_append] using this.symm
      simp [hr]
  rw [h1, h2]
  unfold endsWithDotOrDotDot
  cases s.toList.reverse with
  | nil => rfl
  | cons a as =>
    cases as with
    | nil => simp
    | cons b bs =>
      cases bs with
      | nil => by_cases h : a = '.' ∧ b = '/' <;> simp_all
      | cons c cs =>
        by_cases h1' : a = '.' ∧ b = '/' <;> by_cases h2' : a = '.' ∧ b = '.' ∧ c = '/' <;> simp_all

private theorem stepSegsFwd_map_toList :
    ∀ (segs acc : List String),
      (stepSegsFwd segs acc).map String.toList =
        stepSegments (segs.map String.toList) (acc.map String.toList).reverse := by
  intro segs
  induction segs with
  | nil => intro acc; simp [stepSegsFwd, stepSegments]
  | cons seg rest ih =>
    intro acc
    have hdot : (seg == ".") = (seg.toList == dotSeg) := by
      by_cases h : seg = "."
      · subst h; rfl
      · have hl : seg.toList ≠ dotSeg := by
          intro he; exact h (String.ext (by simpa [dotSeg] using he))
        simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hl]
    have hdd : (seg != "..") = (seg.toList != dotDotSeg) := by
      by_cases h : seg = ".."
      · subst h; rfl
      · have hl : seg.toList ≠ dotDotSeg := by
          intro he; exact h (String.ext (by simpa [dotDotSeg] using he))
        simp [bne, beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hl]
    simp only [stepSegsFwd, List.map_cons, stepSegments, hdot, hdd]
    by_cases h1 : (seg.toList == dotSeg) = true
    · simp only [h1, ↓reduceIte]; exact ih acc
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (seg.toList != dotDotSeg) = true
      · simp only [h2, ↓reduceIte]; simpa [List.map_append, List.reverse_append] using ih (acc ++ [seg])
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        cases hrev : (acc.map String.toList).reverse with
        | nil =>
          have hemp : acc = [] := by
            have := List.reverse_eq_nil_iff.mp hrev
            simpa using this
          subst hemp; simp [ih []]
        | cons x xs =>
          have hne : acc ≠ [] := by
            intro h; subst h; simp at hrev
          have hdl : (acc.dropLast.map String.toList).reverse = xs := by
            have h1' : acc.dropLast.map String.toList = (acc.map String.toList).dropLast := List.map_dropLast
            rw [h1', ← List.tail_reverse, hrev]; rfl
          have hneB : acc.isEmpty = false := by cases acc <;> simp_all
          simp only [hneB, Bool.false_eq_true, ↓reduceIte, ih acc.dropLast, hdl]

private theorem joinStrs_slash_toList :
    ∀ (xs : List String), (joinStrs "/" xs).toList = joinSlash (xs.map String.toList) := by
  intro xs
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons y ys =>
      change (x ++ "/" ++ joinStrs "/" (y :: ys)).toList = x.toList ++ '/' :: joinSlash (y.toList :: ys.map String.toList)
      simp [String.toList_append, ih, List.append_assoc]

theorem removePathDotSegmentsStr_eq_chars (path : String) :
    (removePathDotSegmentsStr path).toList = removePathDotSegmentsChars path.toList := by
  unfold removePathDotSegmentsStr removePathDotSegmentsChars
  dsimp only
  rw [joinStrs_slash_toList]
  congr 1
  have h0 : (stepSegsFwd (splitOnSlash path) []).map String.toList =
      stepSegments (splitSlash path.toList) [] := by
    rw [stepSegsFwd_map_toList, splitOnSlash_map_toList]; rfl
  have hsw := string_startsWith_slash_eq path
  have hew := string_endsWith_dot_eq path
  generalize stepSegsFwd (splitOnSlash path) [] = o0 at h0 ⊢
  generalize stepSegments (splitSlash path.toList) [] = c0 at h0 ⊢
  subst h0
  have h1 :
      (if path.startsWith "/" then
        match o0 with
        | [] => [""]
        | first :: _ => if first != "" then "" :: o0 else o0
       else o0).map String.toList =
      match o0.map String.toList with
      | [] => if startsWithSlash path.toList then [[]] else []
      | first :: _ => if startsWithSlash path.toList && first != [] then [] :: o0.map String.toList else o0.map String.toList := by
    rw [hsw]
    cases o0 with
    | nil => by_cases hs : startsWithSlash path.toList <;> simp [hs]
    | cons first rest =>
      have hne : (first != "") = (first.toList != []) := by
        by_cases hf : first = ""
        · subst hf; rfl
        · have hl : first.toList ≠ [] := by intro he; exact hf (String.ext (by simpa using he))
          simp [bne, beq_eq_false_iff_ne.mpr hf, beq_eq_false_iff_ne.mpr hl]
      by_cases hs : startsWithSlash path.toList <;> by_cases hf : first.toList != [] <;> simp [hs, hne, hf]
  rw [← hew]
  cases path.endsWith "/." || path.endsWith "/.."
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact h1
  · simp only [↓reduceIte, List.map_append, List.map_cons, List.map_nil]; exact congrArg (· ++ [[]]) h1

/-! ### Part 3: RFC 3986 §5.2.4 Refutation & Positive Normalization Proofs (Directly over `removePathDotSegmentsStr`) -/

/-- Property 1 (Refuted on real urllib3): RFC 3986 §5.2.4 conformance (`urllib3/util/url.py:324`
explicitly cites RFC 3986 §5.2.4), stated directly on the bytecode-refined
`removePathDotSegmentsStr`. Fails on `"a/.."` (`""` vs `"/"`). -/
def Urllib3MatchesRFC3986 : Prop :=
  ∀ (path : String), (removePathDotSegmentsStr path).toList = rfc3986RemoveDotSegments path.toList

theorem urllib3MatchesRFC3986_refuted : ¬ Urllib3MatchesRFC3986 := by
  intro h
  have h1 := h "a/.."
  rw [removePathDotSegmentsStr_eq_chars] at h1
  have h2 : removePathDotSegmentsChars "a/..".toList = [] := rfl
  have h3 : rfc3986RemoveDotSegments "a/..".toList = ['/'] := rfl
  rw [h2, h3] at h1
  contradiction

/-- Property 2 (Proven): Positive normalization & plain-path preservation directly on
the bytecode-refined `removePathDotSegmentsStr`:
1. Plain paths (no `.` or `..` segments) are preserved verbatim (`= path`).
2. Middle `"/./"` segments are removed (`pfx ++ "/./" ++ sfx -> pfx ++ "/" ++ sfx`).
3. Middle `"/mid/../"` pairs cancel (`pfx ++ "/" ++ mid ++ "/../" ++ sfx -> pfx ++ "/" ++ sfx`). -/
def Urllib3NormalizesPlainAndMiddleDots : Prop :=
  (∀ (path : String),
    (∀ s ∈ splitSlash path.toList, s ≠ dotSeg ∧ s ≠ dotDotSeg) →
    removePathDotSegmentsStr path = path) ∧
  (∀ (pfx sfx : String),
    pfx ≠ "" → sfx ≠ "" →
    (∀ s ∈ splitSlash pfx.toList, s ≠ dotSeg ∧ s ≠ dotDotSeg) →
    (∀ s ∈ splitSlash sfx.toList, s ≠ dotSeg ∧ s ≠ dotDotSeg) →
    removePathDotSegmentsStr (pfx ++ "/./" ++ sfx) = pfx ++ "/" ++ sfx) ∧
  (∀ (pfx mid sfx : String),
    pfx ≠ "" → sfx ≠ "" → mid ≠ "" → '/' ∉ mid.toList → mid ≠ "." → mid ≠ ".." →
    (∀ s ∈ splitSlash pfx.toList, s ≠ dotSeg ∧ s ≠ dotDotSeg) →
    (∀ s ∈ splitSlash sfx.toList, s ≠ dotSeg ∧ s ≠ dotDotSeg) →
    removePathDotSegmentsStr (pfx ++ "/" ++ mid ++ "/../" ++ sfx) = pfx ++ "/" ++ sfx)

private def Urllib3NormalizesPlainAndMiddleDotsChars : Prop :=
  (∀ (cs : List Char),
    (∀ s ∈ splitSlash cs, s ≠ dotSeg ∧ s ≠ dotDotSeg) →
    removePathDotSegmentsChars cs = cs) ∧
  (∀ (pfx sfx : List Char),
    pfx ≠ [] → sfx ≠ [] →
    (∀ s ∈ splitSlash pfx, s ≠ dotSeg ∧ s ≠ dotDotSeg) →
    (∀ s ∈ splitSlash sfx, s ≠ dotSeg ∧ s ≠ dotDotSeg) →
    removePathDotSegmentsChars (pfx ++ ['/', '.', '/'] ++ sfx) = pfx ++ '/' :: sfx) ∧
  (∀ (pfx mid sfx : List Char),
    pfx ≠ [] → sfx ≠ [] → mid ≠ [] → '/' ∉ mid → mid ≠ dotSeg → mid ≠ dotDotSeg →
    (∀ s ∈ splitSlash pfx, s ≠ dotSeg ∧ s ≠ dotDotSeg) →
    (∀ s ∈ splitSlash sfx, s ≠ dotSeg ∧ s ≠ dotDotSeg) →
    removePathDotSegmentsChars (pfx ++ '/' :: mid ++ ['/', '.', '.', '/'] ++ sfx) = pfx ++ '/' :: sfx)

private theorem splitSlashAux_ne_nil (cs cur : List Char) : splitSlashAux cs cur ≠ [] := by
  cases cs with
  | nil => simp [splitSlashAux]
  | cons c rest =>
    unfold splitSlashAux
    by_cases hc : c == '/' <;> simp [hc, splitSlashAux_ne_nil]

private theorem joinSlash_splitSlashAux :
    ∀ (cs cur : List Char), joinSlash (splitSlashAux cs cur) = cur.reverse ++ cs := by
  intro cs
  induction cs with
  | nil => intro cur; simp [splitSlashAux, joinSlash]
  | cons c rest ih =>
    intro cur
    unfold splitSlashAux
    by_cases hc : c == '/'
    · have hceq : c = '/' := by simpa using hc
      subst hceq
      simp only [beq_self_eq_true, ↓reduceIte]
      have hne := splitSlashAux_ne_nil rest []
      cases hsp : splitSlashAux rest [] with
      | nil => exact absurd hsp hne
      | cons s ss =>
        change cur.reverse ++ '/' :: joinSlash (s :: ss) = cur.reverse ++ '/' :: rest
        have ih' := ih []
        rw [hsp] at ih'
        simpa using congrArg (fun t => cur.reverse ++ '/' :: t) ih'
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rw [ih (c :: cur)]
      simp

private theorem joinSlash_splitSlash (cs : List Char) :
    joinSlash (splitSlash cs) = cs := by
  simpa [splitSlash] using joinSlash_splitSlashAux cs []

private theorem splitSlashAux_append_slash :
    ∀ (pfx tail cur : List Char),
      splitSlashAux (pfx ++ '/' :: tail) cur =
        splitSlashAux pfx cur ++ splitSlashAux tail [] := by
  intro pfx
  induction pfx with
  | nil => intro tail cur; simp [splitSlashAux]
  | cons c rest ih =>
    intro tail cur
    simp only [List.cons_append]
    conv => lhs; unfold splitSlashAux
    conv => rhs; arg 1; unfold splitSlashAux
    by_cases hc : c == '/'
    · simp only [hc, ↓reduceIte, List.cons_append]
      exact congrArg (cur.reverse :: ·) (ih tail [])
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact ih tail (c :: cur)

private theorem splitSlash_append_slash (pfx tail : List Char) :
    splitSlash (pfx ++ '/' :: tail) = splitSlash pfx ++ splitSlash tail :=
  splitSlashAux_append_slash pfx tail []

private theorem splitSlashAux_no_slash_single (seg cur : List Char) (hns : '/' ∉ seg) :
    splitSlashAux seg cur = [cur.reverse ++ seg] := by
  induction seg generalizing cur with
  | nil => simp [splitSlashAux]
  | cons c rest ih =>
    have hne : c ≠ '/' := fun h => hns (by simp [h])
    have hrest : '/' ∉ rest := fun h => hns (List.mem_cons_of_mem c h)
    have hbeq : (c == '/') = false := by simp [hne]
    unfold splitSlashAux
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    rw [ih (c :: cur) hrest]
    simp

private theorem splitSlash_no_slash_single (seg : List Char) (hns : '/' ∉ seg) :
    splitSlash seg = [seg] := by
  simpa [splitSlash] using splitSlashAux_no_slash_single seg [] hns

private theorem splitSlash_startsWithSlash_head :
    ∀ (cs : List Char), startsWithSlash cs = true →
      ∃ rest, splitSlash cs = [] :: rest := by
  intro cs hs
  cases cs with
  | nil => simp [startsWithSlash] at hs
  | cons c rest =>
    unfold startsWithSlash at hs
    split at hs
    · rename_i heq
      injection heq with h1 h2
      subst h1; subst h2
      exact ⟨splitSlashAux rest [], by simp [splitSlash, splitSlashAux]⟩
    · contradiction

private theorem endsWithDotOrDotDot_iff (cs : List Char) :
    endsWithDotOrDotDot cs = true →
      (∃ pfx, cs = pfx ++ ['/', '.']) ∨ (∃ pfx, cs = pfx ++ ['/', '.', '.']) := by
  intro h
  unfold endsWithDotOrDotDot at h
  cases hrev : cs.reverse with
  | nil => simp [hrev] at h
  | cons a as =>
    by_cases ha : a = '.'
    · subst ha
      cases as with
      | nil => simp [hrev] at h
      | cons b bs =>
        by_cases hb : b = '/'
        · subst hb
          left; refine ⟨bs.reverse, ?_⟩
          have hr := congrArg List.reverse hrev; simpa using hr
        · by_cases hb2 : b = '.'
          · subst hb2
            cases bs with
            | nil => simp [hrev] at h
            | cons c cs' =>
              by_cases hc : c = '/'
              · subst hc
                right; refine ⟨cs'.reverse, ?_⟩
                have hr := congrArg List.reverse hrev; simpa using hr
              · simp [hrev, hc] at h
          · simp [hrev, hb, hb2] at h
    · simp [hrev, ha] at h

private theorem plain_not_endsWithDot (cs : List Char)
    (hplain : ∀ s ∈ splitSlash cs, s ≠ dotSeg ∧ s ≠ dotDotSeg) :
    endsWithDotOrDotDot cs = false := by
  cases he : endsWithDotOrDotDot cs with
  | false => rfl
  | true =>
    rcases endsWithDotOrDotDot_iff cs he with ⟨pfx, rfl⟩ | ⟨pfx, rfl⟩
    · have hmem : dotSeg ∈ splitSlash (pfx ++ ['/', '.']) := by
        rw [show pfx ++ ['/', '.'] = pfx ++ '/' :: ['.'] from rfl, splitSlash_append_slash]
        simp [splitSlash, splitSlashAux, dotSeg]
      exact absurd rfl (hplain dotSeg hmem).1
    · have hmem : dotDotSeg ∈ splitSlash (pfx ++ ['/', '.', '.']) := by
        rw [show pfx ++ ['/', '.', '.'] = pfx ++ '/' :: ['.', '.'] from rfl, splitSlash_append_slash]
        simp [splitSlash, splitSlashAux, dotDotSeg]
      exact absurd rfl (hplain dotDotSeg hmem).2

private theorem stepSegments_plain_aux :
    ∀ (segs acc : List Seg),
      (∀ s ∈ segs, s ≠ dotSeg ∧ s ≠ dotDotSeg) →
      stepSegments segs acc = acc.reverse ++ segs := by
  intro segs
  induction segs with
  | nil => intro acc _; simp [stepSegments]
  | cons seg rest ih =>
    intro acc h
    have hseg := h seg (List.mem_cons_self ..)
    have hrest : ∀ s ∈ rest, s ≠ dotSeg ∧ s ≠ dotDotSeg :=
      fun s hs => h s (List.mem_cons_of_mem seg hs)
    have h1 : (seg == dotSeg) = false := by simp [hseg.1]
    have h2 : (seg != dotDotSeg) = true := by simp [hseg.2]
    unfold stepSegments
    simp [h1, h2, ih (seg :: acc) hrest]

private theorem stepSegments_append (s1 s2 acc : List Seg) :
    stepSegments (s1 ++ s2) acc = stepSegments s2 (stepSegments s1 acc).reverse := by
  induction s1 generalizing acc with
  | nil => simp [stepSegments]
  | cons seg rest ih =>
    by_cases h1 : seg == dotSeg
    · rw [List.cons_append,
        show stepSegments (seg :: (rest ++ s2)) acc = stepSegments (rest ++ s2) acc by simp [stepSegments, h1],
        show stepSegments (seg :: rest) acc = stepSegments rest acc by simp [stepSegments, h1]]
      exact ih acc
    · by_cases h2 : seg != dotDotSeg
      · rw [List.cons_append,
          show stepSegments (seg :: (rest ++ s2)) acc = stepSegments (rest ++ s2) (seg :: acc) by simp [stepSegments, h1, h2],
          show stepSegments (seg :: rest) acc = stepSegments rest (seg :: acc) by simp [stepSegments, h1, h2]]
        exact ih (seg :: acc)
      · cases acc with
        | nil =>
          rw [List.cons_append,
            show stepSegments (seg :: (rest ++ s2)) [] = stepSegments (rest ++ s2) [] by simp [stepSegments, h1, h2],
            show stepSegments (seg :: rest) [] = stepSegments rest [] by simp [stepSegments, h1, h2]]
          exact ih []
        | cons x acc' =>
          rw [List.cons_append,
            show stepSegments (seg :: (rest ++ s2)) (x :: acc') = stepSegments (rest ++ s2) acc' by simp [stepSegments, h1, h2],
            show stepSegments (seg :: rest) (x :: acc') = stepSegments rest acc' by simp [stepSegments, h1, h2]]
          exact ih acc'

private theorem removePath_from_split_eq (cs target : List Char)
    (hstep : stepSegments (splitSlash cs) [] = splitSlash target)
    (hsw : startsWithSlash cs = startsWithSlash target)
    (hnd : endsWithDotOrDotDot cs = false) :
    removePathDotSegmentsChars cs = target := by
  unfold removePathDotSegmentsChars
  dsimp only
  rw [hstep, hsw, hnd]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hst : startsWithSlash target with
  | false =>
    cases hsp : splitSlash target with
    | nil => exact absurd hsp (splitSlashAux_ne_nil target [])
    | cons first rest =>
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [← hsp, joinSlash_splitSlash]
  | true =>
    rcases splitSlash_startsWithSlash_head target hst with ⟨rest, hsp⟩
    rw [hsp]
    simp only [bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [← hsp, joinSlash_splitSlash]

private theorem startsWithSlash_append_nonempty (a b : List Char) (ha : a ≠ []) :
    startsWithSlash (a ++ b) = startsWithSlash a := by
  cases a with
  | nil => exact absurd rfl ha
  | cons c rest =>
    by_cases hc : c = '/'
    · subst hc; rfl
    · simp [startsWithSlash, hc]

private theorem last_eq_of_append_singleton {α : Type} {a b c : List α} {x : α}
    (h : a ++ b = c ++ [x]) (hb : b ≠ []) : x ∈ b := by
  have hrev := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at hrev
  cases hbr : b.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hbr) hb
  | cons y ys =>
    rw [hbr] at hrev
    simp only [List.cons_append] at hrev
    injection hrev with hxy _
    have hy : y ∈ b.reverse := by rw [hbr]; exact List.mem_cons_self ..
    rw [hxy] at hy
    exact List.mem_reverse.mp hy

private theorem not_endsWithDot_of_split_suffix (cs : List Char) (pfxSegs : List Seg) (sfx : List Char)
    (hsplit : splitSlash cs = pfxSegs ++ splitSlash sfx)
    (hps : ∀ s ∈ splitSlash sfx, s ≠ dotSeg ∧ s ≠ dotDotSeg) :
    endsWithDotOrDotDot cs = false := by
  cases he : endsWithDotOrDotDot cs with
  | false => rfl
  | true =>
    have hne : splitSlash sfx ≠ [] := splitSlashAux_ne_nil sfx []
    rcases endsWithDotOrDotDot_iff cs he with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hqsp : splitSlash cs = splitSlash q ++ [dotSeg] := by
        rw [hq, show q ++ ['/', '.'] = q ++ '/' :: ['.'] from rfl, splitSlash_append_slash]
        simp [splitSlash, splitSlashAux, dotSeg]
      have hmem : dotSeg ∈ splitSlash sfx :=
        last_eq_of_append_singleton (hsplit.symm.trans hqsp) hne
      exact absurd rfl (hps dotSeg hmem).1
    · have hqsp : splitSlash cs = splitSlash q ++ [dotDotSeg] := by
        rw [hq, show q ++ ['/', '.', '.'] = q ++ '/' :: ['.', '.'] from rfl, splitSlash_append_slash]
        simp [splitSlash, splitSlashAux, dotDotSeg]
      have hmem : dotDotSeg ∈ splitSlash sfx :=
        last_eq_of_append_singleton (hsplit.symm.trans hqsp) hne
      exact absurd rfl (hps dotDotSeg hmem).2

private theorem urllib3NormalizesPlainAndMiddleDots_chars : Urllib3NormalizesPlainAndMiddleDotsChars := by
  refine ⟨?_, ?_, ?_⟩
  · intro cs hplain
    exact removePath_from_split_eq cs cs
      (by simpa using stepSegments_plain_aux (splitSlash cs) [] hplain)
      rfl
      (plain_not_endsWithDot cs hplain)
  · intro pfx sfx hpfx hsfx hpp hps
    have hsplit_in : splitSlash (pfx ++ ['/', '.', '/'] ++ sfx) = (splitSlash pfx ++ [dotSeg]) ++ splitSlash sfx := by
      rw [List.append_assoc]
      change splitSlash (pfx ++ '/' :: (['.'] ++ '/' :: sfx)) = _
      rw [splitSlash_append_slash, splitSlash_append_slash]
      simp [splitSlash, splitSlashAux, dotSeg, List.append_assoc]
    have hstep : stepSegments (splitSlash (pfx ++ ['/', '.', '/'] ++ sfx)) [] = splitSlash (pfx ++ '/' :: sfx) := by
      rw [hsplit_in, splitSlash_append_slash, stepSegments_append, stepSegments_append]
      have h1 : stepSegments (splitSlash pfx) [] = splitSlash pfx := by
        simpa using stepSegments_plain_aux (splitSlash pfx) [] hpp
      rw [h1]
      simp only [stepSegments, beq_self_eq_true, ↓reduceIte, List.reverse_reverse]
      rw [stepSegments_plain_aux (splitSlash sfx) (splitSlash pfx).reverse hps]
      simp
    have hsw : startsWithSlash (pfx ++ ['/', '.', '/'] ++ sfx) = startsWithSlash (pfx ++ '/' :: sfx) := by
      rw [List.append_assoc, startsWithSlash_append_nonempty _ _ hpfx, startsWithSlash_append_nonempty _ _ hpfx]
    have hnd : endsWithDotOrDotDot (pfx ++ ['/', '.', '/'] ++ sfx) = false :=
      not_endsWithDot_of_split_suffix _ _ sfx hsplit_in hps
    exact removePath_from_split_eq _ _ hstep hsw hnd
  · intro pfx mid sfx hpfx hsfx _ hmid_ns hmid1 hmid2 hpp hps
    have hsplit_in : splitSlash (pfx ++ '/' :: mid ++ ['/', '.', '.', '/'] ++ sfx) =
        (splitSlash pfx ++ [mid, dotDotSeg]) ++ splitSlash sfx := by
      have hrw : pfx ++ '/' :: mid ++ ['/', '.', '.', '/'] ++ sfx =
          pfx ++ '/' :: (mid ++ '/' :: (['.', '.'] ++ '/' :: sfx)) := by
        simp [List.append_assoc]
      rw [hrw, splitSlash_append_slash, splitSlash_append_slash, splitSlash_append_slash,
        splitSlash_no_slash_single mid hmid_ns]
      simp [splitSlash, splitSlashAux, dotDotSeg, List.append_assoc]
    have hstep : stepSegments (splitSlash (pfx ++ '/' :: mid ++ ['/', '.', '.', '/'] ++ sfx)) [] =
        splitSlash (pfx ++ '/' :: sfx) := by
      rw [hsplit_in, splitSlash_append_slash, stepSegments_append, stepSegments_append]
      have h1 : stepSegments (splitSlash pfx) [] = splitSlash pfx := by
        simpa using stepSegments_plain_aux (splitSlash pfx) [] hpp
      rw [h1]
      have hm1 : (mid == dotSeg) = false := by simp [hmid1]
      have hm2 : (mid != dotDotSeg) = true := by simp [hmid2]
      have hdd1 : (dotDotSeg == dotSeg) = false := rfl
      have hdd2 : (dotDotSeg != dotDotSeg) = false := rfl
      simp only [stepSegments, hm1, hm2, hdd1, hdd2, Bool.false_eq_true, ↓reduceIte, List.reverse_reverse]
      rw [stepSegments_plain_aux (splitSlash sfx) (splitSlash pfx).reverse hps]
      simp
    have hsw : startsWithSlash (pfx ++ '/' :: mid ++ ['/', '.', '.', '/'] ++ sfx) =
        startsWithSlash (pfx ++ '/' :: sfx) := by
      rw [List.append_assoc, List.append_assoc, startsWithSlash_append_nonempty _ _ hpfx,
        startsWithSlash_append_nonempty _ _ hpfx]
    have hnd : endsWithDotOrDotDot (pfx ++ '/' :: mid ++ ['/', '.', '.', '/'] ++ sfx) = false :=
      not_endsWithDot_of_split_suffix _ _ sfx hsplit_in hps
    exact removePath_from_split_eq _ _ hstep hsw hnd

theorem urllib3NormalizesPlainAndMiddleDots_proven : Urllib3NormalizesPlainAndMiddleDots := by
  obtain ⟨hplain, hdot, hdd⟩ := urllib3NormalizesPlainAndMiddleDots_chars
  refine ⟨?_, ?_, ?_⟩
  · intro path hp
    apply String.ext
    rw [removePathDotSegmentsStr_eq_chars]
    exact hplain path.toList hp
  · intro pfx sfx hpfx hsfx hpp hps
    apply String.ext
    rw [removePathDotSegmentsStr_eq_chars]
    have hp : pfx.toList ≠ [] := fun h => hpfx (String.ext (by simpa using h))
    have hs : sfx.toList ≠ [] := fun h => hsfx (String.ext (by simpa using h))
    have h1 := hdot pfx.toList sfx.toList hp hs hpp hps
    simpa [String.toList_append, List.append_assoc] using h1
  · intro pfx mid sfx hpfx hsfx hmid hns hm1 hm2 hpp hps
    apply String.ext
    rw [removePathDotSegmentsStr_eq_chars]
    have hp : pfx.toList ≠ [] := fun h => hpfx (String.ext (by simpa using h))
    have hs : sfx.toList ≠ [] := fun h => hsfx (String.ext (by simpa using h))
    have hm : mid.toList ≠ [] := fun h => hmid (String.ext (by simpa using h))
    have hm1' : mid.toList ≠ dotSeg := fun h => hm1 (String.ext (by simpa [dotSeg] using h))
    have hm2' : mid.toList ≠ dotDotSeg := fun h => hm2 (String.ext (by simpa [dotDotSeg] using h))
    have h1 := hdd pfx.toList mid.toList sfx.toList hp hs hm hns hm1' hm2' hpp hps
    simpa [String.toList_append, List.append_assoc] using h1

end UserModels.Urllib3Refined
