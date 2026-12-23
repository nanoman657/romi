import PyLean.Core
import PyLean.StrSearch.Model

/-!
ROMI Showcase #2: `urllib3.util.url._remove_path_dot_segments`
(`urllib3/util/url.py:323-350`).

Mirrors `urllib3/util/url.py:323-350` faithfully over `List Char`, states the literal
RFC 3986 §5.2.4 specification (Rules A–E), refutes RFC 3986 §5.2.4 conformance on real
`urllib3` (`"a/.."` -> `""` vs `"/"`), proves positive normalization & plain-path
preservation on `removePathDotSegmentsChars` (defeating both constant and identity stubs),
and proves the **exact flipped equivalence theorem**
`∀ cs, removePathDotSegmentsFixedChars cs = rfc3986RemoveDotSegments cs`
for the patched segment-stack algorithm.
-/

namespace UserModels.Urllib3DotSegments

open PyLean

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

/-- Mirror of `urllib3.util.url._remove_path_dot_segments` (`urllib3/util/url.py:323-350`)
over `List Char`. -/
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

def removePathDotSegments (path : String) : String :=
  String.ofList (removePathDotSegmentsChars path.toList)

/-- Split off the next RFC 3986 §5.2.4 Rule E segment: optional leading `'/'` plus all
non-`'/'` chars up to (not including) the next `'/'`. -/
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
    | '.' :: '.' :: '/' :: rest => rfc3986Aux fuel rest out                         -- Rule A1
    | '.' :: '/' :: rest => rfc3986Aux fuel rest out                                -- Rule A2
    | '/' :: '.' :: '/' :: rest => rfc3986Aux fuel ('/' :: rest) out                -- Rule B1
    | ['/', '.'] => rfc3986Aux fuel ['/'] out                                       -- Rule B2
    | '/' :: '.' :: '.' :: '/' :: rest =>
      rfc3986Aux fuel ('/' :: rest) (match out with | [] => [] | _ :: tl => tl)     -- Rule C1
    | ['/', '.', '.'] =>
      rfc3986Aux fuel ['/'] (match out with | [] => [] | _ :: tl => tl)             -- Rule C2
    | ['.'] => rfc3986Aux fuel [] out                                               -- Rule D1
    | ['.', '.'] => rfc3986Aux fuel [] out                                          -- Rule D2
    | _ =>
      let (seg, rem) := takeNextRfcSeg inp
      rfc3986Aux fuel rem (seg :: out)                                              -- Rule E

def rfc3986RemoveDotSegments (cs : List Char) : List Char :=
  rfc3986Aux (cs.length + 2) cs []

/-- Strip leading `"../"` and `"./"` prefixes (RFC 3986 §5.2.4 Rule A). -/
def stripLeadingDotSlash : Nat → List Char → List Char
  | 0, cs => cs
  | n + 1, '.' :: '.' :: '/' :: rest => stripLeadingDotSlash n rest
  | n + 1, '.' :: '/' :: rest => stripLeadingDotSlash n rest
  | _ + 1, cs => cs

/-- Segment-stack step for patched `urllib3` preserving RFC 3986 §5.2.4 token boundaries. -/
def stepFixedSegs (first : Bool) : List Seg → List (List Char) → List Char
  | [], out => out.reverse.flatten
  | [seg], out =>
    let out' :=
      if seg == dotSeg then ['/'] :: out
      else if seg == dotDotSeg then
        let popped := match out with | [] => [] | _ :: tl => tl
        ['/'] :: popped
      else
        let tok := if first then seg else '/' :: seg
        tok :: out
    out'.reverse.flatten
  | seg :: rest, out =>
    if seg == dotSeg then
      stepFixedSegs false rest out
    else if seg == dotDotSeg then
      let popped := match out with | [] => [] | _ :: tl => tl
      stepFixedSegs false rest popped
    else
      let tok := if first then seg else '/' :: seg
      stepFixedSegs false rest (tok :: out)

/-- Patched `_remove_path_dot_segments`: strips leading `./` & `../` (Rule A), handles
bare `.`/`..`, and runs the RFC 3986-faithful segment stack. -/
def removePathDotSegmentsFixedChars (cs : List Char) : List Char :=
  let p := stripLeadingDotSlash (cs.length + 1) cs
  if p == dotSeg || p == dotDotSeg then
    []
  else
    match splitSlash p with
    | [] => []
    | [] :: rest =>
      if startsWithSlash p then stepFixedSegs false rest []
      else stepFixedSegs true ([] :: rest) []
    | segs => stepFixedSegs true segs []

def removePathDotSegmentsFixed (path : String) : String :=
  String.ofList (removePathDotSegmentsFixedChars path.toList)

-- Structural lemmas on splitSlash / joinSlash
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

private theorem splitSlashAux_no_slash :
    ∀ (cs cur : List Char), '/' ∉ cur →
      ∀ s ∈ splitSlashAux cs cur, '/' ∉ s := by
  intro cs
  induction cs with
  | nil =>
    intro cur hcur s hs
    simp [splitSlashAux] at hs
    subst hs
    simpa using hcur
  | cons c rest ih =>
    intro cur hcur s hs
    unfold splitSlashAux at hs
    by_cases hc : c == '/'
    · simp only [hc, ↓reduceIte, List.mem_cons] at hs
      rcases hs with rfl | hs
      · simpa using hcur
      · exact ih [] (by simp) s hs
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hs
      have hne : c ≠ '/' := by simpa using hc
      apply ih (c :: cur) _ s hs
      simp [hne.symm, hcur]

private theorem splitSlash_no_slash (cs : List Char) :
    ∀ s ∈ splitSlash cs, '/' ∉ s :=
  splitSlashAux_no_slash cs [] (by simp)

private theorem splitSlashAux_append_slash :
    ∀ (pfx tail cur : List Char),
      splitSlashAux (pfx ++ '/' :: tail) cur =
        splitSlashAux pfx cur ++ splitSlashAux tail [] := by
  intro pfx
  induction pfx with
  | nil =>
    intro tail cur
    simp [splitSlashAux]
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
          left
          refine ⟨bs.reverse, ?_⟩
          have hr := congrArg List.reverse hrev
          simpa using hr
        · by_cases hb2 : b = '.'
          · subst hb2
            cases bs with
            | nil => simp [hrev] at h
            | cons c cs' =>
              by_cases hc : c = '/'
              · subst hc
                right
                refine ⟨cs'.reverse, ?_⟩
                have hr := congrArg List.reverse hrev
                simpa using hr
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

-- Lemmas connecting `takeWhile`/`dropWhile` on non-slash segments
private theorem takeWhile_no_slash (seg tail : List Char) (hns : '/' ∉ seg) :
    (seg ++ '/' :: tail).takeWhile (· != '/') = seg := by
  induction seg with
  | nil => simp
  | cons c rest ih =>
    have hne : c ≠ '/' := fun h => hns (by simp [h])
    have hrest : '/' ∉ rest := fun h => hns (List.mem_cons_of_mem c h)
    have hpred : (c != '/') = true := by simp [hne]
    simp [hpred, ih hrest]

private theorem dropWhile_no_slash (seg tail : List Char) (hns : '/' ∉ seg) :
    (seg ++ '/' :: tail).dropWhile (· != '/') = '/' :: tail := by
  induction seg with
  | nil => simp
  | cons c rest ih =>
    have hne : c ≠ '/' := fun h => hns (by simp [h])
    have hrest : '/' ∉ rest := fun h => hns (List.mem_cons_of_mem c h)
    have hpred : (c != '/') = true := by simp [hne]
    simp [hpred, ih hrest]

private theorem takeWhile_no_slash_end (seg : List Char) (hns : '/' ∉ seg) :
    seg.takeWhile (· != '/') = seg := by
  induction seg with
  | nil => simp
  | cons c rest ih =>
    have hne : c ≠ '/' := fun h => hns (by simp [h])
    have hrest : '/' ∉ rest := fun h => hns (List.mem_cons_of_mem c h)
    have hpred : (c != '/') = true := by simp [hne]
    simp [hpred, ih hrest]

private theorem dropWhile_no_slash_end (seg : List Char) (hns : '/' ∉ seg) :
    seg.dropWhile (· != '/') = [] := by
  induction seg with
  | nil => simp
  | cons c rest ih =>
    have hne : c ≠ '/' := fun h => hns (by simp [h])
    have hrest : '/' ∉ rest := fun h => hns (List.mem_cons_of_mem c h)
    have hpred : (c != '/') = true := by simp [hne]
    simp [hpred, ih hrest]

private theorem rfc3986Aux_nil (fuel : Nat) (out : List (List Char)) :
    rfc3986Aux fuel [] out = out.reverse.flatten := by
  cases fuel <;> rfl

-- Fuel-sufficiency & equivalence proof: `removePathDotSegmentsFixedChars = rfc3986RemoveDotSegments`
private theorem stepFixedSegs_eq_rfc3986_false :
    ∀ (segs : List Seg) (out : List (List Char)) (fuel : Nat),
      segs ≠ [] →
      (∀ s ∈ segs, '/' ∉ s) →
      segs.length + 1 ≤ fuel →
      stepFixedSegs false segs out = rfc3986Aux fuel ('/' :: joinSlash segs) out := by
  intro segs
  induction segs with
  | nil => intro _ _ hne; exact absurd rfl hne
  | cons seg rest ih =>
    intro out fuel _ hns hfuel
    have hseg_ns : '/' ∉ seg := hns seg (List.mem_cons_self ..)
    cases rest with
    | nil =>
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by simp at hfuel; omega⟩
      simp only [joinSlash, stepFixedSegs]
      by_cases h1 : seg = dotSeg
      · subst h1
        simp [dotSeg, rfc3986Aux, takeNextRfcSeg, rfc3986Aux_nil]
      · by_cases h2 : seg = dotDotSeg
        · subst h2
          simp [dotSeg, dotDotSeg, rfc3986Aux, takeNextRfcSeg, rfc3986Aux_nil]
        · have hb1 : (seg == dotSeg) = false := by simp [h1]
          have hb2 : (seg == dotDotSeg) = false := by simp [h2]
          simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte]
          have hrfc : rfc3986Aux (f + 2) ('/' :: seg) out = rfc3986Aux (f + 1) [] (('/' :: seg) :: out) := by
            conv => lhs; unfold rfc3986Aux
            split
            · rename_i r heq; cases heq
            · rename_i r heq; cases heq
            · rename_i r heq; injection heq with _ h2'; rw [h2'] at hseg_ns; simp at hseg_ns
            · rename_i heq; injection heq with _ h2'; exact absurd h2' h1
            · rename_i r heq; injection heq with _ h2'; rw [h2'] at hseg_ns; simp at hseg_ns
            · rename_i heq; injection heq with _ h2'; exact absurd h2' h2
            · rename_i heq; cases heq
            · rename_i heq; cases heq
            · simp [takeNextRfcSeg, takeWhile_no_slash_end seg hseg_ns, dropWhile_no_slash_end seg hseg_ns]
          rw [hrfc, rfc3986Aux_nil]
    | cons nxt tl =>
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
      have hrest_ns : ∀ s ∈ nxt :: tl, '/' ∉ s := fun s hs => hns s (List.mem_cons_of_mem seg hs)
      have hf' : (nxt :: tl).length + 1 ≤ f := by simp at hfuel ⊢; omega
      change stepFixedSegs false (seg :: nxt :: tl) out =
        rfc3986Aux (f + 1) ('/' :: (seg ++ '/' :: joinSlash (nxt :: tl))) out
      unfold stepFixedSegs
      by_cases h1 : seg = dotSeg
      · subst h1
        simp only [beq_self_eq_true, ↓reduceIte]
        have hrfc : rfc3986Aux (f + 1) ('/' :: (dotSeg ++ '/' :: joinSlash (nxt :: tl))) out =
            rfc3986Aux f ('/' :: joinSlash (nxt :: tl)) out := by
          simp [dotSeg, rfc3986Aux]
        rw [hrfc]
        exact ih out f (by simp) hrest_ns hf'
      · by_cases h2 : seg = dotDotSeg
        · subst h2
          have hb1 : (dotDotSeg == dotSeg) = false := rfl
          simp only [hb1, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
          have hrfc : rfc3986Aux (f + 1) ('/' :: (dotDotSeg ++ '/' :: joinSlash (nxt :: tl))) out =
              rfc3986Aux f ('/' :: joinSlash (nxt :: tl)) (match out with | [] => [] | _ :: t => t) := by
            simp [dotDotSeg, rfc3986Aux]
          rw [hrfc]
          exact ih _ f (by simp) hrest_ns hf'
        · have hb1 : (seg == dotSeg) = false := by simp [h1]
          have hb2 : (seg == dotDotSeg) = false := by simp [h2]
          simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte]
          have hrfc : rfc3986Aux (f + 1) ('/' :: (seg ++ '/' :: joinSlash (nxt :: tl))) out =
              rfc3986Aux f ('/' :: joinSlash (nxt :: tl)) (('/' :: seg) :: out) := by
            conv => lhs; unfold rfc3986Aux
            split
            · rename_i r heq; cases heq
            · rename_i r heq; cases heq
            · rename_i r heq
              injection heq with _ h2'
              have htake := congrArg (List.takeWhile (· != '/')) h2'
              rw [takeWhile_no_slash seg _ hseg_ns] at htake
              simp at htake
              exact absurd htake h1
            · rename_i heq
              injection heq with _ h2'
              have hmem : '/' ∈ seg ++ '/' :: joinSlash (nxt :: tl) := by simp
              rw [h2'] at hmem; simp at hmem
            · rename_i r heq
              injection heq with _ h2'
              have htake := congrArg (List.takeWhile (· != '/')) h2'
              rw [takeWhile_no_slash seg _ hseg_ns] at htake
              simp at htake
              exact absurd htake h2
            · rename_i heq
              injection heq with _ h2'
              have hmem : '/' ∈ seg ++ '/' :: joinSlash (nxt :: tl) := by simp
              rw [h2'] at hmem; simp at hmem
            · rename_i heq; cases heq
            · rename_i heq; cases heq
            · simp [takeNextRfcSeg, takeWhile_no_slash seg _ hseg_ns, dropWhile_no_slash seg _ hseg_ns]
          rw [hrfc]
          exact ih (('/' :: seg) :: out) f (by simp) hrest_ns hf'

private theorem splitSlashAux_len_le (cs cur : List Char) :
    (splitSlashAux cs cur).length ≤ cs.length + 1 := by
  induction cs generalizing cur with
  | nil => simp [splitSlashAux]
  | cons c rest ih =>
    unfold splitSlashAux
    by_cases hc : c == '/'
    · simp only [hc, ↓reduceIte, List.length_cons]
      have := ih []
      omega
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have := ih (c :: cur)
      omega

private theorem stripLeadingDotSlash_other (n : Nat) (cs : List Char)
    (h1 : ∀ r, cs ≠ '.' :: '/' :: r) (h2 : ∀ r, cs ≠ '.' :: '.' :: '/' :: r) :
    stripLeadingDotSlash (n + 1) cs = cs := by
  cases cs with
  | nil => rfl
  | cons c1 t1 =>
    cases t1 with
    | nil =>
      by_cases hc1 : c1 = '.' <;> simp [stripLeadingDotSlash]
    | cons c2 t2 =>
      cases t2 with
      | nil =>
        by_cases hc1 : c1 = '.'
        · subst hc1
          by_cases hc2 : c2 = '/'
          · subst hc2; exact absurd rfl (h1 [])
          · by_cases hc2' : c2 = '.' <;> simp [stripLeadingDotSlash]
        · simp [stripLeadingDotSlash]
      | cons c3 rest =>
        by_cases hc1 : c1 = '.'
        · subst hc1
          by_cases hc2 : c2 = '/'
          · subst hc2; exact absurd rfl (h1 (c3 :: rest))
          · by_cases hc2' : c2 = '.'
            · subst hc2'
              by_cases hc3 : c3 = '/'
              · subst hc3; exact absurd rfl (h2 rest)
              · simp [stripLeadingDotSlash]
            · simp [stripLeadingDotSlash]
        · simp [stripLeadingDotSlash]

private theorem stripLeading_rfc3986 :
    ∀ (n fuel : Nat) (cs : List Char),
      cs.length ≤ n →
      cs.length + 2 ≤ fuel →
      ∃ fuel', (stripLeadingDotSlash (n + 1) cs).length + 2 ≤ fuel' ∧
        rfc3986Aux fuel cs [] = rfc3986Aux fuel' (stripLeadingDotSlash (n + 1) cs) [] := by
  intro n
  induction n with
  | zero =>
    intro fuel cs hle hfuel
    cases cs with
    | nil => exact ⟨fuel, by simpa [stripLeadingDotSlash] using hfuel, rfl⟩
    | cons _ _ => simp at hle
  | succ n ih =>
    intro fuel cs hle hfuel
    by_cases h2 : ∃ rest, cs = '.' :: '.' :: '/' :: rest
    · rcases h2 with ⟨rest, rfl⟩
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have hlen : rest.length ≤ n := by simp at hle; omega
      have hf : rest.length + 2 ≤ f := by simp at hfuel; omega
      obtain ⟨fuel', hfuel', heq⟩ := ih f rest hlen hf
      refine ⟨fuel', ?_, ?_⟩
      · simpa [stripLeadingDotSlash] using hfuel'
      · simpa [stripLeadingDotSlash, rfc3986Aux] using heq
    · by_cases h1 : ∃ rest, cs = '.' :: '/' :: rest
      · rcases h1 with ⟨rest, rfl⟩
        obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
        have hlen : rest.length ≤ n := by simp at hle; omega
        have hf : rest.length + 2 ≤ f := by simp at hfuel; omega
        obtain ⟨fuel', hfuel', heq⟩ := ih f rest hlen hf
        refine ⟨fuel', ?_, ?_⟩
        · simpa [stripLeadingDotSlash] using hfuel'
        · simpa [stripLeadingDotSlash, rfc3986Aux] using heq
      · have hst : stripLeadingDotSlash (n + 2) cs = cs :=
          stripLeadingDotSlash_other (n + 1) cs (fun r hr => h1 ⟨r, hr⟩) (fun r hr => h2 ⟨r, hr⟩)
        exact ⟨fuel, by rw [hst]; exact hfuel, by rw [hst]⟩

private theorem stripLeading_no_prefix :
    ∀ (n : Nat) (cs : List Char), cs.length ≤ n →
      (∀ r, stripLeadingDotSlash (n + 1) cs ≠ '.' :: '/' :: r) ∧
      (∀ r, stripLeadingDotSlash (n + 1) cs ≠ '.' :: '.' :: '/' :: r) := by
  intro n
  induction n with
  | zero =>
    intro cs hle
    cases cs with
    | nil => simp [stripLeadingDotSlash]
    | cons _ _ => simp at hle
  | succ n ih =>
    intro cs hle
    by_cases h2 : ∃ rest, cs = '.' :: '.' :: '/' :: rest
    · rcases h2 with ⟨rest, rfl⟩
      simpa [stripLeadingDotSlash] using ih rest (by simp at hle; omega)
    · by_cases h1 : ∃ rest, cs = '.' :: '/' :: rest
      · rcases h1 with ⟨rest, rfl⟩
        simpa [stripLeadingDotSlash] using ih rest (by simp at hle; omega)
      · have hst : stripLeadingDotSlash (n + 2) cs = cs :=
          stripLeadingDotSlash_other (n + 1) cs (fun r hr => h1 ⟨r, hr⟩) (fun r hr => h2 ⟨r, hr⟩)
        rw [hst]
        exact ⟨fun r hr => h1 ⟨r, hr⟩, fun r hr => h2 ⟨r, hr⟩⟩

/-- Property 1 (Refuted on real urllib3): RFC 3986 §5.2.4 conformance (`urllib3/util/url.py:324`
explicitly cites RFC 3986 §5.2.4). Fails on `"a/.."` (`""` vs `"/"`). -/
def Urllib3MatchesRFC3986 : Prop :=
  ∀ (cs : List Char), removePathDotSegmentsChars cs = rfc3986RemoveDotSegments cs

theorem urllib3MatchesRFC3986_refuted : ¬ Urllib3MatchesRFC3986 := by
  intro h
  have h1 := h ['a', '/', '.', '.']
  have h2 : removePathDotSegmentsChars ['a', '/', '.', '.'] = [] := rfl
  have h3 : rfc3986RemoveDotSegments ['a', '/', '.', '.'] = ['/'] := rfl
  rw [h2, h3] at h1
  contradiction

/-- Property 2 (Proven): Positive normalization & plain-path preservation directly on
`removePathDotSegmentsChars`:
1. Plain paths (no `.` or `..` segments) are preserved verbatim (`= cs`), defeating empty/constant stubs.
2. Middle `"/./"` segments are removed (`pfx ++ "/./" ++ sfx -> pfx ++ "/" ++ sfx`), defeating identity `fun cs => cs`.
3. Middle `"/mid/../"` pairs cancel (`pfx ++ "/" ++ mid ++ "/../" ++ sfx -> pfx ++ "/" ++ sfx`), defeating no-pop stubs. -/
def Urllib3NormalizesPlainAndMiddleDots : Prop :=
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

theorem urllib3NormalizesPlainAndMiddleDots_proven : Urllib3NormalizesPlainAndMiddleDots := by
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

/-- Property 3 (EXACT Refute -> Patch -> Proven flip of `Urllib3MatchesRFC3986`):
For EVERY input path `cs : List Char`, the patched segment-stack algorithm
`removePathDotSegmentsFixedChars` produces the EXACT same output as the literal
RFC 3986 §5.2.4 specification `rfc3986RemoveDotSegments`. -/
def Urllib3FixedMatchesRFC3986 : Prop :=
  ∀ (cs : List Char), removePathDotSegmentsFixedChars cs = rfc3986RemoveDotSegments cs

theorem urllib3FixedMatchesRFC3986_proven : Urllib3FixedMatchesRFC3986 := by
  intro cs
  unfold removePathDotSegmentsFixedChars rfc3986RemoveDotSegments
  obtain ⟨fuel', hfuel', hrfc_eq⟩ := stripLeading_rfc3986 cs.length (cs.length + 2) cs (Nat.le_refl _) (Nat.le_refl _)
  have hnopfx := stripLeading_no_prefix cs.length cs (Nat.le_refl _)
  rw [hrfc_eq]
  generalize stripLeadingDotSlash (cs.length + 1) cs = p at hfuel' hnopfx ⊢
  dsimp only
  have hns_all : ∀ s ∈ splitSlash p, '/' ∉ s := splitSlash_no_slash p
  have hsplen : (splitSlash p).length ≤ p.length + 1 := splitSlashAux_len_le p []
  by_cases hdot : p = dotSeg
  · subst hdot
    obtain ⟨f, rfl⟩ : ∃ f, fuel' = f + 2 := ⟨fuel' - 2, by simp [dotSeg] at hfuel'; omega⟩
    simp [dotSeg, rfc3986Aux]
  · by_cases hdotdot : p = dotDotSeg
    · subst hdotdot
      obtain ⟨f, rfl⟩ : ∃ f, fuel' = f + 2 := ⟨fuel' - 2, by simp [dotDotSeg] at hfuel'; omega⟩
      simp [dotSeg, dotDotSeg, rfc3986Aux]
    · have hb : (p == dotSeg || p == dotDotSeg) = false := by simp [hdot, hdotdot]
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hne := splitSlashAux_ne_nil p []
      cases hsp : splitSlash p with
      | nil => exact absurd hsp hne
      | cons first rest =>
        have hjoin : joinSlash (first :: rest) = p := by rw [← hsp, joinSlash_splitSlash]
        have hns_first : '/' ∉ first := hns_all first (by rw [hsp]; exact List.mem_cons_self ..)
        have hns_rest : ∀ s ∈ rest, '/' ∉ s := fun s hs => hns_all s (by rw [hsp]; exact List.mem_cons_of_mem first hs)
        cases first with
        | nil =>
          cases rest with
          | nil =>
            simp [joinSlash] at hjoin
            subst hjoin
            simp [startsWithSlash, stepFixedSegs, rfc3986Aux_nil, dotSeg, dotDotSeg]
          | cons r rs =>
            have hp_eq : p = '/' :: joinSlash (r :: rs) := by simpa [joinSlash] using hjoin.symm
            have hsw : startsWithSlash p = true := by rw [hp_eq]; rfl
            simp only [hsw, ↓reduceIte]
            rw [hp_eq]
            have hf' : (r :: rs).length + 1 ≤ fuel' := by
              rw [hsp] at hsplen
              simp at hsplen ⊢
              omega
            exact stepFixedSegs_eq_rfc3986_false (r :: rs) [] fuel' (by simp) hns_rest hf'
        | cons ch chs =>
          dsimp only
          have hfirst_ne_dot : (ch :: chs) ≠ dotSeg := by
            intro heq
            cases rest with
            | nil =>
              rw [heq] at hjoin
              exact hdot (by simpa [joinSlash] using hjoin.symm)
            | cons r rs =>
              have hp_eq : p = '.' :: '/' :: joinSlash (r :: rs) := by
                rw [heq] at hjoin
                simpa [joinSlash, dotSeg] using hjoin.symm
              exact hnopfx.1 (joinSlash (r :: rs)) hp_eq
          have hfirst_ne_dotdot : (ch :: chs) ≠ dotDotSeg := by
            intro heq
            cases rest with
            | nil =>
              rw [heq] at hjoin
              exact hdotdot (by simpa [joinSlash] using hjoin.symm)
            | cons r rs =>
              have hp_eq : p = '.' :: '.' :: '/' :: joinSlash (r :: rs) := by
                rw [heq] at hjoin
                simpa [joinSlash, dotDotSeg] using hjoin.symm
              exact hnopfx.2 (joinSlash (r :: rs)) hp_eq
          have hb1 : (ch :: chs == dotSeg) = false := by simp [hfirst_ne_dot]
          have hb2 : (ch :: chs == dotDotSeg) = false := by simp [hfirst_ne_dotdot]
          cases rest with
          | nil =>
            have hp_eq : p = ch :: chs := by simpa [joinSlash] using hjoin.symm
            obtain ⟨f, rfl⟩ : ∃ f, fuel' = f + 2 := ⟨fuel' - 2, by omega⟩
            simp only [stepFixedSegs, hb1, hb2, Bool.false_eq_true, ↓reduceIte]
            rw [hp_eq]
            have hrfc : rfc3986Aux (f + 2) (ch :: chs) [] = rfc3986Aux (f + 1) [] [ch :: chs] := by
              conv => lhs; unfold rfc3986Aux
              split
              · rename_i r heq; rw [heq] at hns_first; simp at hns_first
              · rename_i r heq; rw [heq] at hns_first; simp at hns_first
              · rename_i r heq; rw [heq] at hns_first; simp at hns_first
              · rename_i heq; rw [heq] at hns_first; simp at hns_first
              · rename_i r heq; rw [heq] at hns_first; simp at hns_first
              · rename_i heq; rw [heq] at hns_first; simp at hns_first
              · rename_i heq; exact absurd heq hfirst_ne_dot
              · rename_i heq; exact absurd heq hfirst_ne_dotdot
              · have hch : ch ≠ '/' := fun h => hns_first (by simp [h])
                have htk : takeNextRfcSeg (ch :: chs) = (ch :: chs, []) := by
                  unfold takeNextRfcSeg
                  split
                  · rename_i heq; cases heq
                  · rename_i r heq; injection heq with e1 _; exact absurd e1 hch
                  · simp [takeWhile_no_slash_end (ch :: chs) hns_first, dropWhile_no_slash_end (ch :: chs) hns_first]
                simp [htk]
            rw [hrfc, rfc3986Aux_nil]
          | cons r rs =>
            have hp_eq : p = (ch :: chs) ++ '/' :: joinSlash (r :: rs) := by
              simpa [joinSlash] using hjoin.symm
            obtain ⟨f, rfl⟩ : ∃ f, fuel' = f + 1 := ⟨fuel' - 1, by omega⟩
            simp only [stepFixedSegs, hb1, hb2, Bool.false_eq_true, ↓reduceIte]
            rw [hp_eq]
            have hch : ch ≠ '/' := fun h => hns_first (by simp [h])
            have hrfc : rfc3986Aux (f + 1) ((ch :: chs) ++ '/' :: joinSlash (r :: rs)) [] =
                rfc3986Aux f ('/' :: joinSlash (r :: rs)) [ch :: chs] := by
              rw [List.cons_append]
              conv => lhs; unfold rfc3986Aux
              split
              · rename_i rem heq
                rw [← List.cons_append] at heq
                have htake := congrArg (List.takeWhile (· != '/')) heq
                rw [takeWhile_no_slash (ch :: chs) _ hns_first] at htake
                simp at htake
                rcases htake with ⟨rfl, rfl⟩
                exact absurd rfl hfirst_ne_dotdot
              · rename_i rem heq
                rw [← List.cons_append] at heq
                have htake := congrArg (List.takeWhile (· != '/')) heq
                rw [takeWhile_no_slash (ch :: chs) _ hns_first] at htake
                simp at htake
                rcases htake with ⟨rfl, rfl⟩
                exact absurd rfl hfirst_ne_dot
              · rename_i rem heq; injection heq with e1 _; exact absurd e1 hch
              · rename_i heq; injection heq with e1 _; exact absurd e1 hch
              · rename_i rem heq; injection heq with e1 _; exact absurd e1 hch
              · rename_i heq; injection heq with e1 _; exact absurd e1 hch
              · rename_i heq
                rw [← List.cons_append] at heq
                have hmem : '/' ∈ (ch :: chs) ++ '/' :: joinSlash (r :: rs) := by simp
                rw [heq] at hmem; simp at hmem
              · rename_i heq
                rw [← List.cons_append] at heq
                have hmem : '/' ∈ (ch :: chs) ++ '/' :: joinSlash (r :: rs) := by simp
                rw [heq] at hmem; simp at hmem
              · have htk : takeNextRfcSeg (ch :: (chs ++ '/' :: joinSlash (r :: rs))) =
                    (ch :: chs, '/' :: joinSlash (r :: rs)) := by
                  unfold takeNextRfcSeg
                  split
                  · rename_i heq; cases heq
                  · rename_i r' heq; injection heq with e1 _; exact absurd e1 hch
                  · simp only [← List.cons_append,
                      takeWhile_no_slash (ch :: chs) _ hns_first,
                      dropWhile_no_slash (ch :: chs) _ hns_first]
                simp [htk]
            rw [hrfc]
            have hf' : (r :: rs).length + 1 ≤ f := by
              rw [hsp] at hsplen
              simp at hsplen ⊢
              omega
            exact stepFixedSegs_eq_rfc3986_false (r :: rs) [ch :: chs] f (by simp) hns_rest hf'

end UserModels.Urllib3DotSegments
