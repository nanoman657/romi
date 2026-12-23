import PyLean.Core
import PyLean.RangeSlice.Model

/-!
ROMI Showcase #3: `packaging.version._cmpkey` (`packaging/version.py:1194-1269`).

Mirrors PEP 440 comparison key construction (trailing-zero stripping, fast path,
6-int suffix tuple encoding `(pre_rank, pre_n, post_rank, post_n, dev_rank, dev_n)`,
and local segment encoding) and proves PEP 440 trailing-zero invariance and strict
stage ordering for all inputs.
-/

namespace UserModels.PackagingCmpkey

open PyLean

inductive PreTag where
  | a | b | rc
  deriving Repr, DecidableEq, Inhabited

def preRank : PreTag → Int
  | .a => 0
  | .b => 1
  | .rc => 2

inductive LocalSeg where
  | intSeg (n : Int)
  | strSeg (s : String)
  deriving Repr, DecidableEq, Inhabited

structure Suffix6 where
  preRank : Int
  preN : Int
  postRank : Int
  postN : Int
  devRank : Int
  devN : Int
  deriving Repr, DecidableEq, Inhabited

def Suffix6.lt (x y : Suffix6) : Prop :=
  x.preRank < y.preRank ∨
  (x.preRank = y.preRank ∧ (x.preN < y.preN ∨
  (x.preN = y.preN ∧ (x.postRank < y.postRank ∨
  (x.postRank = y.postRank ∧ (x.postN < y.postN ∨
  (x.postN = y.postN ∧ (x.devRank < y.devRank ∨
  (x.devRank = y.devRank ∧ x.devN < y.devN)))))))))

structure CmpKey where
  epoch : Int
  release : List Int
  suffix : Suffix6
  localSegs : Option (List (Int × String))
  deriving Repr, DecidableEq, Inhabited

def stableSuffix : Suffix6 := ⟨3, 0, 0, 0, 1, 0⟩

/-- Mirror of trailing-zero strip loop (`packaging/version.py:1237-1241`). -/
def stripTrailingZerosRev : List Int → List Int
  | [] => []
  | 0 :: rest => stripTrailingZerosRev rest
  | x :: rest => (x :: rest).reverse

def stripTrailingZeros (release : List Int) : List Int :=
  stripTrailingZerosRev release.reverse

def encodeLocalSeg : LocalSeg → Int × String
  | .intSeg n => (n, "")
  | .strSeg s => (-1, s)

/-- Mirror of `packaging.version._cmpkey` (`packaging/version.py:1194-1269`). -/
def cmpkey
    (epoch : Int)
    (release : List Int)
    (pre : Option (PreTag × Int))
    (post : Option Int)
    (dev : Option Int)
    (loc : Option (List LocalSeg)) : CmpKey :=
  let trimmed := stripTrailingZeros release
  if pre.isNone && post.isNone && dev.isNone && loc.isNone then
    ⟨epoch, trimmed, stableSuffix, none⟩
  else
    let (pr, pn) :=
      match pre, post, dev with
      | none, none, some _ => (-1, (0 : Int))
      | none, _, _ => (3, (0 : Int))
      | some (tag, n), _, _ => (preRank tag, n)
    let (postR, postN) :=
      match post with
      | none => ((0 : Int), (0 : Int))
      | some n => (1, n)
    let (devR, devN) :=
      match dev with
      | none => ((1 : Int), (0 : Int))
      | some n => (0, n)
    let suffix : Suffix6 := ⟨pr, pn, postR, postN, devR, devN⟩
    match loc with
    | none => ⟨epoch, trimmed, suffix, none⟩
    | some segs => ⟨epoch, trimmed, suffix, some (segs.map encodeLocalSeg)⟩

/-- Property 1 (Proven): PEP 440 trailing-zero invariance AND non-zero tail/epoch
preservation — appending `0` leaves the key unchanged (`1.0.0 == 1`), appending any
non-zero `nz ≠ 0` preserves `release ++ [nz]` verbatim, and `epoch` is preserved
(defeats constant or release-dropping stubs). -/
def PackagingTrailingZeroAndTailSpec : Prop :=
  ∀ (epoch : Int) (release : List Int) (nz : Int)
    (pre : Option (PreTag × Int)) (post dev : Option Int)
    (loc : Option (List LocalSeg)),
    cmpkey epoch (release ++ [0]) pre post dev loc =
      cmpkey epoch release pre post dev loc ∧
    (nz ≠ 0 → (cmpkey epoch (release ++ [nz]) pre post dev loc).release = release ++ [nz]) ∧
    (cmpkey epoch release pre post dev loc).epoch = epoch

theorem packagingTrailingZeroAndTailSpec_proven : PackagingTrailingZeroAndTailSpec := by
  intro epoch release nz pre post dev loc
  have htrim0 : stripTrailingZeros (release ++ [0]) = stripTrailingZeros release := by
    unfold stripTrailingZeros
    simp [List.reverse_append, stripTrailingZerosRev]
  have htrimNz : nz ≠ 0 → stripTrailingZeros (release ++ [nz]) = release ++ [nz] := by
    intro hnz
    unfold stripTrailingZeros
    rw [List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
    unfold stripTrailingZerosRev
    split
    · contradiction
    · rename_i heq
      injection heq with h1 _
      exact absurd h1 hnz
    · rename_i _ _ _ _ heq
      injection heq with h1 h2
      subst h1; subst h2
      simp
  refine ⟨?_, ?_, ?_⟩
  · unfold cmpkey
    rw [htrim0]
  · intro hnz
    unfold cmpkey
    rw [htrimNz hnz]
    by_cases hfast : (pre.isNone && post.isNone && dev.isNone && loc.isNone) = true
    · simp [hfast]
    · simp only [hfast, Bool.false_eq_true, ↓reduceIte]
      cases loc <;> rfl
  · unfold cmpkey
    by_cases hfast : (pre.isNone && post.isNone && dev.isNone && loc.isNone) = true
    · simp [hfast]
    · simp only [hfast, Bool.false_eq_true, ↓reduceIte]
      cases loc <;> rfl

/-- Property 2 (Proven): PEP 440 release stage ordering — for any epoch, release,
and arbitrary segment numbers, `dev-only < alpha < beta < rc < stable < post`. -/
def PackagingPep440StageOrder : Prop :=
  ∀ (epoch : Int) (release : List Int) (nDev nA nB nRc nPost : Int),
    let kDev := cmpkey epoch release none none (some nDev) none
    let kA := cmpkey epoch release (some (.a, nA)) none none none
    let kB := cmpkey epoch release (some (.b, nB)) none none none
    let kRc := cmpkey epoch release (some (.rc, nRc)) none none none
    let kStable := cmpkey epoch release none none none none
    let kPost := cmpkey epoch release none (some nPost) none none
    Suffix6.lt kDev.suffix kA.suffix ∧
    Suffix6.lt kA.suffix kB.suffix ∧
    Suffix6.lt kB.suffix kRc.suffix ∧
    Suffix6.lt kRc.suffix kStable.suffix ∧
    Suffix6.lt kStable.suffix kPost.suffix

theorem packagingPep440StageOrder_proven : PackagingPep440StageOrder := by
  intro epoch release nDev nA nB nRc nPost
  simp only [cmpkey, stableSuffix, preRank, Suffix6.lt,
    Option.isNone_none, Option.isNone_some, Bool.and_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]
  refine ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega), Or.inl (by omega), ?_⟩
  exact Or.inr ⟨trivial, Or.inr ⟨trivial, Or.inl (by omega)⟩⟩

end UserModels.PackagingCmpkey
