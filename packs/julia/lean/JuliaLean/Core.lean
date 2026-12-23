/-!
Core Julia machine semantics for the ROMI `JuliaLean` Language Pack.

Mirrors Julia Base fixed-width two's-complement integer arithmetic (`Int8`..`Int64`,
`UInt8`..`UInt64`) and Julia's exception taxonomy (`JlError`).
-/

namespace JuliaLean

inductive JlError where
  | argumentError (msg : String)
  | domainError (msg : String)
  | boundsError (msg : String)
  | divideError
  | inexactError (msg : String)
  | overflowError (msg : String)
  | modelFuel
  deriving Repr, DecidableEq, Inhabited

def JlError.className : JlError → String
  | .argumentError _ => "ArgumentError"
  | .domainError _ => "DomainError"
  | .boundsError _ => "BoundsError"
  | .divideError => "DivideError"
  | .inexactError _ => "InexactError"
  | .overflowError _ => "OverflowError"
  | .modelFuel => "<model fuel exhausted>"

def JlError.message : JlError → String
  | .argumentError m | .domainError m | .boundsError m
  | .inexactError m | .overflowError m => m
  | .divideError | .modelFuel => ""

abbrev Jl (α : Type) := Except JlError α

structure IntTy where
  bits : Nat
  signed : Bool
  deriving Repr, DecidableEq, Inhabited

namespace IntTy
def i8 : IntTy := ⟨8, true⟩
def i16 : IntTy := ⟨16, true⟩
def i32 : IntTy := ⟨32, true⟩
def i64 : IntTy := ⟨64, true⟩
def u8 : IntTy := ⟨8, false⟩
def u16 : IntTy := ⟨16, false⟩
def u32 : IntTy := ⟨32, false⟩
def u64 : IntTy := ⟨64, false⟩

def modulus (t : IntTy) : Int := (2 : Int) ^ t.bits
def minVal (t : IntTy) : Int := if t.signed then -((2 : Int) ^ (t.bits - 1)) else 0
def maxVal (t : IntTy) : Int :=
  if t.signed then (2 : Int) ^ (t.bits - 1) - 1 else (2 : Int) ^ t.bits - 1
end IntTy

/-- Two's-complement wraparound into `[t.minVal, t.maxVal]`. -/
def wrapInt (t : IntTy) (x : Int) : Int :=
  let m := t.modulus
  let r := x % m
  if t.signed && r ≥ (2 : Int) ^ (t.bits - 1) then r - m else r

/-- Machine integer value constrained to Julia's `typemin(T)..typemax(T)`. -/
def inRange (t : IntTy) (x : Int) : Prop := t.minVal ≤ x ∧ x ≤ t.maxVal

/-- Julia `-x` on fixed-width integers (wraps `-typemin(T) == typemin(T)`). -/
def jlNeg (t : IntTy) (x : Int) : Int := wrapInt t (-x)

/-- Julia `x + y` on fixed-width integers (wrapping). -/
def jlAdd (t : IntTy) (x y : Int) : Int := wrapInt t (x + y)

/-- Julia `x - y` on fixed-width integers (wrapping). -/
def jlSub (t : IntTy) (x y : Int) : Int := wrapInt t (x - y)

/-- Julia `Base.Checked.checked_neg` throws `OverflowError` on `typemin(T)` for signed types. -/
def checkedNeg (t : IntTy) (x : Int) : Jl Int :=
  if t.signed && x == t.minVal then
    .error (.overflowError "~checked_neg overflow")
  else if !t.signed && x != 0 then
    .error (.overflowError "~checked_neg unsigned overflow")
  else
    .ok (-x)

end JuliaLean
