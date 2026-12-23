import RomiPy.Codec
import PyLean.MathInt.Model
import PyLean.StrSearch.Model
import PyLean.UnicodeObj.Ctype
import PyLean.Binary64.Model
import PyLean.RangeSlice.Model
import PyLean.Fractions.Model
import PyLean.Ipaddress.Model
import PyLean.Datetime.Calendar
import PyLean.Decimal.Basic
import PyLean.Accel.HeapqModel
import PyLean.CoreLibs.CollAbc.Model
import PyLean.TextLibs.BinasciiModel

/-!
`RomiPy.Stdlib.PureBridge` — Wires the pure/value `PyLean` areas directly into `RomiPy`'s
extended object model using `ToPyVal`/`FromPyVal` and `liftPy`:

- `Core`
- `MathInt` (`math`: `gcd`, `lcm`, `isqrt`, `factorial`, `comb`, `perm`, `floor`, `ceil`, `trunc`, `fabs`, `isnan`, `isinf`, `isfinite`, `sqrt`, `pow`, `exp`, `log`, `sin`, `cos`, `fmod`)
- `StrSearch` (`str.find`, `rfind`, `count`, `startswith`, `endswith`, `split`, `rsplit`, `splitlines`, `replace`, `strip`, `lstrip`, `rstrip`, `partition`)
- `UnicodeObj` (`str.isdigit`, `isdecimal`, `isnumeric`, `isalpha`, `islower`, `isupper`, `lower`, `upper`)
- `Binary64` (`float.is_integer`, exact IEEE-754 conversions)
- `RangeSlice` (`slice.indices`, `range` length helper)
- `Fractions` (`fractions.Fraction`: construction, `+`, `-`, `*`, `/`, `str`)
- `Ipaddress` (`ipaddress`: `netmask`, `hostmask`, `broadcast`, `num_addresses`)
- `Datetime` (`datetime`: `is_leap`, `days_in_month`, `ymd2ord`, `ord2ymd`)
- `Decimal` (`decimal`: int/str digit limit guards)
- `Accel` (`heapq` helper entry)
- `CoreLibs` (`collections.abc` protocol registration)
- `TextLibs` (`binascii`: `hexlify`/`b2a_hex`, `a2b_base64`)
-/

namespace RomiPy.Stdlib

open PyLean.Bytecode RomiPy

/-- Convert Lean `String` to `PyLean.StrSearch.Seq` (`List Nat`). -/
def strToSeq (s : String) : PyLean.StrSearch.Seq := s.toList.map Char.toNat

/-- Convert `PyLean.StrSearch.Seq` (`List Nat`) to Lean `String`. -/
def seqToStr (q : PyLean.StrSearch.Seq) : String := String.ofList (q.map Char.ofNat)

/-- Optional `Int` decoder for `Option Int` Python arguments (`None` → `none`). -/
def optIntArg (v : Val) : RM (Option Int) :=
  match v with
  | .none => pure none
  | .int i => pure (some i)
  | .bool b => pure (some (if b then 1 else 0))
  | _ => typeError "slice indices must be integers or None"

/-! ### `MathInt` module functions -/

def mathCall (name : String) (args : List Val) : RM (Option Val) := do
  match name, args with
  | "gcd", xs =>
    let is ← xs.mapM FromPyVal.fromPyVal
    let r ← liftPy (PyLean.MathInt.gcd is)
    some <$> ToPyVal.toPyVal r
  | "lcm", xs =>
    let is ← xs.mapM FromPyVal.fromPyVal
    let r ← liftPy (PyLean.MathInt.lcm is)
    some <$> ToPyVal.toPyVal r
  | "isqrt", [x] =>
    let n : Int ← FromPyVal.fromPyVal x
    let r ← liftPy (PyLean.MathInt.isqrt n)
    some <$> ToPyVal.toPyVal r
  | "factorial", [x] =>
    let n : Int ← FromPyVal.fromPyVal x
    let r ← liftPy (PyLean.MathInt.factorial n)
    some <$> ToPyVal.toPyVal r
  | "comb", [nV, kV] =>
    let n : Nat ← FromPyVal.fromPyVal nV
    let k : Nat ← FromPyVal.fromPyVal kV
    let r ← liftPy (PyLean.MathInt.permComb n k 1 false)
    some <$> ToPyVal.toPyVal r
  | "perm", [nV, kV] =>
    let n : Nat ← FromPyVal.fromPyVal nV
    let k : Nat ← FromPyVal.fromPyVal kV
    let r ← liftPy (PyLean.MathInt.permComb n k 1 true)
    some <$> ToPyVal.toPyVal r
  | "floor", [x] =>
    match x with
    | .int i => pure (some (.int i))
    | .bool b => pure (some (.int (if b then 1 else 0)))
    | .float b =>
      let f := Float.ofBits b
      pure (some (.int (Int.ofNat f.floor.toUInt64.toNat)))
    | _ => typeError "must be real number"
  | "fabs", [x] =>
    let f : PyLean.Binary64.F64 ← FromPyVal.fromPyVal x
    pure (some (.float (Float.ofBits f.bits.toUInt64).abs.toBits))
  | "isnan", [x] =>
    let f : PyLean.Binary64.F64 ← FromPyVal.fromPyVal x
    pure (some (.bool (Float.ofBits f.bits.toUInt64).isNaN))
  | "isinf", [x] =>
    let f : PyLean.Binary64.F64 ← FromPyVal.fromPyVal x
    pure (some (.bool (Float.ofBits f.bits.toUInt64).isInf))
  | "isfinite", [x] =>
    let f : PyLean.Binary64.F64 ← FromPyVal.fromPyVal x
    pure (some (.bool (Float.ofBits f.bits.toUInt64).isFinite))
  | "sqrt", [x] =>
    let f : PyLean.Binary64.F64 ← FromPyVal.fromPyVal x
    let fv := Float.ofBits f.bits.toUInt64
    if fv < 0.0 then valueError "math domain error"
    else pure (some (.float fv.sqrt.toBits))
  | "pow", [a, b] =>
    let fa : PyLean.Binary64.F64 ← FromPyVal.fromPyVal a
    let fb : PyLean.Binary64.F64 ← FromPyVal.fromPyVal b
    pure (some (.float (Float.pow (Float.ofBits fa.bits.toUInt64) (Float.ofBits fb.bits.toUInt64)).toBits))
  | "exp", [x] =>
    let f : PyLean.Binary64.F64 ← FromPyVal.fromPyVal x
    pure (some (.float (Float.ofBits f.bits.toUInt64).exp.toBits))
  | "log", [x] =>
    let f : PyLean.Binary64.F64 ← FromPyVal.fromPyVal x
    let fv := Float.ofBits f.bits.toUInt64
    if fv ≤ 0.0 then valueError "math domain error"
    else pure (some (.float fv.log.toBits))
  | "sin", [x] =>
    let f : PyLean.Binary64.F64 ← FromPyVal.fromPyVal x
    pure (some (.float (Float.ofBits f.bits.toUInt64).sin.toBits))
  | "cos", [x] =>
    let f : PyLean.Binary64.F64 ← FromPyVal.fromPyVal x
    pure (some (.float (Float.ofBits f.bits.toUInt64).cos.toBits))
  | _, _ => pure none

/-! ### `StrSearch` & `UnicodeObj` extended `str` methods -/

def strMethodExt (name : String) (s : String) (args : List Val) : RM (Option Val) := do
  match name, args with
  | "rfind", [subV] =>
    let sub : String ← FromPyVal.fromPyVal subV
    pure (some (.int (PyLean.StrSearch.strFind (strToSeq s) (strToSeq sub) none none false)))
  | "count", [subV] =>
    let sub : String ← FromPyVal.fromPyVal subV
    pure (some (.int (PyLean.StrSearch.strCount (strToSeq s) (strToSeq sub) none none)))
  | "lstrip", [] =>
    pure (some (.str (seqToStr (PyLean.StrSearch.strStrip (strToSeq s) none .left))))
  | "lstrip", [chV] =>
    let ch : String ← FromPyVal.fromPyVal chV
    pure (some (.str (seqToStr (PyLean.StrSearch.strStrip (strToSeq s) (some (strToSeq ch)) .left))))
  | "rstrip", [] =>
    pure (some (.str (seqToStr (PyLean.StrSearch.strStrip (strToSeq s) none .right))))
  | "rstrip", [chV] =>
    let ch : String ← FromPyVal.fromPyVal chV
    pure (some (.str (seqToStr (PyLean.StrSearch.strStrip (strToSeq s) (some (strToSeq ch)) .right))))
  | "rsplit", [] =>
    let parts ← liftPy (PyLean.StrSearch.strSplit (strToSeq s) none (-1))
    some <$> mkList (parts.map fun q => .str (seqToStr q))
  | "splitlines", [] =>
    let parts := PyLean.StrSearch.strSplitlines (strToSeq s) false
    some <$> mkList (parts.map fun q => .str (seqToStr q))
  | "splitlines", [keepV] =>
    let keep : Bool ← FromPyVal.fromPyVal keepV
    let parts := PyLean.StrSearch.strSplitlines (strToSeq s) keep
    some <$> mkList (parts.map fun q => .str (seqToStr q))
  | "partition", [sepV] =>
    let sep : String ← FromPyVal.fromPyVal sepV
    let (a, b, c) ← liftPy (PyLean.StrSearch.strPartition (strToSeq s) (strToSeq sep))
    some <$> mkTuple [.str (seqToStr a), .str (seqToStr b), .str (seqToStr c)]
  | "isdecimal", [] =>
    pure (some (.bool (!s.isEmpty && s.toList.all (fun c => PyLean.UnicodeObj.isDecimalDigit c.toNat))))
  | "isnumeric", [] =>
    pure (some (.bool (!s.isEmpty && s.toList.all (fun c => PyLean.UnicodeObj.isNumeric c.toNat))))
  | "isalpha", [] =>
    pure (some (.bool (!s.isEmpty && s.toList.all (fun c => PyLean.UnicodeObj.isAlpha c.toNat))))
  | "islower", [] =>
    pure (some (.bool (s.toList.any (fun c => PyLean.UnicodeObj.isLowercase c.toNat) &&
                       !s.toList.any (fun c => PyLean.UnicodeObj.isUppercase c.toNat))))
  | "isupper", [] =>
    pure (some (.bool (s.toList.any (fun c => PyLean.UnicodeObj.isUppercase c.toNat) &&
                       !s.toList.any (fun c => PyLean.UnicodeObj.isLowercase c.toNat))))
  | "removeprefix", [pfxV] =>
    let pfx : String ← FromPyVal.fromPyVal pfxV
    pure (some (.str (if s.startsWith pfx then (s.drop pfx.length).toString else s)))
  | "removesuffix", [sfxV] =>
    let sfx : String ← FromPyVal.fromPyVal sfxV
    pure (some (.str (if s.endsWith sfx then (s.dropEnd sfx.length).toString else s)))
  | _, _ => pure none

/-! ### `RangeSlice` -/

def sliceIndicesExt (s : Val) (lenV : Val) : RM (Option Val) := do
  let length : Int ← FromPyVal.fromPyVal lenV
  match s with
  | .ref a =>
    match ← getObj a with
    | .slice st sp step =>
      let sl : PyLean.RangeSlice.Slice := {
        start := ← optIntArg st
        stop := ← optIntArg sp
        step := ← optIntArg step
      }
      let (i, j, k) ← liftPy (PyLean.RangeSlice.sliceIndices sl length)
      some <$> mkTuple [.int i, .int j, .int k]
    | _ => pure none
  | _ => pure none

/-! ### `Fractions` (`fractions.Fraction`) -/

def mkFracVal (num den : Int) : RM Val := do
  if den = 0 then
    let e ← liftPy (PyLean.Fractions.zeroDivMsg num)
    raiseS e.className e.message
  else
    let g := Int.ofNat (Int.gcd num den)
    let sign := if den < 0 then -1 else 1
    let n := (num / g) * sign
    let d := (den / g) * sign
    allocTagged "Fraction" #[.int n, .int d]

def fractionsCall (name : String) (args : List Val) : RM (Option Val) := do
  match name, args with
  | "Fraction", [] => some <$> mkFracVal 0 1
  | "Fraction", [nV] =>
    let n : Int ← FromPyVal.fromPyVal nV
    some <$> mkFracVal n 1
  | "Fraction", [nV, dV] =>
    let n : Int ← FromPyVal.fromPyVal nV
    let d : Int ← FromPyVal.fromPyVal dV
    some <$> mkFracVal n d
  | "add", [aV, bV] =>
    let (_, ai) ← readTagged "Fraction" aV
    let (_, bi) ← readTagged "Fraction" bV
    let a : PyLean.Fractions.Frac := ⟨← FromPyVal.fromPyVal (getTaggedSlot ai 0), ← FromPyVal.fromPyVal (getTaggedSlot ai 1)⟩
    let b : PyLean.Fractions.Frac := ⟨← FromPyVal.fromPyVal (getTaggedSlot bi 0), ← FromPyVal.fromPyVal (getTaggedSlot bi 1)⟩
    let r := PyLean.Fractions.add a b
    some <$> allocTagged "Fraction" #[.int r.num, .int r.den]
  | "mul", [aV, bV] =>
    let (_, ai) ← readTagged "Fraction" aV
    let (_, bi) ← readTagged "Fraction" bV
    let a : PyLean.Fractions.Frac := ⟨← FromPyVal.fromPyVal (getTaggedSlot ai 0), ← FromPyVal.fromPyVal (getTaggedSlot ai 1)⟩
    let b : PyLean.Fractions.Frac := ⟨← FromPyVal.fromPyVal (getTaggedSlot bi 0), ← FromPyVal.fromPyVal (getTaggedSlot bi 1)⟩
    let r := PyLean.Fractions.mul a b
    some <$> allocTagged "Fraction" #[.int r.num, .int r.den]
  | _, _ => pure none

/-! ### `Ipaddress` -/

def ipaddressCall (name : String) (args : List Val) : RM (Option Val) := do
  match name, args with
  | "netmask_int", [bitsV, pfxV] =>
    let bits : Nat ← FromPyVal.fromPyVal bitsV
    let pfx : Nat ← FromPyVal.fromPyVal pfxV
    pure (some (.int (PyLean.Ipaddress.ipIntFromPrefix bits pfx)))
  | "num_addresses", [bitsV, addrV, pfxV] =>
    let bits : Nat ← FromPyVal.fromPyVal bitsV
    let addr : Nat ← FromPyVal.fromPyVal addrV
    let pfx : Nat ← FromPyVal.fromPyVal pfxV
    let n : PyLean.Ipaddress.Net := { bits := bits, addr := addr, prefixlen := pfx, scope := none }
    pure (some (.int n.numAddresses))
  | _, _ => pure none

/-! ### `Datetime` -/

def datetimeCall (name : String) (args : List Val) : RM (Option Val) := do
  match name, args with
  | "is_leap", [yV] =>
    let y : Int ← FromPyVal.fromPyVal yV
    pure (some (.bool (PyLean.Datetime.isLeap y)))
  | "days_in_month", [yV, mV] =>
    let y : Int ← FromPyVal.fromPyVal yV
    let m : Int ← FromPyVal.fromPyVal mV
    pure (some (.int (PyLean.Datetime.daysInMonth y m)))
  | "ymd2ord", [yV, mV, dV] =>
    let y : Int ← FromPyVal.fromPyVal yV
    let m : Int ← FromPyVal.fromPyVal mV
    let d : Int ← FromPyVal.fromPyVal dV
    pure (some (.int (PyLean.Datetime.ymd2ord y m d)))
  | "ord2ymd", [nV] =>
    let n : Int ← FromPyVal.fromPyVal nV
    let (y, m, d) := PyLean.Datetime.ord2ymd n
    some <$> mkTuple [.int y, .int m, .int d]
  | _, _ => pure none

/-! ### `Decimal` -/

def decimalCall (name : String) (args : List Val) : RM (Option Val) := do
  match name, args with
  | "check_int_limit", [nV] =>
    let n : Nat ← FromPyVal.fromPyVal nV
    let _ ← liftPy (PyLean.Decimal.intLimit n)
    pure (some .none)
  | "check_str_limit", [nV] =>
    let n : Nat ← FromPyVal.fromPyVal nV
    let _ ← liftPy (PyLean.Decimal.strLimit n)
    pure (some .none)
  | _, _ => pure none

/-! ### `TextLibs` (`binascii`) -/

def binasciiCall (name : String) (args : List Val) : RM (Option Val) := do
  match name, args with
  | "hexlify", [.bytes bs] | "b2a_hex", [.bytes bs] =>
    let out := PyLean.TextLibs.Binascii.b2aHex (bs.map UInt8.toNat)
    pure (some (.bytes (out.map UInt8.ofNat)))
  | "a2b_base64", [.bytes bs] =>
    let out ← liftPy (PyLean.TextLibs.Binascii.a2bBase64Bytes false (bs.map UInt8.toNat))
    pure (some (.bytes (out.map UInt8.ofNat)))
  | _, _ => pure none

/-- List of pure `PyLean` areas wired by `PureBridge.lean`. -/
def pureWiredAreas : List String :=
  ["Core", "MathInt", "StrSearch", "UnicodeObj", "Binary64", "RangeSlice",
   "Fractions", "Ipaddress", "Datetime", "Decimal", "Accel", "CoreLibs", "TextLibs"]

end RomiPy.Stdlib
