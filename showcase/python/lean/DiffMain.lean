import Romi.DiffCore
import UserModels.WerkzeugRange
import UserModels.Urllib3DotSegments
import UserModels.PackagingCmpkey

open Lean Romi.Diff
open UserModels.WerkzeugRange UserModels.Urllib3DotSegments UserModels.PackagingCmpkey

private def parseOptInt (j : Json) : Except String (Option Int) :=
  match j with
  | .null => .ok none
  | _ => some <$> j.getInt?

private def parseRanges (j : Json) : Except String (List (Int × Option Int)) := do
  let arr ← j.getArr?
  let mut out : List (Int × Option Int) := []
  for item in arr do
    let pair ← item.getArr?
    if pair.size != 2 then throw "range item must have 2 elements"
    let s ← pair[0]!.getInt?
    let e ← parseOptInt pair[1]!
    out := out ++ [(s, e)]
  return out

private def werkzeugHandler : Handler := fun fn j =>
  match fn with
  | "range_for_length" => some do
    let units ← getStr j "units"
    let ranges ← parseRanges (← field j "ranges")
    let length ← parseOptInt (← field j "length")
    let res := rangeForLength units ranges length
    return okJson (fun o => match o with | none => Json.null | some (a, b) => toJson [a, b]) res
  | _ => none

private def urllib3Handler : Handler := fun fn j =>
  match fn with
  | "_remove_path_dot_segments" => some do
    let path ← getStr j "path"
    return okJson toJson (removePathDotSegments path)
  | _ => none

private def parsePre (j : Json) : Except String (Option (PreTag × Int)) :=
  match j with
  | .null => .ok none
  | _ => do
    let arr ← j.getArr?
    if arr.size != 2 then throw "pre must be [tag, n]"
    let tag ← arr[0]!.getStr?
    let n ← arr[1]!.getInt?
    let pt ← match tag with
      | "a" => .ok PreTag.a
      | "b" => .ok PreTag.b
      | "rc" => .ok PreTag.rc
      | _ => throw s!"unknown pre tag {tag}"
    return some (pt, n)

private def parseLocal (j : Json) : Except String (Option (List LocalSeg)) :=
  match j with
  | .null => .ok none
  | _ => do
    let arr ← j.getArr?
    let mut out : List LocalSeg := []
    for item in arr do
      match item.getInt? with
      | .ok n => out := out ++ [.intSeg n]
      | .error _ =>
        let s ← item.getStr?
        out := out ++ [.strSeg s]
    return some out

private def encCmpKey (k : CmpKey) : Json :=
  let suf : Json := toJson [k.suffix.preRank, k.suffix.preN, k.suffix.postRank, k.suffix.postN, k.suffix.devRank, k.suffix.devN]
  let base : List Json := [toJson k.epoch, toJson k.release, suf]
  match k.localSegs with
  | none => Json.arr base.toArray
  | some ls =>
    let encLs : List Json := ls.map fun (n, s) => Json.arr #[toJson n, toJson s]
    Json.arr (base ++ [Json.arr encLs.toArray]).toArray

private def packagingHandler : Handler := fun fn j =>
  match fn with
  | "_cmpkey" => some do
    let epoch ← getInt j "epoch"
    let relArr ← (← field j "release").getArr?
    let mut rel : List Int := []
    for item in relArr do
      rel := rel ++ [← item.getInt?]
    let pre ← parsePre (← field j "pre")
    let post ← parseOptInt (← field j "post")
    let dev ← parseOptInt (← field j "dev")
    let loc ← parseLocal (← field j "local")
    return okJson encCmpKey (cmpkey epoch rel pre post dev loc)
  | _ => none

def main : IO Unit :=
  runDriver [
    ("werkzeug", werkzeugHandler),
    ("urllib3", urllib3Handler),
    ("packaging", packagingHandler)
  ]
