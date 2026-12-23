import Romi.DiffCore
import JuliaLean.Range.Model

open Lean Romi.Diff JuliaLean JuliaLean.Range

private def rangeHandler : Handler := fun fn j =>
  match fn with
  | "reverse_i8_len" => some do
    let a ← getInt j "a"
    let st ← getInt j "st"
    let b ← getInt j "b"
    match mkStepRange .i8 a st b with
    | .error e => return excJson e.className e.message
    | .ok r =>
      match reverseWrapping r with
      | .error e => return excJson e.className e.message
      | .ok r' =>
        return okJson toJson [
          r.start, r.step, r.stop, (trueCount r.start r.step r.stop : Int),
          r'.start, r'.step, r'.stop, (trueCount r'.start r'.step r'.stop : Int)
        ]
  | _ => none

def main : IO Unit :=
  runDriver [("range", rangeHandler)]
