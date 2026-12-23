import Lean.Data.Json

/-!
Language-agnostic JSON-lines differential testing protocol for ROMI.

Wire format:
  Request:  {"mod": "<area>", "fn": "<name>", ...args}
  Response: {"ok": <json>}
          | {"exc": "<ClassName>", "msg": "<message>"}
          | {"internal_error": "<reason>"}
-/

namespace Romi.Diff

open Lean

def okJson {α : Type} (enc : α → Json) (v : α) : Json :=
  Json.mkObj [("ok", enc v)]

def excJson (cls msg : String) : Json :=
  Json.mkObj [("exc", toJson cls), ("msg", toJson msg)]

def internalErrorJson (reason : String) : Json :=
  Json.mkObj [("internal_error", toJson reason)]

def encExcept {ε α : Type} (clsOf : ε → String) (msgOf : ε → String)
    (enc : α → Json) : Except ε α → Json
  | .ok v => okJson enc v
  | .error e => excJson (clsOf e) (msgOf e)

def field (j : Json) (key : String) : Except String Json := j.getObjVal? key
def getNat (j : Json) (key : String) : Except String Nat := do (← field j key).getNat?
def getInt (j : Json) (key : String) : Except String Int := do (← field j key).getInt?
def getStr (j : Json) (key : String) : Except String String := do (← field j key).getStr?
def getBool (j : Json) (key : String) : Except String Bool := do (← field j key).getBool?

abbrev Handler := String → Json → Option (Except String Json)

def runDriver (handlers : List (String × Handler)) : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat do
    let line ← stdin.getLine
    if line.isEmpty then break
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty then continue
    let resp : Json := match Json.parse trimmed with
      | .error e => internalErrorJson s!"json parse error: {e}"
      | .ok j =>
        match (j.getObjValAs? String "mod", j.getObjValAs? String "fn") with
        | (.ok m, .ok fn) =>
          match handlers.lookup m with
          | none => internalErrorJson s!"unknown mod: {m}"
          | some h =>
            match h fn j with
            | none => internalErrorJson s!"unknown fn {m}.{fn}"
            | some (.ok out) => out
            | some (.error e) => internalErrorJson e
        | _ => internalErrorJson "missing mod or fn"
    stdout.putStrLn resp.compress
    stdout.flush

end Romi.Diff
