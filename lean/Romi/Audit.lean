import Lean
import Romi.Registry

/-!
Generic zero-escape registry auditor for ROMI workspaces and Language Packs.

Checks:
1. No duplicate entry ids.
2. Every `proven` entry has `thm : prop`; every `refuted` entry has `thm : ¬ prop`
   and a non-empty `bug` id.
3. Every settled `thm` uses only `[propext, Classical.choice, Quot.sound]`.
   Any `sorry` shows up as `sorryAx`; `native_decide`/`bv_decide` show up as
   `Lean.ofReduceBool`/`Lean.trustCompiler`.
4. Generality check: rejects `prop` bodies that are not universally quantified
   (no leading `∀` / `→` binder after unfolding the `Prop` definition), preventing
   concrete worked-example checks from masquerading as general properties.
-/

namespace Romi.Audit

open Lean Elab Command Romi.Registry

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

private partial def hasQuantifier (e : Expr) : Bool :=
  match e with
  | .forallE .. => true
  | .mdata _ b => hasQuantifier b
  | .letE _ _ _ b _ => hasQuantifier b
  | _ =>
    match e.getAppFnArgs with
    | (``And, #[a, b]) => hasQuantifier a && hasQuantifier b
    | _ => false

/-- Unfold top-level `def` constants so refinement checks see the underlying `Prop`. -/
private partial def resolvePropBody (env : Environment) (e : Expr) : Expr :=
  match e with
  | .const n _ =>
    match env.find? n with
    | some info =>
      match info.value? with
      | some v => resolvePropBody env v
      | none => e
    | none => e
  | .mdata _ b => resolvePropBody env b
  | _ => e

/-- Check whether a refinement theorem type mentions `evalFunc` or `evalFrame`. -/
private def mentionsEvalTarget (e : Expr) : Bool :=
  e.foldConsts false fun n acc =>
    acc || n.toString.endsWith "evalFunc" || n.toString.endsWith "evalFrame"

def runAudit (entries : List Entry) (checkGenerality : Bool := true)
    (requireRefinement : Bool := false) : CommandElabM Unit := do
  let env ← getEnv
  let mut failures : Array String := #[]
  let mut proven : Nat := 0
  let mut refuted : Nat := 0
  let mut openCount : Nat := 0
  let mut refinedCount : Nat := 0

  let ids := entries.map (·.id)
  for i in ids.eraseDups do
    if ids.count i > 1 then
      failures := failures.push s!"{i}: duplicate registry id"

  for e in entries do
    if e.status == .open then
      openCount := openCount + 1
      continue
    let some thm := e.thm |
      failures := failures.push s!"{e.id}: missing theorem"
      continue
    let some info := env.find? thm |
      failures := failures.push s!"{e.id}: unknown theorem {thm}"
      continue
    let some propInfo := env.find? e.prop |
      failures := failures.push s!"{e.id}: unknown property {e.prop}"
      continue

    if checkGenerality then
      if let some val := propInfo.value? then
        if !hasQuantifier val then
          failures := failures.push s!"{e.id}: property {e.prop} has no quantifier (worked-example statement rejected)"
          continue

    let expected := match e.status with
      | .refuted => mkApp (mkConst ``Not) (mkConst e.prop)
      | _ => mkConst e.prop
    if info.type != expected then
      failures := failures.push s!"{e.id}: {thm} does not state {if e.status == .refuted then "¬ " else ""}{e.prop}"
      continue

    let axs ← liftCoreM (collectAxioms thm)
    let bad := axs.filter (· ∉ allowedAxioms)
    if !bad.isEmpty then
      failures := failures.push s!"{e.id}: {thm} uses disallowed axioms {bad.toList}"
      continue

    -- Check bytecode refinement theorem if required or supplied
    if requireRefinement || e.refinement.isSome then
      let some rthm := e.refinement |
        failures := failures.push s!"{e.id}: zero-test mode requires a refinement theorem"
        continue
      let some rInfo := env.find? rthm |
        failures := failures.push s!"{e.id}: unknown refinement theorem {rthm}"
        continue
      let rBody := resolvePropBody env rInfo.type
      if checkGenerality && !hasQuantifier rBody then
        failures := failures.push s!"{e.id}: refinement theorem {rthm} has no quantifier"
        continue
      if !mentionsEvalTarget rBody then
        failures := failures.push s!"{e.id}: refinement theorem {rthm} does not reference evalFunc/evalFrame"
        continue
      let rAxs ← liftCoreM (collectAxioms rthm)
      let rBad := rAxs.filter (· ∉ allowedAxioms)
      if !rBad.isEmpty then
        failures := failures.push s!"{e.id}: refinement {rthm} uses disallowed axioms {rBad.toList}"
        continue
      refinedCount := refinedCount + 1

    if e.status == .refuted then
      if e.bug.isNone || e.bug == some "" then
        failures := failures.push s!"{e.id}: refuted without a bug id"
        continue
      refuted := refuted + 1
    else
      proven := proven + 1

  let refSuffix := if refinedCount > 0 then s!" ({refinedCount} refined)" else ""
  logInfo m!"ROMI AUDIT: {entries.length} properties: {proven} proven, {refuted} refuted, {openCount} open, {failures.size} failing{refSuffix}"
  for f in failures do
    logInfo m!"FAIL {f}"
  unless failures.isEmpty do
    throwError "ROMI audit failed"

end Romi.Audit
