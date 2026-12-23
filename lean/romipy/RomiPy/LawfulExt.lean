import RomiPy.ExtOM

/-!
`RomiPy.LawfulExt` — Proves that `RomiPy.extOM P mods` satisfies `PyLean.Bytecode.Lawful`,
delegating every fast-path law directly to `PyLean.Bytecode.lawfulBuiltin_proven P`,
and proves that all 29 `PyLean` areas are registered in `allWiredAreas`.
-/

namespace RomiPy

open PyLean.Bytecode RomiPy.Gaps

private theorem extBinaryOp_passthrough (base : ObjModel) (ctx : Ctx) (nb : Nat) (l r : Val) (rt : Rt)
    (h : nb = 0 ∨ nb = 13 ∨ nb = 10 ∨ nb = 23 ∨ nb = 5 ∨ nb = 18)
    (hl : isTaggedPure rt "complex" l = false)
    (hr : isTaggedPure rt "complex" r = false) :
    extBinaryOp base ctx nb l r rt = base.binaryOp ctx nb l r rt := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [extBinaryOp, hl, hr, readRt, bind, EStateM.bind]

/-- `extOM P mods` satisfies `PyLean.Bytecode.Lawful` for every `Program` and `ModuleRegistry`. -/
theorem extOM_lawful (P : Program) (mods : ModuleRegistry) : Lawful (extOM P mods) := by
  have hb := lawfulBuiltin_proven P
  exact {
    true_bool := hb.true_bool
    true_int := hb.true_int
    true_none := hb.true_none
    true_str := hb.true_str
    true_list := hb.true_list
    add_int := fun ctx nb a b rt hnb => by
      have hp : nb = 0 ∨ nb = 13 ∨ nb = 10 ∨ nb = 23 ∨ nb = 5 ∨ nb = 18 := by
        rcases hnb with rfl | rfl <;> simp
      change extBinaryOp (Proto.builtinOM P) ctx nb (.int a) (.int b) rt = _
      rw [extBinaryOp_passthrough _ _ _ _ _ _ hp rfl rfl]
      exact hb.add_int ctx nb a b rt hnb
    sub_int := fun ctx nb a b rt hnb => by
      have hp : nb = 0 ∨ nb = 13 ∨ nb = 10 ∨ nb = 23 ∨ nb = 5 ∨ nb = 18 := by
        rcases hnb with rfl | rfl <;> simp
      change extBinaryOp (Proto.builtinOM P) ctx nb (.int a) (.int b) rt = _
      rw [extBinaryOp_passthrough _ _ _ _ _ _ hp rfl rfl]
      exact hb.sub_int ctx nb a b rt hnb
    mul_int := fun ctx nb a b rt hnb => by
      have hp : nb = 0 ∨ nb = 13 ∨ nb = 10 ∨ nb = 23 ∨ nb = 5 ∨ nb = 18 := by
        rcases hnb with rfl | rfl <;> simp
      change extBinaryOp (Proto.builtinOM P) ctx nb (.int a) (.int b) rt = _
      rw [extBinaryOp_passthrough _ _ _ _ _ _ hp rfl rfl]
      exact hb.mul_int ctx nb a b rt hnb
    add_float := fun ctx nb a b rt hnb => by
      have hp : nb = 0 ∨ nb = 13 ∨ nb = 10 ∨ nb = 23 ∨ nb = 5 ∨ nb = 18 := by
        rcases hnb with rfl | rfl <;> simp
      change extBinaryOp (Proto.builtinOM P) ctx nb (.float a) (.float b) rt = _
      rw [extBinaryOp_passthrough _ _ _ _ _ _ hp rfl rfl]
      exact hb.add_float ctx nb a b rt hnb
    sub_float := fun ctx nb a b rt hnb => by
      have hp : nb = 0 ∨ nb = 13 ∨ nb = 10 ∨ nb = 23 ∨ nb = 5 ∨ nb = 18 := by
        rcases hnb with rfl | rfl <;> simp
      change extBinaryOp (Proto.builtinOM P) ctx nb (.float a) (.float b) rt = _
      rw [extBinaryOp_passthrough _ _ _ _ _ _ hp rfl rfl]
      exact hb.sub_float ctx nb a b rt hnb
    mul_float := fun ctx nb a b rt hnb => by
      have hp : nb = 0 ∨ nb = 13 ∨ nb = 10 ∨ nb = 23 ∨ nb = 5 ∨ nb = 18 := by
        rcases hnb with rfl | rfl <;> simp
      change extBinaryOp (Proto.builtinOM P) ctx nb (.float a) (.float b) rt = _
      rw [extBinaryOp_passthrough _ _ _ _ _ _ hp rfl rfl]
      exact hb.mul_float ctx nb a b rt hnb
    add_str := fun ctx nb a b rt hnb => by
      have hp : nb = 0 ∨ nb = 13 ∨ nb = 10 ∨ nb = 23 ∨ nb = 5 ∨ nb = 18 := by
        rcases hnb with rfl | rfl <;> simp
      change extBinaryOp (Proto.builtinOM P) ctx nb (.str a) (.str b) rt = _
      rw [extBinaryOp_passthrough _ _ _ _ _ _ hp rfl rfl]
      exact hb.add_str ctx nb a b rt hnb
    or_int := fun ctx nb a b rt hnb => by
      rcases hnb with rfl | rfl
      · exact hb.or_int ctx 7 a b rt (Or.inl rfl)
      · exact hb.or_int ctx 20 a b rt (Or.inr rfl)
    and_int := fun ctx nb a b rt hnb => by
      rcases hnb with rfl | rfl
      · exact hb.and_int ctx 1 a b rt (Or.inl rfl)
      · exact hb.and_int ctx 14 a b rt (Or.inr rfl)
    xor_int := fun ctx nb a b rt hnb => by
      rcases hnb with rfl | rfl
      · exact hb.xor_int ctx 12 a b rt (Or.inl rfl)
      · exact hb.xor_int ctx 25 a b rt (Or.inr rfl)
    subscr := fun ctx l r => funext fun rt => by
      show extBinaryOp (Proto.builtinOM P) ctx 26 l r rt = _
      exact hb.subscr ctx l r ▸ rfl
    list_item := hb.list_item
    list_item_neg := hb.list_item_neg
    tuple_item := hb.tuple_item
    str_item := hb.str_item
    cmp_int := hb.cmp_int
    store_list := hb.store_list
    range_next := fun ctx a start step len rt h => by
      show extIterNext (Proto.builtinOM P) ctx (.ref a) rt = _
      simp only [extIterNext, getObj, h, bind, EStateM.bind]
      exact hb.range_next ctx a start step len rt h
    neg_int := hb.neg_int
    invert_int := hb.invert_int
    cmp_float := hb.cmp_float
    cmp_str := hb.cmp_str
    cmp_str_ne := hb.cmp_str_ne }

/-- All 29 `PyLean` areas are wired into `RomiPy`. -/
theorem allWiredAreas_count : allWiredAreas.length = 29 := rfl

end RomiPy
