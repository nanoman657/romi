import RomiPy

/-!
`RomiPy.SelfTest` — Smoke checks exercising all 13 closed `Bytecode` `fault` stubs
and representative calls across `PureBridge` and `StatefulBridge`.
-/

namespace RomiPy.SelfTest

open PyLean.Bytecode RomiPy RomiPy.Gaps RomiPy.Stdlib

private def dummyCtx : Ctx := { evalFrame := fun _ _ => fault "unused" }
private def freshRt : Rt := {}

def testAllClosedStubs : RM Bool := do
  let om := extOM #[]
  -- 1. IMPORT_NAME + sys.modules cache
  let mathMod ← om.importName dummyCtx {} "math" .none (.int 0)
  let gcdFn ← om.getAttr dummyCtx mathMod "gcd"
  let g ← om.call dummyCtx gcdFn [.int 48, .int 18] []
  -- 2. PEP 810 lazy import + resolve
  let lazyMath ← om.lazyImportName dummyCtx {} "math" .none (.int 0) true
  let isLazy ← om.isLazyImport lazyMath
  let lazyGcd ← om.lazyImportFrom dummyCtx {} lazyMath "gcd"
  let g2 ← om.call dummyCtx lazyGcd [.int 48, .int 18] []
  -- 3. str % formatting with conversions
  let argsTup ← mkTuple [.int 42, .str "ok"]
  let sfmt ← om.binaryOp dummyCtx 6 (.str "n=%d s=%s %%") argsTup
  -- 4. bytes % formatting with conversions
  let bfmt ← om.binaryOp dummyCtx 6 (.bytes [110, 61, 37, 100]) (.int 7)
  -- 5. Non-ASCII str.isdigit / lower / upper
  let d1 := strIsDigitExt "٢٣"
  let l1 := strLowerExt "ÄÖÜ"
  let u1 := strUpperExt "ß"
  -- 6. float ** float complex result
  let cplx ← om.binaryOp dummyCtx 8 (.float ((-1.0 : Float).toBits)) (.float ((0.5 : Float).toBits))
  let cre ← om.getAttr dummyCtx cplx "real"
  -- 7. ExceptionGroup wrap + split
  let ve ← newExc (.cls "ValueError") [.str "bad"]
  let te ← newExc (.cls "TypeError") [.str "wrong"]
  let eg ← om.egWrap dummyCtx (← mkTuple [ve, te])
  let (matched, rest) ← om.egSplit dummyCtx eg (.cls "ValueError")
  -- 8. PEP 750 Interpolation + Template
  let interp ← om.buildInterpolation dummyCtx (.int 1) (.str "1") 1 (.str "")
  let tmpl ← om.buildTemplate dummyCtx (← mkTuple [.str "x="]) (← mkTuple [interp])
  -- 9. CALL_INTRINSIC_1 & CALL_INTRINSIC_2
  let tv ← om.intrinsic1 dummyCtx {} 7 (.str "T")
  let tvb ← om.intrinsic2 dummyCtx {} 2 (.str "U") (.cls "int")
  -- 10. Stateful bridges: bytearray, memoryview, StringIO, itertools.count, Future, Lock
  let ba ← om.call dummyCtx (.builtin "bytearray") [] []
  let _ ← bytearrayMethod "append" ba [.int 65]
  let baLen ← om.length dummyCtx ba
  let mv ← om.call dummyCtx (.builtin "memoryview") [ba] []
  let mvb ← memoryviewMethod "tobytes" mv []
  let sio ← om.call dummyCtx (.builtin "io.StringIO") [] []
  let _ ← stringIOMethod "write" sio [.str "hi"]
  let sioVal ← stringIOMethod "getvalue" sio []
  let cnt ← om.call dummyCtx (.builtin "itertools.count") [.int 10, .int 2] []
  let c0 ← om.iterNext dummyCtx cnt
  let fut ← om.call dummyCtx (.builtin "asyncio.Future") [] []
  let _ ← futureMethod "set_result" fut [.int 99]
  let fv ← futureMethod "result" fut []
  let lck ← om.call dummyCtx (.builtin "threading.Lock") [] []
  let _ ← lockMethod "threading.Lock" "acquire" lck []
  let lh ← lockMethod "threading.Lock" "locked" lck []
  let _ := (cre, matched, rest, tmpl, tv, tvb, mvb, sioVal, c0, fv, lh)
  pure (g == .int 6 && isLazy && g2 == .int 6 &&
        sfmt == .str "n=42 s=ok %" &&
        bfmt == .bytes [110, 61, 55] &&
        d1 && l1 == "äöü" && u1 == "SS" &&
        baLen == 1)

#eval match testAllClosedStubs freshRt with
  | .ok true _ => "SELFTEST PASS"
  | .ok false _ => "SELFTEST FAIL: false"
  | .error (.fault msg) _ => s!"SELFTEST FAULT: {msg}"
  | .error (.exc _) _ => "SELFTEST EXC"
  | .error _ _ => "SELFTEST ERROR"

end RomiPy.SelfTest
