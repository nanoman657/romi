import Romi.Registry
import UserModels.WerkzeugRefined
import UserModels.Urllib3Refined
import UserModels.Tier1StdlibRefined

namespace UserModels

open Romi.Registry

def entries : List Entry := [
  { id := "werkzeug-range-exact-spec"
    sourceFile := "werkzeug/datastructures/range.py"
    targetFns := ["Range.range_for_length", "is_byte_range_valid"]
    statement := "Exact bounds soundness and explicit-range completeness of range_for_length plus None-branch behavior of is_byte_range_valid."
    source := "werkzeug/datastructures/range.py:69-83 & werkzeug/http.py:1486-1501 (CPython 3.15.2 bytecode refinement)"
    status := .proven
    prop := ``WerkzeugRefined.WerkzeugRangeExactSpec
    thm := some ``WerkzeugRefined.werkzeugRangeExactSpec_proven
    refinement := some ``WerkzeugRefined.rangeForLength_refines_bytecode },
  { id := "werkzeug-suffix-range-satisfiable"
    sourceFile := "werkzeug/datastructures/range.py"
    targetFns := ["Range.range_for_length"]
    statement := "RFC 9110 §14.1.2: a positive suffix byte range -suffixLen on any positive length returns (max(0, length - suffixLen), length)."
    source := "RFC 9110 §14.1.2 (CPython 3.15.2 bytecode refinement)"
    status := .refuted
    prop := ``WerkzeugRefined.WerkzeugSuffixRangeSatisfiable
    thm := some ``WerkzeugRefined.werkzeugSuffixRangeSatisfiable_refuted
    refinement := some ``WerkzeugRefined.rangeForLength_refines_bytecode
    bug := some "werkzeug-suffix-range-clamping"
    notes := "range_for_length adds length to negative start without clamping at 0, so suffixLen > length returns None." },
  { id := "urllib3-matches-rfc3986"
    sourceFile := "urllib3/util/url.py"
    targetFns := ["_remove_path_dot_segments"]
    statement := "RFC 3986 §5.2.4 conformance: _remove_path_dot_segments agrees with literal RFC 3986 §5.2.4 remove_dot_segments on every path."
    source := "RFC 3986 §5.2.4 (cited at urllib3/util/url.py:324; CPython 3.15.2 bytecode refinement)"
    status := .refuted
    prop := ``Urllib3Refined.Urllib3MatchesRFC3986
    thm := some ``Urllib3Refined.urllib3MatchesRFC3986_refuted
    refinement := some ``Urllib3Refined.urllib3_refines_bytecode
    bug := some "urllib3-dot-segments-trailing-slash"
    notes := "_remove_path_dot_segments('a/..') returns '' instead of '/' (and '/..//' returns '/' instead of '//')." },
  { id := "urllib3-normalizes-plain-and-middle-dots"
    sourceFile := "urllib3/util/url.py"
    targetFns := ["_remove_path_dot_segments"]
    statement := "_remove_path_dot_segments preserves plain paths verbatim, removes middle '/./' segments, and cancels middle '/mid/../' pairs."
    source := "RFC 3986 §5.2.4 & urllib3/util/url.py:323-350 (CPython 3.15.2 bytecode refinement)"
    status := .proven
    prop := ``Urllib3Refined.Urllib3NormalizesPlainAndMiddleDots
    thm := some ``Urllib3Refined.urllib3NormalizesPlainAndMiddleDots_proven
    refinement := some ``Urllib3Refined.urllib3_refines_bytecode },
  { id := "tier1-stdlib-demo-spec"
    sourceFile := "tier1_stdlib_demo.py"
    targetFns := ["demo_tier1"]
    statement := "Complete specification of demo_tier1(a, b): returns 'gcd=<gcd(a,b)> len=1' when gcd(a,b) has at most 4300 decimal digits, raises ValueError beyond 4300 digits (CPython 3.15.2 int_max_str_digits), is symmetric, and satisfies the zero identity."
    source := "tier1_stdlib_demo.py (CPython 3.15.2 bytecode refinement: import math, math.gcd, bytearray, len, str %)"
    status := .proven
    prop := ``Tier1StdlibRefined.Tier1StdlibDemoSpec
    thm := some ``Tier1StdlibRefined.tier1StdlibDemoSpec_proven
    refinement := some ``Tier1StdlibRefined.demoTier1_refines_bytecode }
]

end UserModels
