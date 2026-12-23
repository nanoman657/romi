import Romi.Registry
import UserModels.WerkzeugRange
import UserModels.Urllib3DotSegments
import UserModels.PackagingCmpkey

namespace UserModels

open Romi.Registry

def entries : List Entry := [
  { id := "werkzeug-range-exact-spec"
    sourceFile := "werkzeug/datastructures/range.py"
    targetFns := ["Range.range_for_length", "is_byte_range_valid"]
    statement := "Exact bounds soundness and explicit-range completeness of range_for_length plus None-branch behavior of is_byte_range_valid."
    source := "werkzeug/datastructures/range.py:69-83 & werkzeug/http.py:1486-1501"
    status := .proven
    prop := ``WerkzeugRange.WerkzeugRangeExactSpec
    thm := some ``WerkzeugRange.werkzeugRangeExactSpec_proven },
  { id := "werkzeug-suffix-range-satisfiable"
    sourceFile := "werkzeug/datastructures/range.py"
    targetFns := ["Range.range_for_length"]
    statement := "RFC 9110 §14.1.2: a positive suffix byte range -suffixLen on any positive length returns (max(0, length - suffixLen), length)."
    source := "RFC 9110 §14.1.2"
    status := .refuted
    prop := ``WerkzeugRange.WerkzeugSuffixRangeSatisfiable
    thm := some ``WerkzeugRange.werkzeugSuffixRangeSatisfiable_refuted
    bug := some "werkzeug-suffix-range-clamping"
    notes := "range_for_length adds length to negative start without clamping at 0, so suffixLen > length returns None." },
  { id := "werkzeug-suffix-range-fixed-spec"
    sourceFile := "werkzeug/datastructures/range.py"
    targetFns := ["Range.range_for_length (patched)"]
    statement := "After clamping start = max(0, start + length), the RFC 9110 §14.1.2 suffix contract, explicit-range completeness, and 0 <= s < e <= l bounds all hold."
    source := "RFC 9110 §14.1.2 (Refute -> Fix -> Proven flip)"
    status := .proven
    prop := ``WerkzeugRange.WerkzeugSuffixRangeFixedSpec
    thm := some ``WerkzeugRange.werkzeugSuffixRangeFixedSpec_proven },
  { id := "urllib3-matches-rfc3986"
    sourceFile := "urllib3/util/url.py"
    targetFns := ["_remove_path_dot_segments"]
    statement := "RFC 3986 §5.2.4 conformance: _remove_path_dot_segments agrees with literal RFC 3986 §5.2.4 remove_dot_segments on every path."
    source := "RFC 3986 §5.2.4 (cited at urllib3/util/url.py:324)"
    status := .refuted
    prop := ``Urllib3DotSegments.Urllib3MatchesRFC3986
    thm := some ``Urllib3DotSegments.urllib3MatchesRFC3986_refuted
    bug := some "urllib3-dot-segments-trailing-slash"
    notes := "_remove_path_dot_segments('a/..') returns '' instead of '/' (and '/..//' returns '/' instead of '//')." },
  { id := "urllib3-normalizes-plain-and-middle-dots"
    sourceFile := "urllib3/util/url.py"
    targetFns := ["_remove_path_dot_segments"]
    statement := "_remove_path_dot_segments preserves plain paths verbatim, removes middle '/./' segments, and cancels middle '/mid/../' pairs."
    source := "RFC 3986 §5.2.4 & urllib3/util/url.py:323-350"
    status := .proven
    prop := ``Urllib3DotSegments.Urllib3NormalizesPlainAndMiddleDots
    thm := some ``Urllib3DotSegments.urllib3NormalizesPlainAndMiddleDots_proven },
  { id := "urllib3-fixed-matches-rfc3986"
    sourceFile := "urllib3/util/url.py"
    targetFns := ["_remove_path_dot_segments (patched)"]
    statement := "Exact Refute -> Fix -> Proven flip: patched _remove_path_dot_segments agrees with literal RFC 3986 §5.2.4 remove_dot_segments on every path."
    source := "RFC 3986 §5.2.4 (Refute -> Fix -> Proven flip)"
    status := .proven
    prop := ``Urllib3DotSegments.Urllib3FixedMatchesRFC3986
    thm := some ``Urllib3DotSegments.urllib3FixedMatchesRFC3986_proven },
  { id := "packaging-trailing-zero-and-tail-spec"
    sourceFile := "packaging/version.py"
    targetFns := ["_cmpkey"]
    statement := "PEP 440: appending 0 to release preserves _cmpkey, appending any non-zero preserves release ++ [nz] verbatim, and epoch is preserved."
    source := "packaging/version.py:1194-1269 docstring"
    status := .proven
    prop := ``PackagingCmpkey.PackagingTrailingZeroAndTailSpec
    thm := some ``PackagingCmpkey.packagingTrailingZeroAndTailSpec_proven },
  { id := "packaging-pep440-stage-order"
    sourceFile := "packaging/version.py"
    targetFns := ["_cmpkey"]
    statement := "PEP 440: for any epoch, release, and stage numbers, dev-only < alpha < beta < rc < stable < post."
    source := "packaging/version.py:1214-1221 docstring"
    status := .proven
    prop := ``PackagingCmpkey.PackagingPep440StageOrder
    thm := some ``PackagingCmpkey.packagingPep440StageOrder_proven }
]

end UserModels
