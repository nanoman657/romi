#!/usr/bin/env python3
"""Reproducer for werkzeug-suffix-range-clamping (RFC 9110 §14.1.2)."""
import werkzeug.http

rng = werkzeug.http.parse_range_header("bytes=-500")
assert rng is not None
res = rng.range_for_length(100)
# RFC 9110 §14.1.2: suffix length exceeding representation length selects the entire
# representation (0, 100), not None (416 Range Not Satisfiable).
assert res is None, f"expected bug (None), got {res!r}"
print("REPRODUCED werkzeug-suffix-range-clamping")
