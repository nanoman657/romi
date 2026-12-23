#!/usr/bin/env python3
"""Reproducer for urllib3-dot-segments-trailing-slash (RFC 3986 §5.2.4)."""
from urllib3.util.url import _remove_path_dot_segments

res = _remove_path_dot_segments("a/..")
# RFC 3986 §5.2.4 removes dot segments from "a/.." yielding "/", ending with '/'.
assert res == "", f"expected bug (''), got {res!r}"
assert not res.endswith("/")
print("REPRODUCED urllib3-dot-segments-trailing-slash")
