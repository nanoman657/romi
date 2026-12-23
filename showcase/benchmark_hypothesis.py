#!/usr/bin/env python3
"""Honest head-to-head comparison: Hypothesis vs. ROMI on the showcase bugs & fixes.

Measures:
1. Can Hypothesis with idiomatic default strategies find the bug within 1k / 10k / 50k examples?
2. Can Hypothesis with targeted domain strategies find the bug?
3. After applying the patch, can Hypothesis prove the property for all inputs? (No — bounded testing only.)
"""

from __future__ import annotations

import json
import time
from typing import Callable

from hypothesis import HealthCheck, Phase, given, settings
from hypothesis import strategies as st
from urllib3.util.url import _remove_path_dot_segments
import werkzeug.datastructures as wds


def run_hyp(name: str, strategy, prop: Callable, max_examples: int) -> dict:
    t0 = time.perf_counter()
    found = False
    counterexample = None
    calls = 0

    @settings(
        max_examples=max_examples,
        deadline=None,
        database=None,
        derandomize=True,
        suppress_health_check=list(HealthCheck),
        phases=[Phase.explicit, Phase.reuse, Phase.generate, Phase.shrink],
    )
    @given(strategy)
    def test_fn(x):
        nonlocal calls
        calls += 1
        assert prop(x), f"counterexample: {x!r}"

    try:
        test_fn()
    except AssertionError as exc:
        found = True
        counterexample = str(exc)
    elapsed = time.perf_counter() - t0
    return {
        "name": name,
        "max_examples": max_examples,
        "calls": calls,
        "found_bug": found,
        "elapsed_s": round(elapsed, 3),
        "counterexample": counterexample[:160] if counterexample else None,
    }


def main() -> None:
    results = []

    # Bug 1: urllib3._remove_path_dot_segments("a/..") == "" (RFC 3986 §5.2.4 trailing slash)
    def urllib3_prop(path: str) -> bool:
        if path.endswith(("/.", "/..")):
            return _remove_path_dot_segments(path).endswith("/")
        return True

    # 1a: Idiomatic generic string strategy (what most devs write first)
    results.append(run_hyp("urllib3 / generic st.text()", st.text(max_size=30), urllib3_prop, 50000))

    # 1b: Prefix-guided generic string strategy (`s + "/.."` or `s + "/."`)
    guided_path = st.builds(lambda s, suf: s + suf, st.text(max_size=15), st.sampled_from(["/.", "/.."]))
    results.append(run_hyp("urllib3 / suffix-guided st.text()+('/.'|'/..')", guided_path, urllib3_prop, 10000))

    # Bug 2: werkzeug Range("bytes", [(-suffix, None)]).range_for_length(length)
    def werkzeug_prop(pair: tuple[int, int]) -> bool:
        suffix_len, length = pair
        res = wds.Range("bytes", [(-suffix_len, None)]).range_for_length(length)
        return res == (max(0, length - suffix_len), length)

    # 2a: Idiomatic positive ints strategy
    results.append(
        run_hyp(
            "werkzeug / st.integers(min_value=1)",
            st.tuples(st.integers(min_value=1, max_value=10**9), st.integers(min_value=1, max_value=10**9)),
            werkzeug_prop,
            10000,
        )
    )

    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
