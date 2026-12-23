"""Tier 1 multi-area stdlib demo: IMPORT_NAME (math), math.gcd, bytearray, len, str %."""


def demo_tier1(a: int, b: int) -> str:
    import math
    g = math.gcd(a, b)
    buf = bytearray()
    buf.append(g % 256)
    return "gcd=%d len=%d" % (g, len(buf))
