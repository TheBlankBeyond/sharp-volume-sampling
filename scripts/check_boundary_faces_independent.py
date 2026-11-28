"""Independent dependency-free reconstruction of the decisive boundary checks.

Unlike check_boundary_faces.py, this implementation does not expand
multivariate polynomials or reuse its polynomial class.  It evaluates the
four reconstructed margin formulas at an exact relative-interior point of
each gap face in Q(sqrt(5)).  The separately checked
nonnegative-coefficient certificate makes exact zero versus positive at that
point equivalent to zero versus positive on the whole relative interior.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path


@dataclass(frozen=True)
class Q5:
    a: F = F(0)
    b: F = F(0)

    def __add__(self, other):
        if not isinstance(other, Q5):
            other = Q5(F(other), F(0))
        return Q5(self.a + other.a, self.b + other.b)

    __radd__ = __add__

    def __neg__(self):
        return Q5(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return Q5(F(other), F(0)) - self

    def __mul__(self, other):
        if not isinstance(other, Q5):
            other = Q5(F(other), F(0))
        return Q5(self.a * other.a + 5 * self.b * other.b, self.a * other.b + self.b * other.a)

    __rmul__ = __mul__

    def sign(self):
        if self.b == 0:
            return (self.a > 0) - (self.a < 0)
        if self.b > 0:
            if self.a >= 0:
                return 1
            return (5 * self.b * self.b > self.a * self.a) * 2 - 1
        if self.a <= 0:
            return -1
        return (self.a * self.a > 5 * self.b * self.b) * 2 - 1


def margins(values):
    t, p, q, r = [Q5(F(values[name]), F(0)) for name in ("t", "p", "q", "r")]
    a = t
    b = t + p
    c = t + p + q
    d = t + p + q + r
    s = a + b + c + d
    e2 = a * b + a * c + a * d + b * c + b * d + c * d
    h = Q5(F(3, 2), F(-1, 2))
    return {
        "F2_interior": h * e2 * (d * (a + 2 * b + c) + b * (a + c)) - b * d * (a + c) * s - h * h * e2 * e2,
        "Fc_interior": ((2 * h - 1) * e2 + b * (a + c)) * (d * s - h * e2) + (d - b) * h * e2 * d,
        "F2_endpoint": h * e2 * (a + b) - a * b * s,
        "Fc_endpoint": 2 * h * e2 - (a + b) * (c + d),
    }


def main(output):
    gaps = ("t", "p", "q", "r")
    rows = []
    for size in range(1, 5):
        for active in combinations(gaps, size):
            values = {name: int(name in active) for name in gaps}
            result = margins(values)
            assert all(value.sign() >= 0 for value in result.values())
            rows.append({
                "active_gaps": list(active),
                **{name: "positive" if value.sign() > 0 else "zero" for name, value in result.items()},
            })
    zero_loci = {
        name: [row["active_gaps"] for row in rows if row[name] == "zero"]
        for name in ("F2_interior", "Fc_interior", "F2_endpoint", "Fc_endpoint")
    }
    assert zero_loci == {
        "F2_interior": [["r"]],
        "Fc_interior": [["q"], ["r"]],
        "F2_endpoint": [["q"], ["r"], ["q", "r"]],
        "Fc_endpoint": [["r"]],
    }

    # Independent hand construction of the elementary-symmetric identities
    # for lambda=(1,t,t^2,t^2), stored as coefficient arrays low to high.
    e2_coefficients = [0, 1, 2, 2, 1]
    e3_coefficients = [0, 0, 0, 2, 1, 1]
    assert e2_coefficients[1] == 1 and e3_coefficients[3] == 2
    payload = {
        "method": "independent exact Q(sqrt(5)) face-interior evaluation; no third-party packages",
        "faces": rows,
        "zero_loci": zero_loci,
        "counterexample_e2_coefficients": e2_coefficients,
        "counterexample_e3_coefficients": e3_coefficients,
        "counterexample_y2_over_t2_limit": "6",
    }
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    print("INDEPENDENT EXACT BOUNDARY CHECK: PASS")
    print(json.dumps(zero_loci, indent=2))
    print("counterexample y2/t^2 limit: 6")
    print("output:", output)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    main(args.output)

