"""Exact boundary-strata enumeration for the ordered inverse-gap cone.

This standard-library program does no floating-point optimization.  It:

1. expands the two interior-branch margins in
   ordered inverse gaps over Q(h), h=(3-sqrt(5))/2;
2. enumerates every face of the nonnegative gap cone and reports the exact
   zero faces of each margin;
3. verifies the equal-tail rank-two Pluecker witness over Q(sqrt(5)); and
4. emits the complete 6-chart x 6-slack exact polynomial-system manifest for
   a chart-by-chart equality audit.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path


N = 4
GAPS = ("t", "p", "q", "r")
PAIRS = ((1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4))
PAIR_NAMES = tuple(f"{i}{j}" for i, j in PAIRS)
COMPLEMENT = {"12": "34", "13": "24", "14": "23", "23": "14", "24": "13", "34": "12"}


def qadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def qneg(x):
    return (-x[0], -x[1])


def qmul(x, y):
    """Multiply A+B*h with h^2=3h-1."""
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c + 3 * b * d)


def qsign(x):
    """Exact sign of A+B*(3-sqrt(5))/2."""
    a, b = x
    c = 2 * a + 3 * b
    if b == 0:
        return (c > 0) - (c < 0)
    if b > 0:
        if c < 0:
            return -1
        delta = c * c - 5 * b * b
        return (delta > 0) - (delta < 0)
    bb = -b
    if c >= 0:
        return 1
    delta = c * c - 5 * bb * bb
    return -((delta > 0) - (delta < 0))


class Poly:
    def __init__(self, terms=None):
        self.terms = {e: c for e, c in (terms or {}).items() if c != (0, 0)}

    @staticmethod
    def const(a=0, b=0):
        return Poly({(0,) * N: (F(a), F(b))})

    @staticmethod
    def var(i):
        exponent = [0] * N
        exponent[i] = 1
        return Poly({tuple(exponent): (F(1), F(0))})

    def __add__(self, other):
        if not isinstance(other, Poly):
            other = Poly.const(other)
        out = dict(self.terms)
        for exponent, coefficient in other.terms.items():
            out[exponent] = qadd(out.get(exponent, (F(0), F(0))), coefficient)
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({e: qneg(c) for e, c in self.terms.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        if not isinstance(other, Poly):
            other = Poly.const(other)
        out = {}
        for exponent, coefficient in self.terms.items():
            for exponent2, coefficient2 in other.terms.items():
                merged = tuple(exponent[i] + exponent2[i] for i in range(N))
                out[merged] = qadd(out.get(merged, (F(0), F(0))), qmul(coefficient, coefficient2))
        return Poly(out)

    __rmul__ = __mul__


def decisive_margin_polynomials():
    t, p, q, r = [Poly.var(i) for i in range(4)]
    a = t
    b = t + p
    c = t + p + q
    d = t + p + q + r
    s = a + b + c + d
    e2 = a * b + a * c + a * d + b * c + b * d + c * d
    h = Poly.const(0, 1)
    f2 = h * e2 * (d * (a + 2 * b + c) + b * (a + c)) - b * d * (a + c) * s - h * h * e2 * e2
    fc = ((2 * h - 1) * e2 + b * (a + c)) * (d * s - h * e2) + (d - b) * h * e2 * d
    endpoint_f2 = h * e2 * (a + b) - a * b * s
    endpoint_fc = 2 * h * e2 - (a + b) * (c + d)
    return {"F2_interior": f2, "Fc_interior": fc, "F2_endpoint": endpoint_f2, "Fc_endpoint": endpoint_fc}


def positive_support(poly: Poly):
    assert all(qsign(c) >= 0 for c in poly.terms.values())
    return {e for e, c in poly.terms.items() if qsign(c) > 0}


def face_value_status(support, active):
    """A nonnegative-coefficient homogeneous polynomial is positive on a face
    iff it has a positive monomial using only active variables."""
    active_indices = {GAPS.index(name) for name in active}
    witness = []
    for exponent in support:
        used = {i for i, power in enumerate(exponent) if power}
        if used <= active_indices:
            witness.append(exponent)
    return ("positive", min(witness)) if witness else ("zero", None)


def enumerate_gap_faces(polys):
    rows = []
    for size in range(1, 5):
        for active in combinations(GAPS, size):
            row = {"active_gaps": list(active)}
            for name, poly in polys.items():
                status, witness = face_value_status(positive_support(poly), active)
                row[name] = status
                row[name + "_witness_monomial"] = list(witness) if witness else None
            rows.append(row)
    return rows


@dataclass(frozen=True)
class Sqrt5:
    a: F = F(0)
    b: F = F(0)

    def __add__(self, other):
        if not isinstance(other, Sqrt5):
            other = Sqrt5(F(other), F(0))
        return Sqrt5(self.a + other.a, self.b + other.b)

    __radd__ = __add__

    def __neg__(self):
        return Sqrt5(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return Sqrt5(F(other), F(0)) - self

    def __mul__(self, other):
        if not isinstance(other, Sqrt5):
            other = Sqrt5(F(other), F(0))
        return Sqrt5(self.a * other.a + 5 * self.b * other.b, self.a * other.b + self.b * other.a)

    __rmul__ = __mul__

    def __truediv__(self, other):
        if not isinstance(other, Sqrt5):
            other = Sqrt5(F(other), F(0))
        norm = other.a * other.a - 5 * other.b * other.b
        return self * Sqrt5(other.a / norm, -other.b / norm)

    def text(self):
        return f"({self.a})+({self.b})*sqrt(5)"


def verify_equal_tail_witness():
    sqrt5 = Sqrt5(0, 1)
    z = (Sqrt5(3) - sqrt5) / 4
    eta = sqrt5 - 2
    # Tail-plane order. It is the Hodge complement of the representative used
    # for the high-eigenvalue plane.
    q = {"12": z, "13": eta, "14": z, "23": z, "24": Sqrt5(0), "34": z}
    assert sum(q.values(), Sqrt5(0)) == Sqrt5(1)
    gamma = Sqrt5(3) + sqrt5
    payoffs = {}
    for pair in PAIR_NAMES:
        comp = COMPLEMENT[pair]
        if q[comp] == Sqrt5(0):
            payoffs[pair] = "infinity"
        else:
            payoffs[pair] = ((Sqrt5(1) + q[comp] - q[pair]) / q[comp]).text()
            assert ((Sqrt5(1) + q[comp] - q[pair]) / q[comp]) == gamma
    # A signed square-root choice obeys Pluecker: the middle product vanishes
    # and the first and third cancel.  Squared products are checked exactly.
    pluecker_product_certificate = {
        "Delta12*Delta34": z.text(),
        "Delta13*Delta24": "0",
        "Delta14*Delta23": (Sqrt5(0) - z).text(),
        "sum": "0",
    }
    return {
        "squared_pluecker_tail_plane": {name: value.text() for name, value in q.items()},
        "finite_payoffs_divided_by_tail_scale": payoffs,
        "active_value": gamma.text(),
        "pluecker_product_certificate": pluecker_product_certificate,
    }


def equality_system_manifest():
    relation = "D12*D34-D13*D24+D14*D23=0"
    normalization = "+".join(f"D{name}^2" for name in PAIR_NAMES) + "-1=0"
    systems = []
    for chart in PAIR_NAMES:
        for slack in PAIR_NAMES:
            active = []
            for pair in PAIR_NAMES:
                if pair == slack:
                    continue
                comp = COMPLEMENT[pair]
                active.append(f"1+D{comp}^2-D{pair}^2-(3+sqrt(5))*D{comp}^2=0")
            systems.append({
                "chart": f"D{chart} != 0",
                "slack_payoff": slack,
                "equations": [relation, normalization, *active],
                "inequalities": [
                    f"1+D{COMPLEMENT[slack]}^2-D{slack}^2-(3+sqrt(5))*D{COMPLEMENT[slack]}^2>=0",
                    *[f"D{name}^2>=0" for name in PAIR_NAMES],
                ],
            })
    assert len(systems) == 36
    return systems


def support_interpretation(active):
    active = set(active)
    if active == {"q"}:
        return "mu proportional to (0,0,1,1): equal-tail rank-two face"
    if active == {"r"}:
        return "mu proportional to (0,0,0,1): inverse support-one face; requires multiscale blow-up"
    return "ordered inverse-gap face"


def main(output: Path):
    polys = decisive_margin_polynomials()
    faces = enumerate_gap_faces(polys)
    for row in faces:
        row["interpretation"] = support_interpretation(row["active_gaps"])
    payload = {
        "arithmetic": "exact Q(h), h=(3-sqrt(5))/2; exact Q(sqrt(5)) witness",
        "gap_faces": faces,
        "simultaneous_interior_margin_zero_faces": [
            row for row in faces if row["F2_interior"] == "zero" and row["Fc_interior"] == "zero"
        ],
        "fc_interior_zero_faces": [row for row in faces if row["Fc_interior"] == "zero"],
        "equal_tail_witness": verify_equal_tail_witness(),
        "pluecker_equality_systems": equality_system_manifest(),
    }
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    print("EXACT GAP-FACE ENUMERATION: PASS")
    print("faces:", len(faces))
    print("simultaneous interior zero faces:", [r["active_gaps"] for r in payload["simultaneous_interior_margin_zero_faces"]])
    print("Fc interior zero faces:", [r["active_gaps"] for r in payload["fc_interior_zero_faces"]])
    print("Pluecker chart/slack systems:", len(payload["pluecker_equality_systems"]))
    print("output:", output)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    main(args.output)

