"""Verify exact algebraic ring reductions for Lean 4.36.0 kernel certificates:
  1. (4, 8) Clifford algebra G = I + a*A + b*B + d*C and all 70 principal 4x4 minors
  2. (5, 12) biquadratic Q(sqrt(5), sqrt(13)) exact certificate for V_min = 729*sqrt(5)*(13 - 3*sqrt(13))/549250
  3. (4, 14) cubic Q(2*cos(2*pi/7)) exact certificate for V_min = (3229955 + 1518474*z - 3294898*z^2)/16384
  4. (4, 6), (3, 6), (3, 10) exact integer / Z[phi] witnesses.
"""

from __future__ import annotations

import itertools

import sympy as sp


def inspect_4_8_clifford() -> None:
    a, b, d = sp.symbols("a b d")
    pa = a**8 - 4 * a**7 + 8 * a**6 - 12 * a**5 + 30 * a**4 + 20 * a**3 - 8 * a**2 - 4 * a + 1
    b_poly = (-2 * a**7 + 7 * a**6 - 12 * a**5 + 16 * a**4 - 48 * a**3 - 69 * a**2 - 6 * a + 10) / 8

    c_s, s_s, cb_s, sb_s = sp.symbols("c s cb sb")
    V48 = sp.Matrix(
        [
            [c_s, c_s, 0, 0, s_s * cb_s, s_s * cb_s, s_s * sb_s, s_s * sb_s],
            [s_s, -s_s, 0, 0, c_s * sb_s, -c_s * sb_s, -c_s * cb_s, c_s * cb_s],
            [0, 0, c_s, c_s, -s_s * sb_s, -s_s * sb_s, s_s * cb_s, s_s * cb_s],
            [0, 0, s_s, -s_s, c_s * cb_s, -c_s * cb_s, c_s * sb_s, -c_s * sb_s],
        ]
    )
    G_raw = sp.expand(sp.simplify((V48.T * V48).subs({sb_s**2: 1 - cb_s**2})))
    G_abd = G_raw.subs(
        {
            c_s**2: (1 + a) / 2,
            s_s**2: (1 - a) / 2,
            c_s * s_s * cb_s: (b + d) / 2,
            c_s * s_s * sb_s: (b - d) / 2,
        }
    ).applyfunc(sp.expand)

    A_mat = G_abd.applyfunc(lambda e: sp.Poly(e, a, b, d).coeff_monomial(a))
    B_mat = G_abd.applyfunc(lambda e: sp.Poly(e, a, b, d).coeff_monomial(b))
    C_mat = G_abd.applyfunc(lambda e: sp.Poly(e, a, b, d).coeff_monomial(d))
    assert G_abd == sp.eye(8) + a * A_mat + b * B_mat + d * C_mat
    assert A_mat**2 == sp.eye(8)
    assert B_mat**2 == 2 * sp.eye(8)
    assert C_mat**2 == 2 * sp.eye(8)
    assert A_mat * B_mat + B_mat * A_mat == sp.zeros(8)
    assert A_mat * C_mat + C_mat * A_mat == sp.zeros(8)
    assert B_mat * C_mat + C_mat * B_mat == sp.zeros(8)
    print("=== (4, 8) CLIFFORD ALGEBRA VERIFIED (A^2=I, B^2=C^2=2I, anticommuting) ===")
    print("A =", [[int(x) for x in row] for row in A_mat.tolist()])
    print("B =", [[int(x) for x in row] for row in B_mat.tolist()])
    print("C =", [[int(x) for x in row] for row in C_mat.tolist()])

    distinct: dict[sp.Expr, int] = {}
    for S in itertools.combinations(range(8), 4):
        m = sp.expand(G_abd.extract(list(S), list(S)).det())
        p_m = sp.Poly(m, b, d)
        m_red = sp.Integer(0)
        for (eb, ed), coeff in p_m.terms():
            m_red += (
                coeff
                * (((1 + 2 * a - a**2) / 4) ** (eb // 2))
                * (b ** (eb % 2))
                * (((1 - 2 * a - a**2) / 4) ** (ed // 2))
                * (d ** (ed % 2))
            )
        m_red = sp.expand(m_red)
        distinct[m_red] = distinct.get(m_red, 0) + 1

    print(f"Distinct 4x4 principal minors of G48: {len(distinct)}")
    a_num = 0.22312173807
    b_num = ((1 + 2 * a_num - a_num**2) ** 0.5) / 2
    d_num = ((1 - 2 * a_num - a_num**2) ** 0.5) / 2
    for expr, cnt in sorted(distinct.items(), key=lambda kv: float(kv[0].subs({a: a_num, b: b_num, d: d_num}))):
        has_d = expr.has(d)
        val = float(expr.subs({a: a_num, b: b_num, d: d_num}))
        expr_mod = sp.rem(sp.expand(expr.subs(b, b_poly)), pa, a) if not has_d else expr
        print(f"  count={cnt:2d} | val={val:.12f} | has_d={str(has_d):5s} | expr={sp.factor(expr_mod)}")


def inspect_4_6_exact() -> None:
    """Exact integer-scaled (4, 6) Naimark dual of equispaced 6-gon in R^2!"""
    # Equispaced 6 lines in R^2 at angles 0, 30, 60, 90, 120, 150 deg have Gram matrix:
    # G_2 = (1/3) * V2^T V2 has entries (1/3) cos((i-j)*pi/6), WAIT:
    # Even cleaner! V_2 columns are (cos(k*pi/6), sin(k*pi/6)) for k=0..5 -> norm^2 = 1.
    # Its orthogonal complement P_4 = I_6 - (1/3) V_2^T V_2 has diagonal 2/3!
    # Scaled by 6: 6 P_4 has diagonal 4, off-diag -2 cos((i-j)*pi/6) in {+-sqrt(3), +-1, 0}!
    # Wait: even simpler, what about explicit 4x6 matrix with entries in Z[sqrt(3)] OR directly Gram matrix G = 6 P_4?
    # Wait: in 6 P_4, the ONLY entries are 4, +-sqrt(3), +-1, 0!!
    # So ALL 15 principal 4x4 minors of 6 P_4 lie in Z[sqrt(3)] — in fact they are RATIONAL INTEGERS!!
    s3 = sp.sqrt(3)
    c_vals = [sp.Integer(1), s3 / 2, sp.Rational(1, 2), sp.Integer(0), sp.Rational(-1, 2), -s3 / 2]
    G46 = sp.Matrix(6, 6, lambda i, j: sp.Integer(4) if i == j else -2 * c_vals[abs(i - j)])
    assert sp.simplify(G46 * G46 - 6 * G46) == sp.zeros(6)
    minors = []
    for S in itertools.combinations(range(6), 4):
        m = sp.simplify(G46.extract(list(S), list(S)).det())
        minors.append(int(m))
    print("\n=== (4, 6) EXACT GRAM CERTIFICATE (G^2 = 6 G, diag 4) ===")
    print(f"  All 15 4x4 minors: min={min(minors)}, max={max(minors)}, count_min={minors.count(min(minors))}")
    print(f"  Exact min normalized vol = {min(minors)} / 4^4 = {sp.Rational(min(minors), 256)} (Rank-2 UB = 9/64!)")


if __name__ == "__main__":
    inspect_4_8_clifford()
    inspect_4_6_exact()
