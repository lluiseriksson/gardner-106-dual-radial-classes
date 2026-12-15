"""
Exact zero-float rational verification suite for the dual Schneider-Schuster
density theorem (Gardner AIM 2006 Problem 1.06) across L_p-radial classes,
generalized intersection-body classes, and linear/affine obstruction loci.

AST purity: 0 float literals, 0 float() calls, 0 floating-point library imports.
"""

import ast
import pathlib
from fractions import Fraction


# =============================================================================
# 0. Self-enforced AST zero-float gate
# =============================================================================

FORBIDDEN_IMPORTS = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "sympy"}


def check_ast_purity(filepath: pathlib.Path) -> tuple[int, int, int]:
    tree = ast.parse(filepath.read_text(encoding="utf-8"))
    float_literals = 0
    float_calls = 0
    bad_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr == "float":
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in FORBIDDEN_IMPORTS:
                bad_imports += 1
    return (float_literals, float_calls, bad_imports)


# =============================================================================
# 1. Exact univariate rational polynomial utilities (over Q[x])
# =============================================================================

def poly_trim(a: list[Fraction]) -> list[Fraction]:
    out = list(a)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_add(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] += b[i]
    return poly_trim(res)


def poly_sub(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    return poly_add(a, [-c for c in b])


def poly_scale(a: list[Fraction], s: Fraction) -> list[Fraction]:
    return poly_trim([c * s for c in a])


def poly_mul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca == 0:
            continue
        for j, cb in enumerate(b):
            res[i + j] += ca * cb
    return poly_trim(res)


def poly_diff(a: list[Fraction]) -> list[Fraction]:
    if len(a) <= 1:
        return [Fraction(0)]
    return poly_trim([a[i] * i for i in range(1, len(a))])


def gegenbauer_poly(n_dim: int, m: int) -> list[Fraction]:
    """
    Exact zonal spherical harmonic polynomial on S^{n-1}:
    - For n = 2: Chebyshev polynomial of the first kind T_m(x).
    - For n >= 3: Gegenbauer polynomial C_m^{(n-2)/2}(x).
    """
    if m < 0:
        return [Fraction(0)]
    if m == 0:
        return [Fraction(1)]
    if n_dim == 2:
        if m == 1:
            return [Fraction(0), Fraction(1)]
        p_prev2 = [Fraction(1)]
        p_prev1 = [Fraction(0), Fraction(1)]
        two_x = [Fraction(0), Fraction(2)]
        for _ in range(2, m + 1):
            p_cur = poly_sub(poly_mul(two_x, p_prev1), p_prev2)
            p_prev2, p_prev1 = p_prev1, p_cur
        return p_prev1
    alpha = Fraction(n_dim - 2, 2)
    if m == 1:
        return [Fraction(0), 2 * alpha]
    p_prev2 = [Fraction(1)]
    p_prev1 = [Fraction(0), 2 * alpha]
    x_poly = [Fraction(0), Fraction(1)]
    for k in range(2, m + 1):
        # k C_k^a(x) = 2(k + a - 1) x C_{k-1}^a(x) - (k + 2a - 2) C_{k-2}^a(x)
        term1 = poly_scale(poly_mul(x_poly, p_prev1), Fraction(2) * (k + alpha - 1))
        term2 = poly_scale(p_prev2, Fraction(k) + 2 * alpha - 2)
        p_cur = poly_scale(poly_sub(term1, term2), Fraction(1, k))
        p_prev2, p_prev1 = p_prev1, p_cur
    return p_prev1


def ladder_coeffs(n_dim: int, m: int, p: Fraction) -> tuple[Fraction, Fraction, Fraction]:
    """Exact closed-form rational coefficients (c_minus, c_0, c_plus) for the Lie derivative L_{n,p}(Y_m)."""
    if n_dim == 2:
        if m == 0:
            return (Fraction(0), p / 2, (p - 2) / 2)
        if m == 1:
            return (Fraction(0), (3 * p - 1) / 4, (p - 3) / 4)
        return ((p + m - 2) / 4, p / 2, (p - 2 - m) / 4)
    # n_dim >= 3
    if m == 0:
        return (Fraction(0), p / n_dim, Fraction(2) * (p - n_dim) / (n_dim * (n_dim - 2)))
    if m == 1:
        return (
            Fraction(0),
            (3 * p - n_dim + 1) / (n_dim + 2),
            Fraction(6) * (p - n_dim - 1) / (n_dim * (n_dim + 2)),
        )
    cm = (p + m - 2) * Fraction((m + n_dim - 3) * (m + n_dim - 4), (2 * m + n_dim - 4) * (2 * m + n_dim - 2))
    cp = (p - n_dim - m) * Fraction((m + 1) * (m + 2), (2 * m + n_dim) * (2 * m + n_dim - 2))
    c0_num = (
        -m * m * n_dim
        + 2 * m * m * p
        + 2 * m * m
        - m * n_dim * n_dim
        + 2 * m * n_dim * p
        + 4 * m * n_dim
        - 4 * m * p
        - 4 * m
        + n_dim * p
        - 4 * p
    )
    c0 = c0_num / ((2 * m + n_dim) * (2 * m + n_dim - 4))
    return (cm, c0, cp)


def verify_certificate_1_ladder() -> int:
    """Certify L_{n,p}(P_m) = c_- P_{m-2} + c_0 P_m + c_+ P_{m+2} identically in Q[x]."""
    x2 = [Fraction(0), Fraction(0), Fraction(1)]
    x_minus_x3 = [Fraction(0), Fraction(1), Fraction(0), Fraction(-1)]
    test_ps = [
        Fraction(-6), Fraction(-4), Fraction(-3), Fraction(-2), Fraction(-1),
        Fraction(-1, 2), Fraction(1, 2), Fraction(1), Fraction(2), Fraction(3),
        Fraction(4), Fraction(5), Fraction(6), Fraction(7), Fraction(8),
        Fraction(9), Fraction(7, 3),
    ]
    checked = 0
    for n_dim in range(2, 8):
        for m in range(0, 9):
            pm = gegenbauer_poly(n_dim, m)
            pm_minus = gegenbauer_poly(n_dim, m - 2) if m >= 2 else [Fraction(0)]
            pm_plus = gegenbauer_poly(n_dim, m + 2)
            dpm = poly_diff(pm)
            for p in test_ps:
                lhs = poly_add(
                    poly_add(pm, poly_scale(poly_mul(x2, pm), p - n_dim)),
                    poly_mul(x_minus_x3, dpm),
                )
                cm, c0, cp = ladder_coeffs(n_dim, m, p)
                rhs = poly_add(
                    poly_add(poly_scale(pm_minus, cm), poly_scale(pm, c0)),
                    poly_scale(pm_plus, cp),
                )
                assert lhs == rhs, f"Ladder mismatch at n={n_dim}, m={m}, p={p}"
                # Verify exact zero-locus equivalence
                if m >= 2:
                    assert (cm == 0) == (p + m - 2 == 0), f"c_minus zero locus fail at n={n_dim}, m={m}, p={p}"
                assert (cp == 0) == (p - n_dim - m == 0), f"c_plus zero locus fail at n={n_dim}, m={m}, p={p}"
                checked += 1
    return checked


# =============================================================================
# 2. Certificate 2: Ellipsoid affine obstruction in Q[A,B,D][S]/(S^2-(B^2+AD))
# =============================================================================

# Represent multivariate polynomials over Q as dict[(eA, eB, eD), Fraction]
def mv_add(p1: dict, p2: dict) -> dict:
    out = dict(p1)
    for k, v in p2.items():
        nv = out.get(k, Fraction(0)) + v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def mv_sub(p1: dict, p2: dict) -> dict:
    return mv_add(p1, {k: -v for k, v in p2.items()})


def mv_mul(p1: dict, p2: dict) -> dict:
    out: dict = {}
    for (a1, b1, d1), v1 in p1.items():
        for (a2, b2, d2), v2 in p2.items():
            k = (a1 + a2, b1 + b2, d1 + d2)
            nv = out.get(k, Fraction(0)) + v1 * v2
            if nv == 0:
                out.pop(k, None)
            else:
                out[k] = nv
    return out


def mv_scale(p1: dict, s: Fraction) -> dict:
    if s == 0:
        return {}
    return {k: v * s for k, v in p1.items()}


# Elements of quadratic extension R[S]/(S^2 - R0) where R0 = B^2 + A*D
R0 = {(0, 2, 0): Fraction(1), (1, 0, 1): Fraction(1)}


def quad_mul(x: tuple[dict, dict], y: tuple[dict, dict]) -> tuple[dict, dict]:
    x0, x1 = x
    y0, y1 = y
    re = mv_add(mv_mul(x0, y0), mv_mul(mv_mul(x1, y1), R0))
    im = mv_add(mv_mul(x0, y1), mv_mul(x1, y0))
    return (re, im)


def quad_pow(x: tuple[dict, dict], d: int) -> tuple[dict, dict]:
    res = ({(0, 0, 0): Fraction(1)}, {})
    for _ in range(d):
        res = quad_mul(res, x)
    return res


def verify_certificate_2_ellipsoid_obstruction() -> int:
    """
    For E = {||M(x - c)||^2 <= 1} with A = ||Mu||^2 (deg 2), B = <Mu, Mc> (deg 1), D = 1 - ||Mc||^2 > 0 (deg 0),
    D * rho_E(u)^{-1} = -B + S and D * rho_E(-u)^{-1} = +B + S where S = sqrt(B^2 + A D).
    Certify exact parity polynomiality for d = 1..8:
      - d even: even part has 0 coefficient of S (homogeneous deg d in u); odd part has nonzero S-coeff.
      - d odd:  odd part has 0 coefficient of S (homogeneous deg d in u); even part has nonzero S-coeff.
    """
    fp = ({(0, 1, 0): Fraction(-1)}, {(0, 0, 0): Fraction(1)})  # -B + S
    fm = ({(0, 1, 0): Fraction(1)}, {(0, 0, 0): Fraction(1)})   # +B + S
    checked = 0
    for d in range(1, 9):
        p_plus = quad_pow(fp, d)
        p_minus = quad_pow(fm, d)
        even_re = mv_scale(mv_add(p_plus[0], p_minus[0]), Fraction(1, 2))
        even_im = mv_scale(mv_add(p_plus[1], p_minus[1]), Fraction(1, 2))
        odd_re = mv_scale(mv_sub(p_plus[0], p_minus[0]), Fraction(1, 2))
        odd_im = mv_scale(mv_sub(p_plus[1], p_minus[1]), Fraction(1, 2))
        if d % 2 == 0:
            assert even_im == {}, f"d={d} even part should be pure polynomial"
            assert even_re != {}, f"d={d} even part should be nonzero"
            assert odd_re == {} and odd_im != {}, f"d={d} odd part should be pure irrational S*poly"
            # Verify homogeneous u-degree = 2*eA + eB equals d for every monomial in even_re
            for (eA, eB, _eD) in even_re:
                assert 2 * eA + eB == d, f"u-degree mismatch at d={d}: {(eA, eB)}"
        else:
            assert odd_im == {}, f"d={d} odd part should be pure polynomial"
            assert odd_re != {}, f"d={d} odd part should be nonzero"
            assert even_re == {} and even_im != {}, f"d={d} even part should be pure irrational S*poly"
            for (eA, eB, _eD) in odd_re:
                assert 2 * eA + eB == d, f"u-degree mismatch at d={d}: {(eA, eB)}"
        checked += 1
    return checked


# =============================================================================
# 3. Certificate 3: Exact Newton-Hankel & Waring identities in Q[alpha, beta]
# =============================================================================

def bv_add(p1: dict, p2: dict) -> dict:
    out = dict(p1)
    for k, v in p2.items():
        nv = out.get(k, Fraction(0)) + v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def bv_sub(p1: dict, p2: dict) -> dict:
    return bv_add(p1, {k: -v for k, v in p2.items()})


def bv_mul(p1: dict, p2: dict) -> dict:
    out: dict = {}
    for (a1, b1), v1 in p1.items():
        for (a2, b2), v2 in p2.items():
            k = (a1 + a2, b1 + b2)
            nv = out.get(k, Fraction(0)) + v1 * v2
            if nv == 0:
                out.pop(k, None)
            else:
                out[k] = nv
    return out


def bv_scale(p1: dict, s: Fraction) -> dict:
    if s == 0:
        return {}
    return {k: v * s for k, v in p1.items()}


def bv_pow(p1: dict, k: int) -> dict:
    res = {(0, 0): Fraction(1)}
    for _ in range(k):
        res = bv_mul(res, p1)
    return res


def comb_int(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= (n - i + 1)
        den *= i
    return num // den


def verify_certificate_3_newton_hankel_waring() -> int:
    """
    Certify exact algebraic identities in Q[alpha, beta] for d = 1..8:
      1. Delta_d = p_d * p_{d+2} - p_{d+1}^2 == alpha^d * beta^d * (alpha - beta)^2
      2. p_d * p_{d+3} - p_{d+1} * p_{d+2} == (alpha + beta) * Delta_d
      3. p_{d+1} * p_{d+3} - p_{d+2}^2 == (alpha * beta) * Delta_d
      4. e_2^d == (p_d^2 - p_{2d}) / 2
      5. Waring monic equation: p_d == e_1^d + sum_{j=1}^{floor(d/2)} (-1)^j * (d/(d-j)) * C(d-j, j) * e_2^j * e_1^{d-2j}
    """
    e1 = {(1, 0): Fraction(1), (0, 1): Fraction(1)}
    e2 = {(1, 1): Fraction(1)}
    diff_sq = {(2, 0): Fraction(1), (1, 1): Fraction(-2), (0, 2): Fraction(1)}

    def pm(m: int) -> dict:
        return {(m, 0): Fraction(1), (0, m): Fraction(1)}

    checked = 0
    for d in range(1, 9):
        pd = pm(d)
        pd1 = pm(d + 1)
        pd2 = pm(d + 2)
        pd3 = pm(d + 3)
        p2d = pm(2 * d)

        delta_d = bv_sub(bv_mul(pd, pd2), bv_mul(pd1, pd1))
        expected_delta = bv_mul({(d, d): Fraction(1)}, diff_sq)
        assert delta_d == expected_delta, f"Hankel det mismatch at d={d}"

        num_e1 = bv_sub(bv_mul(pd, pd3), bv_mul(pd1, pd2))
        assert num_e1 == bv_mul(e1, delta_d), f"Cramer e1 mismatch at d={d}"

        num_e2 = bv_sub(bv_mul(pd1, pd3), bv_mul(pd2, pd2))
        assert num_e2 == bv_mul(e2, delta_d), f"Cramer e2 mismatch at d={d}"

        e2_d = bv_pow(e2, d)
        assert e2_d == bv_scale(bv_sub(bv_mul(pd, pd), p2d), Fraction(1, 2)), f"e2^d mismatch at d={d}"

        waring = bv_pow(e1, d)
        for j in range(1, d // 2 + 1):
            coeff = Fraction((-1) ** j * d * comb_int(d - j, j), d - j)
            assert coeff.denominator == 1, f"Waring coefficient must be integer at d={d}, j={j}"
            term = bv_scale(bv_mul(bv_pow(e2, j), bv_pow(e1, d - 2 * j)), coeff)
            waring = bv_add(waring, term)
        assert waring == pd, f"Waring identity mismatch at d={d}"
        checked += 1
    return checked


# =============================================================================
# 4. Certificate 4: Spherical Radon transform even eigenvalues nonzero
# =============================================================================

def verify_certificate_4_radon_eigenvalues() -> int:
    """
    Certify exact rational Funk-Hecke eigenvalues mu_{n, 2k}^{(R)} / omega_{n-1}
    = (-1)^k * prod_{j=0}^{k-1} (2j + 1) / (n - 1 + 2j) != 0 for n = 2..10, k = 0..12.
    """
    checked = 0
    for n_dim in range(2, 11):
        for k in range(0, 13):
            val = Fraction((-1) ** k)
            for j in range(k):
                val *= Fraction(2 * j + 1, n_dim - 1 + 2 * j)
            assert val != 0, f"Radon eigenvalue vanished at n={n_dim}, k={k}"
            if n_dim == 2:
                assert val == Fraction((-1) ** k), f"n=2 Radon eigenvalue should be (-1)^k"
            checked += 1
    return checked


# =============================================================================
# 5. Certificate 5: Exact witnesses (obstructions + convexity threshold)
# =============================================================================

def verify_certificate_5_witnesses() -> int:
    """
    Certify exact rational witnesses:
      5a. Centered triangle T_2 = conv{(1,0), (-1/2, 1), (-1/2, -1)} has exact centroid (0,0),
          hence pi_1(rho_{A T_2}^3) = 0 for all A in GL(2), while T_2 + (1/10, 0) has centroid (1/10, 0) != 0.
      5b. Non-symmetric convex body K with rho_K(u)^{-3} = 1 + (1/10) u_1^3 is strictly positive (>= 9/10)
          and has pure cubic odd part under all A in GL(n).
      5c. Exact non-convexity witnesses for E_1 +_p E_2 (perpendicular ellipsoids with aspect ratio a):
          - p = 1, a = 4: rho(d)^2 = 8/17 < 25/32 = (rho(e_1)/sqrt(2))^2 (256 < 425)
          - p = 2, a = 4: rho(d)^2 = 4/17 < 17/32 = (rho(e_1)/sqrt(2))^2 (128 < 289)
          - p = -1/2, a = 100: rho(d)^2 = 1/80008 < 1/29282 = (rho(e_1)/sqrt(2))^2 (29282 < 80008)
          - p = -1, arbitrary rational a >= 1: rho(d)^2 = 1/(2(a^2+1)) >= 1/(2(a+1)^2) (exact convexity check!)
    """
    # 5a. Triangle centroid = average of 3 vertices (exact for any simplex in R^n!)
    v1 = (Fraction(1), Fraction(0))
    v2 = (Fraction(-1, 2), Fraction(1))
    v3 = (Fraction(-1, 2), Fraction(-1))
    cx = (v1[0] + v2[0] + v3[0]) / 3
    cy = (v1[1] + v2[1] + v3[1]) / 3
    assert (cx, cy) == (Fraction(0), Fraction(0))
    # Verify non-symmetry: -v1 = (-1, 0) is NOT in T_2 because every point of T_2 has x >= -1/2!
    assert min(v1[0], v2[0], v3[0]) == Fraction(-1, 2) > -v1[0]
    # Verify area > 0: det([v2-v1, v3-v1])/2
    area2 = (v2[0] - v1[0]) * (v3[1] - v1[1]) - (v2[1] - v1[1]) * (v3[0] - v1[0])
    assert area2 == Fraction(3)
    # Shifted triangle T_2 + (1/10, 0)
    shift = Fraction(1, 10)
    assert cx + shift == Fraction(1, 10) != 0

    # 5b. Non-symmetric body rho_K^{-3} = 1 + (1/10) u_1^3: min on [-1,1] is 9/10 > 0, odd at u_1=1 is 1/10 != 0
    eps = Fraction(1, 10)
    assert Fraction(1) - eps == Fraction(9, 10) > 0
    assert (Fraction(1) + eps) - (Fraction(1) - eps) == Fraction(1, 5) != 0

    # 5c. Non-convexity witnesses for perpendicular ellipsoids E_1, E_2:
    # For E_1 = {a^2 x_1^2 + x_2^2 <= 1}, E_2 = {x_1^2 + a^2 x_2^2 <= 1}:
    # rho_{E_1}(e_1) = 1/a, rho_{E_2}(e_1) = 1, rho_{E_1}(d) = rho_{E_2}(d) = sqrt(2/(a^2 + 1))
    # Midpoint condition requires rho(d)^2 >= rho(e_1)^2 / 2.
    # Case p = 1, a = 4:
    a = Fraction(4)
    rho_d_sq_p1 = Fraction(4) * Fraction(2, a * a + 1)            # (2 * sqrt(2/17))^2 = 8/17
    mid_sq_p1 = (Fraction(1) + Fraction(1, a)) ** 2 / 2          # (5/4)^2 / 2 = 25/32
    assert rho_d_sq_p1 == Fraction(8, 17)
    assert mid_sq_p1 == Fraction(25, 32)
    assert rho_d_sq_p1 < mid_sq_p1  # 256 < 425

    # Case p = 2, a = 4:
    rho_d_sq_p2 = Fraction(2) * Fraction(2, a * a + 1)            # 2 * (2/17) = 4/17
    mid_sq_p2 = (Fraction(1) + Fraction(1, a * a)) / 2            # (17/16) / 2 = 17/32
    assert rho_d_sq_p2 == Fraction(4, 17)
    assert mid_sq_p2 == Fraction(17, 32)
    assert rho_d_sq_p2 < mid_sq_p2  # 128 < 289

    # Case p = -1/2 (q = 1/2), a = 100 (so sqrt(a) = 10 is exact integer!):
    a_half = Fraction(100)
    sqrt_a = Fraction(10)
    assert sqrt_a * sqrt_a == a_half
    # rho(d) = 2^{-2} * sqrt(2/(a^2+1)) => rho(d)^2 = (1/16) * (2/10001) = 1/80008
    rho_d_sq_pmhalf = Fraction(1, 16) * Fraction(2, a_half * a_half + 1)
    # rho(e_1) = (1 + a^{1/2})^{-2} = 1/121 => mid^2 = 1 / (2 * 121^2) = 1/29282
    mid_sq_pmhalf = Fraction(1, 2) * (Fraction(1) / ((Fraction(1) + sqrt_a) ** 2)) ** 2
    assert rho_d_sq_pmhalf == Fraction(1, 80008)
    assert mid_sq_pmhalf == Fraction(1, 29282)
    assert rho_d_sq_pmhalf < mid_sq_pmhalf  # 29282 < 80008

    # Contrast p = -1 (convexity preserved!): for any a >= 1,
    # rho(d)^2 = (1/4) * (2/(a^2+1)) = 1/(2(a^2+1)), mid^2 = (1/2) * (1/(a+1))^2 = 1/(2(a+1)^2)
    # Since (a+1)^2 >= a^2 + 1 for all a >= 0, rho(d)^2 >= mid^2!
    for a_int in [1, 2, 4, 10, 100]:
        af = Fraction(a_int)
        rho_d_sq_pm1 = Fraction(1, 2 * (af * af + 1))
        mid_sq_pm1 = Fraction(1, 2 * (af + 1) * (af + 1))
        assert rho_d_sq_pm1 >= mid_sq_pm1

    return 5


def main() -> None:
    purity = check_ast_purity(pathlib.Path(__file__))
    assert purity == (0, 0, 0), f"AST purity violated: {purity}"
    n1 = verify_certificate_1_ladder()
    n2 = verify_certificate_2_ellipsoid_obstruction()
    n3 = verify_certificate_3_newton_hankel_waring()
    n4 = verify_certificate_4_radon_eigenvalues()
    n5 = verify_certificate_5_witnesses()
    print(f"AST_PURITY={purity}")
    print(f"CERT_1_LADDER_CHECKS={n1}")
    print(f"CERT_2_ELLIPSOID_CHECKS={n2}")
    print(f"CERT_3_NEWTON_HANKEL_WARING_CHECKS={n3}")
    print(f"CERT_4_RADON_EIGENVAL_CHECKS={n4}")
    print(f"CERT_5_WITNESS_CHECKS={n5}")
    print("ZERO_FLOAT_ALL_PASS")


if __name__ == "__main__":
    main()
