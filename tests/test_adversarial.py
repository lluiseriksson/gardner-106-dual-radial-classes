"""
Adversarial pytest suite (-W error) for the dual Schneider-Schuster density
theorem (Gardner AIM 2006 Problem 1.06).
"""

import pathlib
import sys
from fractions import Fraction

import pytest

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verify"))

import verify_zero_float as vzf  # noqa: E402


def test_ast_purity_gate_passes_and_catches_float():
    assert vzf.check_ast_purity(ROOT / "verify" / "verify_zero_float.py") == (0, 0, 0)
    # Adversarial negative control: hp_check.py imports mpmath so purity must flag it
    fl, fc, bi = vzf.check_ast_purity(ROOT / "verify" / "hp_check.py")
    assert bi >= 1


def test_ladder_certificates_and_adversarial_mutation():
    assert vzf.verify_certificate_1_ladder() == 918
    # Adversarial negative control: mutating c_minus by +1/1000 breaks the Q[x] identity
    x2 = [Fraction(0), Fraction(0), Fraction(1)]
    x_minus_x3 = [Fraction(0), Fraction(1), Fraction(0), Fraction(-1)]
    n_dim, m, p = 3, 4, Fraction(1)
    pm = vzf.gegenbauer_poly(n_dim, m)
    pm_minus = vzf.gegenbauer_poly(n_dim, m - 2)
    pm_plus = vzf.gegenbauer_poly(n_dim, m + 2)
    lhs = vzf.poly_add(
        vzf.poly_add(pm, vzf.poly_scale(vzf.poly_mul(x2, pm), p - n_dim)),
        vzf.poly_mul(x_minus_x3, vzf.poly_diff(pm)),
    )
    cm, c0, cp = vzf.ladder_coeffs(n_dim, m, p)
    mutated_rhs = vzf.poly_add(
        vzf.poly_add(vzf.poly_scale(pm_minus, cm + Fraction(1, 1000)), vzf.poly_scale(pm, c0)),
        vzf.poly_scale(pm_plus, cp),
    )
    assert lhs != mutated_rhs


def test_critical_exponent_zero_loci_and_nonvanishing_p1():
    # At p = 1, upward step NEVER vanishes for any n >= 2, m >= 0; downward vanishes ONLY at m = 1
    for n_dim in range(2, 10):
        for m in range(0, 12):
            cm, _c0, cp = vzf.ladder_coeffs(n_dim, m, Fraction(1))
            assert cp != 0
            if m >= 2:
                assert cm != 0
    # At p = -2k, downward vanishes precisely at m = 2k + 2
    for k in range(1, 5):
        p = Fraction(-2 * k)
        for n_dim in [2, 3, 4, 5]:
            cm_hit, _, _ = vzf.ladder_coeffs(n_dim, 2 * k + 2, p)
            assert cm_hit == 0
            cm_miss, _, _ = vzf.ladder_coeffs(n_dim, 2 * k + 4, p)
            assert cm_miss != 0
    # At p = n + 2k + 1, upward vanishes precisely at m = 2k + 1
    for n_dim in [2, 3, 4, 5]:
        for k in range(0, 4):
            p = Fraction(n_dim + 2 * k + 1)
            _, _, cp_hit = vzf.ladder_coeffs(n_dim, 2 * k + 1, p)
            assert cp_hit == 0
            _, _, cp_miss = vzf.ladder_coeffs(n_dim, 2 * k + 3, p)
            assert cp_miss != 0


def test_ellipsoid_obstruction_and_non_ellipsoid_contrast():
    assert vzf.verify_certificate_2_ellipsoid_obstruction() == 8
    # Adversarial negative control: flipping sign of one component breaks pure polynomiality at d=2
    fp = ({(0, 1, 0): Fraction(-1)}, {(0, 0, 0): Fraction(1)})
    fm_bad = ({(0, 1, 0): Fraction(2)}, {(0, 0, 0): Fraction(1)})
    p_plus = vzf.quad_pow(fp, 2)
    p_minus_bad = vzf.quad_pow(fm_bad, 2)
    even_im = vzf.mv_add(p_plus[1], p_minus_bad[1])
    assert even_im != {}


def test_newton_hankel_and_waring_identities_and_negative_control():
    assert vzf.verify_certificate_3_newton_hankel_waring() == 8
    # Adversarial negative control: wrong sign in Cramer's rule fails
    pd = {(2, 0): Fraction(1), (0, 2): Fraction(1)}
    pd1 = {(3, 0): Fraction(1), (0, 3): Fraction(1)}
    pd2 = {(4, 0): Fraction(1), (0, 4): Fraction(1)}
    pd3 = {(5, 0): Fraction(1), (0, 5): Fraction(1)}
    e1 = {(1, 0): Fraction(1), (0, 1): Fraction(1)}
    delta = vzf.bv_sub(vzf.bv_mul(pd, pd2), vzf.bv_mul(pd1, pd1))
    wrong_num_e1 = vzf.bv_sub(vzf.bv_mul(pd1, pd2), vzf.bv_mul(pd, pd3))  # negated!
    assert wrong_num_e1 != vzf.bv_mul(e1, delta)


def test_radon_eigenvalues_nonvanishing():
    assert vzf.verify_certificate_4_radon_eigenvalues() == 117


def test_witnesses_and_convexity_threshold():
    assert vzf.verify_certificate_5_witnesses() == 5
    # Verify exact threshold at p = -1: (a+1)^2 - (a^2 + 1) = 2a > 0 for all a > 0
    for a_int in [1, 2, 3, 5, 10, 100]:
        a = Fraction(a_int)
        assert (a + 1) ** 2 - (a ** 2 + 1) == 2 * a > 0


def test_high_precision_suite_passes():
    import hp_check

    hp_check.main()
