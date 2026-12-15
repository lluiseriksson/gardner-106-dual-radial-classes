"""
50-digit high-precision mpmath verification suite for the dual Schneider-Schuster
density theorem (Gardner AIM 2006 Problem 1.06).
"""

import mpmath as mp

mp.mp.dps = 50


def verify_change_of_variables_and_lie_derivative_n2() -> None:
    """
    In n = 2, let K be a smooth non-symmetric star body rho_K(t) = 1 + 0.15*cos(t) + 0.08*cos(2t) + 0.05*cos(3t).
    Verify to 40+ digits:
      1. Spherical change-of-variables formula:
         int_0^{2pi} rho_{A(lam)K}(phi)^p cos(m phi) dphi
         = lam * int_0^{2pi} rho_K(psi)^p * T_m(lam cos psi / sqrt(lam^2 cos^2 psi + sin^2 psi))
                                         / (lam^2 cos^2 psi + sin^2 psi)^((2 - p)/2) dpsi
      2. Exact Lie derivative at lam = 1 matches c_- I_{m-2} + c_0 I_m + c_+ I_{m+2}.
    """
    def rho_K(psi):
        return (
            mp.mpf("1")
            + mp.mpf("0.15") * mp.cos(psi)
            + mp.mpf("0.08") * mp.cos(2 * psi)
            + mp.mpf("0.05") * mp.cos(3 * psi)
        )

    def rho_AK(lam, phi):
        # A(lam) = diag(lam, 1) => A^{-1}(cos phi, sin phi) = (cos phi / lam, sin phi)
        vx = mp.cos(phi) / lam
        vy = mp.sin(phi)
        r = mp.sqrt(vx * vx + vy * vy)
        psi = mp.atan2(vy, vx)
        return rho_K(psi) / r

    N = 128  # spectral trapezoidal rule on periodic smooth integrand converges exponentially!
    h = 2 * mp.pi / N
    pts = [k * h for k in range(N)]

    def direct_int(lam, m, p):
        return h * sum((rho_AK(lam, phi) ** p) * mp.cos(m * phi) for phi in pts)

    def cov_int(lam, m, p):
        tot = mp.mpf("0")
        for psi in pts:
            c = mp.cos(psi)
            s = mp.sin(psi)
            norm = mp.sqrt((lam * c) ** 2 + s * s)
            phi = mp.atan2(s, lam * c)
            tot += (rho_K(psi) ** p) * mp.cos(m * phi) * (norm ** (p - 2))
        return lam * h * tot

    lam_test = mp.mpf("1.23")
    for p_str in ["-3", "-2", "-1", "-0.5", "0.5", "1", "2", "3", "4"]:
        p = mp.mpf(p_str)
        for m in [0, 1, 2, 3, 4]:
            v1 = direct_int(lam_test, m, p)
            v2 = cov_int(lam_test, m, p)
            assert abs(v1 - v2) < mp.mpf("1e-35"), f"CoV mismatch n=2 p={p_str} m={m}: {abs(v1-v2)}"

        # Check Lie derivative at lam = 1 using central 4th-order finite difference with eps = 1e-8
        # or exact differentiation under the integral sign via complex step!
        # Use complex step Im(cov_int(1 + i*eps)) / eps with eps = 1e-22 (gives ~44 digits exact!)
        eps = mp.mpf("1e-22")
        I_vals = {k: cov_int(mp.mpf("1"), k, p) for k in range(0, 7)}
        for m in [0, 1, 2, 3, 4]:
            # Analytic complex-step derivative of cov_int(lam, m, p) at lam = 1:
            z = mp.mpc(1, eps)
            tot = mp.mpc(0)
            for psi in pts:
                c = mp.cos(psi)
                s = mp.sin(psi)
                nsq = (z * c) ** 2 + s * s
                # cos(m * phi) = T_m(z*c / sqrt(nsq))
                x_arg = (z * c) / mp.sqrt(nsq)
                tm = mp.chebyt(m, x_arg)
                tot += (rho_K(psi) ** p) * tm * (nsq ** ((p - 2) / 2))
            deriv = mp.im(z * h * tot) / eps
            if m == 0:
                rhs = (p / 2) * I_vals[0] + ((p - 2) / 2) * I_vals[2]
            elif m == 1:
                rhs = ((3 * p - 1) / 4) * I_vals[1] + ((p - 3) / 4) * I_vals[3]
            else:
                rhs = ((p + m - 2) / 4) * I_vals[m - 2] + (p / 2) * I_vals[m] + ((p - 2 - m) / 4) * I_vals[m + 2]
            assert abs(deriv - rhs) < mp.mpf("1e-35"), f"Lie deriv mismatch n=2 p={p_str} m={m}: {abs(deriv-rhs)}"


def verify_change_of_variables_and_lie_derivative_n3() -> None:
    """
    In n = 3, take a smooth non-symmetric star body of revolution around x_1:
      rho_K(x) = 1 + 0.12*x + 0.07*P_2(x) + 0.04*P_3(x)  (x = v_1 in [-1, 1]).
    Verify to 35+ digits both the spherical change of variables and the Legendre Lie derivative
    for A(lam) = diag(lam, 1, 1) across p in {-3, -2, -1, 1, 2, 4}.
    """
    def rho_K(x):
        p2 = (3 * x * x - 1) / 2
        p3 = (5 * x ** 3 - 3 * x) / 2
        return mp.mpf("1") + mp.mpf("0.12") * x + mp.mpf("0.07") * p2 + mp.mpf("0.04") * p3

    # Gauss-Legendre nodes/weights on [-1, 1] via mp.quad (or explicit high-order GL)
    # Using mpmath's built-in gauss-legendre quadrature nodes for speed & 45-digit precision!
    M = 48
    # Compute GL nodes on [-1, 1] using legendre roots
    # Simpler: use mp.quad with degree 50, or tanh-sinh / gauss-legendre from mp.quadgl
    def cov_int_n3(z, m, p):
        def f(x):
            nsq = (z * x) ** 2 + (1 - x * x)
            arg = (z * x) / mp.sqrt(nsq)
            return (rho_K(x) ** p) * mp.legendre(m, arg) * (nsq ** ((p - 3) / 2))
        return 2 * mp.pi * z * mp.quad(f, [-1, 1])

    def direct_int_n3(lam, m, p):
        def f(u):
            # A^{-1}(u, sqrt(1-u^2), 0) = (u/lam, sqrt(1-u^2), 0)
            r = mp.sqrt((u / lam) ** 2 + (1 - u * u))
            x = (u / lam) / r
            return ((rho_K(x) / r) ** p) * mp.legendre(m, u)
        return 2 * mp.pi * mp.quad(f, [-1, 1])

    lam_test = mp.mpf("1.17")
    eps = mp.mpf("1e-22")
    for p_str in ["-3", "-2", "-1", "1", "2", "4"]:
        p = mp.mpf(p_str)
        # CoV check at m = 1, 2, 3
        for m in [1, 2, 3]:
            v1 = direct_int_n3(lam_test, m, p)
            v2 = cov_int_n3(lam_test, m, p)
            assert abs(v1 - v2) < mp.mpf("1e-35"), f"CoV mismatch n=3 p={p_str} m={m}: {abs(v1-v2)}"

        I_vals = {k: cov_int_n3(mp.mpf("1"), k, p) for k in range(0, 6)}
        for m in [0, 1, 2, 3]:
            deriv = mp.im(cov_int_n3(mp.mpc(1, eps), m, p)) / eps
            if m == 0:
                rhs = (p / 3) * I_vals[0] + (2 * (p - 3) / 3) * I_vals[2]
            elif m == 1:
                rhs = ((3 * p - 2) / 5) * I_vals[1] + (2 * (p - 4) / 5) * I_vals[3]
            else:
                cm = (p + m - 2) * mp.mpf(m * (m - 1)) / mp.mpf((2 * m - 1) * (2 * m + 1))
                cp = (p - 3 - m) * mp.mpf((m + 1) * (m + 2)) / mp.mpf((2 * m + 3) * (2 * m + 1))
                c0 = (
                    mp.mpf(2 * m * m - 1) * p + mp.mpf(2 * m * m - 3 * m - 3) * 0
                )
                # Use exact formula from Theorem 2:
                c0 = (
                    -3 * m * m + 2 * m * m * p + 2 * m * m
                    - 9 * m + 6 * m * p + 12 * m
                    - 4 * m * p - 4 * m + 3 * p - 4 * p
                ) / mp.mpf((2 * m + 3) * (2 * m - 1))
                rhs = cm * I_vals[m - 2] + c0 * I_vals[m] + cp * I_vals[m + 2]
            assert abs(deriv - rhs) < mp.mpf("1e-35"), f"Lie deriv mismatch n=3 p={p_str} m={m}: {abs(deriv-rhs)}"


def verify_shifted_b4_vs_ellipsoid_and_triangle() -> None:
    """
    1. Shifted ellipsoid E = B_2^2 + (0.2, 0) at p = -4: pi_6(rho_E^{-4}) == 0 (< 1e-42),
       while shifted B_4^2 + (0.2, 0) at p = -4 has |pi_6(rho_{B_4^2+t}^{-4})| > 1e-3!
    2. Centered triangle T_2 at p = 3 (n+1 = 3): pi_1(rho_{A T_2}^3) == 0 (< 1e-42),
       while shifted T_2 + (0.1, 0) has |pi_1| > 0.1!
    """
    t = mp.mpf("0.2")
    N = 256
    h = 2 * mp.pi / N
    pts = [k * h for k in range(N)]

    # Shifted unit disk (x - t)^2 + y^2 = 1 => rho(theta) = t cos + sqrt(1 - t^2 sin^2)
    def rho_shifted_disk(th):
        return t * mp.cos(th) + mp.sqrt(1 - (t * mp.sin(th)) ** 2)

    c6_disk = h * sum((rho_shifted_disk(th) ** (-4)) * mp.cos(6 * th) for th in pts)
    assert abs(c6_disk) < mp.mpf("1e-42"), f"Shifted disk deg-6 coeff should vanish: {c6_disk}"

    # Shifted B_4^2: (r cos th - t)^4 + (r sin th)^4 = 1, solve for r > 0 by Newton's method
    def rho_shifted_b4(th):
        c, s = mp.cos(th), mp.sin(th)
        r = mp.mpf("1")
        for _ in range(30):
            u = r * c - t
            v = r * s
            val = u ** 4 + v ** 4 - 1
            dval = 4 * (u ** 3) * c + 4 * (v ** 3) * s
            r -= val / dval
        return r

    c6_b4 = h * sum((rho_shifted_b4(th) ** (-4)) * mp.cos(6 * th) for th in pts)
    assert abs(c6_b4) > mp.mpf("1e-3"), f"Shifted B_4^2 deg-6 coeff should be nonzero: {c6_b4}"

    # Centered triangle T_2 = conv{(1,0), (-1/2, 1), (-1/2, -1)} under A = [[2, 0.3], [0, 0.7]]
    # Edges of T_2:
    #   e1: x >= -1/2  => -2x <= 1
    #   e2: 2x + 3y <= 2 (connects (1,0) and (-1/2,1): 2(1)+0=2, 2(-1/2)+3(1)=2)
    #   e3: 2x - 3y <= 2 (connects (1,0) and (-1/2,-1))
    # Verify exact polar integral int_{S^1} u * rho_{A(T_2+shift)}(u)^3 du = 3 * |det A| * area(T_2) * A(centroid)!
    A = mp.matrix([[mp.mpf("2"), mp.mpf("0.3")], [mp.mpf("0"), mp.mpf("0.7")]])
    Ainv = A ** (-1)
    detA = mp.det(A)
    area_T2 = mp.mpf("3") / 2  # base 2 along x=-1/2, height 3/2 => area = 3/2!

    def rho_tri_shifted(th, sx):
        # point r*u in A(T_2 + (sx,0)) <=> A^{-1}(r*u) - (sx,0) in T_2
        ux, uy = mp.cos(th), mp.sin(th)
        wx = Ainv[0, 0] * ux + Ainv[0, 1] * uy
        wy = Ainv[1, 0] * ux + Ainv[1, 1] * uy
        # Constraints on (r*wx - sx, r*wy) in T_2:
        # 1) -2(r*wx - sx) <= 1  => r*(-2*wx) <= 1 - 2*sx
        # 2) 2(r*wx - sx) + 3*(r*wy) <= 2 => r*(2*wx + 3*wy) <= 2 + 2*sx
        # 3) 2(r*wx - sx) - 3*(r*wy) <= 2 => r*(2*wx - 3*wy) <= 2 + 2*sx
        r_max = mp.mpf("1e50")
        for lhs, rhs in [
            (-2 * wx, 1 - 2 * sx),
            (2 * wx + 3 * wy, 2 + 2 * sx),
            (2 * wx - 3 * wy, 2 + 2 * sx),
        ]:
            if lhs > 0:
                cand = rhs / lhs
                if cand < r_max:
                    r_max = cand
        return r_max

    # Compute exact integral by splitting at the 3 vertex angles of A(T_2 + (sx, 0))!
    verts = [(mp.mpf("1"), mp.mpf("0")), (mp.mpf("-0.5"), mp.mpf("1")), (mp.mpf("-0.5"), mp.mpf("-1"))]
    for sx_str, expected_cx in [("0", mp.mpf("0")), ("0.1", mp.mpf("0.1"))]:
        sx = mp.mpf(sx_str)
        angs = []
        for vx, vy in verts:
            tx = A[0, 0] * (vx + sx) + A[0, 1] * vy
            ty = A[1, 0] * (vx + sx) + A[1, 1] * vy
            a = mp.atan2(ty, tx)
            if a < 0:
                a += 2 * mp.pi
            angs.append(a)
        angs.sort()
        segs = [(angs[0], angs[1]), (angs[1], angs[2]), (angs[2], angs[0] + 2 * mp.pi)]
        int_x = sum(mp.quad(lambda th: mp.cos(th) * (rho_tri_shifted(th, sx) ** 3), [a, b]) for a, b in segs)
        int_y = sum(mp.quad(lambda th: mp.sin(th) * (rho_tri_shifted(th, sx) ** 3), [a, b]) for a, b in segs)
        exp_x = 3 * detA * area_T2 * (A[0, 0] * expected_cx)
        exp_y = 3 * detA * area_T2 * (A[1, 0] * expected_cx)
        assert abs(int_x - exp_x) < mp.mpf("1e-40"), f"Triangle moment x mismatch sx={sx_str}: {abs(int_x-exp_x)}"
        assert abs(int_y - exp_y) < mp.mpf("1e-40"), f"Triangle moment y mismatch sx={sx_str}: {abs(int_y-exp_y)}"
        if sx == 0:
            assert abs(int_x) < mp.mpf("1e-40") and abs(int_y) < mp.mpf("1e-40")
        else:
            assert abs(int_x) > mp.mpf("0.5")


def main() -> None:
    verify_change_of_variables_and_lie_derivative_n2()
    verify_change_of_variables_and_lie_derivative_n3()
    verify_shifted_b4_vs_ellipsoid_and_triangle()
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
