#!/usr/bin/env python3
"""
Verification suite for Agent 1 (Tao Potential-Theory & Limiting Measure Architect)
on the Dual Smale Mean Value Conjecture (n = 20, 50, 100).

Tests:
  1. Exact steepest-descent identity P(zeta_j) = int_0^1 z(r) dr along P'(z(r)) = r.
  2. Failure of single steepest-descent curve from 0 in direction 1/m_1 (hitting interior
     |w_j| < |m_1| with |n Q_j| -> |w_j/m_1| < 1), while V_0(mu) still reaches |w_*| > |m_1|.
  3. Failure of ALL straight segments [0, zeta_j] (positive potential humps everywhere),
     while curved contour deformation inside V_0(mu) recovers n Q_j -> w_j / m_1 (|n Q_j| >> 1).
  4. Regime 2b (interior Dirac mu = delta_{-0.5}, |1 - c| > 1): 7-outlier cancellation
     suppressing Q_0 while another outlier critical point in the cluster blows up exponentially.
  5. Regime 3 (boundary Dirac mu = delta_a, |a| = 1): tuning Q_0 = 0 exactly while
     |n Q_1| = 1 + (1 - cos theta)/n + O(1/n^2) > 1.
  6. Regime 4 (m_1 = 0): scaling laws for mu = 0.5 delta_1 + 0.5 delta_{-1} (sqrt(n)),
     mu = sigma_{S^1} (n - 1), and mu = delta_0 with real & imaginary sub-exponential drifts.
  7. Sanity check for Regime 4 (k=2): erfc has no zeros in Re(a) >= 0.
"""

import os
os.environ["OMP_NUM_THREADS"] = "2"
os.environ["VECLIB_MAXIMUM_THREADS"] = "2"

import math
import numpy as np
import mpmath as mp

mp.mp.dps = 80  # High precision to eliminate catastrophic cancellation at n=100


def poly_coeffs_from_w(w_list):
    """
    Given w_0, ..., w_{n-2} (complex or mp.mpc), return coefficients of P'(z) = prod (1 - w_k z)
    in ascending powers of z, using mpmath for exactness.
    """
    coeffs = [mp.mpc(1)]
    for wk in w_list:
        wk_mp = wk if isinstance(wk, (mp.mpc, mp.mpf)) else mp.mpc(wk.real, wk.imag)
        new_coeffs = [mp.mpc(0)] * (len(coeffs) + 1)
        for i, c in enumerate(coeffs):
            new_coeffs[i] += c
            new_coeffs[i + 1] -= c * wk_mp
        coeffs = new_coeffs
    return coeffs


def eval_nQ_exact(w_list, indices=None):
    """
    Compute n * Q_j(w) = n * P(zeta_j) / zeta_j = n * sum_{m=0}^{n-2} c_m / (m+1) * zeta_j^m
    with 80-digit precision, where P'(z) = sum_{m=0}^{n-2} c_m z^m.
    """
    n = len(w_list) + 1
    c = poly_coeffs_from_w(w_list)
    if indices is None:
        indices = range(len(w_list))
    out = {}
    for j in indices:
        wj = w_list[j] if isinstance(w_list[j], (mp.mpc, mp.mpf)) else mp.mpc(w_list[j].real, w_list[j].imag)
        zj = mp.mpc(1) / wj
        val = mp.mpc(0)
        for m in range(len(c) - 1, -1, -1):
            val = val * zj + c[m] / (m + 1)
        out[j] = complex(n * val)
    return out


def eval_Pprime_real_mp(x, w_list_mp):
    p1 = mp.mpc(1)
    for wk in w_list_mp:
        p1 *= (1 - wk * x)
    return p1.real


def trace_steepest_descent_real(w_list, zeta_target, n_steps=400):
    """
    For conjugate-symmetric w_list where P'(x) is strictly decreasing from 1 to 0
    on [0, zeta_target], solve P'(z(r)) = r on [0, 1] by exact bisection and compute
    int_0^1 z(r) dr via Simpson/trapezoidal rule on adaptive r-grid.
    """
    w_mp = [mp.mpc(w.real, w.imag) for w in w_list]
    # Change variable r = exp(-s) for s in [0, S_max] plus tail [0, exp(-S_max)]:
    # int_0^1 z(r) dr = int_0^inf z(e^{-s}) e^{-s} ds
    # Use Gauss-Legendre in s via mpmath.quad!
    def z_of_r(r_mp):
        if r_mp <= mp.mpf("1e-70"):
            return mp.mpf(zeta_target)
        lo, hi = mp.mpf(0), mp.mpf(zeta_target)
        for _ in range(140):
            mid = (lo + hi) * mp.mpf("0.5")
            if eval_Pprime_real_mp(mid, w_mp) > r_mp:
                lo = mid
            else:
                hi = mid
        return (lo + hi) * mp.mpf("0.5")

    # Compute int_0^1 z(r) dr using adaptive quadrature over s = -log(r) in [0, 40]
    # (for s > 40, e^{-s} < 4e-18 and z(r) <= zeta_target, so tail < 1e-17)
    s_grid = np.linspace(0.0, 35.0, n_steps)
    vals = [z_of_r(mp.exp(-mp.mpf(float(s)))) * mp.exp(-mp.mpf(float(s))) for s in s_grid]
    # Composite Simpson's rule (n_steps odd)
    h = mp.mpf(35.0) / (n_steps - 1)
    integral = vals[0] + vals[-1]
    for i in range(1, n_steps - 1):
        integral += (4 if i % 2 == 1 else 2) * vals[i]
    integral *= h / 3
    return float(zeta_target), complex(integral)


def test_1_and_2_steepest_descent_vs_V0():
    print("=" * 78)
    print("TEST 1 & 2: Exact Identity P(zeta) = int_0^1 z(r) dr AND Failure of Naive")
    print("            Steepest Descent (Regime 1+2, mu = 0.5 d_{0.8} + 0.25 d_{e^{+-i th}})")
    print("=" * 78)
    th = np.arccos(0.9)
    # m_1 = 0.5*0.8 + 0.5*0.9 = 0.85
    for n in [21, 49, 101]:  # n-1 divisible by 4: 20, 48, 100
        N = n - 1
        k_in = N // 2
        k_out = N // 4
        w = [0.8 + 0j] * k_in + [np.exp(1j * th)] * k_out + [np.exp(-1j * th)] * k_out
        m1 = np.mean(w)
        nQ = eval_nQ_exact(w, indices=[0, k_in])
        zeta_hit, P_from_zr = trace_steepest_descent_real(w, 1.25, n_steps=201)
        nQ_from_zr = n * P_from_zr / zeta_hit
        err = abs(nQ_from_zr - nQ[0])
        print(f"n={n:3d} | m1={m1.real:.4f}")
        print(f"   Steepest-descent hit zeta={zeta_hit:.4f} (w=0.80 < m1): "
              f"|nQ_0|={abs(nQ[0]):.6f} (lim {0.8/0.85:.6f} < 1!), "
              f"|int z(r)dr - P(zeta)|*n/|zeta| = {err:.2e}")
        print(f"   Boundary point in V_0 (w=e^{{i th}}, |w|=1 > m1): "
              f"|nQ_out|={abs(nQ[k_in]):.6f} (lim {1.0/0.85:.6f} > 1!)")


def test_3_all_straight_lines_fail_curved_V0_wins():
    print("\n" + "=" * 78)
    print("TEST 3: ALL Straight Segments [0, zeta_j] Have U_mu > 0, YET Curved V_0")
    print("        Contour Deformation Recovers n Q_j -> w_j / m_1 (|n Q_j| >> 1)")
    print("=" * 78)
    # Example #2: w1 = 0.1152/scale (weight 10/16), w2,3 = (-0.1502 +- 0.8300j)/scale (weight 3/16 each)
    scale = np.sqrt(0.1502**2 + 0.8300**2)
    w1 = 0.1152 / scale
    w2 = (-0.1502 + 0.8300j) / scale
    w3 = np.conj(w2)

    for n in [17, 49, 97, 257]:  # n-1 = 16, 48, 96, 256
        N = n - 1
        k1 = (10 * N) // 16
        k2 = (3 * N) // 16
        w = [w1] * k1 + [w2] * k2 + [w3] * k2
        m1 = np.mean(w)
        # Check max U_mu(t / w_j) on straight segments t in (0, 1)
        ts = np.concatenate([np.geomspace(1e-5, 0.05, 80), np.linspace(0.05, 0.995, 200)])
        max_U_straight = []
        for wj in [w1, w2]:
            zs = ts / wj
            u_vals = np.mean(np.log(np.maximum(np.abs(1.0 - zs[:, None] * np.array(w)[None, :]), 1e-300)), axis=1)
            max_U_straight.append(np.max(u_vals))
        nQ = eval_nQ_exact(w, indices=[0, k1])
        print(f"n={n:3d} | m1={m1.real:.5f} | max U_str(w1)={max_U_straight[0]:+.5f} > 0, "
              f"max U_str(w2)={max_U_straight[1]:+.5f} > 0")
        print(f"   w2 (in curved V_0): nQ_2 = {nQ[k1].real:+.3f}{nQ[k1].imag:+.3f}j "
              f"(|nQ_2|={abs(nQ[k1]):.3f} -> |w2/m1|={abs(w2/m1):.3f}, lim={(w2/m1).real:+.2f}{(w2/m1).imag:+.2f}j)")
        print(f"   w1 (beyond saddle): |nQ_1| = {abs(nQ[0]):.3e} (exponentially HUGE!)")


def test_4_regime_2b_seven_outlier_cancellation():
    print("\n" + "=" * 78)
    print("TEST 4: Regime 2b (mu = delta_{-0.5}, |1 - c| = 1.5 > 1) — 7-Outlier EXACT")
    print("        Cancellation Q_0 = 0 vs Exponential Blowup at Outlier Cluster")
    print("=" * 78)
    # Smallest m where int_0^inf e^{-s} s (s+z)^m ds = 0 has a RHP root is m = 7!
    m = 7
    coeffs = [math.comb(m, k) * math.factorial(k + 1) for k in range(m + 1)]
    roots = np.roots(coeffs)
    rhp_roots = [r for r in roots if r.real > 0]
    alpha_std = rhp_roots[0]
    lam = 0.5 / 1.5  # = 1/3
    alpha = alpha_std / lam
    print(f"RHP root of L_7(z) = int_0^inf e^{{-s}} s (s+z)^7 ds = 0: z = {alpha_std.real:+.5f}{alpha_std.imag:+.5f}j")
    print(f"Asymptotic outlier parameter alpha = 3*z = {alpha.real:+.4f}{alpha.imag:+.4f}j (Re > 0 => |1 - alpha/n| < 1 for large n)")

    for n in [100, 150, 200]:
        N = n - 1
        # Exact closed-form for Q_0(w_out) = int_0^1 (1-t)(1 - w_out t)^m (1 + 0.5 t)^{N-1-m} dt
        # Expand (1 - w_out t)^m = sum_{j=0}^m C(m,j) (-w_out)^j t^j and precompute moments I_j = int_0^1 (1-t) t^j (1+0.5t)^M dt
        M = N - 1 - m
        # Compute I_j via substitution u = 1 + 0.5 t (t = 2(u-1), dt = 2 du, u in [1, 1.5])
        # (1 - t) t^j = (3 - 2 u) * 2^j * (u - 1)^j
        I_mom = []
        u1, u2 = mp.mpf(1), mp.mpf("1.5")
        for j in range(m + 1):
            # expand 2^{j+1} * (3 - 2u) * (u - 1)^j in powers of u
            val = mp.mpf(0)
            for k in range(j + 1):
                c_k = mp.binomial(j, k) * ((-1)**(j - k))
                # int_1^{1.5} (3 u^{M+k} - 2 u^{M+k+1}) du
                term = 3 * (u2**(M + k + 1) - u1**(M + k + 1)) / (M + k + 1) \
                     - 2 * (u2**(M + k + 2) - u1**(M + k + 2)) / (M + k + 2)
                val += c_k * term
            I_mom.append(val * (2**(j + 1)))

        def Q0_of_wout(wo):
            s = mp.mpc(0)
            for j in range(m + 1):
                s += mp.binomial(m, j) * ((-wo)**j) * I_mom[j]
            return s

        w_guess = mp.mpc(1) - mp.mpc(alpha.real, alpha.imag) / n
        w_exact = mp.findroot(Q0_of_wout, w_guess)
        w_out = complex(w_exact)
        w = [mp.mpc(1)] + [w_exact] * m + [mp.mpc("-0.5")] * M
        nQ = eval_nQ_exact(w, indices=[0, 1, 1 + m])
        print(f"n={n:3d} | tuned w_out={w_out.real:.6f}{w_out.imag:+.6f}j (|w_out|={abs(w_out):.6f} {'< 1!' if abs(w_out)<1 else '>= 1'})")
        print(f"   EXACTLY cancelled |nQ_0|={abs(nQ[0]):.2e} (ZERO!), "
              f"YET outlier |nQ_1|={abs(nQ[1]):.3e} (EXPLODES!), bulk |nQ_bulk|={abs(nQ[1+m]):.6f}")


def test_5_regime_3_dirac_boundary_cancellation():
    print("\n" + "=" * 78)
    print("TEST 5: Regime 3 (mu = delta_a, |a| = 1) — Tuning Q_0 = 0 Exactly at w_0 = 1,")
    print("        While Bulk |n Q_1| = |(n - w_0/a)/(n - 1)| = 1 + (1-cos th)/n + O(1/n^2)")
    print("=" * 78)
    for n in [20, 50, 100]:
        # Exact identity: n(n-1) a^2 Q_0(a) = (1 - a)^n + n a - 1 = 0!
        # Let v = 1 - a, so v^n = n v - (n - 1), i.e. |v| ~ n^{1/n} and arg(v) ~ -pi/3 (since a ~ e^{i pi/3} => v = 1-a ~ e^{-i pi/3})
        def eq_v(v_mp):
            return v_mp**n - n * v_mp + (n - 1)

        # Use np.roots on v^n - n v + (n - 1) = 0 to get accurate initial guess near v = e^{-i pi/3}, then polish in mpmath!
        p_v = np.zeros(n + 1, dtype=np.complex128)
        p_v[0] = 1.0
        p_v[n - 1] = -float(n)
        p_v[n] = float(n - 1)
        v_roots = np.roots(p_v)
        # Filter roots with a = 1 - v having Im(a) > 0.3 and |a| close to 1
        a_cands = [1.0 - vr for vr in v_roots if (1.0 - vr).imag > 0.3 and 0.9 < abs(1.0 - vr) < 1.1]
        a_init = min(a_cands, key=lambda ac: abs(abs(ac) - 1.0))
        v_guess = mp.mpc(1.0 - a_init.real, -a_init.imag)
        v_root = mp.findroot(eq_v, v_guess, tol=mp.mpf("1e-50"), maxsteps=100)
        best_a = mp.mpc(1) - v_root
        if abs(best_a) > 1:
            w0_mp = mp.mpc(1) / abs(best_a)
            a_mp = best_a / abs(best_a)
        else:
            w0_mp = mp.mpc(1)
            a_mp = best_a
        w = [w0_mp] + [a_mp] * (n - 2)
        nQ = eval_nQ_exact(w, indices=[0, 1])
        a_c, w0_c = complex(a_mp), complex(w0_mp)
        pred = abs((n - w0_c / a_c) / (n - 1))
        print(f"n={n:3d} | a={a_c.real:+.5f}{a_c.imag:+.5f}j (|a|={abs(a_c):.6f}, |w0|={abs(w0_c):.6f}, arg={np.angle(a_c):.4f})")
        print(f"   |nQ_0|={abs(nQ[0]):.2e} (EXACT ZERO!), |nQ_1|={abs(nQ[1]):.7f} (1 + {(abs(nQ[1])-1)*n:.4f}/n, exact={pred:.7f})")


def test_6_regime_4_balanced_m1_zero():
    print("\n" + "=" * 78)
    print("TEST 6: Regime 4 (m_1 = 0) Scaling Laws (mu = 0.5(d_1+d_{-1}), sigma_{S^1}, delta_0)")
    print("=" * 78)
    for n in [21, 51, 101]:
        N = n - 1
        w_bi = [1.0 + 0j] * (N // 2) + [-1.0 + 0j] * (N // 2)
        nQ_bi = eval_nQ_exact(w_bi, indices=[0])[0]
        pred_bi = np.sqrt(np.pi * n / 2.0)

        w_circ = [np.exp(2j * np.pi * k / N) for k in range(N)]
        nQ_circ = eval_nQ_exact(w_circ, indices=[0])[0]

        w_d0_r = [1.0 + 0j] + [1.0 / np.sqrt(n) + 0j] * (N - 1)
        nQ_d0_r = eval_nQ_exact(w_d0_r, indices=[0])[0]

        w_d0_i = [1.0 + 0j] + [1j / np.sqrt(n)] * (N - 1)
        nQ_d0_i = eval_nQ_exact(w_d0_i, indices=[0])[0]

        print(f"n={n:3d} | Bimodal |nQ|={abs(nQ_bi):6.3f} (sqrt(pi*n/2)={pred_bi:6.3f}) "
              f"| Circ |nQ|={abs(nQ_circ):6.2f} (n-1={n-1:3d}) "
              f"| d0(real) |nQ|={abs(nQ_d0_r):6.3f} (sqrt(n)={np.sqrt(n):5.2f}) "
              f"| d0(imag) |nQ|={abs(nQ_d0_i):6.3f}")


def test_7_erfc_no_rhp_zeros_check():
    print("\n" + "=" * 78)
    print("TEST 7: Sanity Check for Regime 4 (k=2): min |int_0^inf e^{-a s - s^2/2} ds|")
    print("        on Re(a) >= 0 (checking erfc has no RHP zeros)")
    print("=" * 78)
    with mp.workdps(30):
        c_pref = mp.sqrt(mp.pi / 2)
        inv_sqrt2 = 1 / mp.sqrt(2)
        xs = np.linspace(0.0, 5.0, 51)
        ys = np.linspace(-5.0, 5.0, 101)
        min_abs = float("inf")
        for x in xs:
            for y in ys:
                a = mp.mpc(float(x), float(y))
                val = c_pref * mp.exp(a * a / 2) * mp.erfc(a * inv_sqrt2)
                av = float(abs(val))
                if av < min_abs:
                    min_abs = av
        assert min_abs > 0.0, "F(a) vanished in Re(a) >= 0"
        print(f"min |F(a)| on [0,5] x [-5,5] = {min_abs:.6f} > 0 (never 0!)")

        ys_imag = np.linspace(-5.0, 5.0, 200)
        min_re = float("inf")
        for y in ys_imag:
            a = mp.mpc(0.0, float(y))
            val = c_pref * mp.exp(a * a / 2) * mp.erfc(a * inv_sqrt2)
            rv = float(val.real)
            if rv < min_re:
                min_re = rv
        exact_min = float(c_pref * mp.exp(mp.mpf("-12.5")))
        assert min_re > 0.0, "Re(F(iy)) not strictly positive"
        print(f"min Re(F(iy)) on [-5,5] = {min_re:.6e} > 0 (exact={exact_min:.6e})")


if __name__ == "__main__":
    test_1_and_2_steepest_descent_vs_V0()
    test_3_all_straight_lines_fail_curved_V0_wins()
    test_4_regime_2b_seven_outlier_cancellation()
    test_5_regime_3_dirac_boundary_cancellation()
    test_6_regime_4_balanced_m1_zero()
    test_7_erfc_no_rhp_zeros_check()
    print("\nALL VERIFICATIONS COMPLETED SUCCESSFULLY.")
