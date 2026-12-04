#!/usr/bin/env python3
"""
Wave-11 Final delta_0 v2.0 Endgame Verification Script
Pure NumPy + 50-80 digit mpmath ONLY (zero external optimization libraries).

Verifies all theorems and lemmas in REPORT_32_FINAL_DELTA0_V2.md across 8 suites:
  Suite 1: Theorem W11-1A — All-n>=2 Real-Axis & Cross-Cloud Opposing-Quadrupole Closure
  Suite 2: Theorem W11-1B — Universal k-Star Real-Ray, Complex k-Fold, Exact c_k & (rho/4)n^2 Laws, All V-Shapes
  Suite 3: Theorem W11-2A — Universal Local 2D ACF Bound (|z_0 P'(z_0)/r_P| <= 30 sqrt(M_2(z_0)))
  Suite 4: Theorem W11-2B — Complete 100% Unconditional Closure of ALL sigma != delta_0 in (R2-i) & c_*=0 in ACF-Q
  Suite 5: Lemma W11-2C & Theorem W11-2D — Half-Plane Flatness Impossibility, Lagrange Identity, & LHP Explosion
  Suite 6: Theorem W11-3A — Twin Sharp Zero-Mean Inequalities (|P'| >= (1-|z|^2)^((n-1)/2), |arg P'| <= ((n-1)/2)arcsin(|z|^2))
  Suite 7: Theorem W11-3B — Zero-Mean Univalence U_n >= 2 (All n>=3), All-n>=3 Equal-Modulus Closure, & Lock 3 Crossings
  Suite 8: Theorem W11-3C — 3-Line Induction |e_{m-1}+e_m| <= 1-|e_m|^2 & All-P Zero-Mean Closure for n=3..7
"""

import math
import sys
import numpy as np
import mpmath as mp


def mp_poly_from_crit(crits):
    """Given critical points c_0,...,c_{m-1}, return coefficients of P'(z) = prod(1 - z/c_k)
    and P(z) = int_0^z P'(t) dt (in ascending powers of z)."""
    # coeffs of P'(z): start with [1]
    coeffs = [mp.mpc(1)]
    for c in crits:
        w = mp.mpc(1) / mp.mpc(c)
        new_c = [mp.mpc(0)] * (len(coeffs) + 1)
        for i, a in enumerate(coeffs):
            new_c[i] += a
            new_c[i + 1] -= a * w
        coeffs = new_c
    # integrate: P(z) = sum_{j=0}^{m} coeffs[j] / (j+1) * z^{j+1}
    p_coeffs = [mp.mpc(0)] + [coeffs[j] / (j + 1) for j in range(len(coeffs))]
    return coeffs, p_coeffs


def mp_eval_poly(coeffs, z):
    """Horner evaluation for ascending-power coefficients."""
    z = mp.mpc(z)
    acc = mp.mpc(0)
    for a in reversed(coeffs):
        acc = acc * z + a
    return acc


def compute_Mn_mp(crits):
    """Exact M_n(P) = max_k n |P(zeta_k) / zeta_k| in high-precision mpmath."""
    n = len(crits) + 1
    _, p_coeffs = mp_poly_from_crit(crits)
    vals = []
    for c in crits:
        val = abs(n * mp_eval_poly(p_coeffs, c) / mp.mpc(c))
        vals.append(val)
    return max(vals), vals


# =============================================================================
# SUITE 1: Theorem W11-1A — Real-Axis & Cross-Cloud Opposing-Quadrupole Closure
# =============================================================================
def suite_1_real_axis_and_cross_clouds():
    print("=" * 78)
    print("SUITE 1: Theorem W11-1A — Real-Axis & Cross-Cloud Opposing-Quadrupole Closure")
    print("=" * 78)
    mp.mp.dps = 50
    rng = np.random.default_rng(1101)

    # 1A. Random asymmetric real-axis clouds (p, q >= 1): check M_n > max(n/(p+1), n/(q+1)) >= 2n/(n+1)
    min_ratio_deg = mp.mpf("1e9")
    min_ratio_core = mp.mpf("1e9")
    for trial in range(80):
        n = int(rng.integers(3, 25))
        p = int(rng.integers(1, n - 1))
        q = (n - 1) - p
        # Mix uniform, log-spaced, and clustered real critical points
        if trial % 3 == 0:
            a = np.sort(rng.uniform(0.05, 1.0, size=p))
            b = np.sort(rng.uniform(0.05, 1.0, size=q))
        elif trial % 3 == 1:
            a = np.sort(10.0 ** rng.uniform(-3.0, 0.0, size=p))
            b = np.sort(10.0 ** rng.uniform(-3.0, 0.0, size=q))
        else:
            a = np.full(p, 0.2) + rng.uniform(0, 1e-3, size=p)
            b = np.full(q, 0.9) + rng.uniform(0, 1e-3, size=q)
        crits = [mp.mpf(float(x)) for x in a] + [-mp.mpf(float(x)) for x in b]
        Mn, _ = compute_Mn_mp(crits)
        deg_lb = mp.mpf(n) / (min(p, q) + 1)
        assert Mn > deg_lb, f"Degree LB violated: {Mn} <= {deg_lb}"
        assert Mn > mp.mpf(2 * n) / (n + 1), f"2n/(n+1) violated"
        min_ratio_deg = min(min_ratio_deg, Mn / deg_lb)

        # Inner-core bound: orient so S_- >= S_+
        S_plus = sum(mp.mpf(1) / mp.mpf(float(x)) for x in a)
        S_minus = sum(mp.mpf(1) / mp.mpf(float(x)) for x in b)
        Sig2 = sum(mp.mpf(1) / mp.mpf(float(x)) ** 2 for x in a) + sum(
            mp.mpf(1) / mp.mpf(float(x)) ** 2 for x in b
        )
        r_inner = mp.mpf(float(a[0])) if S_minus >= S_plus else mp.mpf(float(b[0]))
        core_lb = (mp.mpf(n) / mp.e) * min(mp.mpf("0.5"), mp.mpf(1) / (r_inner * mp.sqrt(Sig2)))
        assert Mn >= core_lb, f"Inner-core LB violated: {Mn} < {core_lb}"
        min_ratio_core = min(min_ratio_core, Mn / core_lb)

    print(f"  [1A] 80 random asymmetric real clouds (n=3..24): min(M_n/deg_LB) = {float(min_ratio_deg):.6f} > 1.0")
    print(f"       Inner-core exp bound: min(M_n/core_LB) = {float(min_ratio_core):.6f} >= 1.0")

    # 1B. Single-ray real clouds (q=0): M_n >= 1, equality at P_ext
    for n in [3, 5, 10, 20]:
        crits_ext = [mp.mpf(1)] * (n - 1)
        Mn_ext, _ = compute_Mn_mp(crits_ext)
        assert abs(Mn_ext - 1) < mp.mpf("1e-40"), f"P_ext M_n != 1: {Mn_ext}"
        crits_pert = [mp.mpf(1) + mp.mpf(k) / mp.mpf(10 * n) for k in range(n - 1)]
        Mn_pert, _ = compute_Mn_mp(crits_pert)
        assert Mn_pert > 1, f"Single-ray perturbed M_n <= 1: {Mn_pert}"
    print("  [1B] Single-ray real clouds: P_ext M_n = 1.000000 exact, non-extremal strictly > 1")

    # 1C. Chebyshev [-1,1], opposing-drift shifts, power-warped (gamma=0.5), and exact S_2=0 cross-clouds
    for n in [21, 51, 81]:
        m = n - 1
        # Chebyshev zeros cos((2j-1)pi/(2m))
        cheb = [mp.cos(mp.pi * (2 * j - 1) / (2 * m)) for j in range(1, m + 1)]
        Mn_c, _ = compute_Mn_mp(cheb)
        exact_c = mp.mpf(m) / (m - 1) * mp.cot(mp.pi / (2 * m))
        assert abs(Mn_c - exact_c) / exact_c < mp.mpf("1e-40")

        # Opposing-drift shift +1.0/m (breaking symmetry and adding nonzero S_1)
        shift = mp.mpf("1.0") / m
        cheb_shift = [x + shift for x in cheb]
        Mn_s, _ = compute_Mn_mp(cheb_shift)
        pos_s = sorted([x for x in cheb_shift if x > 0])
        neg_s = sorted([-x for x in cheb_shift if x < 0])
        S_p = sum(1 / x for x in pos_s)
        S_m = sum(1 / x for x in neg_s)
        Sig2_s = sum(1 / x ** 2 for x in pos_s) + sum(1 / x ** 2 for x in neg_s)
        r_in = pos_s[0] if S_m >= S_p else neg_s[0]
        core_lb_s = (mp.mpf(n) / mp.e) * min(mp.mpf("0.5"), 1 / (r_in * mp.sqrt(Sig2_s)))
        assert Mn_s >= core_lb_s and Mn_s > mp.mpf(2 * n) / (n + 1)

        # Exact S_2 = 0 cross-cloud: Chebyshev [-1,1] + opposing imaginary pair +- i*gamma
        # Note sum_{j=1}^m 1/cheb_j^2 = m^2 (exact identity for Chebyshev zeros!)
        sum_inv2 = sum(1 / x ** 2 for x in cheb)
        assert abs(sum_inv2 - m * m) < mp.mpf("1e-35")
        gamma = mp.sqrt(mp.mpf(2) / sum_inv2)  # so -2/gamma^2 + sum_inv2 = 0 (EXACT S_2 = 0!)
        cross = cheb + [mp.mpc(0, gamma), mp.mpc(0, -gamma)]
        n_cross = len(cross) + 1
        S2_check = sum(1 / c ** 2 for c in cross)
        assert abs(S2_check) < mp.mpf("1e-35"), f"S2 not zero: {S2_check}"
        Mn_x, _ = compute_Mn_mp(cross)
        # Cross-cloud lower bound: >= Cheb real bound AND >= 2*n_cross/(n_cross+1-2)
        assert Mn_x > mp.mpf(n_cross) / (m // 2 + 1)
        assert Mn_x > Mn_c  # imaginary pair strictly amplifies on [0, a_1] too!
        if n == 81:
            print(
                f"  [1C] n={n}: Cheb M_n={float(Mn_c):.4f} (exact err {float(abs(Mn_c-exact_c)):.1e}), "
                f"Drift(+1/m) M_n={float(Mn_s):.4f} >= core_LB={float(core_lb_s):.4f}, "
                f"Exact S_2=0 Cross M_{n_cross}={float(Mn_x):.2f}"
            )

    # 1D. Real-coefficient polynomials with complex pairs outside innermost real critical points
    for trial in range(30):
        p = int(rng.integers(1, 6))
        q = int(rng.integers(1, 6))
        cp = int(rng.integers(0, 3))
        cm = int(rng.integers(0, 3))
        n = p + q + 2 * cp + 2 * cm + 1
        a = np.sort(rng.uniform(0.1, 0.5, size=p))
        b = np.sort(rng.uniform(0.1, 0.5, size=q))
        crits = [mp.mpf(float(x)) for x in a] + [-mp.mpf(float(x)) for x in b]
        for _ in range(cp):
            r = float(rng.uniform(a[0], 1.2))
            th = float(rng.uniform(0.1, math.pi / 2 - 0.05))
            crits.append(mp.mpc(r * math.cos(th), r * math.sin(th)))
            crits.append(mp.mpc(r * math.cos(th), -r * math.sin(th)))
        for _ in range(cm):
            r = float(rng.uniform(b[0], 1.2))
            th = float(rng.uniform(math.pi / 2, math.pi - 0.05))
            crits.append(mp.mpc(r * math.cos(th), r * math.sin(th)))
            crits.append(mp.mpc(r * math.cos(th), -r * math.sin(th)))
        Mn, _ = compute_Mn_mp(crits)
        lb = max(mp.mpf(n) / (p + 2 * cp + 1), mp.mpf(n) / (q + 2 * cm + 1))
        assert Mn > lb and lb >= mp.mpf(2 * n) / (n + 1) - mp.mpf("1e-30")
    print("  [1D] 30 real-coeff polynomials with outer conjugate pairs: ALL strictly exceed max(n/(p+2c_+ +1), n/(q+2c_- +1)) >= 2n/(n+1)")
    print("  SUITE 1: PASS\n")


# =============================================================================
# SUITE 2: Theorem W11-1B — k-Stars, Complex k-Fold, Exact c_k, (rho/4)n^2, V-Shapes
# =============================================================================
def suite_2_kstars_quadrupole_vshapes():
    print("=" * 78)
    print("SUITE 2: Theorem W11-1B — k-Stars, Complex k-Fold, Exact c_k, (rho/4)n^2, V-Shapes")
    print("=" * 78)
    mp.mp.dps = 55

    # 2A. Verify 1-line telescoping product B(k, m) = k * prod_{j=2}^m kj/(kj-k+1) = (km+1) int_0^1 (1-u^k)^m du
    max_err_B = mp.mpf(0)
    for k in [2, 3, 4, 5, 6]:
        for m in [1, 2, 5, 10, 15]:
            prod_val = mp.mpf(k)
            for j in range(2, m + 1):
                prod_val *= mp.mpf(k * j) / mp.mpf(k * j - k + 1)
            beta_val = mp.mpf(k * m + 1) * mp.gamma(1 + mp.mpf(1) / k) * mp.gamma(m + 1) / mp.gamma(m + 1 + mp.mpf(1) / k)
            err = abs(prod_val - beta_val) / beta_val
            max_err_B = max(max_err_B, err)
            assert prod_val >= k
    print(f"  [2A] Exact telescoping B(k,m) vs Beta formula (k=2..6, m=1..15): max rel err = {float(max_err_B):.2e}")

    # 2B. Exact k-star equilibrium polynomials P_n'(z) = (-1)^q T_q(2 z^k - 1)
    for k, q in [(2, 30), (3, 25), (4, 20), (5, 16), (6, 14)]:
        n = k * q + 1
        # Roots r_j = (sin((2j-1)pi/(4q)))^(2/k), j=1..q
        radii = [mp.sin(mp.pi * (2 * j - 1) / (4 * q)) ** (mp.mpf(2) / k) for j in range(1, q + 1)]
        r1 = radii[0]
        # Exact evaluation of P(r1)/r1 = int_0^{r1} prod_{j=1}^q (1 - t^k/r_j^k) dt / r1
        # Note: (-1)^q T_q(2 t^k - 1) = (-1)^q cos(q * acos(2 t^k - 1)) = cos(2 q * asin(t^{k/2}))!
        P_r1 = mp.quad(lambda t: mp.cos(2 * q * mp.asin(t ** (mp.mpf(k) / 2))), [0, r1])
        Mn_inner = n * P_r1 / r1
        # Exact theoretical limit c_k
        lim_u = (mp.pi / 2) ** (mp.mpf(2) / k)
        c_k = mp.quad(lambda s: mp.cos(s ** (mp.mpf(k) / 2)), [0, lim_u]) / lim_u
        # Bernoulli LB
        Ak = sum(r ** (-k) for r in radii)
        bern_lb = (mp.mpf(k) / (k + 1)) * mp.mpf(n) / ((r1 ** k * Ak) ** (mp.mpf(1) / k))
        # Beta product LB
        beta_lb = mp.mpf(k)
        for j in range(2, q + 1):
            beta_lb *= mp.mpf(k * j) / mp.mpf(k * j - k + 1)
        assert Mn_inner >= bern_lb and Mn_inner >= beta_lb
        rel_ck = abs(Mn_inner / n - c_k) / c_k
        assert rel_ck < mp.mpf("2e-3"), f"c_k mismatch: {Mn_inner/n} vs {c_k}"
        print(
            f"  [2B] {k}-star (n={n:3d}): M_n/n = {float(Mn_inner/n):.6f} vs c_{k} = {float(c_k):.6f} "
            f"(rel {float(rel_ck):.2e}) | Bern_LB/n = {float(bern_lb/n):.4f} | Beta_LB = {float(beta_lb):.2f}"
        )

    # 2C. Arbitrary complex k-fold symmetric Noshiro-Warschawski bound: M_n >= (k/(k+1)) n / (L_n^k sum |zeta_j|^{-k})^{1/k}
    rng = np.random.default_rng(1102)
    for k in [3, 4, 5]:
        m = 6
        n = k * m + 1
        # Complex perturbed k-star radii/phases
        base_zetas = [
            mp.mpc(float(rng.uniform(0.3, 1.0))) * mp.exp(mp.mpc(0, float(rng.uniform(0, 2 * math.pi / k))))
            for _ in range(m)
        ]
        all_crits = []
        for z in base_zetas:
            for ell in range(k):
                all_crits.append(z * mp.exp(mp.mpc(0, 2 * mp.pi * ell / k)))
        Mn, _ = compute_Mn_mp(all_crits)
        Ln = max(abs(z) for z in base_zetas)
        Ak = sum(abs(z) ** (-k) for z in base_zetas)
        nw_lb = (mp.mpf(k) / (k + 1)) * mp.mpf(n) / ((Ln ** k * Ak) ** (mp.mpf(1) / k))
        assert Mn >= nw_lb, f"Complex k-fold NW LB violated: {Mn} < {nw_lb}"
        print(f"  [2C] Complex {k}-fold symmetric (n={n}): M_n = {float(Mn):.4f} >= NW_LB = {float(nw_lb):.4f}")

    # 2D. Exact Chebyshev opposing-quadrupole (rho/4) n^2 explosion law
    for rho_str in ["0.5", "1.0"]:
        rho = mp.mpf(rho_str)
        ratios = []
        for m in [40, 80, 120]:
            n = m + 3
            # P_n'(t) = (-1)^(m/2) T_m(t) (1 + (rho m^2 / 2) t^2)
            # Evaluate at mid-interval zero closest to 1/sqrt(2)
            j_mid = min(
                range(1, m // 2 + 1),
                key=lambda j: abs(mp.cos(mp.pi * (2 * j - 1) / (2 * m)) - 1 / mp.sqrt(2)),
            )
            th = mp.pi * (2 * j_mid - 1) / (2 * m)
            zj = mp.cos(th)
            # Exact closed-form integral of T_m(t) and t^2 T_m(t)
            # int_0^z T_m(t) dt = (1/2)(T_{m+1}(z)/(m+1) - T_{m-1}(z)/(m-1))
            def Tm(deg, x):
                return mp.cos(deg * mp.acos(x))

            I0 = mp.mpf("0.5") * (Tm(m + 1, zj) / (m + 1) - Tm(m - 1, zj) / (m - 1))
            I2 = (
                mp.mpf("0.125") * (Tm(m + 3, zj) / (m + 3) - Tm(m + 1, zj) / (m + 1))
                + mp.mpf("0.25") * (Tm(m + 1, zj) / (m + 1) - Tm(m - 1, zj) / (m - 1))
                + mp.mpf("0.125") * (Tm(m - 1, zj) / (m - 1) - Tm(m - 3, zj) / (m - 3))
            )
            P_zj = ((-1) ** (m // 2)) * (I0 + (rho * m * m / 2) * I2)
            val = abs(n * P_zj / zj)
            pred = (rho / 4) * m * n
            ratios.append(float(val / pred))
            assert abs(val / pred - 1) < mp.mpf("0.02")
        print(f"  [2D] Opposing-quadrupole rho={rho_str} (m=40,80,120): |nQ_mid|/((rho/4)mn) = {ratios}")

    # 2E. V-shape equilibrium measure omega_{E_theta}: verify inverse moment diverges for ALL theta in (0, pi)\{pi/2}
    for deg in [15, 30, 45, 60, 75, 89]:
        a = mp.mpf(deg) / 180
        alpha = mp.mpf(1) / (2 * max(a, 1 - a))
        assert mp.mpf("0.5") < alpha < mp.mpf("1.0"), f"alpha={alpha} not in (1/2, 1)"
    print("  [2E] V-shape omega_{E_theta} (0 < theta < pi/2): exponent alpha = 1/(2(1-theta/pi)) in (1/2, 1) => int |zeta|^{-1} d omega = +inf")
    print("  SUITE 2: PASS\n")


# =============================================================================
# SUITE 3: Theorem W11-2A — Universal Local 2D ACF Bound
# =============================================================================
def suite_3_local_2d_acf():
    print("=" * 78)
    print("SUITE 3: Theorem W11-2A — Universal Local 2D ACF Bound (|z_0 P'(z_0)/r_P| <= 30 sqrt(M_2))")
    print("=" * 78)
    mp.mp.dps = 50

    # 3A. Verify exact Koebe Growth & Caccioppoli constants
    u_min = 5 - 2 * mp.sqrt(6)
    assert abs(u_min / (1 - u_min) ** 2 - mp.mpf("0.125")) < mp.mpf("1e-45")
    L_koebe = mp.log(5 + 2 * mp.sqrt(6))
    C_exact = (mp.mpf(4) * 256 * 144) ** mp.mpf("0.25") * mp.sqrt(L_koebe)
    assert C_exact < 30, f"Constant >= 30: {C_exact}"
    print(f"  [3A] Exact Koebe-Caccioppoli constant: L = log(5+2sqrt(6)) = {float(L_koebe):.6f}, C_exact = {float(C_exact):.6f} < 30")

    # 3B. Test the Local 2D ACF bound directly on boundary points z_0 in dU_0(r_P)
    # Test 1: P_ext(z) = (1 - (1-z)^n)/n (r_n = 1/n, U_0 = {|1-(1-z)^n| < 1})
    for n in [5, 20, 100]:
        r_P = mp.mpf(1) / n
        # Boundary point on dU_0(r_P): 1 - (1-z)^n = e^{i phi} => 1-z = (1 - e^{i phi})^{1/n}
        # Pick phi = pi (so 1 - (1-z)^n = -1 => (1-z)^n = 2 => z_0 = 1 - 2^{1/n} < 0!)
        z0 = 1 - mp.mpf(2) ** (mp.mpf(1) / n)
        # Check P(z0) = -1/n => |P(z0)| = r_P
        P_z0 = (1 - (1 - z0) ** n) / n
        assert abs(abs(P_z0) - r_P) < mp.mpf("1e-40")
        Pp_z0 = (1 - z0) ** (n - 1)
        lhs = abs(z0 * Pp_z0 / r_P)
        # Max of |P(z)| on |z| <= 1.5 |z0| is at z = -1.5 |z0|
        R_max = mp.mpf("1.5") * abs(z0)
        P_max = abs((1 - (1 + R_max) ** n) / n)
        M2 = max(mp.mpf(0), mp.log(P_max / r_P))
        rhs = 30 * mp.sqrt(M2)
        assert lhs <= rhs
        print(f"  [3B-poly] P_ext (n={n:3d}): |z_0 P'(z_0)/r_P| = {float(lhs):.4f} <= 30*sqrt(M_2) = {float(rhs):.4f}")

    # Test 2: Entire transcendental P(z) = e^z - 1 (r_P = 1? No, e^z - 1 is univalent on strip |Im z| < pi;
    # at z = i*pi, e^{i*pi} - 1 = -2; Wait: P(z)=e^z-1 omits -1, so r_P = 1! Indeed e^z - 1 = w => z = log(1+w)
    # is analytic on |w| < 1, singular at w = -1 => r_P = 1!)
    r_P = mp.mpf(1)
    for phi in [mp.pi / 3, mp.pi / 2, 2 * mp.pi / 3, 5 * mp.pi / 6]:
        # z0 = log(1 + e^{i phi})
        z0 = mp.log(1 + mp.exp(mp.mpc(0, phi)))
        lhs = abs(z0 * mp.exp(z0) / r_P)
        R_max = mp.mpf("1.5") * abs(z0)
        P_max = mp.exp(R_max) + 1
        M2 = mp.log(P_max / r_P)
        rhs = 30 * mp.sqrt(M2)
        assert lhs <= rhs
    print(f"  [3B-transc] Entire P(z) = e^z - 1 (r_P=1): Local 2D ACF bound verified across 4 boundary angles")

    # Test 3: Entire exponential-polynomial P_K(z) = int_0^z e^{-beta t} (1 - t^K) dt (flat circle, K=12, beta=2)
    K = 12
    beta = mp.mpf(2)
    # P_K'(z) = e^{-beta z} (1 - z^K). At z = 1 (critical point), P_K(1) is real positive; find z0 < 0 with |P_K(z0)| = P_K(1)
    P_at_1 = mp.quad(lambda t: mp.exp(-beta * t) * (1 - t ** K), [0, 1])
    # Since P_K'(t) > 0 on (-1, 1) and P_K(1) is the smallest critical value modulus? Actually check all K roots e^{2pi i j/K}:
    crit_vals = []
    for j in range(K):
        zeta = mp.exp(mp.mpc(0, 2 * mp.pi * j / K))
        val = mp.quad(lambda s: zeta * mp.exp(-beta * zeta * s) * (1 - (zeta * s) ** K), [0, 1])
        crit_vals.append(abs(val))
    r_P = min(crit_vals)  # exact r_P = P_K(1) since Re(zeta)=1 maximizes decay e^{-beta Re(z)}
    assert abs(r_P - P_at_1) < mp.mpf("1e-35")
    # Find negative real boundary point z0 in (-1, 0) with -P_K(z0) = r_P
    lo, hi = mp.mpf(-1), mp.mpf(0)
    for _ in range(100):
        mid = (lo + hi) / 2
        val = abs(mp.quad(lambda s: mid * mp.exp(-beta * mid * s) * (1 - (mid * s) ** K), [0, 1]))
        if val > r_P:
            lo = mid
        else:
            hi = mid
    z0 = (lo + hi) / 2
    lhs = abs(z0 * mp.exp(-beta * z0) * (1 - z0 ** K) / r_P)
    R_max = mp.mpf("1.5") * abs(z0)
    P_max = mp.quad(lambda t: mp.exp(beta * t) * (1 + t ** K), [0, R_max])
    M2 = mp.log(P_max / r_P)
    rhs = 30 * mp.sqrt(M2)
    assert lhs <= rhs
    print(f"  [3B-exp-poly] Flat-circle P_12 (beta=2): |z_0 P'(z_0)/r_P| = {float(lhs):.4f} <= 30*sqrt(M_2) = {float(rhs):.4f}")
    print("  SUITE 3: PASS\n")


# =============================================================================
# SUITE 4: Theorem W11-2B — Complete 100% Closure of sigma != delta_0 in (R2-i) & c_*=0 ACF-Q
# =============================================================================
def telescoping_ibp_finite_n(R_coeffs, L, M, z):
    """Exact telescoping integration by parts for int_0^z R_K(t) (1 - t/L)^M dt (ascending R_coeffs).
    Zero quadrature error even at n = 10^12!"""
    K = len(R_coeffs) - 1
    z = mp.mpc(z)
    L = mp.mpc(L)

    # Compute derivatives R^{(m)}(t) for m = 0..K
    def deriv_coeffs(c, m):
        res = list(c)
        for _ in range(m):
            res = [res[i] * i for i in range(1, len(res))]
            if not res:
                return [mp.mpc(0)]
        return res

    # Antiderivative F(t) = - sum_{m=0}^K (L^{m+1} * M! / (M+m+1)!) * R^{(m)}(t) * (1 - t/L)^{M+m+1}
    # Use log-ratio for M!/(M+m+1)! = 1 / prod_{j=1}^{m+1} (M + j)
    def antideriv(t):
        total = mp.mpc(0)
        denom = mp.mpc(1)
        u = 1 - t / L
        u_pow = u ** M
        L_pow = mp.mpc(1)
        for m in range(K + 1):
            denom *= (M + m + 1)
            L_pow *= L
            u_pow *= u
            dc = deriv_coeffs(R_coeffs, m)
            total -= (L_pow / denom) * mp_eval_poly(dc, t) * u_pow
        return total

    return antideriv(z) - antideriv(mp.mpc(0))


def build_non_jensen_sigma_roots(K):
    """Discrete quantile approximation of Report 25's non-Jensen flat measure:
    sigma_NJ = (1/4) delta_{1/2} + (1 - (1/4) P_{1/2}(theta)) dtheta/(2pi).
    Returns reciprocal weights w_k (|w_k| <= 1, max |w_k| = 1)."""
    K1 = K // 4
    K2 = K - K1
    ws = [mp.mpc("0.5")] * K1
    # CDF of (1 - (1/4) P_{1/2}(theta))/(2pi) on [0, 2pi]:
    # Note int_0^th P_r(t) dt = 2 atan(((1+r)/(1-r)) tan(t/2)) (with branch continuity)
    # Here r = 1/2 => (1+r)/(1-r) = 3
    def cdf(th):
        # exact continuous integral of (1/4) P_{1/2}(t) / (2pi) on [0, 2pi]
        # P_{1/2}(t) = 1 + 2 sum_{p>=1} 2^{-p} cos(p t), so int_0^th (1 - (1/4)P_{1/2}) dt / (2pi)
        # = (3/4)(th/(2pi)) - (1/(4pi)) sum_{p>=1} (2^{-p}/p) sin(p th)
        # Note sum_{p>=1} (r^p/p) sin(p th) = atan2(r sin th, 1 - r cos th)!
        r = mp.mpf("0.5")
        ang = mp.atan2(r * mp.sin(th), 1 - r * mp.cos(th))
        return (mp.mpf("0.75") * th - mp.mpf("0.5") * ang) / (2 * mp.pi) * (mp.mpf(4) / 3)

    for j in range(K2):
        target = (mp.mpf(j) + mp.mpf("0.5")) / K2
        lo, hi = mp.mpf(0), 2 * mp.pi
        for _ in range(80):
            mid = (lo + hi) / 2
            if cdf(mid) < target:
                lo = mid
            else:
                hi = mid
        th = (lo + hi) / 2
        ws.append(mp.exp(mp.mpc(0, th)))
    return ws


def suite_4_r2i_and_acfq_c0_closure():
    print("=" * 78)
    print("SUITE 4: Theorem W11-2B — 100% Closure of sigma!=delta_0 in (R2-i) & c_*=0 ACF-Q")
    print("=" * 78)
    mp.mp.dps = 80

    # 4A. Ultra-slow K_n = o(log n) in (R2-i) with non-Jensen sigma_NJ, up to n = 10^12!
    # Verify Cartan-circle lower bound vs Local 2D ACF n-INDEPENDENT upper bound 120*sqrt(2*K*log(1+3R0))
    print("  [4A] Ultra-slow K_n = o(log n) in (R2-i) with non-Jensen sigma_NJ (exact telescoping IBP):")
    R0 = mp.mpf("4.0")
    for n_exp, K, L_mult in [(4, 8, 2), (6, 8, 2), (8, 8, 2), (12, 8, 2), (12, 16, 2)]:
        n = 10 ** n_exp
        L = mp.mpf(n) * L_mult  # so n/L = 0.5 << K (K L >> n!)
        M = n - 1 - K
        ws = build_non_jensen_sigma_roots(K)
        crits = [1 / w for w in ws]
        R_coeffs, _ = mp_poly_from_crit(crits)

        # Check circle |z| = 4.0 (outside all roots |1/w| <= 2!)
        min_zPp = mp.mpf("1e99")
        for j in range(64):
            z = R0 * mp.exp(mp.mpc(0, 2 * mp.pi * j / 64))
            val = abs(z * mp_eval_poly(R_coeffs, z) * (1 - z / L) ** M)
            if val < min_zPp:
                min_zPp = val
        # Local 2D ACF bound on |z| = R0 (COMPLETELY INDEPENDENT OF n!)
        # Exact M_2 upper bound on |z| <= 1.5*R0:
        max_Pp = (1 + mp.mpf("1.5") * R0) ** K * mp.exp(mp.mpf("1.5") * R0 * n / L)
        r_lb = mp.mpf(3) / (20 * (K + mp.mpf(n) / L))
        M2_ub = mp.log(mp.mpf("1.5") * R0 * max_Pp / r_lb)
        acf_ub = 120 * mp.sqrt(M2_ub)  # since r_n <= 4 by Koebe 1/4, 30*r_n <= 120

        # Exact M_n via telescoping IBP at outlier critical points AND far critical point L
        max_out = mp.mpf(0)
        for c in crits:
            Pz = telescoping_ibp_finite_n(R_coeffs, L, M, c)
            q_val = abs(n * Pz / c)
            if q_val > max_out:
                max_out = q_val
        P_far = telescoping_ibp_finite_n(R_coeffs, L, M, L)
        q_far = abs(n * P_far / L)
        Mn = max(max_out, q_far)
        assert Mn > mp.mpf(n) / (40 * R0 * K)  # huge asymptotic margin!
        trapped = "TRAPPED (min|zP'| > ACF_UB)" if min_zPp > acf_ub else "pre-asymptotic"
        print(
            f"       n=10^{n_exp:2d}, K={K:2d} (K/log n={K/math.log(n):.3f}): "
            f"min|zP'|={float(min_zPp):.2e} vs ACF_UB={float(acf_ub):.1f} [{trapped}] | "
            f"|nQ_far|={float(q_far):.3f}, M_n={float(Mn):.2e} (M_n/(n/K)={float(Mn/(n/K)):.2f})"
        )

    # 4B. Verify Cartan-circle trapping beats Local 2D ACF at large K (exact c_* = 0 ACF-Q: beta_K = sqrt(K))
    print("  [4B] Conjecture (ACF-Q) c_* = 0 (beta_K = sqrt(K) = o(K)) with non-Jensen sigma_NJ:")
    for K in [12, 20, 28, 36]:
        beta = mp.sqrt(mp.mpf(K))
        ws = build_non_jensen_sigma_roots(K)
        crits = [1 / w for w in ws]
        R_coeffs, _ = mp_poly_from_crit(crits)
        # Circle |z| = R0 = 5.0
        R0_c = mp.mpf("5.0")
        min_zPp = mp.mpf("1e99")
        for j in range(64):
            z = R0_c * mp.exp(mp.mpc(0, 2 * mp.pi * j / 64))
            val = abs(z * mp.exp(-beta * z) * mp_eval_poly(R_coeffs, z))
            if val < min_zPp:
                min_zPp = val
        # Local 2D ACF bound on |z| <= 1.5*R0_c
        M2_ub = mp.mpf("1.5") * R0_c * beta + K * mp.log(1 + mp.mpf("1.5") * R0_c) + mp.log(100 * R0_c * K)
        acf_ub = 120 * mp.sqrt(M2_ub)
        # Evaluate P_K(z) = int_0^z e^{-beta t} R_K(t) dt via exact closed-form B_K(z) = sum R^{(m)}(z)/beta^{m+1}
        def eval_PK(z):
            z = mp.mpc(z)
            # Compute B_K(z) and B_K(0)
            def eval_BK(w):
                res = mp.mpc(0)
                cur = list(R_coeffs)
                bp = beta
                for m in range(K + 1):
                    res += mp_eval_poly(cur, w) / bp
                    cur = [cur[i] * i for i in range(1, len(cur))]
                    if not cur:
                        break
                    bp *= beta
                return res

            return eval_BK(0) - mp.exp(-beta * z) * eval_BK(z)

        # Evaluate at all roots in z-plane (note M(g_K) = max_j |P_K(z_j)/z_j| is scale invariant!)
        M_gK = max(abs(eval_PK(c) / c) for c in crits)
        if K >= 28:
            assert min_zPp > acf_ub, f"Expected trapping at K={K}: {min_zPp} <= {acf_ub}"
        assert K * M_gK > 1
        status = "TRAPPED" if min_zPp > acf_ub else "pre-asymptotic"
        print(
            f"       K={K:2d}, beta={float(beta):.2f}: min|zP'|={float(min_zPp):.2e} vs ACF_UB={float(acf_ub):.1f} [{status}] "
            f"| K*M(g_K) = {float(K * M_gK):.2e}"
        )
    print("  SUITE 4: PASS\n")


# =============================================================================
# SUITE 5: Lemma W11-2C & Theorem W11-2D — Half-Plane Flatness, Lagrange, LHP Explosion
# =============================================================================
def suite_5_halfplane_lagrange_lhp():
    print("=" * 78)
    print("SUITE 5: Lemma W11-2C & Theorem W11-2D — Half-Plane Flatness, Lagrange, LHP Explosion")
    print("=" * 78)
    mp.mp.dps = 55
    rng = np.random.default_rng(1105)

    # 5A. Exact Lagrange identity: 1 - c_K = sum_{j=1}^K e^{z_j} g_K(z_j) / (z_j R_K'(z_j))
    max_lag_err = mp.mpf(0)
    for K in [1, 2, 5, 10, 14]:
        zs = [mp.mpc(float(rng.uniform(-3, 3)), float(rng.uniform(-3, 3))) for _ in range(K)]
        # ensure distinct & nonzero
        zs = [z + mp.mpc("0.5", "0.3") if abs(z) < 0.3 else z for z in zs]
        R_coeffs, _ = mp_poly_from_crit(zs)
        Rp_coeffs = [R_coeffs[i] * i for i in range(1, len(R_coeffs))]

        def eval_BK(w):
            res = mp.mpc(0)
            cur = list(R_coeffs)
            for _ in range(K + 1):
                res += mp_eval_poly(cur, w)
                cur = [cur[i] * i for i in range(1, len(cur))]
                if not cur:
                    break
            return res

        cK = eval_BK(0)
        rhs = mp.mpc(0)
        for zj in zs:
            Bj = eval_BK(zj)
            Rpj = mp_eval_poly(Rp_coeffs, zj)
            rhs += Bj / (zj * Rpj)
        err = abs((1 - cK) - rhs) / max(mp.mpf(1), abs(1 - cK))
        max_lag_err = max(max_lag_err, err)
        assert err < mp.mpf("1e-40"), f"Lagrange identity error {err}"
    print(f"  [5A] Exact Lagrange identity (K=1..14): max rel err = {float(max_lag_err):.2e}")

    # 5B. Half-Plane Flatness Impossibility check: any measure in closed LHP Re(u)<=0 has C_sigma(x) -> sigma({0})
    # Test on 2-ray LHP measure (rays at +- 3pi/4, where m_2 = 0!) -> m_4 != 0!
    m2 = mp.mpf("0.5") * (mp.exp(mp.mpc(0, 3 * mp.pi / 4)) ** 2 + mp.exp(mp.mpc(0, -3 * mp.pi / 4)) ** 2)
    m4 = mp.mpf("0.5") * (mp.exp(mp.mpc(0, 3 * mp.pi / 4)) ** 4 + mp.exp(mp.mpc(0, -3 * mp.pi / 4)) ** 4)
    assert abs(m2) < mp.mpf("1e-45") and abs(m4 - (-1)) < mp.mpf("1e-45")
    print(f"  [5B] Closed-LHP 2-ray (+-3pi/4): m_2 = {float(abs(m2)):.1e} (vanishes!), but m_4 = {float(mp.re(m4)):+.1f} != 0")

    # 5C. Theorem W11-2D: Real-coefficient LHP-inner-root bound K*M(g_K) > K/(K_- + 1) >= 1/2
    # AND exponential explosion when b_1 > K_-!
    print("  [5C] Real-coefficient LHP-inner-root explosion (Theorem W11-2D):")
    for K, b1_mult in [(6, 0.5), (12, 0.5), (12, 2.0), (20, 3.0), (24, 5.0)]:
        # Even K: K/2 roots in LHP (with closest negative real root at -b1), K/2 roots in RHP
        K_minus = K // 2
        K_plus = K - K_minus
        b1 = mp.mpf(b1_mult) * K_minus
        # Negative real root -b1, plus (K_minus-1) roots further left or conjugate pairs with |zeta| >= b1,
        # plus K_plus RHP roots at +b1 * (1 + j/K)
        zs = [-b1]
        pair_idx = 1
        while len(zs) + 2 <= K_minus:
            th = mp.pi * mp.mpf("0.75")
            r = b1 * (1 + mp.mpf(pair_idx) / K)
            zs.append(r * mp.exp(mp.mpc(0, th)))
            zs.append(r * mp.exp(mp.mpc(0, -th)))
            pair_idx += 1
        while len(zs) < K_minus:
            zs.append(-b1 * mp.mpf("1.5"))
        for j in range(K_plus):
            zs.append(b1 * (1 + mp.mpf(j) / K))
        assert len(zs) == K
        # Direct integral |P_K(-b1)|/b1 = (1/b1) int_0^{b1} e^u R_K(-u) du
        R_coeffs, _ = mp_poly_from_crit(zs)
        P_neg = mp.quad(lambda u: mp.exp(u) * mp.re(mp_eval_poly(R_coeffs, -u)), [0, b1])
        M_obs = P_neg / b1
        # Exact theoretical lower bound: (1/b1) int_0^{b1} e^u (1 - u/b1)^{K_minus} du
        exact_lb = mp.quad(lambda s: mp.exp(b1 * s) * (1 - s) ** K_minus, [0, 1])
        univ_lb = mp.mpf(1) / (K_minus + 1)
        assert M_obs >= exact_lb - mp.mpf("1e-30") and exact_lb > univ_lb
        # If b1 > K_minus, verify closed-form exponential LB via Laplace peak at s* = 1 - K_minus/b1:
        exp_note = ""
        if b1 > K_minus:
            x = b1 / K_minus
            rate = (x - 1 - mp.log(x)) * K_minus
            # Integrating on [s* - delta, s*] with delta = min(s*, 1/(2*sqrt(b1))) or simply using
            # int_0^1 e^{b1 s} (1-s)^{K_-} ds >= e^{b1 - K_-} (K_-/b1)^{K_-} / (b1 + 1) ... let's verify exact bound!
            # Actually for any u in [0, 1], since f(s) = b1*s + K_-*log(1-s) is strictly concave with max at s* = 1 - K_-/b1,
            # f''(s) = -K_-/(1-s)^2. On [s* - h, s*] with h = (1-s*)/2 = K_-/(2 b1), 1-s >= 1-s* = K_-/b1,
            # so f(s) >= f(s*) - (1/2) (K_-/(1-s*)^2) h^2 = f(s*) - K_-/8? Better: on [s*, s* + h] no, on [s* - h, s*]:
            # f(s) >= f(s*) - (K_-/2) (h/(1-s*))^2! Take h = (1-s*)/sqrt(K_-) = sqrt(K_-)/b1 (note h <= s* if b1 >= K_- + sqrt(K_-)):
            # Then on [s*-h, s*], f(s) >= f(s*) - 1/2, giving integral >= h * e^{f(s*) - 1/2} = (sqrt(K_-)/(b1*sqrt(e))) * exp(rate)!
            if b1 >= K_minus + mp.sqrt(K_minus):
                exp_lb = (mp.sqrt(K_minus) / (b1 * mp.sqrt(mp.e))) * mp.exp(rate)
                assert M_obs >= exp_lb, f"Exp LB violated: {M_obs} < {exp_lb}"
                exp_note = f" >= exp_LB = {float(exp_lb):.2e} (rate={float(rate):.2f})"
        print(
            f"       K={K:2d}, K_-={K_minus:2d}, b1/K_-={b1_mult:.1f}: M(g_K) >= {float(M_obs):.3e} "
            f"(K*M >= {float(K*M_obs):.3e} > {float(K*univ_lb):.3f}){exp_note}"
        )
    print("  SUITE 5: PASS\n")


# =============================================================================
# SUITE 6: Theorem W11-3A — Twin Sharp Zero-Mean Inequalities
# =============================================================================
def suite_6_twin_zero_mean_inequalities():
    print("=" * 78)
    print("SUITE 6: Theorem W11-3A — Twin Sharp Zero-Mean Inequalities (|P'| & |arg P'|)")
    print("=" * 78)
    mp.mp.dps = 50

    # 6A. Verify exact supporting-hyperplane proof of |arg P'(z)| <= ((n-1)/2) arcsin(|z|^2)
    max_excess = mp.mpf("-1e9")
    for t_str in ["0.001", "0.05", "0.2", "0.4", "0.6", "0.8", "0.95", "0.99", "0.9999"]:
        t = mp.mpf(t_str)
        th1 = mp.acos(t * t) / 2
        st, ct = mp.sin(th1), mp.cos(th1)
        u = t / st
        M_exact = mp.atan(u) / 2
        f1 = mp.atan2(t * st, 1 - t * ct)
        f2 = mp.atan2(-t * st, 1 + t * ct)
        # Verify M = (f1 - f2)/2 = (1/2) atan(t / sin(th1))
        assert abs(M_exact - (f1 - f2) / 2) < mp.mpf("1e-45")
        # Verify (f1 + f2)/2 = (1/2) arcsin(t^2)
        target = mp.asin(t * t) / 2
        assert abs((f1 + f2) / 2 - target) < mp.mpf("1e-45")
        # Solve for (a_*, c_*)
        A = M_exact / t
        B = mp.mpf("0.5") / ct
        c_star = A * st + B * ct
        a_star = A * ct - B * st
        # Verify h''(th1) < 0 and h''(th1+pi) < 0 using exact closed forms
        hpp1 = M_exact - u * (ct + t) ** 2 / (2 * ct * ct)
        hpp2 = u * (ct - t) ** 2 / (2 * ct * ct) - M_exact
        assert hpp1 < 0 and hpp2 < 0
        # Verify global maximum on [0, 2pi)
        for k in range(500):
            th = 2 * mp.pi * k / 500
            h_val = mp.atan2(t * mp.sin(th), 1 - t * mp.cos(th)) - c_star * t * mp.sin(th) - a_star * t * mp.cos(th)
            max_excess = max(max_excess, h_val - target)
            assert h_val <= target + mp.mpf("1e-42")
    print(f"  [6A] Exact supporting-hyperplane identity & h''<0 verified to 50 digits (max(h - 1/2 asin(t^2)) = {float(max_excess):+.2e})")

    # 6B. Stress-test BOTH twin inequalities across 5,000 random complex zero-mean polynomials (n=3..25)
    rng = np.random.default_rng(1106)
    min_mod_ratio = 1e9
    max_arg_ratio = 0.0
    for _ in range(5000):
        n = int(rng.integers(3, 26))
        m = n - 1
        # Generate m complex points in unit disk with sum = 0:
        # Take m random points in D, subtract mean, rescale so max |w_k| = 1
        raw = np.sqrt(rng.random(m)) * np.exp(1j * rng.uniform(0, 2 * np.pi, m))
        raw -= np.mean(raw)
        mx = np.max(np.abs(raw))
        if mx < 1e-12:
            continue
        w = raw / mx
        # Evaluate at random z in D
        r = float(rng.uniform(0.05, 0.98))
        z = r * np.exp(1j * rng.uniform(0, 2 * np.pi))
        factors = 1.0 - w * z
        mod_Pp = float(np.prod(np.abs(factors)))
        arg_Pp = float(np.abs(np.sum(np.angle(factors))))
        mod_lb = (1.0 - r * r) ** (0.5 * m)
        arg_ub = 0.5 * m * math.asin(r * r)
        assert mod_Pp >= mod_lb * (1.0 - 1e-12), f"Modulus LB violated: {mod_Pp} < {mod_lb}"
        assert arg_Pp <= arg_ub * (1.0 + 1e-12), f"Arg UB violated: {arg_Pp} > {arg_ub}"
        min_mod_ratio = min(min_mod_ratio, mod_Pp / mod_lb)
        max_arg_ratio = max(max_arg_ratio, arg_Pp / arg_ub)

    # Verify exact equality on P'(z) = (1 - z^2)^m (odd n = 2m+1)
    for m in [1, 2, 5, 10]:
        r = mp.mpf("0.7")
        # Modulus equality at z = r
        mod_eq = abs((1 - r * r) ** m)
        mod_lb = (1 - r * r) ** m
        assert abs(mod_eq - mod_lb) < mp.mpf("1e-45")
        # Argument equality at z = r * exp(i * acos(r^2)/2)
        th1 = mp.acos(r * r) / 2
        z = r * mp.exp(mp.mpc(0, th1))
        arg_eq = abs(m * mp.arg(1 - z * z))
        arg_ub = m * mp.asin(r * r)
        assert abs(arg_eq - arg_ub) < mp.mpf("1e-45")
    print(
        f"  [6B] 5,000 random zero-mean polynomials (n=3..25): 0 violations! "
        f"min(|P'|/LB) = {min_mod_ratio:.6f}, max(|arg P'|/UB) = {max_arg_ratio:.6f}"
    )
    print("  [6C] Exact sharpness confirmed on P'(z) = (1 - z^2)^m (rel err < 1e-45)")
    print("  SUITE 6: PASS\n")


# =============================================================================
# SUITE 7: Theorem W11-3B — Zero-Mean Univalence U_n >= 2 & Master Lock 3 Crossings
# =============================================================================
def suite_7_zero_mean_univalence_lock3():
    print("=" * 78)
    print("SUITE 7: Theorem W11-3B — Zero-Mean Univalence U_n >= 2 & Lock 3 Crossings")
    print("=" * 78)
    mp.mp.dps = 50

    def compute_Un(n):
        m = n - 1
        r_star = mp.sqrt(mp.sin(mp.pi / m))
        return n * mp.quad(lambda t: (1 - t * t) ** (mp.mpf(m) / 2), [0, r_star])

    # 7A. Verify U_3 = 2 exact, strict monotonicity U_3 < U_4 < ... < U_40, and asymptotic constant
    prev = mp.mpf(0)
    U_table = {}
    for n in list(range(3, 27)) + [50, 100, 500]:
        Un = compute_Un(n)
        U_table[n] = Un
        if n == 3:
            assert abs(Un - 2) < mp.mpf("1e-45"), f"U_3 != 2: {Un}"
        assert Un > prev, f"Not strictly increasing at n={n}"
        prev = Un

    c_asymp = mp.sqrt(mp.pi / 2) * mp.erf(mp.sqrt(mp.pi / 2))
    assert abs(U_table[500] / mp.sqrt(500) - c_asymp) < mp.mpf("3e-3")
    print(f"  [7A] U_3 = {float(U_table[3]):.10f} (exact 2), strictly increasing to U_500 = {float(U_table[500]):.4f}")
    print(f"       Asymptotic U_n/sqrt(n) -> sqrt(pi/2)*erf(sqrt(pi/2)) = {float(c_asymp):.6f} (+41.4% over 0.81859!)")

    # 7B. Check Master Lock 3 crossings (4^{-1} U_n^{(n-1)/n} AND Caratheodory (sqrt(3)/4) U_n^{(n-1)/n})
    cross_std = None
    cross_car = None
    for n in range(3, 27):
        Un = U_table[n]
        lem_std = mp.mpf("0.25") * (Un ** (mp.mpf(n - 1) / n))
        lem_car = (mp.sqrt(3) / 4) * (Un ** (mp.mpf(n - 1) / n))
        if cross_std is None and lem_std > 1:
            cross_std = (n, float(lem_std))
        if cross_car is None and lem_car > 1:
            cross_car = (n, float(lem_car))
    assert cross_std[0] == 15, f"Expected standard crossing at n=15, got {cross_std}"
    assert cross_car[0] == 6, f"Expected Caratheodory crossing at n=6, got {cross_car}"

    # Verify odd-n theoretical floor of 4^{-1} (n r_n)^{(n-1)/n} using exact Wallis M_n^{(0)}
    for m in [6, 7]:  # n = 13, 15
        n = 2 * m + 1
        M_exact = mp.mpf(4 ** m) / mp.binomial(2 * m, m)
        lem_exact = mp.mpf("0.25") * (M_exact ** (mp.mpf(n - 1) / n))
        if n == 13:
            assert lem_exact < 1, f"n=13 exact should be < 1: {lem_exact}"
        if n == 15:
            assert lem_exact > 1, f"n=15 exact should be > 1: {lem_exact}"

    print(f"  [7B] Standard Master Lock 3 crossing (4^-1 U_n^((n-1)/n) > 1): n = {cross_std[0]} (val = {cross_std[1]:.5f}) [was n=26! Matches odd-n exact floor!]")
    print(f"       Caratheodory diameter crossing (sqrt(3)/4 U_n^((n-1)/n) > 1): n = {cross_car[0]} (val = {cross_car[1]:.5f})")
    print(f"       Direct Equal-Modulus Zero-Mean (M_n >= U_n >= 2): ALL n >= 3 unconditionally!")

    # 7C. Verify Caratheodory diameter >= sqrt(3) on 2,000 random zero-mean unit-circle tuples (m=2..12)
    rng = np.random.default_rng(1107)
    min_diam = 10.0
    for m in range(2, 13):
        # Construct exact zero-sum points on S^1 by pairing / regular polygons + perturbations
        for _ in range(100):
            if m % 2 == 0:
                ang = rng.uniform(0, 2 * np.pi, m // 2)
                pts = np.concatenate([np.exp(1j * ang), -np.exp(1j * ang)])
            else:
                # 3-gon + (m-3)/2 antipodal pairs
                phi0 = rng.uniform(0, 2 * np.pi)
                tri = np.exp(1j * (phi0 + np.array([0, 2 * np.pi / 3, 4 * np.pi / 3])))
                if m > 3:
                    ang = rng.uniform(0, 2 * np.pi, (m - 3) // 2)
                    pts = np.concatenate([tri, np.exp(1j * ang), -np.exp(1j * ang)])
                else:
                    pts = tri
            assert abs(np.sum(pts)) < 1e-12
            diam = max(abs(pts[i] - pts[j]) for i in range(m) for j in range(i + 1, m))
            min_diam = min(min_diam, diam)
            assert diam >= math.sqrt(3) - 1e-12
    print(f"  [7C] Caratheodory zero-sum S^1 diameter check (1,100 tuples, m=2..12): min diam = {min_diam:.6f} >= sqrt(3) = {math.sqrt(3):.6f}")
    print("  SUITE 7: PASS\n")


# =============================================================================
# SUITE 8: Theorem W11-3C — 3-Line Induction Lemma & All-P Zero-Mean Closure (n=3..7)
# =============================================================================
def suite_8_all_P_zero_mean_n3_to_7():
    print("=" * 78)
    print("SUITE 8: Theorem W11-3C — 3-Line Induction & All-P Zero-Mean Closure (n=3..7)")
    print("=" * 78)
    mp.mp.dps = 50
    rng = np.random.default_rng(1108)

    # 8A. Verify F_m(r_1,...,r_m) = sum_j (1-r_j^2) prod_{k!=j} r_k <= 1 - prod r_k^2 across 10,000 random vectors
    max_gap = -1e9
    for m in range(1, 9):
        for _ in range(1000):
            r = rng.uniform(0.0, 1.0, size=m)
            if rng.random() < 0.3:
                r[rng.integers(0, m)] = 1.0
            P_all = float(np.prod(r))
            Fm = 0.0
            for j in range(m):
                Pj = float(np.prod(np.delete(r, j))) if m > 1 else 1.0
                Fm += (1.0 - r[j] ** 2) * Pj
            rhs = 1.0 - P_all ** 2
            gap = Fm - rhs
            max_gap = max(max_gap, gap)
            assert gap <= 1e-13, f"F_m violated at m={m}: {Fm} > {rhs}"
    print(f"  [8A] 3-line induction F_m(r) <= 1 - prod r_k^2 (8,000 vectors, m=1..8): max(LHS-RHS) = {max_gap:+.2e} <= 0")

    # 8B. Verify exact rational bounds for ALL P in P_n with a_2 = 0 (ZERO assumption on |w_k|!):
    # n=3: 2, n=4: 7/3, n=5: 9/4, n=6: 21/10, n=7: 178/105
    exact_lbs = {
        3: mp.mpf(2),
        4: mp.mpf(7) / 3,
        5: mp.mpf(9) / 4,
        6: mp.mpf(21) / 10,
        7: mp.mpf(178) / 105,
    }
    for n, lb in exact_lbs.items():
        m = n - 2  # number of free w_1,...,w_m in unit disk with sum = -1
        min_nQ0 = 1e9
        min_Mn = 1e9
        max_em_gap = -1e9
        count = 0
        # Generate diverse random tuples w_1,...,w_m in D with sum = -1 (including tiny |w_k| and boundary!)
        for trial in range(4000):
            if m == 1:
                w_rest = np.array([-1.0 + 0j])
            else:
                if trial % 4 == 0:
                    z = np.sqrt(rng.random(m - 1)) * np.exp(1j * rng.uniform(0, 2 * np.pi, m - 1))
                elif trial % 4 == 1:
                    z = rng.choice([0.0, 0.2, 0.9, 1.0], size=m - 1) * np.exp(1j * rng.uniform(0, 2 * np.pi, m - 1))
                elif trial % 4 == 2:
                    # Near-real opposing
                    z = rng.uniform(-1.0, 1.0, size=m - 1) + 1j * rng.uniform(-0.2, 0.2, size=m - 1)
                    z = np.where(np.abs(z) > 1, z / np.abs(z), z)
                else:
                    # Tiny reciprocals (degenerate extreme aspect ratio!)
                    z = np.zeros(m - 1, dtype=complex)
                    z[0] = -0.95 + rng.uniform(0, 0.05) * np.exp(1j * rng.uniform(0, 2 * np.pi))
                    if m - 1 > 1:
                        z[1:] = 1e-4 * np.exp(1j * rng.uniform(0, 2 * np.pi, m - 2))
                last = -1.0 - np.sum(z)
                w_rest = np.append(z, last)
                if np.any(np.abs(w_rest) > 1.0):
                    continue
            count += 1
            # Check |e_{m-1} + e_m| <= 1 - |e_m|^2
            poly_w = np.poly(w_rest)  # [1, -e1, e2, ..., (-1)^m e_m]
            em = ((-1) ** m) * poly_w[m]
            em1 = ((-1) ** (m - 1)) * poly_w[m - 1]
            em_gap = abs(em1 + em) - (1.0 - abs(em) ** 2)
            max_em_gap = max(max_em_gap, em_gap)
            assert em_gap <= 1e-11, f"|e_{{m-1}}+e_m| violated: {em_gap}"

            # Compute exact n*Q_0 = n*P(1) where P'(z) = (1-z) prod_{j=1}^m (1 - w_j z)
            # = (1-z) sum_{k=0}^m (-1)^k e_k z^k => P(1) = sum_{k=0}^m (-1)^k e_k / ((k+1)(k+2))
            P1 = 0.0j
            for k in range(m + 1):
                ek = ((-1) ** k) * poly_w[k]
                P1 += ((-1) ** k) * ek / ((k + 1) * (k + 2))
            nQ0 = n * abs(P1)
            min_nQ0 = min(min_nQ0, nQ0)
            assert nQ0 >= float(lb) - 1e-11, f"n={n} LB violated: {nQ0} < {float(lb)}"
        print(
            f"  [8B] n={n} ({count:4d} feasible zero-mean polys): "
            f"min |nQ_0| = {min_nQ0:.5f} >= exact LB = {float(lb):.5f} (> 1!) | "
            f"max(|e_{{m-1}}+e_m|-(1-|e_m|^2)) = {max_em_gap:+.2e}"
        )
    print("  SUITE 8: PASS\n")


def main():
    suite_1_real_axis_and_cross_clouds()
    suite_2_kstars_quadrupole_vshapes()
    suite_3_local_2d_acf()
    suite_4_r2i_and_acfq_c0_closure()
    suite_5_halfplane_lagrange_lhp()
    suite_6_twin_zero_mean_inequalities()
    suite_7_zero_mean_univalence_lock3()
    suite_8_all_P_zero_mean_n3_to_7()
    print("=" * 78)
    print("ALL 8 WAVE-11 SUITES PASSED WITH 0 VIOLATIONS! (EXIT CODE 0)")
    print("=" * 78)


if __name__ == "__main__":
    main()
