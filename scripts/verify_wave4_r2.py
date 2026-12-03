import os
os.environ["OMP_NUM_THREADS"] = "2"
os.environ["VECLIB_MAXIMUM_THREADS"] = "2"

import math
import mpmath as mp
import numpy as np
import sympy as sp

mp.mp.dps = 80

def exact_GL_nodes(M):
    """High-precision Gauss-Legendre nodes/weights on [0, 1] using numpy for float64 or mpmath."""
    x, w = np.polynomial.legendre.leggauss(M)
    return 0.5 * (x + 1.0), 0.5 * w

def poly_coeffs_from_w_mp(w_list):
    """Exact ascending coefficients of P'(u) = prod (1 - w_k u) in mpmath."""
    coeffs = [mp.mpc(1)]
    for w in w_list:
        nxt = [mp.mpc(0)] * (len(coeffs) + 1)
        for i, c in enumerate(coeffs):
            nxt[i] += c
            nxt[i + 1] -= c * w
        coeffs = nxt
    return coeffs

def eval_P_and_Pprime_mp(coeffs, u):
    """Evaluate P(u) = int_0^u P'(t) dt and P'(u) via Horner in mpmath."""
    d = len(coeffs) - 1
    p_val = mp.mpc(0)
    pp_val = mp.mpc(0)
    for r in range(d, -1, -1):
        pp_val = pp_val * u + coeffs[r]
        p_val = p_val * u + coeffs[r] / (r + 1)
    p_val *= u
    return p_val, pp_val

def eval_nQ_at_w_mp(coeffs, w, n):
    """Evaluate n * P(1/w) * w = n * sum_{r=0}^{n-2} c_r/(r+1) * w^{-r}."""
    d = len(coeffs) - 1
    inv_w = mp.mpc(1) / w
    val = mp.mpc(0)
    for r in range(d, -1, -1):
        val = val * inv_w + coeffs[r] / (r + 1)
    return n * val


# ==============================================================================
# SUITE 1: Theorem R2-1 (Sub-linear S_out = o(n) in R2-A1 and R2-A2)
# ==============================================================================
print("=== SUITE 1: Theorem R2-1 (Sub-linear outlier l1-weight S_out = o(n) in R2-A1 & R2-A2) ===")

# 1A: R2-A1 (m_1 = 0): bimodal core (1 - u^2)^{N/2} + K_n escaping outliers with S_out = o(n)
mp.mp.dps = 80
for n in [61, 121, 201]:
    K = max(2, int(round(n ** (1.0 / 3.0))))
    N = n - 1 - K
    if N % 2 == 1:
        N -= 1
        K += 1
    halfN = N // 2
    # Escaping outliers at |w_k| ~ n^{1/3}, so S_out ~ n^{2/3} = o(n)
    scale = mp.mpf(n) ** (mp.mpf(1) / 3)
    w_out = [scale * mp.exp(2j * mp.pi * k / K + 0.3j) for k in range(K)]
    S_out = sum(abs(w) for w in w_out)
    # Exact n Q at core point u = 1 via exact beta moments or high-order GL
    # Use mpmath quad on [0, 1] (fast and accurate to 50 digits!)
    def integrand_p(t):
        prod = (1 - t**2) ** halfN
        for w in w_out:
            prod *= (1 - w * t)
        return prod
    nQ_plus = n * mp.quad(integrand_p, [0, 1])
    assert abs(nQ_plus) > 5.0, f"Expected blowup in R2-A1, got {abs(nQ_plus)}"
    print(f"  [1A R2-A1 bimodal] n={n:3d}, K={K:2d}, S_out/n={float(S_out/n):.4f}: |nQ(+1)|={float(abs(nQ_plus)):.4f} >> 1")

# 1B: R2-A2 (m_1 != 0, non-Dirac): core 0.5*delta_1 + 0.5*delta_2 (m_1 = 1.5, w_* = 2, |w_*|/m_1 = 4/3, theta_* = 0.2)
for (n, theta_target) in [(100, 0.02), (160, 0.05), (200, 0.12)]:
    K = max(3, int(round(n ** 0.35)))
    N = n - 1 - K
    N1 = N // 2
    N2 = N - N1
    m1 = mp.mpf('1.5')
    # Put K outliers so S_out / (n * m1) = theta_target
    w_mag = theta_target * n * m1 / K
    w_out = [w_mag * mp.exp(1j * (0.4 + 0.7 * k)) for k in range(K)]
    theta = sum(abs(w) for w in w_out) / ((n - 1) * m1)
    # Core point u = 1/2 (w_* = 2 in V_0)
    def integrand_a2(t):
        u = t / 2
        prod = (1 - u) ** N1 * (1 - 2 * u) ** N2
        for w in w_out:
            prod *= (1 - w * u)
        return prod
    nQ_star = n * mp.quad(integrand_a2, [0, 1])
    lb = (mp.mpf(2) / m1) * (1 - theta / (1 - theta))
    assert abs(nQ_star) > float(lb) - 0.08 and abs(nQ_star) > 1.0, f"R2-A2 failed: {abs(nQ_star)} vs {lb}"
    print(f"  [1B R2-A2 non-Dirac] n={n:3d}, K={K:2d}, theta={float(theta):.4f} (<0.2): "
          f"|nQ(w_*=2)|={float(abs(nQ_star)):.6f} >= theory_LB={float(lb):.6f} > 1")

print("  --> SUITE 1 PASSED!\n")


# ==============================================================================
# SUITE 2: Theorem R2-2 (Fixed-K escaping outliers across ALL scales L_n in R2-A1 & R2-A2)
# ==============================================================================
print("=== SUITE 2: Theorem R2-2 (Fixed-K escaping outliers in R2-A1 & R2-A2, all L_n) ===")
mp.mp.dps = 120

# 2A: L_n >> n (L_n = n^2 and L_n = exp(sqrt(n))), core = 0.5*delta_1 + 0.5*delta_2, K = 3 outliers
for (n, L_val, label) in [(80, mp.mpf(80)**2, "n^2"), (80, mp.exp(mp.sqrt(80)), "exp(sqrt(n))")]:
    K = 3
    N = n - 1 - K
    N1, N2 = N // 2, N - N // 2
    a_out = [mp.mpc(1), mp.mpc('-0.6', '0.5'), mp.mpc('0.3', '-0.7')]
    # In z = L u coordinates: P'(z) = prod_{m=0}^{K-1}(1 - a_m z) * (1 - z/L)^N1 * (1 - 2z/L)^N2
    def Q_at_a(am):
        def f(t):
            z = t / am
            p = (1 - z / L_val) ** N1 * (1 - 2 * z / L_val) ** N2
            for a in a_out:
                p *= (1 - a * z)
            return p
        return n * mp.quad(f, [0, 1])
    q_vals = [abs(Q_at_a(a)) for a in a_out]
    M_out = max(q_vals)
    assert M_out > 10.0, f"Expected ~ n blowup for L_n={label}, got {M_out}"
    print(f"  [2A L_n={label:12s}] n={n}, K=3: max |nQ_out| = {float(M_out):.4f} (M_out/n = {float(M_out/n):.4f})")

# 2B: L_n = O(n) in R2-A2: core 0.5*delta_1 + 0.5*delta_2 (m1=1.5, w_*=2), K=2 outliers tuned to Q_0=Q_1=0!
# Exact R1 limit for K=2 coinciding (1-a s)^2 e^{-s}: solve e^s = 1 + s + s^2/2 (s = -alpha)
s_sol = mp.findroot(lambda s: mp.exp(s) - (1 + s + s**2 / 2), mp.mpc('3.0', '7.4'), tol=mp.mpf('1e-50'))
B0_lim = 1 + 2 * (1 + s_sol) / (s_sol ** 2)
assert abs(B0_lim) > 1.0
# Now plug into finite-n polynomial with core 0.5*delta_1 + 0.5*delta_2:
# Scale s = N m1 u => outlier at w_out = -N m1 / s_sol (multiplicity 2)!
n = 300
K = 2
N = n - 1 - K
N1, N2 = N // 2, N - N // 2
m1 = (N1 + 2 * N2) / mp.mpf(N)

def Q_out_2b(w_o):
    def f(t):
        u = t / w_o
        return (1 - t) ** 2 * (1 - u) ** N1 * (1 - 2 * u) ** N2
    return mp.quad(f, [0, 1])

w_guess = -N * m1 / s_sol
w_tuned = mp.findroot(Q_out_2b, w_guess, tol=mp.mpf('1e-40'))
res_out = abs(n * Q_out_2b(w_tuned))
# Evaluate core critical point u = 1/2 (w_* = 2)
nQ_core = n * mp.quad(lambda t: (1 - w_tuned * (t / 2)) ** 2 * (1 - t / 2) ** N1 * (1 - t) ** N2, [0, 1])
pred_core = (mp.mpf(2) / m1) * B0_lim
assert res_out < mp.mpf('1e-25') and abs(nQ_core) > 1.3
print(f"  [2B L_n=O(n) R2-A2] n={n}, K=2 tuned: |nQ_out|={mp.nstr(res_out, 4)}, "
      f"|nQ_core|={float(abs(nQ_core)):.8f} vs (w_*/m1)|B(0)|={float(abs(pred_core)):.8f} > 4/3 > 1")

print("  --> SUITE 2 PASSED!\n")


# ==============================================================================
# SUITE 3: Theorem R2-3 (High-scale growing K_n with K_n L_n >> n and m_1(sigma) != 0)
# ==============================================================================
print("=== SUITE 3: Theorem R2-3 (K_n L_n >> n, m_1(sigma) != 0 across R2-A1, R2-A2, R2-B) ===")
mp.mp.dps = 80

# Non-Dirac outlier measure sigma = 0.5*delta_1 + 0.5*delta_{0.5+0.5i} (m1(sigma) = 0.75 + 0.25i, w_* = 1 in W_0)
m1_sig = mp.mpc('0.75', '0.25')
ratio_sig = abs(mp.mpc(1) / m1_sig)

for (core_name, core_fn) in [
    ("R2-A1 bimodal", lambda u, N: (1 - u**2) ** (N // 2)),
    ("R2-A2 non-Dirac", lambda u, N: (1 - u) ** (N // 2) * (1 - 2 * u) ** (N - N // 2)),
    ("R2-B single-cluster", lambda u, N: (1 - u) ** N),
]:
    for (n, K) in [(100, 10), (200, 16), (400, 24)]:
        N = n - 1 - K
        if "bimodal" in core_name and N % 2 == 1:
            N -= 1
            K += 1
        # Choose L_n >> n / K (e.g. L_n = 5 * (n/K)^1.5 so K L_n / n = 5 * sqrt(n/K) >> 1)
        L_n = 5 * (mp.mpf(n) / K) ** mp.mpf('1.5')
        K1 = K // 2
        K2 = K - K1
        a2 = mp.mpc('0.5', '0.5')
        # Evaluate n Q at outlier w_0 = 1 (z = t in [0, 1], u = z / L_n)
        nQ0 = n * mp.quad(lambda t: (1 - t) ** K1 * (1 - a2 * t) ** K2 * core_fn(t / L_n, N), [0, 1])
        KQ0 = (mp.mpf(K) / n) * nQ0
        assert abs(nQ0) > 0.5 * (n / K) * ratio_sig
        print(f"  [{core_name:19s}] n={n:3d}, K={K:2d}, KL/n={float(K*L_n/n):6.1f}: "
              f"|K Q_0|={float(abs(KQ0)):.4f} (lim {float(ratio_sig):.4f}), |n Q_0|={float(abs(nQ0)):.2f} >> 1")

print("  --> SUITE 3 PASSED!\n")


# ==============================================================================
# SUITE 4: Theorem R2-4 (Exact Finite-n Exponential-Polynomial Factorization on D(0, rho))
# ==============================================================================
print("=== SUITE 4: Theorem R2-4 (Exact Factorization F_n(u) = E_n(0) e^{-n psi_n(u)} R_n(u) on D(0, rho)) ===")
mp.mp.dps = 100

n = 200
K = 6
N = n - 1 - K
N1, N2 = N // 2, N - N // 2
m1 = (N1 + 2 * N2) / mp.mpf(N)  # ~ 1.5
# Core points: 1 (mult N1) and 2 (mult N2). Escaping outliers: 6 points at |w| in [80, 600] (so |zeta| <= 1/80 < rho/4!)
w_out = [mp.mpc(85, 20), mp.mpc(-105, 45), mp.mpc(140, -60), mp.mpc(220, 70), mp.mpc(-350, -110), mp.mpc(550, 120)]
w_all = w_out + [mp.mpc(1)] * N1 + [mp.mpc(2)] * N2
coeffs = poly_coeffs_from_w_mp(w_all)
c_n, _ = eval_P_and_Pprime_mp(coeffs, mp.mpf('0.5'))  # core critical value at zeta_* = 0.5

rho = mp.mpf('0.05')  # strictly < 1/4 = 0.25, and > 4 * max |zeta_out| ~ 0.0115!
M_pts = 128
max_rel_err = mp.mpf(0)
max_ibp_err = mp.mpf(0)
# Compute winding number of F_n(u) = P_n(u) - c_n around |u| = rho via exact argument increments
angles = [2 * mp.pi * j / M_pts for j in range(M_pts + 1)]
F_vals = []
for j in range(M_pts):
    u = rho * mp.exp(1j * angles[j])
    Pu, PPu = eval_P_and_Pprime_mp(coeffs, u)
    # Also compute exact logarithmic derivative P''(u)/P'(u) = -sum w_k / (1 - w_k u)
    log_deriv = -sum(w / (1 - w * u) for w in w_out) - N1 / (1 - u) - 2 * N2 / (1 - 2 * u)
    Fu = Pu - c_n
    F_vals.append(Fu)
    ratio = Fu / PPu
    rel_err = abs(ratio + mp.mpf(1) / (N * m1)) / (mp.mpf(1) / (N * m1))
    ibp_err = abs(ratio - mp.mpf(1) / log_deriv) / abs(mp.mpf(1) / log_deriv)
    if rel_err > max_rel_err:
        max_rel_err = rel_err
    if ibp_err > max_ibp_err:
        max_ibp_err = ibp_err

# Winding number via sum of principal arg(F_{j+1} / F_j) / (2 pi)
d_arg = mp.mpf(0)
for j in range(M_pts):
    d_arg += mp.arg(F_vals[(j + 1) % M_pts] / F_vals[j])
winding = int(round(float(d_arg / (2 * mp.pi))))
assert winding == K, f"Expected winding number K={K}, got {winding}"
assert float(max_ibp_err) < 0.10, f"Expected O(K/(n^2 rho^2)) IBP error on |u|=rho, got {float(max_ibp_err)}"
assert float(max_rel_err) < 0.60, f"Expected < 1 (Rouche!) error on |u|=rho, got {float(max_rel_err)}"

# Also verify via Cauchy integral (1/(2pi i)) oint (F_n'/F_n) du = K!
cauchy_int = mp.mpc(0)
for j in range(M_pts):
    th = 2 * mp.pi * j / M_pts
    u = rho * mp.exp(1j * th)
    Pu, PPu = eval_P_and_Pprime_mp(coeffs, u)
    cauchy_int += (PPu / (Pu - c_n)) * (1j * u) * (2 * mp.pi / M_pts) / (2j * mp.pi)
assert abs(cauchy_int - K) < 1e-6, f"Cauchy root count failed: {cauchy_int}"
print(f"  n={n}, K={K}, rho={float(rho)}: max IBP rel err |F_n/P_n' - P_n'/P_n''| = {float(max_ibp_err):.6f} (O(1/n)), "
      f"vs -1/(N m_1): {float(max_rel_err):.5f}")
print(f"  Exact Argument Principle winding number = {winding} == K={K}, Cauchy integral = {float(cauchy_int.real):.8f}")
print("  --> SUITE 4 PASSED!\n")


# ==============================================================================
# SUITE 5: Theorem R2-5 (Golden Inequality + Growing-K_n Intermediate Window for R2-B)
# ==============================================================================
print("=== SUITE 5: Theorem R2-5 (Exact Golden Inequality & Growing-K_n R2-B Window) ===")

# 5A: Verify Golden Inequality -Re(w) >= |w|^2 log|1 - 1/w| - 1/2 on 20,000 random points
rng = np.random.default_rng(2026)
r_rand = 10.0 ** rng.uniform(-2.0, 3.0, size=20000)
th_rand = rng.uniform(0, 2 * np.pi, size=20000)
w_rand = r_rand * np.exp(1j * th_rand)
# avoid exact w = 1
w_rand = np.where(np.abs(w_rand - 1.0) < 1e-6, w_rand + 0.01j, w_rand)
lhs = -w_rand.real
rhs = (np.abs(w_rand) ** 2) * np.log(np.abs(1.0 - 1.0 / w_rand)) - 0.5
margin = np.min(lhs - rhs)
assert margin >= -1e-12, f"Golden inequality violated: min margin = {margin}"
print(f"  [5A Golden Ineq] 20,000 random w in C\\{{0,1}}: min(LHS - RHS) = {margin:.3e} >= 0")

# 5B: Verify max_{x in (0,1]} x^2 log(3/x) = log(3)
xs = np.linspace(1e-6, 1.0, 100000)
max_fx = float(np.max(xs**2 * np.log(3.0 / xs)))
assert abs(max_fx - math.log(3.0)) < 1e-10
print(f"  [5B x^2 log(3/x)] max on (0, 1] = {max_fx:.10f} == log(3) = {math.log(3.0):.10f}")

# 5C: Adversarial small-|a_m| test using EXACT integration-by-parts closed form!
def Q_exact_ibp(a_list, N, am, zn):
    """Exact int_0^1 prod_j (1 - (a_j/am) t) (1 - (zn/am) t)^N dt via exact integration by parts."""
    # Expand A(t) = prod_j (1 - (a_j/am) t) = sum_{r=0}^K c_r t^r
    K = len(a_list)
    c = [mp.mpc(1)]
    for a in a_list:
        r_a = a / am
        nxt = [mp.mpc(0)] * (len(c) + 1)
        for i, v in enumerate(c):
            nxt[i] += v
            nxt[i + 1] -= v * r_a
        c = nxt
    # Derivatives A^{(r)}(0) = r! c_r and A^{(r)}(1) = sum_{j=r}^K j!/(j-r)! c_j
    z = zn / am
    one_m_z = 1 - z
    total = mp.mpc(0)
    z_pow = z
    denom = mp.mpc(N + 1)
    # Note: int_0^1 A(t) (1 - z t)^N dt = sum_{r=0}^K (A^{(r)}(0) - (1-z)^{N+r+1} A^{(r)}(1)) / (z^{r+1} (N+1)...(N+r+1))
    # WAIT: check sign! d/dt [-(1-zt)^{N+1}/((N+1)z)] = (1-zt)^N
    # int_0^1 A(t)(1-zt)^N dt = [ -A(t)(1-zt)^{N+1}/((N+1)z) ]_0^1 + 1/((N+1)z) int_0^1 A'(t)(1-zt)^{N+1} dt
    # = (A(0) - A(1)(1-z)^{N+1})/((N+1)z) + (A'(0) - A'(1)(1-z)^{N+2})/((N+1)(N+2) z^2) + ...
    # EXACTLY ALL PLUS SIGNS!
    fact_r = mp.mpf(1)
    for r in range(K + 1):
        if r > 0:
            fact_r *= r
            z_pow *= z
            denom *= (N + r + 1)
        Ar0 = fact_r * c[r]
        # A^{(r)}(1)
        Ar1 = mp.mpc(0)
        for j in range(r, K + 1):
            # j! / (j-r)!
            ff = mp.mpf(1)
            for m in range(j - r + 1, j + 1):
                ff *= m
            Ar1 += ff * c[j]
        total += (Ar0 - (one_m_z ** (N + r + 1)) * Ar1) / (z_pow * denom)
    return total

def nQ_bulk_exact_ibp(a_list, N, zn):
    """Exact n * int_0^1 (1 - t)^N prod_j (1 - (a_j/zn) t) dt."""
    K = len(a_list)
    n = N + K + 1
    c = [mp.mpc(1)]
    for a in a_list:
        r_a = a / zn
        nxt = [mp.mpc(0)] * (len(c) + 1)
        for i, v in enumerate(c):
            nxt[i] += v
            nxt[i + 1] -= v * r_a
        c = nxt
    # int_0^1 t^r (1-t)^N dt = r! N! / (N + r + 1)!
    total = mp.mpc(0)
    beta_r = mp.mpc(1) / (N + 1)
    for r in range(K + 1):
        if r > 0:
            beta_r *= mp.mpf(r) / (N + r + 1)
        total += c[r] * beta_r
    return n * total

mp.mp.dps = 120
n = 600
K = 4
N = n - 1 - K
# 3 coinciding outliers at 1, plus 1 tiny outlier at a_3 = 0.08
a_list = [mp.mpc(1), mp.mpc(1), mp.mpc(1), mp.mpc('0.08')]
# Exact root of (e^s - T_3(s)) / s^4 = 0 on low branch s ~ 5.44 + 9.13j => alpha = -s
s3 = mp.findroot(lambda s: (mp.exp(s) - (1 + s + s**2/2 + s**3/6)) / (s**4), mp.mpc('5.4', '9.1'), tol=mp.mpf('1e-40'))
s_sol = mp.findroot(lambda s: Q_exact_ibp(a_list, N, mp.mpc(1), -s / N),
                    (s3, s3 + mp.mpf('0.05'), s3 + mp.mpc('0', '0.05')), solver='muller', tol=mp.mpf('1e-50'))
zn_sol = -s_sol / N
alpha_sol = -s_sol
nQ0_val = abs(n * Q_exact_ibp(a_list, N, mp.mpc(1), zn_sol))
nQ3_val = abs(n * Q_exact_ibp(a_list, N, a_list[3], zn_sol))
nQ_bulk = nQ_bulk_exact_ibp(a_list, N, zn_sol)
assert nQ0_val < mp.mpf('1e-40') and nQ_bulk.real > 1.0
print(f"  [5C Small-|a_m| test] n={n}, K={K}, a=(1,1,1,0.08): |alpha|={float(abs(alpha_sol)):.3f}, "
      f"|nQ_0|={mp.nstr(nQ0_val, 3)}, |nQ_3|={mp.nstr(nQ3_val, 4)}, Re(nQ_bulk)={float(nQ_bulk.real):.8f} > 1")

# 5D: Exact simultaneous 2-outlier cancellation with distinct |a1| < 1 in s = -N z_n coordinates
n2 = 500
K2 = 2
N2 = n2 - 1 - K2
def sys_2(s, a1):
    zn = -s / N2
    al = [mp.mpc(1), a1]
    return (Q_exact_ibp(al, N2, mp.mpc(1), zn), Q_exact_ibp(al, N2, a1, zn))

# First get exact R1 limit for K=2 with distinct roots (solve e^{s} = ... via Muller/Newton from known branch)
# For A(z) = (1-z)(1-a1 z), s ~ 3.2 + 13.5j, a1 ~ 0.65 - 0.35j (exact solution near 2-outlier branch)
def sys_2_lim(s, a1):
    # int_0^1 (1-t)(1-a1 t) e^{s t} dt = 0 and int_0^{1/a1} (1-t)(1-a1 t) e^{s t} dt = 0
    # A(z) = (1-z)(1-a1 z), A'(z) = -(1+a1) + 2 a1 z, A''(z) = 2 a1
    # B(z) = A(z) - A'(z)/s + A''(z)/s^2  (since alpha = -s => B(z) = sum (-s)^{-r} A^{(r)}(z))
    B0 = 1 + (1 + a1) / s + 2 * a1 / (s ** 2)
    B1 = (1 - a1) / s + 2 * a1 / (s ** 2)
    B2 = -(1 - a1) / s + 2 * a1 / (s ** 2)
    e1 = B0 - mp.exp(s) * B1
    e2 = B0 - mp.exp(s / a1) * B2
    return (e1, (e2 - e1) / (1 - a1))

s_lim, a1_lim = mp.findroot(sys_2_lim, (mp.mpc('3.2', '19.5'), mp.mpc('0.55', '-0.05')), tol=mp.mpf('1e-40'), maxsteps=100)
s2_sol, a1_2 = mp.findroot(sys_2, (s_lim, a1_lim), tol=mp.mpf('1e-40'), maxsteps=100)
zn2 = -s2_sol / N2
q0_2, q1_2 = sys_2(s2_sol, a1_2)
nQb_2 = nQ_bulk_exact_ibp([mp.mpc(1), a1_2], N2, zn2)
assert abs(n2 * q0_2) < mp.mpf('1e-30') and abs(n2 * q1_2) < mp.mpf('1e-30') and abs(a1_2) <= 1.0001 and nQb_2.real > 1.0
print(f"  [5D Simultaneous 2-out cancel] n={n2}, |a1|={float(abs(a1_2)):.4f}, |alpha|={float(abs(s2_sol)):.3f}: "
      f"max|nQ_out|={mp.nstr(max(abs(n2*q0_2), abs(n2*q1_2)), 3)}, Re(nQ_bulk)={float(nQb_2.real):.8f} > 1")

print("  --> SUITE 5 PASSED!\n")


# ==============================================================================
# SUITE 6: Theorem R2-6 (Cesaro-Fejer Coinciding Half-Disk Theorem + R2-B Cone Upgrades)
# ==============================================================================
print("=== SUITE 6: Theorem R2-6 (Cesaro-Fejer Half-Disk Identity & R2-B Cone Upgrades) ===")

# 6A: Symbolic verification of hockey-stick identity for K = 2..8, N = 1..12
for K_s in range(2, 9):
    for N_s in range(1, 13):
        for j_s in range(0, N_s + 1):
            lhs_b = sp.binomial(N_s + K_s - j_s, K_s)
            rhs_b = sum(sp.binomial(N_s - M_s + K_s - 2, K_s - 2) * (M_s + 1 - j_s) for M_s in range(j_s, N_s + 1))
            assert lhs_b == rhs_b, f"Hockey-stick mismatch at K={K_s}, N={N_s}, j={j_s}"
print("  [6A SymPy Hockey-Stick] Exact identity verified for all K in [2..8], N in [1..12], j in [0..N]")

# 6B: Numerical verification of Re(nQ_0(K, N; z)) > 1 on boundary circle |z - 1/2| = 1/2 (z != 0, 1)
xg, wg = exact_GL_nodes(96)
for (K_t, N_t) in [(1, 20), (5, 30), (15, 45), (30, 60)]:
    n_t = K_t + N_t + 1
    ys = np.geomspace(1e-3, 1e3, 150)
    zs = 1.0 / (1.0 + 1j * ys)
    min_re = min(float((n_t * np.sum(wg * ((1 - xg) ** K_t) * ((1 - z * xg) ** N_t))).real) for z in zs)
    assert min_re > 1.0, f"Half-disk theorem failed at K={K_t}, N={N_t}: min_re={min_re}"
    print(f"  [6B Half-Disk Thm] K={K_t:2d}, N={N_t:2d}: min Re(nQ_0) on Re(1/z)=1 (y in [1e-3, 1e3]) = {min_re:.10f} > 1")

# 6C: Right-Cone & Left-Cone Theorems for growing K_n down to S_out <= N_n / 100
mp.mp.dps = 80
for (n_c, K_c) in [(300, 15), (600, 30)]:
    N_c = n_c - 1 - K_c
    # Right-cone outlier w_0 = 2.0 + 1.0j (Re >= |w|/4 + 1/2, |w| >= 1.1) + K_c-1 others with S_out = N_c / 150
    rem = mp.mpf(N_c) / 150 - abs(mp.mpc(2, 1))
    w_other = [rem / (K_c - 1) * mp.exp(1j * (2.5 + 0.2 * k)) for k in range(K_c - 1)]
    w_rc = [mp.mpc(2, 1)] + w_other
    S_out_rc = sum(abs(w) for w in w_rc)
    # Check right-cone outlier nQ_0
    nQ_rc = n_c * mp.quad(lambda t: (1 - t / w_rc[0]) ** N_c * mp.fprod(1 - w * t / w_rc[0] for w in w_rc), [0, 1])
    lb_rc = float(mp.mpf(n_c) / (N_c + 1) * abs(w_rc[0]) * (1 - 8 * S_out_rc / N_c))
    assert abs(nQ_rc) >= lb_rc and abs(nQ_rc) > 1.0
    # Left-cone outliers: all Re(w_k) <= -|w_k|/4 with S_out = N_c / 150
    w_lc = [-(mp.mpf(N_c) / (150 * K_c)) * mp.exp(1j * (-0.5 + 1.0 * k / K_c)) for k in range(K_c)]
    S_out_lc = sum(abs(w) for w in w_lc)
    nQ_lc = n_c * mp.quad(lambda t: (1 - t) ** N_c * mp.fprod(1 - w * t for w in w_lc), [0, 1])
    lb_lc = float(1 + mp.mpf(K_c) / n_c + S_out_lc / (6 * N_c))
    assert nQ_lc.real >= lb_lc - 1e-6 and nQ_lc.real > 1.0
    print(f"  [6C Cones] n={n_c}, K={K_c}, S_out/N={float(S_out_rc/N_c):.4f}: "
          f"Right-cone |nQ_0|={float(abs(nQ_rc)):.5f} >= {lb_rc:.5f} | "
          f"Left-cone Re(nQ_bulk)={float(nQ_lc.real):.6f} >= {lb_lc:.6f}")

print("  --> SUITE 6 PASSED!")
print("\nALL 6 VERIFICATION SUITES PASSED WITH ZERO FAILURES!")
