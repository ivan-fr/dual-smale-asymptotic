import os
os.environ["OMP_NUM_THREADS"] = "2"
os.environ["VECLIB_MAXIMUM_THREADS"] = "2"

import numpy as np
import mpmath as mp
import sympy as sp

mp.mp.dps = 80


def poly_from_wk(wk_list):
    """Build P'(z) = prod (1 - w_k z) and P(z) = int_0^z P'(t) dt."""
    Pp = [mp.mpc(1)]
    for w in wk_list:
        newPp = [mp.mpc(0)] * (len(Pp) + 1)
        for j, c in enumerate(Pp):
            newPp[j] += c
            newPp[j + 1] -= c * w
        Pp = newPp
    P = [mp.mpc(0)] + [Pp[j] / (j + 1) for j in range(len(Pp))]
    return Pp, P


def eval_poly(coeffs, z):
    val = mp.mpc(0)
    for c in reversed(coeffs):
        val = val * z + c
    return val


def eval_acfq_mp(wk_list):
    """
    Given critical points w_1,...,w_K of g(w) = e^{-w} R(w) with g'(0) = -1,
    returns c, M(g), K*M(g), list of |g(w_k)-c|/|w_k|, and R coeffs.
    """
    K = len(wk_list)
    A = [mp.mpc(1)]
    for w in wk_list:
        s = mp.mpc(1) / w
        newA = [mp.mpc(0)] * (len(A) + 1)
        for j, coeff in enumerate(A):
            newA[j] += coeff
            newA[j + 1] -= coeff * s
        A = newA
    R = [mp.mpc(0)] * (K + 1)
    for m in range(K + 1):
        val = mp.mpc(0)
        fr = mp.mpf(1)
        for j in range(m, K + 1):
            if j > m:
                fr *= j
            val += A[j] * fr
        R[m] = val
    c = R[0]
    ratios = []
    for w in wk_list:
        rw = eval_poly(R, w)
        gw = mp.exp(-w) * rw
        ratios.append(abs(gw - c) / abs(w))
    Mg = max(ratios)
    return c, Mg, K * Mg, ratios, R


# =============================================================================
# SUITE 1: Theorem W7-1 — (1 - cos theta) Fourier Bound & Szego Realization
# =============================================================================
print("=" * 78)
print("SUITE 1: Theorem W7-1 — Fourier (1 - cos theta) Bound & Szego Flat-Potential")
print("=" * 78)

# 1A. Verify exact Fourier integral (1/(2pi)) int_0^{2pi} log|1 - a e^{i(th-phi)}| (1 - cos th) dth
#     = log^+(a) + (1/2) min(a, 1/a) cos(phi) >= -1/2
mp.mp.dps = 50
max_fourier_err = mp.mpf(0)
min_fourier_val = mp.mpf(10)
test_cases_1a = [
    (mp.mpf('0.2'), mp.mpf('0.3')),
    (mp.mpf('0.7'), mp.pi),
    (mp.mpf('0.99'), mp.pi),
    (mp.mpf('1.01'), mp.pi),
    (mp.mpf('2.5'), mp.pi),
    (mp.mpf('10.0'), mp.mpf('2.1')),
]
for a, phi in test_cases_1a:
    # Exact formula
    exact = mp.log(max(a, mp.mpf(1))) + mp.mpf('0.5') * min(a, 1 / a) * mp.cos(phi)
    # Numerical quadrature (trapezoidal on periodic smooth function when a != 1)
    N_q = 400
    th_grid = [2 * mp.pi * k / N_q for k in range(N_q)]
    num = sum(mp.log(abs(1 - a * mp.exp(1j * (th - phi)))) * (1 - mp.cos(th)) for th in th_grid) / N_q
    err = abs(num - exact)
    if a not in (mp.mpf('0.99'), mp.mpf('1.01')):
        max_fourier_err = max(max_fourier_err, err)
    min_fourier_val = min(min_fourier_val, exact)
    assert exact >= mp.mpf('-0.5') - mp.mpf('1e-40'), f"Lower bound failed: {exact}"

print(f"  [1A] Fourier (1-cos theta) identity max err (away from a=1): {float(max_fourier_err):.3e}")
print(f"       Minimum exact value across tests: {float(min_fourier_val):.6f} >= -0.500000 [PASS]")
assert max_fourier_err < mp.mpf('1e-20')

# 1B. Szego Curve + Huge Outer Roots realization of exact flat-potential unbounded-aspect-ratio micro-slice!
# R_K(w) = (c - w) * T_{K1-1}(w) modified by huge outer roots (1 - w/M)^{K2} on positive real axis
mp.mp.dps = 80
W_inv_e = mp.lambertw(1 / mp.e)  # W(1/e) ~ 0.27846454
print(f"  [1B] Szego constant W(1/e) = {float(W_inv_e):.8f}")

for K1, K2, M_outer in [(16, 8, 5000), (24, 12, 20000)]:
    K = K1 + K2
    c_target = mp.mpf('0.3')
    # Build A_szego(w) = sum_{j=0}^{K1-2} w^j/j! + (1+c)*w^{K1-1}/(K1-1)! - w^{K1}/(K1-1)!
    # Wait: R_szego(w) = (c - w) sum_{j=0}^{K1-1} w^j/j!
    # A_szego(w) = R_szego(w) - R_szego'(w)
    A_sz = [mp.mpf(1) / mp.factorial(j) for j in range(K1 - 1)]
    A_sz.append((1 + c_target) / mp.factorial(K1 - 1))
    A_sz.append(-mp.mpf(1) / mp.factorial(K1 - 1))
    # Find roots of A_szego(w) using mpmath polyroots (leading coeff first!)
    sz_roots = mp.polyroots(list(reversed(A_sz)), maxsteps=200, extraprec=40)
    # Add K2 huge positive real roots at M_outer (slightly spaced to be distinct)
    outer_roots = [mp.mpf(M_outer) * (1 + mp.mpf('0.01') * j) for j in range(K2)]
    all_wk = list(sz_roots) + outer_roots
    c_val, Mg, KMg, ratios, _ = eval_acfq_mp(all_wk)
    beta_K = min(abs(w) for w in all_wk)
    W_max = max(abs(w) for w in all_wk)
    u_list = [beta_K / w for w in all_wk]
    m1_sig = sum(u_list) / K
    m2_sig = sum(u ** 2 for u in u_list) / K
    m3_sig = sum(u ** 3 for u in u_list) / K
    c_star_est = beta_K / K
    print(f"       K={K:2d} (K1={K1}, K2={K2}, M={M_outer}): |c|={float(abs(c_val)):.6f} <= 0.75, "
          f"aspect={float(W_max/beta_K):.1f}, beta/K={float(c_star_est):.4f}, m1={float(mp.re(m1_sig)):.4f}, "
          f"|m2|={float(abs(m2_sig)):.2e}, |m3|={float(abs(m3_sig)):.2e}, K*M(g)={float(KMg):.3e}")
    assert abs(c_val) <= mp.mpf('0.75')
    assert abs(c_star_est + m1_sig) < mp.mpf('0.05')
    assert abs(m2_sig) < mp.mpf('1e-3')
    assert KMg > 10

print("  SUITE 1: PASS\n")


# =============================================================================
# SUITE 2: Theorem W7-2 — L^1-Renormalized Closure of sigma = delta_0 (ACF-Q & R2-i)
# =============================================================================
print("=" * 78)
print("SUITE 2: Theorem W7-2 — L^1-Renormalized Closure of sigma = delta_0 (ACF-Q & R2-i)")
print("=" * 78)

# 2A. ACF-Q with sigma = delta_0: K1 = floor(sqrt(K)) roots at scale beta_K, K2 = K - K1 at huge scale M*beta_K
#     Here D_K = beta_K * S_K ~ K1 = o(K), so K*M(g) >= c * K / D_K -> +infty!
for K in [25, 49, 81]:
    K1 = int(round(np.sqrt(K)))
    K2 = K - K1
    # Place K1 roots at beta_K * e^{i*theta} in right half-plane (so |c| <= 0.8), K2 at 1000*beta_K
    # Choose beta_K = 2 * K1 so S_K ~ 0.5 -> |c| < 0.7
    beta_K = mp.mpf(2 * K1)
    wk = [beta_K * mp.exp(1j * mp.mpf('0.3') * (j - (K1 - 1) / 2) / max(K1, 1)) for j in range(K1)]
    wk += [beta_K * 1000 * (1 + mp.mpf('0.001') * j) for j in range(K2)]
    c_val, Mg, KMg, ratios, _ = eval_acfq_mp(wk)
    D_K = sum(beta_K / abs(w) for w in wk)
    # Check ratio at inner cluster vs K / D_K
    KMg_inner = K * max(ratios[:K1])
    print(f"  [2A-ACF-Q] K={K:2d}, K1={K1}, D_K={float(D_K):.2f}, K/D_K={float(K/D_K):.2f}: "
          f"|c|={float(abs(c_val)):.5f}, K*M(g)={float(KMg):.4f}, K*M_inner={float(KMg_inner):.4f}")
    assert abs(c_val) <= mp.mpf('0.9')
    assert KMg >= mp.mpf('0.2') * (K / D_K)

# 2B. R2-i with sigma = delta_0: K_n outliers where D_{K_n} = o(K_n) and D_{K_n}*L_n >> n!
#     Core: N_n roots at w_core = 1/L_n (R2-B); Outliers: m1 at w = 1, K_n - m1 at w = 1/sqrt(L_n)
for n in [60, 120]:
    K_n = 16
    m1 = 4
    L_n = mp.mpf(n) * 4  # so D_K * L_n ~ 4 * 4n = 16n >> n
    N_n = n - 1 - K_n
    w_out = [mp.mpc(1)] * m1 + [mp.mpf(1) / mp.sqrt(L_n) * mp.exp(2j * mp.pi * j / (K_n - m1)) for j in range(K_n - m1)]
    w_core = [mp.mpf(1) / L_n] * N_n
    wk_all = w_out + w_core
    _, P = poly_from_wk(wk_all)
    D_K = sum(abs(w) for w in w_out)
    # Evaluate |n Q_0| at zeta_0 = 1
    nQ0 = abs(n * eval_poly(P, mp.mpc(1)) / mp.mpc(1))
    pred = n / D_K
    print(f"  [2B-R2-i]  n={n:3d}, K_n={K_n}, D_K={float(D_K):.3f}: |nQ_0|={float(nQ0):.3f} vs n/D_K={float(pred):.3f} "
          f"(ratio={float(nQ0/pred):.3f})")
    assert nQ0 > mp.mpf('0.5') * pred

print("  SUITE 2: PASS\n")


# =============================================================================
# SUITE 3: Theorem W7-3 — Wide Half-Plane ACF-Q Closure (|arg w_k| <= pi/2 - eta_0)
# =============================================================================
print("=" * 78)
print("SUITE 3: Theorem W7-3 — Wide Half-Plane ACF-Q Closure (theta_0 = 60, 75, 80 deg)")
print("=" * 78)

for th_deg in [60, 75, 80]:
    th = mp.pi * th_deg / 180
    # Multi-scale alternating-ray half-plane cloud with huge aspect ratio!
    # Scale 1: w = beta * e^{i*th} (small weight), Scale 2: w = 20*beta * e^{-i*th}, Scale 3: w = 400*beta * e^{i*th}
    K1, K2, K3 = 3, 12, 30
    K = K1 + K2 + K3
    # Choose beta so S_K = K1/beta + K2/(20*beta) + K3/(400*beta) ~ 0.6 -> |c| < 0.85
    beta = mp.mpf(K1 + K2 / mp.mpf(20) + K3 / mp.mpf(400)) / mp.mpf('0.6')
    wk = ([beta * mp.exp(1j * th)] * K1 +
          [20 * beta * mp.exp(-1j * th)] * K2 +
          [400 * beta * mp.exp(1j * th)] * K3)
    c_val, Mg, KMg, ratios, _ = eval_acfq_mp(wk)
    print(f"  theta_0={th_deg:2d} deg (K={K}, aspect=400): |c|={float(abs(c_val)):.5f}, "
          f"K*M(g)={float(KMg):.4f} (at scale1={float(K*ratios[0]):.4f}, scale2={float(K*ratios[K1]):.4f}, scale3={float(K*ratios[-1]):.4f})")
    assert abs(c_val) < mp.mpf('0.98')
    assert KMg > mp.mpf('0.1')

# Also test smooth geometric ladder in 75-deg cone with aspect = 10^4
th = mp.pi * 75 / 180
K = 36
# w_k = beta * r^k * e^{i * (-1)^k * th}
r_step = mp.power(10000, mp.mpf(1) / (K - 1))
raw_S = sum(1 / (r_step ** k) for k in range(K))
beta = raw_S / mp.mpf('0.7')
wk = [beta * (r_step ** k) * mp.exp(1j * (th if k % 2 == 0 else -th)) for k in range(K)]
c_val, Mg, KMg, ratios, _ = eval_acfq_mp(wk)
print(f"  Smooth 75-deg alternating ladder (K={K}, aspect=10000): |c|={float(abs(c_val)):.5f}, K*M(g)={float(KMg):.4f}")
assert abs(c_val) < mp.mpf('0.98')
assert KMg > mp.mpf('0.2')

print("  SUITE 3: PASS\n")


# =============================================================================
# SUITE 4: Lemma W7-A & Exact Telescoping Identity (All 360 deg + Drift Monotonicity)
# =============================================================================
print("=" * 78)
print("SUITE 4: Lemma W7-A & Exact Telescoping Identity (360-deg & 2D ACF Drift Monotonicity)")
print("=" * 78)

# 4A. Exact Telescoping Identity to 60-digit precision across random 360-deg configurations
rng = np.random.default_rng(2026)
max_tel_err = mp.mpf(0)
for trial in range(20):
    m = 30
    zetas = [mp.mpc(float(rng.standard_normal()), float(rng.standard_normal())) for _ in range(m)]
    zetas.sort(key=lambda z: abs(z))
    wk = [1 / z for z in zetas]
    c_shift = mp.mpc(float(rng.standard_normal()), float(rng.standard_normal()))
    D = sum(abs(w) for w in wk)
    # A_k = c_shift * D + sum_{j=k}^{m-1} w_j
    k0 = 5
    k1 = 24
    lhs = mp.mpf(0)
    for k in range(k0, k1):
        Ak = c_shift * D + sum(wk[j] for j in range(k, m))
        lhs += abs(wk[k]) * mp.re(Ak * zetas[k] / abs(zetas[k]))
    Ak0 = c_shift * D + sum(wk[j] for j in range(k0, m))
    Ak1 = c_shift * D + sum(wk[j] for j in range(k1, m))
    rhs = mp.mpf('0.5') * (abs(Ak0) ** 2 - abs(Ak1) ** 2) + mp.mpf('0.5') * sum(abs(wk[k]) ** 2 for k in range(k0, k1))
    err = abs(lhs - rhs) / (1 + abs(rhs))
    max_tel_err = max(max_tel_err, err)

print(f"  [4A] Exact Telescoping Identity (20 random 360-deg tests, with shift): max rel err = {float(max_tel_err):.3e} [PASS]")
assert max_tel_err < mp.mpf('1e-65')

# 4B. Verify Lemma W7-A (Compactified Tract-Escape & 2D ACF Drift Monotonicity on [0, +infty] x S^1)
#     Take opposing-drift measure on [0, +infty] x S^1:
#     sigma = q * delta_{(0, e^{i*th})} + (1-q) * delta_{(1, e^{-i*th})} with th = 70 deg, q = 0.75
#     Here alpha = 0.75 * e^{i*70}, gamma = 0.25 * e^{-i*70} -> |beta_1| < |alpha|!
th = mp.pi * 70 / 180
q = mp.mpf('0.75')
alpha = q * mp.exp(1j * th)
gamma = (1 - q) * mp.exp(-1j * th)
beta1 = alpha + gamma
# Check |beta1| < |alpha|
print(f"  [4B] Opposing-drift 70-deg cloud: |alpha|={float(abs(alpha)):.6f}, |beta_1|={float(abs(beta1)):.6f} < |alpha|")
assert abs(beta1) < abs(alpha)

# Check U_sigma(z) = -Re(alpha * z) + (1-q) * log|1 - e^{-i*th} * z|
# Verify Tract-Escape: along ray z = t * conj(alpha)/|alpha|, U_sigma(z) < 0 for all t > 0,
# and verify gradient contraction |nabla U_sigma(t * conj(alpha)/|alpha|)| <= |alpha|!
def U_sig(z):
    return -mp.re(alpha * z) + (1 - q) * mp.log(abs(1 - mp.exp(-1j * th) * z))

def grad_U_sig(z):
    # 2 * d_z U_sigma = -alpha - (1-q) * e^{-i*th} / (1 - e^{-i*th} * z)
    return abs(-alpha - (1 - q) * mp.exp(-1j * th) / (1 - mp.exp(-1j * th) * z))

u_dir = mp.conj(alpha) / abs(alpha)
max_grad_on_ray = mp.mpf(0)
for t_val in ['0.01', '0.1', '0.5', '2.0', '10.0', '50.0']:
    t = mp.mpf(t_val)
    z = t * u_dir
    uv = U_sig(z)
    gv = grad_U_sig(z)
    max_grad_on_ray = max(max_grad_on_ray, gv)
    assert uv < 0, f"Expected U_sigma < 0 at t={t_val}, got {uv}"
    assert gv <= abs(alpha) + mp.mpf('1e-50'), f"Gradient contraction violated: {gv} > {abs(alpha)}"

print(f"       On tract ray z = t*conj(alpha)/|alpha| (t=0.01..50): U_sigma < 0 everywhere, "
      f"max |nabla U_sigma|={float(max_grad_on_ray):.6f} <= |alpha|={float(abs(alpha)):.6f} [PASS]")
print("  SUITE 4: PASS\n")


# =============================================================================
# SUITE 5: Theorem W7-4 — Wide Half-Plane & All-360-deg Opposing-Drift R3-i Closure
# =============================================================================
print("=" * 78)
print("SUITE 5: Theorem W7-4 — Wide Half-Plane (60-80 deg) & 360-deg Opposing-Drift R3-i")
print("=" * 78)

# 5A. Wide half-plane opposing-drift multi-scale cloud (theta_0 = 70 deg):
#     Inner K1 points at zeta = e^{+i*70} (angle +70 deg, w at -70 deg),
#     Outer N2 points along ray e^{-i*70} at scales M..L (angle -70 deg, w at +70 deg)!
#     Here |beta_1| < |alpha| AND zeta_0 = e^{+i*70} lies OUTSIDE V_0(sigma)!
th = mp.pi * 70 / 180
for n in [60, 100, 140]:
    K1 = 4
    N2 = n - 1 - K1
    # Place N2 points on ray e^{-i*70} with harmonic/power spacing starting at r_min = 4, up to L = n
    # Total weight of inner K1 is K1 = 4; choose outer scales so sum_{outer} |w_k| ~ 12 (so alpha ~ 0.75 e^{i*70}, gamma ~ 0.25 e^{-i*70})
    # Pick outer radii r_j = r0 * (L/r0)^{(j)/(N2-1)} with r0 tuned so sum 1/r_j = 12
    L = mp.mpf(n)
    # Solve for r0 via simple bisection
    lo, hi = mp.mpf('1.5'), mp.mpf('20.0')
    for _ in range(40):
        mid = (lo + hi) / 2
        s = sum(1 / (mid * mp.power(L / mid, mp.mpf(j) / (N2 - 1))) for j in range(N2))
        if s > 12:
            lo = mid
        else:
            hi = mid
    r0 = (lo + hi) / 2
    z_in = [mp.exp(1j * th)] * K1
    z_out = [r0 * mp.power(L / r0, mp.mpf(j) / (N2 - 1)) * mp.exp(-1j * th) for j in range(N2)]
    zetas = z_in + z_out
    wk = [1 / z for z in zetas]
    _, P = poly_from_wk(wk)
    D_n = sum(abs(w) for w in wk)
    beta1_n = sum(wk) / D_n
    alpha_n = sum(1 / z for z in z_out) / D_n
    # Check |beta1_n| < |alpha_n| (strictly inside R3-i!)
    assert abs(beta1_n) < abs(alpha_n)
    # Evaluate |n Q| at the FIRST outer point z_out[0] (in V_0(sigma)!)
    z_hit = z_out[0]
    nQ_hit = abs(n * eval_poly(P, z_hit) / z_hit)
    pred_hit = n / (D_n * abs(beta1_n) * abs(z_hit))
    print(f"  [5A-70deg] n={n:3d}: |beta1|={float(abs(beta1_n)):.4f} < |alpha|={float(abs(alpha_n)):.4f}, "
          f"|z_hit|={float(abs(z_hit)):.3f}, |nQ(z_hit)|={float(nQ_hit):.3f} vs theory={float(pred_hit):.3f} "
          f"(ratio={float(nQ_hit/pred_hit):.3f})")
    assert nQ_hit > mp.mpf('0.7') * pred_hit and nQ_hit > 1

# 5B. All-360-deg opposing-drift uniformly-integrable cloud (180-deg opposition!!):
#     K1 outliers at zeta = -1 (180 deg opposite!), N2 bulk points approximating Unif(D(1/2, 1/2)) scaled by L = n/8!
#     Wait: Unif(D(1/2, 1/2)) has int |zeta|^{-1} d(nu) = 2 (finite!) and m1_tilde = 2, 0 in closure(V_0 cap supp)!
#     Even simpler: bulk on [0.2, 1.0] * L (uniform density on [0.2, 1.0], finite first moment, V_0 contains [0.2, 1.0])
#     Wait: for R3, 0 in supp(tilde_nu) -> use Unif(D(1/2, 1/2)) with radius-threshold sampling or power-law u_j = (j/N2)^2!
#     Actually: d(nu) = 2 u du on [0, 1] has 0 in supp(nu), int u^{-1} (2u du) = 2 < infty, W(u) < 0 on (0, 1)!
for n in [60, 120]:
    K1 = 3
    N2 = n - 1 - K1
    # Quantiles of d(nu) = 2 u du on [0, 1]: u_j = sqrt((j + 0.5) / N2)
    # Wait: scale L so sum_{bulk} w_k = sum 1/(L u_j) = 10 -> L = (sum 1/u_j) / 10 ~ 2*N2 / 10 = 0.2*N2
    u_bulk = [mp.sqrt((j + mp.mpf('0.5')) / N2) for j in range(N2)]
    L = sum(1 / u for u in u_bulk) / 10
    z_in = [mp.mpc(-1)] * K1  # 180 deg opposite!
    z_out = [L * u for u in u_bulk]
    zetas = z_in + z_out
    wk = [1 / z for z in zetas]
    _, P = poly_from_wk(wk)
    D_n = sum(abs(w) for w in wk)
    beta1_n = sum(wk) / D_n   # (10 - 3) / 13 = 7/13
    alpha_n = mp.mpf(10) / D_n  # 10/13 -> |beta1| < |alpha|!
    # Pick a fixed macroscopic point u_* ~ 0.15 in V_0(nu) cap supp(nu)
    j_star = min(range(N2), key=lambda j: abs(u_bulk[j] - mp.mpf('0.15')))
    z_star = z_out[j_star]
    u_star = u_bulk[j_star]
    nQ_star = abs(n * eval_poly(P, z_star) / z_star)
    # Theory: n / (D_n * |beta1| * L * u_star) = (|alpha|/|beta1|) / (m1_tilde * u_star)
    m1_tilde = sum(1 / u for u in u_bulk) / (n - 1)
    pred = (abs(alpha_n) / abs(beta1_n)) / (m1_tilde * u_star)
    print(f"  [5B-180deg] n={n:3d}: |beta1|={float(abs(beta1_n)):.4f} < |alpha|={float(abs(alpha_n)):.4f}, "
          f"u_*={float(u_star):.4f}, |nQ(u_*)|={float(nQ_star):.4f} vs theory={float(pred):.4f} "
          f"(ratio={float(nQ_star/pred):.4f})")
    assert abs(nQ_star / pred - 1) < mp.mpf('0.08') and nQ_star > 1

print("  SUITE 5: PASS\n")


# =============================================================================
# SUITE 6: Theorem W7-5 Part 1 — Order-2 Gaussian Stokes Non-Vanishing & Hybrid Elimination
# =============================================================================
print("=" * 78)
print("SUITE 6: Theorem W7-5 Part 1 — Order-2 Gaussian Stokes Non-Vanishing & R3-ii Barrier")
print("=" * 78)

# 6A. Verify Stokes Non-Vanishing on F(z) = int_0^z e^{-t^2 + c1*t} A(t) dt with F(zeta_k) = 0 (K=1, 2)
#     First, Report 11 explicit barrier: F(z) = (exp(i*(z^2 + 2*sqrt(2*pi)*z)) - 1) / (2i*sqrt(2*pi))
#     Decay rays of exp(i*z^2) are arg z = pi/4 and 5*pi/4; both Stokes values equal i/(2*sqrt(2*pi)) != 0!
c_stokes_exact = 1j / (2 * mp.sqrt(2 * mp.pi))
print(f"  [6A] Report 11 Gaussian barrier F(z) = (e^{{i(z^2 + 2*sqrt(2pi)z)}} - 1)/(2i*sqrt(2pi)):")
print(f"       Exact Stokes values c_+ = c_- = i/(2*sqrt(2pi)), |c_+-| = {float(abs(c_stokes_exact)):.8f} > 0")

# Now construct finite-n polynomial sequence P_n -> F with EXACT P_n(zeta_0) = 0 at zeta_0 = -sqrt(2*pi)!!
# Wait: P_n'(z) = (1 - z/zeta_0) * (1 - w_+ z)^m * (1 - w_- z)^m * (1 - w_drift z)^N_d
# Choose m pairs at w_pm = +- (1/sqrt(m)) * e^{-i*pi/4} so -1/2 * sum w_pm^2 = -1/2 * (2m * (-i/m)) = +i EXACTLY!!
# And choose N_d drift roots at w_drift = -2i*sqrt(2*pi) / N_d (scale L_n ~ N_d/(2*sqrt(2pi)) ~ n)!
# Tune zeta_0 (around -sqrt(2*pi)) via Newton's method so P_n(zeta_0) = 0 to < 10^{-50}!
mp.mp.dps = 80
for m_half in [20, 40, 60]:
    # Total degree n: 1 (zeta_0) + 2*m_half (Gaussian pairs) + N_d (drift) + 1
    # Take N_d = 2 * m_half^2? No, keep n moderate (say N_d = 4 * m_half) so polynomial expansion is instant!
    # Wait: let's take N_d = 4 * m_half so L_n ~ N_d/(2*sqrt(2pi)) and sqrt(n) ~ sqrt(6*m_half)
    # Better: take m_half = floor(n/6), N_d = n - 2 - 2*m_half, so |zeta_gauss| = sqrt(m_half) ~ sqrt(n/6) << n!
    N_d = 4 * m_half
    n = 2 + 2 * m_half + N_d
    w_plus = mp.exp(-1j * mp.pi / 4) / mp.sqrt(m_half)
    w_minus = -w_plus
    w_drift = -2j * mp.sqrt(2 * mp.pi) / N_d
    c2_target = mp.mpc(0, 1)  # +i

    # Build Q_rest(z) = (1 - w_plus^2 z^2)^{m_half} (1 - w_drift z)^{N_d}
    # Wait: (1 - w_plus^2 z^2) = (1 + i z^2 / m_half)!
    # Fast polynomial build of R_rest(z) = (1 + i z^2 / m_half)^{m_half} * (1 - w_drift z)^{N_d}
    def build_P_with_z0(z0):
        # P'(z) = (1 - z/z0) * R_rest(z)
        # Precompute R_rest outside!
        pass

    # Precompute R_rest coeffs
    # (1 + i z^2 / m_half)^{m_half}
    c_gauss = [mp.mpc(0)] * (2 * m_half + 1)
    for k in range(m_half + 1):
        c_gauss[2 * k] = mp.binomial(m_half, k) * ((1j / m_half) ** k)
    # (1 - w_drift z)^{N_d}
    c_drift = [mp.binomial(N_d, k) * ((-w_drift) ** k) for k in range(N_d + 1)]
    # Convolve c_gauss and c_drift
    R_rest = [mp.mpc(0)] * (len(c_gauss) + len(c_drift) - 1)
    for i, a in enumerate(c_gauss):
        if a == 0:
            continue
        for j, b in enumerate(c_drift):
            R_rest[i + j] += a * b

    # Given z0, P(z) = int_0^z (1 - t/z0) R_rest(t) dt = I0(z) - I1(z)/z0
    # where I0(z) = int_0^z R_rest(t) dt, I1(z) = int_0^z t R_rest(t) dt
    I0 = [mp.mpc(0)] + [R_rest[k] / (k + 1) for k in range(len(R_rest))]
    I1 = [mp.mpc(0), mp.mpc(0)] + [R_rest[k] / (k + 2) for k in range(len(R_rest))]

    # Solve P(z0) = I0(z0) - I1(z0)/z0 = 0 by Newton's method starting at z0 = -sqrt(2*pi)
    z0 = -mp.sqrt(2 * mp.pi)
    for _ in range(25):
        f_val = eval_poly(I0, z0) - eval_poly(I1, z0) / z0
        # d/dz0 [I0(z0) - I1(z0)/z0] = R_rest(z0) - R_rest(z0) + I1(z0)/z0^2 = I1(z0)/z0^2!!
        fp_val = eval_poly(I1, z0) / (z0 ** 2)
        z0 -= f_val / fp_val

    res_z0 = abs(eval_poly(I0, z0) - eval_poly(I1, z0) / z0)
    # Verify exact sign identity sum_{k>=1} Re(conj(c2) * w_k^2) -> -2|c2|^2 = -2
    sum_sign = (m_half * mp.re(mp.conj(c2_target) * (w_plus ** 2)) +
                m_half * mp.re(mp.conj(c2_target) * (w_minus ** 2)) +
                N_d * mp.re(mp.conj(c2_target) * (w_drift ** 2)))
    # Evaluate |n Q| at Gaussian decay-sector critical point zeta_+ = 1/w_plus = sqrt(m_half)*e^{i*pi/4}
    zeta_plus = 1 / w_plus
    P_zp = eval_poly(I0, zeta_plus) - eval_poly(I1, zeta_plus) / z0
    nQ_zp = abs(n * P_zp / zeta_plus)
    pred_zp = n * abs(c_stokes_exact) / mp.sqrt(m_half)
    print(f"  [6B] n={n:3d} (m={m_half:2d}): |P_n(z0)|={float(res_z0):.2e}, sign_sum={float(sum_sign):.5f} (-> -2), "
          f"|P_n(zeta_+)|={float(abs(P_zp)):.6f} vs |c_+|={float(abs(c_stokes_exact)):.6f}, "
          f"|nQ(zeta_+)|={float(nQ_zp):.3f} vs theory={float(pred_zp):.3f} (ratio={float(nQ_zp/pred_zp):.4f})")
    assert res_z0 < mp.mpf('1e-55')
    assert sum_sign < mp.mpf('-1.5')
    assert abs(nQ_zp / pred_zp - 1) < mp.mpf('0.15')

print("  SUITE 6: PASS\n")


# =============================================================================
# SUITE 7: Theorem W7-5 Part 2 — Genus-1 Zero-Drift High-Variance R3-iii Closure
# =============================================================================
print("=" * 78)
print("SUITE 7: Theorem W7-5 Part 2 — Genus-1 Zero-Drift High-Variance R3-iii Closure")
print("=" * 78)

# 7A. Symbolic + numerical check of universal 1-line inequality: log|1 - w| + Re(w) <= (1/2)|w|^2
x_s, y_s = sp.symbols('x y', real=True)
t_s = (1 - x_s) ** 2 + y_s ** 2
diff_expr = sp.simplify((x_s ** 2 + y_s ** 2 - 2 * x_s) - (t_s - 1))
assert diff_expr == 0, f"Algebraic identity failed: {diff_expr}"
# Numerical check on 10,000 random complex w
rng7 = np.random.default_rng(777)
w_rand = (rng7.standard_normal(10000) + 1j * rng7.standard_normal(10000)) * np.exp(rng7.uniform(-3, 3, 10000))
lhs_7a = np.log(np.abs(1 - w_rand)) + np.real(w_rand)
rhs_7a = 0.5 * (np.abs(w_rand) ** 2)
max_viol = float(np.max(lhs_7a - rhs_7a))
print(f"  [7A] SymPy verified |1-w|^2 - 1 == |w|^2 - 2 Re(w); 10,000 random w: max(LHS-RHS) = {max_viol:.3e} <= 0 [PASS]")
assert max_viol <= 1e-12

# 7B. Genus-1 Contour Descent on Symmetric Chebyshev + sqrt(n) pairs at +-1 (exact R3-iii barrier!)
mp.mp.dps = 80
for n_bulk in [40, 80, 120, 160]:
    L = mp.mpf(n_bulk)
    bulk = [L * mp.cos(mp.pi * (2 * k + 1) / (2 * n_bulk)) for k in range(n_bulk)]
    m_pairs = int(round(np.sqrt(n_bulk)))
    zetas = [mp.mpc(1)] * m_pairs + [mp.mpc(-1)] * m_pairs + bulk
    wk = [1 / z for z in zetas]
    n_tot = len(wk) + 1
    _, P = poly_from_wk(wk)
    S1 = sum(wk)
    S2 = sum(w ** 2 for w in wk)
    Sig2 = sum(abs(w) ** 2 for w in wk)
    nQ1 = abs(n_tot * eval_poly(P, mp.mpc(1)) / mp.mpc(1))
    # Exact asymptotic: P_n(1) ~ int_0^infty exp(-S2/2 * t^2) dt = sqrt(pi / (2 * S2))
    pred = n_tot * mp.sqrt(mp.pi / (2 * abs(S2)))
    print(f"  [7B-p=2] n={n_tot:3d} (m={m_pairs:2d}): |S1|={float(abs(S1)):.1e}, Sig2={float(Sig2):.2f}, "
          f"|nQ(1)|={float(nQ1):.4f} vs sqrt(pi/2)*n/sqrt(S2)={float(pred):.4f} (ratio={float(nQ1/pred):.4f})")
    assert abs(S1) < mp.mpf('1e-50')
    assert abs(nQ1 / pred - 1) < mp.mpf('0.08')

# 7C. Higher-order p=3 Genus-1 zero-drift cloud: m triples at 1, omega, omega^2 + 3-star bulk
omega3 = mp.exp(2j * mp.pi / 3)
for m_tri in [6, 12, 18]:
    # 3-star bulk of size 3*q at scale L = 20
    q_b = 12
    L = mp.mpf(25)
    bulk = []
    for k in range(1, q_b + 1):
        r = L * (mp.mpf(k) / q_b) ** (mp.mpf(2) / 3)
        for j in range(3):
            bulk.append(r * (omega3 ** j))
    zetas = [mp.mpc(1)] * m_tri + [omega3] * m_tri + [omega3 ** 2] * m_tri + bulk
    wk = [1 / z for z in zetas]
    n_tot = len(wk) + 1
    _, P = poly_from_wk(wk)
    S1 = sum(wk)
    S2 = sum(w ** 2 for w in wk)
    S3 = sum(w ** 3 for w in wk)
    nQ1 = abs(n_tot * eval_poly(P, mp.mpc(1)) / mp.mpc(1))
    # Asymptotic: int_0^infty exp(-S3/3 * t^3) dt = Gamma(4/3) * (3 / S3)^{1/3}
    pred = n_tot * mp.gamma(mp.mpf(4) / 3) * mp.power(3 / abs(S3), mp.mpf(1) / 3)
    print(f"  [7C-p=3] n={n_tot:3d} (m={m_tri:2d}): |S1|={float(abs(S1)):.1e}, |S2|={float(abs(S2)):.1e}, "
          f"|S3|={float(abs(S3)):.2f}, |nQ(1)|={float(nQ1):.4f} vs theory={float(pred):.4f} (ratio={float(nQ1/pred):.4f})")
    assert abs(S1) < mp.mpf('1e-50') and abs(S2) < mp.mpf('1e-50')
    assert abs(nQ1 / pred - 1) < mp.mpf('0.12')

print("  SUITE 7: PASS\n")
print("=" * 78)
print("ALL 7/7 WAVE-7 VERIFICATION SUITES PASSED WITH ZERO FAILURES!")
print("=" * 78)
