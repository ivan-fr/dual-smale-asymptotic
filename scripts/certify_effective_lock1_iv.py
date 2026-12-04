"""
Standalone 100% Outward-Rounded 50-Digit mpmath.iv Interval-Arithmetic
Certification Suite for Effective Lock 1 (paper/effective_lock1.pdf).

Pure Python 3 standard library + mpmath (mpmath.iv, dps = 50) ONLY.
Zero floating-point grid scans for universal claims: every continuous-domain
claim is certified by covering the entire domain with contiguous outward-rounded
mpmath.iv interval boxes, checking every lower bound via `.a` and every upper
bound via `.b`.

Suites:
  Suite IV-1 (Section 2): 15-Tier Partitioned Cantelli-Parseval USGC at
      R_1 = 80.5, 168.144, R_{1,l}(32.032) (~1184.896), 1184.897, and 1e6;
      certifies R_1^2 m_{f,0}(80.5) >= 0.36534, R_1^2 m_{f,14}(80.5) >= 0.05973,
      R_1^2 m_{f,0}(1e6) >= 0.3657, R_1^2 m_{f,14}(1e6) >= 0.0630,
      and m_{f,sc}(32.032) >= 0.05944.
  Suite IV-2 (Section 3): All 5 Case-B unimodal supremum constants on (0, inf),
      2-Tier AM-GM Containment & Disjoint-Max Case B continuously over ALL
      R in [1.24, inf) via u = 1/R in [0, 25/31], and
      Delta_tilde_*(32.032) >= 3.268e-10 across all 7 branches.
  Suite IV-3 (Section 4): 4-Band (m_2, m_3) Valley Bridge, continuous 2D Case 2
      angular sectors over [0, 180 deg] x [0, 60 deg], continuous 2D Case 4
      Band 0-3 overlaps via adaptive branch-and-bound, C_4(32.032) >= 0.013566,
      c_*(32.032) >= 1.057e-9, and C_4(R) > 0.0024 across benchmark R and
      asymptotic R -> inf.
  Suite IV-4 (Section 5): Outward-rounded certification of all 4 Lock 1
      inequalities + Lock 2 + Lock 3 at N = 7.85e10, N = 8.00e10, and all 5
      (delta, eta) benchmark pairs from Table 2 of paper/effective_lock1.pdf.
"""
import math
import time
import mpmath as mp
from mpmath import iv

# Set 50-digit outward-rounded interval precision globally
iv.dps = 50


# ===========================================================================
# Exact Outward-Rounded Interval Primitives & Helpers
# ===========================================================================
def iv_dec(s: str):
    """Outward-rounded 50-digit interval containing exact decimal string s."""
    return iv.mpf(s)


def iv_rat(p: int, q: int = 1):
    """Outward-rounded 50-digit interval containing exact rational p / q."""
    if q == 1:
        return iv.mpf(p)
    return iv.mpf(p) / iv.mpf(q)


def iv_box(lo, hi):
    """Outward-rounded interval [lo.a, hi.b] covering all reals between lo and hi."""
    lo_a = lo.a if hasattr(lo, "a") else iv.mpf(lo).a
    hi_b = hi.b if hasattr(hi, "b") else iv.mpf(hi).b
    assert lo_a <= hi_b, f"Invalid interval box: {lo_a} > {hi_b}"
    return iv.mpf([lo_a, hi_b])


def iv_max(x, y):
    """Exact outward-rounded enclosure of max(x, y)."""
    return iv.mpf([max(x.a, y.a), max(x.b, y.b)])


def iv_min(x, y):
    """Exact outward-rounded enclosure of min(x, y)."""
    return iv.mpf([min(x.a, y.a), min(x.b, y.b)])


def iv_pos(x):
    """Exact outward-rounded enclosure of max(x, 0)."""
    return iv_max(x, ZERO)


def assert_ge_iv(val, target, msg=""):
    """Assert rigorously that every point in val is >= every point in target."""
    assert val.a >= target.b, f"assert_ge_iv failed: {val.a} < {target.b} ({msg})"


def assert_gt_iv(val, target, msg=""):
    """Assert rigorously that every point in val is > every point in target."""
    assert val.a > target.b, f"assert_gt_iv failed: {val.a} <= {target.b} ({msg})"


def assert_le_iv(val, target, msg=""):
    """Assert rigorously that every point in val is <= every point in target."""
    assert val.b <= target.a, f"assert_le_iv failed: {val.b} > {target.a} ({msg})"


def assert_lt_iv(val, target, msg=""):
    """Assert rigorously that every point in val is < every point in target."""
    assert val.b < target.a, f"assert_lt_iv failed: {val.b} >= {target.a} ({msg})"


def fmt_lo(x, digits=6):
    """Format lower endpoint .a conservatively."""
    return mp.nstr(mp.mpf(x.a.a), digits)


def fmt_hi(x, digits=6):
    """Format upper endpoint .b conservatively."""
    return mp.nstr(mp.mpf(x.b.b), digits)


# Common exact constants
ZERO = iv.mpf(0)
ONE = iv.mpf(1)
TWO = iv.mpf(2)
THREE = iv.mpf(3)
FOUR = iv.mpf(4)
HALF = iv_rat(1, 2)
QUARTER = iv_rat(1, 4)
EIGHT = iv.mpf(8)
LOG2 = iv.log(TWO)
C_SP = TWO * LOG2 - ONE

# Lock 3 constants (exact decimals)
C0_L3 = iv_dec("1.001")
S_L3 = iv_dec("0.9995")
EPS_L3 = iv_dec("0.0004")
M_L3 = iv.log(ONE / (ONE - S_L3))

# Lock 2 & variance-split constants
V_CUT = iv_dec("0.55")
TAU1 = iv_dec("0.88")
TAU2 = iv_dec("0.83")
R_MIN = iv_dec("1.24")
U_MAX = ONE / R_MIN  # 25 / 31

# Exterior containment constants
KAPPA = iv_dec("0.89")
C1_L = iv_rat(100, 89)
G_T1_CAP = iv_dec("0.03")
G_T1_NUM = iv_dec("0.25")
C_T1 = iv_dec("2.50")
R1_T1_FLOOR = iv_dec("80.5")
LAM_T1 = iv_dec("0.285")

G_T2_CAP = iv_dec("0.10")
C_T2 = iv_dec("4.50")
B_T2 = iv.mpf(24)
LAM_T2 = iv_dec("0.38")

# Case B constants
EM_B = iv_dec("0.21")
EP_B = iv_dec("0.62")
Y0_B = iv_dec("0.25")
B2_B = iv_dec("0.55")
B3L_B = iv_dec("0.32")
B3R_B = iv_dec("0.67")
C_G2, C_G1, C_G0 = iv.mpf(26), iv.mpf(115), iv.mpf(620)

# 15-Tier USGC exact rational partition constants
EDGES_30_STR = [
    "1", "1.05", "1.11", "1.18", "1.26", "1.35", "1.46", "1.58", "1.72",
    "1.88", "2.06", "2.28", "2.54", "2.85", "3.22", "3.68", "4.25", "4.95",
    "5.85", "7", "8.5", "10.5", "13", "16.5", "21.5", "28.5", "38", "52",
    "75", "110",
]
EDGES_30_IV = [iv_dec(s) for s in EDGES_30_STR]
EDGES_30_F = [float(s) for s in EDGES_30_STR]

TIERS_15_STR = [
    ("0",     "0.002"),
    ("0.002", "0.007"),
    ("0.007", "0.020"),
    ("0.020", "0.050"),
    ("0.050", "0.120"),
    ("0.120", "0.260"),
    ("0.260", "0.500"),
    ("0.500", "0.780"),
    ("0.780", "1.040"),
    ("1.040", "1.240"),
    ("1.240", "1.420"),
    ("1.420", "1.580"),
    ("1.580", "1.720"),
    ("1.720", "1.860"),
    ("1.860", "2.000"),
]
TIERS_15_IV = [(iv_dec(a), iv_dec(b)) for a, b in TIERS_15_STR]
TIERS_15_F = [(float(a), float(b)) for a, b in TIERS_15_STR]

THETA_T1_HI = iv_dec("0.82")
THETA_T2_HI = iv_dec("0.80")
THETA_LG_HI = iv_dec("0.82")
THETA_LOW_TIERS_IV = [
    ZERO,
    iv_dec("0.80"),
    iv_dec("0.75"),
    iv_dec("0.70"),
    iv_dec("0.60"),
    iv_dec("0.50"),
    iv_dec("0.35"),
    iv_dec("0.22"),
    iv_dec("0.12"),
    iv_dec("0.06"),
    iv_dec("0.03"),
    iv_dec("0.02"),
    iv_dec("0.01"),
    iv_dec("0.008"),
    iv_dec("0.005"),
]


# ===========================================================================
# Suite IV-1: 15-Tier Partitioned Cantelli-Parseval USGC (mpmath.iv)
# ===========================================================================
def li2_tail_iv(z_iv):
    """
    100% outward-rounded enclosure of sum_{k=2}^{inf} z^k / k^2 for 0 < z <= 1.
      - At z = 1: exact pi^2 / 6 - 1.
      - For 0 < z < 1: sum_{k=2}^{40} z^k / k^2 + [0, z^41 / (41^2 * (1 - z))].
    """
    if z_iv.a == ONE.a and z_iv.b == ONE.b:
        return (iv.pi ** 2) / iv.mpf(6) - ONE
    assert z_iv.a > ZERO.b and z_iv.b < ONE.a, f"z_iv out of (0, 1): {z_iv}"
    s = ZERO
    zp = z_iv
    for k in range(2, 41):
        zp = zp * z_iv
        s = s + zp / iv.mpf(k * k)
    tail_ub = (z_iv ** 41) / (iv.mpf(41 * 41) * (ONE - z_iv))
    return s + iv.mpf([ZERO.a, tail_ub.b])


# Precompute 29-bin s-arrays in 50-digit mpmath.iv
_A_IV = EDGES_30_IV[:-1]
_B_IV = EDGES_30_IV[1:]
_A2_IV = [a * a for a in _A_IV]
_B4_IV = [b ** 4 for b in _B_IV]
_LOG_A_IV = [iv.log(a) for a in _A_IV]
_LOG_B_IV = [iv.log(b) for b in _B_IV]
_LOG_BA_IV = [iv.log(b / a) for a, b in zip(_A_IV, _B_IV)]
_INV_DIFF_IV = [ONE / (a * a) - ONE / (b * b) for a, b in zip(_A_IV, _B_IV)]
_LI2_IV = [li2_tail_iv(ONE / (a * a)) for a in _A_IV]
_SIG_LO_IV = [iv_rat(i, 10) for i in range(10)]
_SIG_HI_IV = [iv_rat(i + 1, 10) for i in range(10)]
_A_LAST_IV = EDGES_30_IV[-1]
_A_LAST2_IV = _A_LAST_IV * _A_LAST_IV

# Float mirror arrays ONLY for untrusted witness-finding (never trusted for certification!)
def _li2_tail_f(z: float) -> float:
    if z >= 1.0:
        return (math.pi ** 2) / 6.0 - 1.0
    s = 0.0
    zp = z
    for k in range(2, 120):
        zp *= z
        s += zp / (k * k)
    return s

_A_F = EDGES_30_F[:-1]
_B_F = EDGES_30_F[1:]
_A2_F = [a * a for a in _A_F]
_B4_F = [b ** 4 for b in _B_F]
_LOG_A_F = [math.log(a) for a in _A_F]
_LOG_B_F = [math.log(b) for b in _B_F]
_LOG_BA_F = [math.log(b / a) for a, b in zip(_A_F, _B_F)]
_INV_DIFF_F = [1.0 / (a * a) - 1.0 / (b * b) for a, b in zip(_A_F, _B_F)]
_LI2_F = [_li2_tail_f(1.0 / (a * a)) for a in _A_F]

# Precomputed tier tables (R1-independent!)
_TIER_TABLES_IV = {}
_TIER_TABLES_F = {}
_J_SC_CACHE = {}


def _get_tier_table_iv(k: int):
    if k in _TIER_TABLES_IV:
        return _TIER_TABLES_IV[k]
    tau_lo, tau_hi = TIERS_15_IV[k]
    # Exact c_mp = max_{tau in [tau_lo, tau_hi]} (1 + tau + tau*log(1/tau))
    # Concave with unique max 2 at tau = 1.
    if tau_lo.a <= ONE.b and ONE.a <= tau_hi.b:
        c_mp_ub = TWO
    elif tau_hi.b < ONE.a:
        c_mp_ub = (ONE + tau_hi + tau_hi * iv.log(ONE / tau_hi)).b
    else:
        c_mp_ub = (ONE + tau_lo + tau_lo * iv.log(ONE / tau_lo)).b

    # 18 contiguous rational-scaled bands covering [0, c_mp_ub]
    c_edges = [(iv.mpf(j) * c_mp_ub) / iv.mpf(18) for j in range(19)]
    c_lo_arr = [c_edges[j].a for j in range(18)]
    c_hi_arr = [c_edges[j + 1].b for j in range(18)]

    # Precompute (j, l): D_ab_ub, c0_min_lb
    tau_lo2 = tau_lo * tau_lo
    tau_hi2 = tau_hi * tau_hi
    D_ab_over_a2 = [
        [((TWO * tau_hi * (c_hi_arr[j] + tau_hi * _LOG_B_IV[l])) / _A2_IV[l]).b
         for l in range(29)]
        for j in range(18)
    ]
    c0_min_lb = [
        [(c_lo_arr[j] + tau_lo * _LOG_A_IV[l]).a for l in range(29)]
        for j in range(18)
    ]

    # Precompute (i, l): sig_term_lb and V_max_ub
    sig_term_lb = [
        [((tau_lo2 * (_SIG_LO_IV[i] ** 2)) / _B4_IV[l]).a for l in range(29)]
        for i in range(10)
    ]
    V_max_ub = []
    for i in range(10):
        row = []
        sh = _SIG_HI_IV[i]
        for l in range(29):
            t1 = (_A_IV[l] + tau_hi * sh / _A_IV[l]).b
            t2 = (_B_IV[l] + tau_hi * sh / _B_IV[l]).b
            st = t1 if t1 >= t2 else t2
            vm = (HALF * (st * st) + HALF * tau_hi2 * _LI2_IV[l]).b
            row.append(vm)
        V_max_ub.append(row)

    # Precompute (i, j): s_bar_1_ub, q_ab_ub[l], lb2_factor[l] (where lb2 = R1 * lb2_factor)
    cells = []
    for i in range(10):
        s_sig0 = (tau_lo2 * (_SIG_LO_IV[i] ** 2)).a
        for j in range(18):
            s_bar_1_ub = (ONE - s_sig0 + TWO * tau_hi * c_hi_arr[j]).b
            q_row = []
            lb2_fac_row = []
            lb2_fac_sum = ZERO
            for l in range(29):
                q_ub = (ONE - sig_term_lb[i][l] + D_ab_over_a2[j][l]).b
                q_row.append(q_ub)
                c0m = c0_min_lb[j][l]
                if c0m > ZERO.b:
                    u_ub = (V_max_ub[i][l] / (c0m * c0m)).b
                    if u_ub < ONE.a:
                        fac = ((((ONE - u_ub) ** 2) / u_ub) * (_LOG_BA_IV[l] / tau_hi)).a
                        lb2_fac_row.append(fac)
                        lb2_fac_sum = (lb2_fac_sum + fac).a
                    else:
                        lb2_fac_row.append(None)
                else:
                    lb2_fac_row.append(None)
            cells.append((s_bar_1_ub, q_row, lb2_fac_row, lb2_fac_sum))

    tbl = (tau_lo, tau_hi, cells)
    _TIER_TABLES_IV[k] = tbl
    return tbl


def _find_J_candidate_float(k: int, R1_f: float) -> float:
    """Fast pure-Python untrusted witness finder for J_sc candidate."""
    tau_lo, tau_hi = TIERS_15_F[k]
    if k not in _TIER_TABLES_F:
        if tau_lo <= 1.0 <= tau_hi:
            c_mp = 2.0
        elif tau_hi < 1.0:
            c_mp = 1.0 + tau_hi + tau_hi * math.log(1.0 / tau_hi)
        else:
            c_mp = 1.0 + tau_lo + tau_lo * math.log(1.0 / tau_lo)
        c_edges = [c_mp * j / 18.0 for j in range(19)]
        cells_f = []
        for i in range(10):
            sl = i * 0.1
            sh = (i + 1) * 0.1
            for j in range(18):
                cl = c_edges[j]
                ch = c_edges[j + 1]
                s_bar_1 = 1.0 - (tau_lo * sl) ** 2 + 2.0 * tau_hi * ch
                q_row = []
                lb2_fac_row = []
                for l in range(29):
                    D_ab = 2.0 * tau_hi * (ch + tau_hi * _LOG_B_F[l])
                    q_ab = 1.0 - ((tau_lo * sl) ** 2) / _B4_F[l] + D_ab / _A2_F[l]
                    q_row.append(q_ab)
                    st = max(_A_F[l] + tau_hi * sh / _A_F[l], _B_F[l] + tau_hi * sh / _B_F[l])
                    Vm = 0.5 * st * st + 0.5 * (tau_hi ** 2) * _LI2_F[l]
                    c0m = cl + tau_lo * _LOG_A_F[l]
                    if c0m > 0.0:
                        u_ub = Vm / (c0m * c0m)
                        if u_ub < 1.0:
                            lb2_fac_row.append((((1.0 - u_ub) ** 2) / u_ub) * _LOG_BA_F[l] / tau_hi)
                        else:
                            lb2_fac_row.append(0.0)
                    else:
                        lb2_fac_row.append(0.0)
                cells_f.append((s_bar_1, q_row, lb2_fac_row))
        _TIER_TABLES_F[k] = cells_f

    cells_f = _TIER_TABLES_F[k]
    a_last2 = 110.0 * 110.0

    def eval_f(J_t: float) -> float:
        H_lb = math.exp(-(tau_hi / R1_f) * J_t)
        sqrt_H = math.sqrt(H_lb)
        M_tail = 0.5 * (1.0038 + math.sqrt(max(0.0, 1.0038 * 1.0038 - H_lb)))
        x_tail = (2.0 * tau_hi / R1_f) / (M_tail * a_last2)
        t_tail = ((2.0 - 0.25 * min(x_tail, 8.0)) / M_tail) / a_last2
        best = 1e9
        c_num = 2.0 * tau_hi / R1_f
        for s_bar_1, q_row, lb2_fac_row in cells_f:
            if s_bar_1 < sqrt_H:
                continue
            tot = t_tail
            impossible = False
            for l in range(29):
                q = q_row[l]
                if q < sqrt_H:
                    impossible = True
                    break
                M = 0.5 * (q + math.sqrt(max(0.0, q * q - H_lb)))
                x = c_num / (M * _A2_F[l])
                lb1 = ((2.0 - 0.25 * min(x, 8.0)) / M) * _INV_DIFF_F[l]
                lb2 = R1_f * lb2_fac_row[l]
                tot += lb1 if lb1 >= lb2 else lb2
            if not impossible and tot < best:
                best = tot
        return best

    lo, hi = 0.1, 4.0
    for _ in range(26):
        mid = 0.5 * (lo + hi)
        if eval_f(mid) >= mid:
            lo = mid
        else:
            hi = mid
    return lo


def eval_J_iv(k: int, R1_iv, J_target_iv):
    """
    100% outward-rounded mpmath.iv evaluation of the RHS of the 15-tier
    Cantelli-Parseval fixed-point inequality for tier k at radius R1_iv and
    candidate J_target_iv.

    Returns a certified lower endpoint (ivmpf point interval) `min_tot_lb` such
    that EVERY valid cell (i, j) satisfies tot(i, j) >= min_tot_lb.
    """
    tau_lo, tau_hi, cells = _get_tier_table_iv(k)
    # H_lb = exp(-(tau_hi / R1) * J_target): use lower endpoint H_lb.a in M_ab
    # and in sqrt_H.a (so cells are only discarded if strictly impossible).
    rhs_iv = (tau_hi / R1_iv) * J_target_iv
    H_lb_iv = iv.exp(-rhs_iv)
    H_lb_lo = H_lb_iv.a
    sqrt_H_lo = iv.sqrt(H_lb_iv).a

    # Tail contribution on [110, inf) with q_tail = 1.0038
    q_tail = iv_dec("1.0038")
    M_tail_ub = (HALF * (q_tail + iv.sqrt(iv_pos(q_tail * q_tail - H_lb_lo)))).b
    c_num_ub = (TWO * tau_hi / R1_iv).b
    x_tail_ub = (c_num_ub / (M_tail_ub * _A_LAST2_IV)).b
    xm_tail = x_tail_ub if x_tail_ub < EIGHT.a else EIGHT
    tail_lb = (((TWO - QUARTER * xm_tail) / M_tail_ub) / _A_LAST2_IV).a

    R1_lo = R1_iv.a
    J_need = J_target_iv.b
    min_tot_lb = None

    for s_bar_1_ub, q_row, lb2_fac_row, lb2_fac_sum in cells:
        # Discard cell ONLY if strictly impossible: s_bar_1_ub < sqrt_H_lo
        if s_bar_1_ub < sqrt_H_lo:
            continue
        # Rigorous fast path: since lb1 >= 0 and tail >= 0 and impossible cells
        # contribute +inf, if R1_lo * sum(lb2_fac) >= J_need, this cell is
        # already rigorously certified >= R1_lo * lb2_fac_sum >= J_need!
        if lb2_fac_sum > ZERO.b:
            lb2_only_lb = (R1_lo * lb2_fac_sum).a
            if lb2_only_lb >= J_need:
                if min_tot_lb is None or lb2_only_lb < min_tot_lb:
                    min_tot_lb = lb2_only_lb
                continue

        # Full outward-rounded evaluation over all 29 s-bins
        impossible = False
        tot_lb = tail_lb
        for l in range(29):
            q_ub = q_row[l]
            if q_ub < sqrt_H_lo:
                impossible = True
                break
            M_ub = (HALF * (q_ub + iv.sqrt(iv_pos(q_ub * q_ub - H_lb_lo)))).b
            x_ub = (c_num_ub / (M_ub * _A2_IV[l])).b
            xm = x_ub if x_ub < EIGHT.a else EIGHT
            lb1_lb = (((TWO - QUARTER * xm) / M_ub) * _INV_DIFF_IV[l]).a
            fac = lb2_fac_row[l]
            if fac is not None:
                lb2_lb = (R1_lo * fac).a
                bin_lb = lb1_lb if lb1_lb >= lb2_lb else lb2_lb
            else:
                bin_lb = lb1_lb
            tot_lb = (tot_lb + bin_lb).a
        if not impossible:
            if min_tot_lb is None or tot_lb < min_tot_lb:
                min_tot_lb = tot_lb

    if min_tot_lb is None:
        return iv.mpf(10 ** 9)
    return min_tot_lb


def J_sc_tier_iv(k: int, R1_iv):
    """
    Certifies a rigorous outward-rounded lower bound J_cert <= J_{sc,k}(R_1)
    by finding a tight candidate rational and verifying
        eval_J_iv(k, R1_iv, J_cert).a >= J_cert.b
    in 50-digit mpmath.iv.
    """
    cache_key = (k, str(R1_iv.a), str(R1_iv.b))
    if cache_key in _J_SC_CACHE:
        return _J_SC_CACHE[cache_key]

    J_approx = _find_J_candidate_float(k, float(R1_iv.a))
    # Back off slightly to a clean rational and certify outward-rounded fixed point
    step = 10 ** 6
    num = max(1, int(math.floor(J_approx * step)) - 2)
    for _ in range(15):
        J_cert = iv_rat(num, step)
        rhs_lb = eval_J_iv(k, R1_iv, J_cert)
        if rhs_lb.a >= J_cert.b:
            _J_SC_CACHE[cache_key] = J_cert
            return J_cert
        num -= 10
    raise AssertionError(f"Failed to certify J_sc fixed point for tier {k}, R1={R1_iv}")


def mf_tier_iv(k: int, R1_iv):
    """
    100% outward-rounded lower bound on min_{u in dD}(-f(u)) for tier k at R1_iv.
    Returns (mf_lb_iv, R1sq_mf_lb_iv, J_sc_cert_iv).
    """
    _, tau_hi = TIERS_15_IV[k]
    J_sc = J_sc_tier_iv(k, R1_iv)
    # J_true >= J_lb := J_sc / R1^2; since 1 - exp(-y) is increasing in y,
    # evaluating at y_tilde = (t/4)*J_lb <= (tau_hi*R1/4)*J_lb = y_ub is rigorous.
    J_iv = J_sc / (R1_iv * R1_iv)
    y_ub = (QUARTER * tau_hi * R1_iv * J_iv).b
    mf_iv = C_SP * (ONE - HALF * y_ub) * QUARTER * J_iv.a
    R1sq_mf_iv = C_SP * (ONE - HALF * y_ub) * QUARTER * J_sc.a
    return mf_iv.a, R1sq_mf_iv.a, J_sc


def suite_iv_1():
    t0 = time.perf_counter()
    print("=== SUITE IV-1: Section 2 -- 15-Tier Partitioned Cantelli-Parseval USGC (50-digit mpmath.iv) ===")

    # 1a. Verify [110, inf) tail constant 4*(2 + 2*log(110))/110^2 < 0.0038
    tail_const = FOUR * (TWO + TWO * iv.log(iv.mpf(110))) / (iv.mpf(110) ** 2)
    assert_lt_iv(tail_const, iv_dec("0.0038"), "[110, inf) tail bound")
    print(f"  1a. [110, inf) tail bound: 4*(2+2*log(110))/110^2 <= {fmt_hi(tail_const, 8)} < 0.0038  [CERTIFIED]")

    # 1b. Certify all 15 tiers at R1 = 80.5, 168.144, R_{1,l}(32.032), and 1184.897
    R0_32 = iv_dec("32.032")
    R1_t1 = R1_T1_FLOOR                           # exact 80.5
    R1_t2 = C_T2 * R0_32 + B_T2                   # exact 168.144
    R1_l_exact = C1_L * (R0_32 ** 2) + R0_32      # 1184.89607191...
    R1_l_1184 = iv_dec("1184.897")                # explicit prompt benchmark (> R1_l_exact)
    assert_lt_iv(R1_l_exact, R1_l_1184, "R1_l(32.032) < 1184.897")

    mf_t1 = [mf_tier_iv(k, R1_t1) for k in range(15)]
    mf_t2 = [mf_tier_iv(k, R1_t2) for k in range(15)]
    mf_l = [mf_tier_iv(k, R1_l_exact) for k in range(15)]
    mf_l_bench = [mf_tier_iv(k, R1_l_1184) for k in range(15)]

    # Check exact R1 = 80.5 bounds and large-R1 (1e6) asymptotic bounds
    r1sq_mf0_805 = mf_t1[0][1]
    r1sq_mf14_805 = mf_t1[14][1]
    assert_ge_iv(r1sq_mf0_805, iv_dec("0.36534"), "R1^2 * mf_0(80.5) >= 0.36534")
    assert_ge_iv(r1sq_mf14_805, iv_dec("0.05973"), "R1^2 * mf_14(80.5) >= 0.05973")

    R1_asym = iv.mpf(10 ** 6)
    _, r1sq_mf0_1e6, _ = mf_tier_iv(0, R1_asym)
    _, r1sq_mf14_1e6, _ = mf_tier_iv(14, R1_asym)
    assert_ge_iv(r1sq_mf0_1e6, iv_dec("0.3657"), "R1^2 * mf_0(1e6) >= 0.3657")
    assert_ge_iv(r1sq_mf14_1e6, iv_dec("0.0630"), "R1^2 * mf_14(1e6) >= 0.0630")

    # Verify R_{1,min}(32.032) = 80.5: s_1(0, 0; 32.032) * 32.032^(4/3) > 80.5
    s1_00_lo = s1_kappa_lower_iv(ZERO, ZERO, R0_32)
    r1_s1_lo = s1_00_lo * (R0_32 ** iv_rat(4, 3))
    assert_gt_iv(r1_s1_lo, R1_t1, "s1(0,0;32.032)*32.032^(4/3) > 80.5")

    # Compute m_{f,sc}(32.032) using strictly outward-rounded lower bounds
    # Since R_{1,min}(32.032) = R_{1,t1}(32.032) = 80.5:
    candidates_sc = [
        ((ONE - THETA_T1_HI) * mf_t1[0][1]).a,
        ((ONE - THETA_T2_HI) * mf_t2[0][1]).a,
        ((ONE - THETA_LG_HI) * mf_t1[0][1]).a,
    ]
    for k in range(1, 15):
        candidates_sc.append(((ONE - THETA_LOW_TIERS_IV[k]) * mf_t1[k][1]).a)
    mf_sc_32 = min(candidates_sc)
    assert_ge_iv(mf_sc_32, iv_dec("0.05944"), "m_{f,sc}(32.032) >= 0.05944")

    dt = time.perf_counter() - t0
    print(f"  1b. Certified all 15 tiers at R1 = 80.5, 168.144, {fmt_lo(R1_l_exact, 8)}, and 1184.897:")
    print(f"      R1^2 * m_{{f,0}}(80.5)   >= {fmt_lo(r1sq_mf0_805, 8)} >= 0.36534  [CERTIFIED]")
    print(f"      R1^2 * m_{{f,14}}(80.5)  >= {fmt_lo(r1sq_mf14_805, 8)} >= 0.05973  [CERTIFIED]")
    print(f"      R1^2 * m_{{f,0}}(1e6)    >= {fmt_lo(r1sq_mf0_1e6, 8)} >= 0.3657   [CERTIFIED]")
    print(f"      R1^2 * m_{{f,14}}(1e6)   >= {fmt_lo(r1sq_mf14_1e6, 8)} >= 0.0630   [CERTIFIED]")
    print(f"      R1^2 * m_{{f,0}}(168.144)  >= {fmt_lo(mf_t2[0][1], 8)}, R1^2 * m_{{f,14}}(168.144)  >= {fmt_lo(mf_t2[14][1], 8)}")
    print(f"      R1^2 * m_{{f,0}}(1184.897) >= {fmt_lo(mf_l_bench[0][1], 8)}, R1^2 * m_{{f,14}}(1184.897) >= {fmt_lo(mf_l_bench[14][1], 8)}")
    print(f"      m_{{f,sc}}(32.032)       >= {fmt_lo(mf_sc_32, 8)} >= 0.05944  [CERTIFIED]  ({dt:.2f}s)\n")
    return {
        "mf_t1": mf_t1,
        "mf_t2": mf_t2,
        "mf_l": mf_l,
        "mf_sc_32": mf_sc_32,
    }


# ===========================================================================
# Suite IV-2: Section 3 -- Case-B Suprema, 2-Tier Containment & Case B on [1.24, inf)
# ===========================================================================
def _certify_unimodal_sup(name, f_iv, N_iv, s_dom_lo, s_guess_lo, s_guess_hi, K_ub_str, s_tail_str):
    """
    Certifies sup_{s > s_dom_lo} f(s) <= K_ub in 50-digit mpmath.iv where
    f'(s) = N(s) / (c * s^2) with N'(s) < 0 identically on (s_dom_lo, inf).
    Steps:
      1. Bisect N(s) = 0 in high-precision mpmath.iv to bracket unique root
         s* in [s_lo, s_hi] with N(s_lo).a > 0 and N(s_hi).b < 0.
      2. Verify s_lo > s_dom_lo and N(s_tail).b < 0 explicitly.
      3. Since N'(s) < 0 everywhere on (s_dom_lo, inf), N > 0 on (s_dom_lo, s_lo]
         and N < 0 on [s_hi, inf), so the global supremum on ALL of (0, inf)
         is achieved inside [s_lo, s_hi].
      4. Certify f([s_lo, s_hi]).b <= K_ub!
    """
    lo = iv_dec(s_guess_lo)
    hi = iv_dec(s_guess_hi)
    assert_gt_iv(lo, s_dom_lo, f"{name}: s_lo > s_dom_lo")
    assert_gt_iv(N_iv(lo), ZERO, f"{name}: initial N(lo) > 0")
    assert_lt_iv(N_iv(hi), ZERO, f"{name}: initial N(hi) < 0")
    # Refine bracket to width < 1e-18
    for _ in range(65):
        mid = HALF * (lo.a + hi.b)
        mid_pt = mid.a
        nv = N_iv(mid_pt)
        if nv.a > ZERO.b:
            lo = mid_pt
        elif nv.b < ZERO.a:
            hi = mid_pt
        else:
            break
    assert_gt_iv(N_iv(lo), ZERO, f"{name}: final N(s_lo) > 0")
    assert_lt_iv(N_iv(hi), ZERO, f"{name}: final N(s_hi) < 0")
    s_tail = iv_dec(s_tail_str)
    assert_lt_iv(N_iv(s_tail), ZERO, f"{name}: tail N(s_tail) < 0")
    s_box = iv_box(lo, hi)
    f_box = f_iv(s_box)
    K_ub = iv_dec(K_ub_str)
    assert_le_iv(f_box, K_ub, f"{name}: sup <= {K_ub_str}")
    return f_box, K_ub, s_box


def certify_caseB_suprema_iv():
    """
    Certifies all 6 Case-B constants (K2p + 5 unimodal suprema) over ALL s > 0
    in 50-digit mpmath.iv with ZERO grid sampling.

    Exact derivative-numerator monotonicity proofs (holding identically):
      - f_{2m}(s) = log((2s + s^2)/B2^2)/(2s):
          N_{2m}(s) = (2 + 2s)/(2 + s) - log((2s + s^2)/B2^2),
          N'_{2m}(s) = -(4 + 4s + 2s^2) / (s * (2 + s)^2) < 0 for all s > 0.
      - f_+(s; a, B) = log((s + a)/B)/s:
          N_+(s) = s/(s + a) - log((s + a)/B),
          N'_+(s) = -s / (s + a)^2 < 0 for all s > 0.
      - f_-(s; a, B) = log((s - a)/B)/s:
          N_-(s) = s/(s - a) - log((s - a)/B),
          N'_-(s) = -s / (s - a)^2 < 0 for all s > a.
    """
    K2p_iv = ONE / (iv.e * B2_B)
    K2p_ub = iv_dec("0.668872")
    assert_le_iv(K2p_iv, K2p_ub, "K2p <= 0.668872")

    # 1. K2m: B2 = 0.55, domain s > sqrt(1 + 0.55^2) - 1 = 0.14127...
    s0_2m = iv.sqrt(ONE + B2_B * B2_B) - ONE
    f_2m = lambda s: HALF * iv.log((TWO * s + s * s) / (B2_B * B2_B)) / s
    N_2m = lambda s: (TWO + TWO * s) / (TWO + s) - iv.log((TWO * s + s * s) / (B2_B * B2_B))
    K2m_iv, K2m_ub, _ = _certify_unimodal_sup(
        "K2m", f_2m, N_2m, s0_2m, "0.20", "2.0", "1.443650", "5.0"
    )

    # 2. K3Lp: f_+(s; EM_B=0.21, B3L_B=0.32), domain s > 0.11
    f_3Lp = lambda s: iv.log((s + EM_B) / B3L_B) / s
    N_3Lp = lambda s: s / (s + EM_B) - iv.log((s + EM_B) / B3L_B)
    K3Lp_iv, K3Lp_ub, _ = _certify_unimodal_sup(
        "K3Lp", f_3Lp, N_3Lp, B3L_B - EM_B, "0.20", "2.0", "1.613168", "2.0"
    )

    # 3. K3Lm: f_-(s; EM_B=0.21, B3L_B=0.32), domain s > 0.53
    f_3Lm = lambda s: iv.log((s - EM_B) / B3L_B) / s
    N_3Lm = lambda s: s / (s - EM_B) - iv.log((s - EM_B) / B3L_B)
    K3Lm_iv, K3Lm_ub, _ = _certify_unimodal_sup(
        "K3Lm", f_3Lm, N_3Lm, B3L_B + EM_B, "0.80", "3.0", "0.943074", "5.0"
    )

    # 4. K3Rp: f_-(s; EP_B=0.62, B3R_B=0.67), domain s > 1.29
    f_3Rp = lambda s: iv.log((s - EP_B) / B3R_B) / s
    N_3Rp = lambda s: s / (s - EP_B) - iv.log((s - EP_B) / B3R_B)
    K3Rp_iv, K3Rp_ub, _ = _certify_unimodal_sup(
        "K3Rp", f_3Rp, N_3Rp, B3R_B + EP_B, "2.0", "6.0", "0.422532", "10.0"
    )

    # 5. K3Rm: f_+(s; EP_B=0.62, B3R_B=0.67), domain s > 0.05
    f_3Rm = lambda s: iv.log((s + EP_B) / B3R_B) / s
    N_3Rm = lambda s: s / (s + EP_B) - iv.log((s + EP_B) / B3R_B)
    K3Rm_iv, K3Rm_ub, _ = _certify_unimodal_sup(
        "K3Rm", f_3Rm, N_3Rm, B3R_B - EP_B, "0.20", "3.0", "1.058177", "4.0"
    )

    return {
        "K2p": (K2p_iv, K2p_ub),
        "K2m": (K2m_iv, K2m_ub),
        "K3Lp": (K3Lp_iv, K3Lp_ub),
        "K3Lm": (K3Lm_iv, K3Lm_ub),
        "K3Rp": (K3Rp_iv, K3Rp_ub),
        "K3Rm": (K3Rm_iv, K3Rm_ub),
    }


def _build_u_partition():
    """
    Build exact contiguous rational subintervals covering u = 1/R in [0, 25/31]
    (i.e. R in [1.24, inf)), including exact structural breakpoints:
      u = 5/161 (R = 32.2, where 2.5*R = 80.5),
      u = 3/25  (R = 25/3, where 0.25/R = 0.03),
      u = 50/67 (R = 1.34 = 2*B3R_B).
    """
    key_pts = [
        ZERO,
        iv_rat(5, 161),   # 0.0310559...
        iv_rat(3, 25),    # 0.12
        iv_rat(50, 67),   # 0.7462686...
        iv_rat(25, 31),   # 0.8064516... = 1/1.24
    ]
    # Subdivide each segment into clean contiguous subintervals
    subdivs = [8, 12, 32, 8]
    boxes = []
    for seg_i, n_sub in enumerate(subdivs):
        a = key_pts[seg_i]
        b = key_pts[seg_i + 1]
        for j in range(n_sub):
            lo = a + (b - a) * iv_rat(j, n_sub)
            hi = a + (b - a) * iv_rat(j + 1, n_sub)
            boxes.append(iv_box(lo, hi))
    # Verify exact contiguity from 0 to 25/31
    assert boxes[0].a <= ZERO.a
    assert boxes[-1].b >= iv_rat(25, 31).b
    for idx in range(len(boxes) - 1):
        assert boxes[idx].b >= boxes[idx + 1].a, "Gap in u-partition!"
    return boxes


def gamma0_iv(R_iv):
    return ONE / (C_G2 * (R_iv ** 2) + C_G1 * R_iv + C_G0)


def R1_large_iv(R_iv):
    return C1_L * (R_iv ** 2) + R_iv


def R1_t1_iv(R_iv):
    return iv_min(iv_max(C_T1 * R_iv, R1_T1_FLOOR), R1_large_iv(R_iv))


def R1_t2_iv(R_iv):
    return iv_min(C_T2 * R_iv + B_T2, R1_large_iv(R_iv))


def delta_tilde_iv(R_iv, mf_1=None, mf_2=None, mf_l=None):
    """
    100% outward-rounded lower bound on Delta_tilde_*(R) checking all 7 branches
    in 50-digit mpmath.iv.
    """
    g0 = gamma0_iv(R_iv)
    R1_1 = R1_t1_iv(R_iv)
    R1_2 = R1_t2_iv(R_iv)
    R1_l = R1_large_iv(R_iv)

    if mf_1 is None:
        mf_1 = [mf_tier_iv(k, R1_1) for k in range(15)]
    if mf_2 is None:
        mf_2 = [mf_tier_iv(k, R1_2) for k in range(15)]
    if mf_l is None:
        mf_l = [mf_tier_iv(k, R1_l) for k in range(15)]

    L_1 = iv_dec("0.002") + iv.log(ONE + R1_1)
    L_2 = iv_dec("0.002") + iv.log(ONE + R1_2)
    L_l = iv_dec("0.002") + iv.log(ONE + R1_l)

    bM_t1_hi = L_1 * (iv_dec("1.035") / g0 + TWO * R_iv)
    inv_g_t2 = iv_max(ONE / G_T1_CAP, R_iv / G_T1_NUM)
    bM_t2_hi = L_2 * (iv_dec("1.035") * inv_g_t2 + TWO * R_iv)
    bM_lg_hi = L_l * (iv_dec("1.035") / G_T2_CAP + TWO * R_iv)

    dt_t1_hi = (THETA_T1_HI * mf_1[0][0] / bM_t1_hi).a
    dt_t2_hi = (THETA_T2_HI * mf_2[0][0] / bM_t2_hi).a
    dt_lg_hi = (THETA_LG_HI * mf_l[0][0] / bM_lg_hi).a

    dt_t1_lo = None
    dt_t2_lo = None
    dt_lg_lo = None
    for k in range(1, 15):
        tau_lo, _ = TIERS_15_IV[k]
        th_k = THETA_LOW_TIERS_IV[k]
        v1 = (th_k * mf_1[k][0] * tau_lo * R1_1 / iv_dec("1.50")).a
        v2 = (th_k * mf_2[k][0] * tau_lo * R1_2 / (ONE + TWO * G_T2_CAP * R_iv)).a
        vl = (th_k * mf_l[k][0] * tau_lo * R1_l / (R_iv * R_iv)).a
        dt_t1_lo = v1 if dt_t1_lo is None else min(dt_t1_lo, v1)
        dt_t2_lo = v2 if dt_t2_lo is None else min(dt_t2_lo, v2)
        dt_lg_lo = vl if dt_lg_lo is None else min(dt_lg_lo, vl)

    dt_cap = (iv_dec("0.03") * g0 / (R_iv * R_iv)).a
    branches = {
        "dt_t1_hi": dt_t1_hi,
        "dt_t2_hi": dt_t2_hi,
        "dt_lg_hi": dt_lg_hi,
        "dt_t1_lo": dt_t1_lo,
        "dt_t2_lo": dt_t2_lo,
        "dt_lg_lo": dt_lg_lo,
        "dt_cap": dt_cap,
    }
    dt_min = min(branches.values())
    return dt_min, branches, (R1_1, R1_2, R1_l, g0, mf_1, mf_2, mf_l)


def suite_iv_2(s1_res):
    t0 = time.perf_counter()
    print("=== SUITE IV-2: Section 3 -- Case-B Suprema, 2-Tier Containment & Case B on [1.24, inf) ===")

    # 2a. Certify all 5 Case-B unimodal suprema + K2p over ALL s in (0, inf)
    sup_map = certify_caseB_suprema_iv()
    print("  2a. Certified all 6 Case-B supremum constants over ALL s in (0, inf):")
    for kname in ["K2p", "K2m", "K3Lp", "K3Lm", "K3Rp", "K3Rm"]:
        val_iv, ub_iv = sup_map[kname]
        print(f"      {kname:4s} in [{fmt_lo(val_iv, 8)}, {fmt_hi(val_iv, 8)}] <= {fmt_hi(ub_iv, 7)}  [CERTIFIED]")

    K2p_ub = sup_map["K2p"][1]
    K2m_ub = sup_map["K2m"][1]
    K3Lp_ub = sup_map["K3Lp"][1]
    K3Lm_ub = sup_map["K3Lm"][1]
    K3Rp_ub = sup_map["K3Rp"][1]
    K3Rm_ub = sup_map["K3Rm"][1]

    # 2b. Cover ENTIRE continuous domain R in [1.24, inf) via u = 1/R in [0, 25/31]
    u_boxes = _build_u_partition()

    # Precompute Tier-1 and Tier-2 AM-GM constants
    tier_cfg = [
        ("Tier1", C_T1, LAM_T1),
        ("Tier2", C_T2, LAM_T2),
    ]
    tier_consts = []
    for label, C, lam in tier_cfg:
        inv_p = ONE / ((ONE + ONE / C) ** 2)
        inv_m = ONE / ((ONE - ONE / C) ** 2)
        cos_a = ONE - TWO / (C * C)
        sin2_a = ONE - cos_a * cos_a
        c_w2 = cos_a - lam
        c_x2 = TWO * cos_a - lam + sin2_a / lam
        K_split = iv_dec("0.85") * (ONE - ONE / C)
        assert_gt_iv(c_w2, ZERO, f"{label} c_w2 > 0")
        tier_consts.append((label, C, lam, inv_p, inv_m, c_w2, c_x2, K_split))

    # Circle-band inequalities (exact)
    r_ub_sq = iv_dec("1.002") ** 2 - (ONE - EM_B) ** 2
    assert_gt_iv((TWO * B3L_B) ** 2, r_ub_sq, "(2*B3L_B)^2 > 1.002^2 - (1-EM_B)^2")
    assert_gt_iv((TWO * B2_B) ** 2, r_ub_sq, "(2*B2_B)^2 > 1.002^2 - (1-EM_B)^2")

    inv_eta = ONE / EM_B + ONE / EP_B
    neg1 = HALF * iv_min(ONE - TWO * EM_B, ONE - EP_B * EP_B)
    circ_factor = ONE / (iv_dec("0.49") * Y0_B * Y0_B)
    segs_B2 = [
        ("Seg2",  ONE,        B2_B,  K2m_ub,  K2p_ub,  iv_dec("1.42")),
        ("Seg3L", ONE - EM_B, B3L_B, K3Lm_ub, K3Lp_ub, ZERO),
        ("Seg3R", ONE,        B3R_B, K3Rm_ub, K3Rp_ub, ZERO),
    ]

    max_lhs_B1 = ZERO
    min_p_ok = ONE
    min_seg_margin = iv.mpf(10)
    min_ratio_seg1a = iv.mpf(1e9)
    min_ratio_seg1b = iv.mpf(1e9)
    min_ratio_seg23_floor = iv.mpf(1e9)
    min_ratio_seg23_actual = iv.mpf(1e9)
    min_ratio_seg23_R0 = iv.mpf(1e9)
    min_ratio_by_seg = {name: iv.mpf(1e9) for name, *_ in segs_B2}
    min_ratio_by_seg_R0 = {name: iv.mpf(1e9) for name, *_ in segs_B2}
    min_ratio_base = iv.mpf(1e9)
    u_R0_max = ONE / iv_dec("4.004")

    # Analytic 2-line upper bound on m_{f,sc}(R) for all R >= 1.24:
    # From cell (i=0, j=0) of tier k=0 in Theorem 2.3 (tau_lo = sigma_lo = c_lo = 0 => LB^(2)=0, M >= 1/2),
    # J_{sc,0}(R1) <= 4 => R1^2 * m_{f,0}(R1) <= C_SP = 2*log(2) - 1,
    # hence m_{f,sc}(R) <= 0.18 * R_{1,t1}^2 * m_{f,0}(R_{1,t1}) <= 0.18 * C_SP < 0.070.
    mf_sc_global_ub = iv_dec("0.18") * C_SP
    assert_lt_iv(mf_sc_global_ub, iv_dec("0.070"), "0.18 * C_SP < 0.070")

    for u in u_boxes:
        D_u = C_G2 + C_G1 * u + C_G0 * u * u
        g0_u = (u * u) / D_u

        # --- Lemma 3B': Tier-1 & Tier-2 AM-GM containment (dependency-free, smooth at u=0) ---
        for label, C, lam, inv_p, inv_m, c_w2, c_x2, K_split in tier_consts:
            if label == "Tier1":
                g_m = iv_min(G_T1_CAP, G_T1_NUM * u)
                dx_left = -inv_p + inv_m * g_m
                assert_lt_iv(dx_left, iv_dec("-0.15"), f"{label} dx_left < -0.15 on u={u}")
                alpha_0 = (inv_p - inv_m * g_m) / inv_m
                assert_lt_iv(alpha_0 / K_split, iv_dec("0.85"), f"{label} alpha_0/K_split < 0.85 on u={u}")

                if u.b <= iv_rat(5, 161).b:
                    # R >= 32.2 => R1 = 2.5*R (u*R1 = 2.5), g_m = 0.25*u
                    u_unim = C_T1 * c_w2 * inv_p - (C_T1 * c_w2 * inv_m * G_T1_NUM + c_x2 * inv_m * iv_dec("1.50")) * u
                    assert_gt_iv(u_unim, ZERO, f"{label} unimodality (R>=32.2) on u={u}")
                    u_y2 = (HALF * inv_p - iv_dec("0.04")) * K_split * C_T1 - HALF * (inv_p + inv_m) * iv_dec("1.50") * u
                    assert_gt_iv(u_y2, ZERO, f"{label} y2_net (R>=32.2) on u={u}")
                else:
                    # R <= 32.2 => R1 = 80.5 (constant, no u factor needed!)
                    unim = R1_T1_FLOOR * c_w2 * (inv_p - inv_m * g_m) - c_x2 * inv_m * iv_dec("1.50")
                    assert_gt_iv(unim, ZERO, f"{label} unimodality (R<=32.2) on u={u}")
                    y2 = (HALF * inv_p - iv_dec("0.04")) * K_split * R1_T1_FLOOR - HALF * (inv_p + inv_m) * iv_dec("1.50")
                    assert_gt_iv(y2, ZERO, f"{label} y2_net (R<=32.2) on u={u}")
            else:
                g_m = G_T2_CAP
                dx_left = -inv_p + inv_m * g_m
                assert_lt_iv(dx_left, iv_dec("-0.15"), f"{label} dx_left < -0.15 on u={u}")
                alpha_0 = (inv_p - inv_m * g_m) / inv_m
                assert_lt_iv(alpha_0 / K_split, iv_dec("0.85"), f"{label} alpha_0/K_split < 0.85 on u={u}")

                # Exact linear-in-u form: u*R1 = 4.5 + 24*u, u*m2x = 0.20 + u
                c_pos = c_w2 * (inv_p - inv_m * g_m)
                c_neg = c_x2 * inv_m
                u_unim = (C_T2 * c_pos - TWO * G_T2_CAP * c_neg) + (B_T2 * c_pos - c_neg) * u
                assert_gt_iv(u_unim, ZERO, f"{label} unimodality on u={u}")
                k_y2 = (HALF * inv_p - iv_dec("0.04")) * K_split
                k_m2 = HALF * (inv_p + inv_m)
                u_y2 = (C_T2 * k_y2 - TWO * G_T2_CAP * k_m2) + (B_T2 * k_y2 - k_m2) * u
                assert_gt_iv(u_y2, ZERO, f"{label} y2_net > 0.04*S2_lb on u={u}")

        # --- Lemma 3C: Disjoint-Max Case B (multiplied through by u^2, smooth at u=0) ---
        # Subcase B1:
        num_B1 = (
            ((ONE + u) ** 2) / EM_B
            + ONE / EP_B
            + (TWO + TWO * iv_max(EM_B, EP_B) + iv_dec("0.09")) * u * u
        )
        lhs_B1 = num_B1 / D_u + Y0_B * Y0_B
        assert_lt_iv(lhs_B1, iv_dec("0.53"), f"Subcase B1 < 0.53 on u={u}")
        if lhs_B1.b > max_lhs_B1.b:
            max_lhs_B1 = lhs_B1.b

        # Mass lower bound p_ok_lb (on A_ok ∩ S_x):
        p_ok_lb = ONE - (inv_eta + circ_factor) * g0_u
        assert_gt_iv(p_ok_lb, iv_dec("0.90"), f"p_ok_lb > 0.90 on u={u}")
        if p_ok_lb.a < min_p_ok.a:
            min_p_ok = p_ok_lb.a

        # Universal upper bound on c_*(R) * R^2 on box u = [u_lo, u_hi]:
        # Since R_{1,t2}(R) = min(4.5*R + 24, (100/89)*R^2 + R) is decreasing in u = 1/R,
        # R_{1,t2}(R) >= R_{1,t2}(1 / u_hi) on box u.
        u_hi_iv = iv.mpf(u.b)
        u_lo_iv = iv.mpf(u.a)
        r1_t2_lin = iv_dec("4.5") / u_hi_iv + iv.mpf(24)
        r1_t2_lrg = iv_rat(100, 89) / (u_hi_iv * u_hi_iv) + ONE / u_hi_iv
        R1_t2_lb = iv_min(r1_t2_lin, r1_t2_lrg)
        cstar_R2_ub = mf_sc_global_ub / (TWO * R1_t2_lb * R1_t2_lb * (LOG2 + u_lo_iv))

        # Base-point connection [1/R_{1,l}(R), 1/R^2] via Jensen U <= -z/2:
        # depth * R^2 >= 0.5 / (100/89 + u) > c_*(R) * R^2.
        base_depth_R2 = HALF / (iv_rat(100, 89) + u)
        assert_gt_iv(base_depth_R2, cstar_R2_ub, f"Base [1/R1l, 1/R^2] depth > c_*(R) on u={u}")
        ratio_base = base_depth_R2 / cstar_R2_ub
        if ratio_base.a < min_ratio_base.a:
            min_ratio_base = ratio_base.a

        # Segment 1 Case 1a (R^2 >= 1 + M^2, z in [1/R^2, 1/(1+M^2)]):
        # Full RHS includes both {x notin S_x} (R*z) and A_{bad,circ} (1.002*z).
        seg1_lhs = (inv_eta * u + iv_dec("1.002") * circ_factor * u * u) / D_u
        seg1_rhs = (p_ok_lb - iv_dec("0.05")) * neg1
        assert_lt_iv(seg1_lhs, seg1_rhs, f"Segment 1 Case 1a on u={u}")
        seg1a_depth_R2 = p_ok_lb * neg1 - seg1_lhs
        assert_gt_iv(seg1a_depth_R2, cstar_R2_ub, f"Segment 1a depth > c_*(R) on u={u}")
        ratio_1a = seg1a_depth_R2 / cstar_R2_ub
        if ratio_1a.a < min_ratio_seg1a.a:
            min_ratio_seg1a = ratio_1a.a

        # Segment 1 Case 1b (R^2 < 1 + M^2, z in [1/(1+M^2), 1/R^2]):
        # Since 0 < z <= 1/R^2, Jensen gives U(z) <= -z/2 <= -1/(2*(1 + R^2)).
        seg1b_depth_R2 = HALF / (ONE + u * u)
        assert_gt_iv(seg1b_depth_R2, cstar_R2_ub, f"Segment 1b Jensen depth > c_*(R) on u={u}")
        ratio_1b = seg1b_depth_R2 / cstar_R2_ub
        if ratio_1b.a < min_ratio_seg1b.a:
            min_ratio_seg1b = ratio_1b.a

        # Subcase B2 Segments 2, 3L, 3R:
        for seg_name, tau_w, B_abs, Km_ub, Kp_ub, extra_lam0 in segs_B2:
            neg = HALF * (tau_w * tau_w - B_abs * B_abs)
            t0_sq_c = tau_w * tau_w + FOUR * B_abs * B_abs
            lin_A = TWO * B_abs + (tau_w * tau_w - B_abs * B_abs) / (TWO * B_abs) + tau_w + extra_lam0
            quad_A = t0_sq_c * (LOG2 + HALF + iv.log(ONE + ONE / tau_w))
            A_plus_u = ONE + lin_A * u + quad_A * u * u

            u2_t0_max_sq = (tau_w * u) ** 2 + (iv_max(ONE, TWO * B_abs * u)) ** 2
            u2_pos_m = iv_max(Km_ub * u2_t0_max_sq, A_plus_u / EM_B)
            u2_pos_p = iv_max(Kp_ub * u2_t0_max_sq, A_plus_u / EP_B)

            slope_c = TWO / (iv.mpf(5) * B_abs)
            circ_term = circ_factor * (
                slope_c * t0_sq_c * iv_dec("1.002") + t0_sq_c * iv.log(ONE + iv_dec("1.002") / tau_w)
            )
            rhs_tot = (u2_pos_m + u2_pos_p + (u * u) * circ_term) / D_u
            lhs_allow = (p_ok_lb - iv_dec("0.02")) * neg
            assert_lt_iv(rhs_tot, lhs_allow, f"Case B {seg_name} on u={u}")
            marg = lhs_allow - rhs_tot
            if marg.a < min_seg_margin.a:
                min_seg_margin = marg.a
            # Certify BOTH the conservative 0.02*neg floor AND the actual certified excess depth > c_*(R):
            seg_depth_floor_R2 = iv_dec("0.02") * neg / u2_t0_max_sq
            assert_gt_iv(seg_depth_floor_R2, cstar_R2_ub, f"Case B {seg_name} floor depth > c_*(R) on u={u}")
            ratio_floor = seg_depth_floor_R2 / cstar_R2_ub
            if ratio_floor.a < min_ratio_seg23_floor.a:
                min_ratio_seg23_floor = ratio_floor.a

            actual_excess = p_ok_lb * neg - rhs_tot
            seg_depth_actual_R2 = actual_excess / u2_t0_max_sq
            assert_gt_iv(seg_depth_actual_R2, iv.mpf(6) * cstar_R2_ub, f"Case B {seg_name} actual depth > 6*c_*(R) on u={u}")
            ratio_actual = seg_depth_actual_R2 / cstar_R2_ub
            if ratio_actual.a < min_ratio_seg23_actual.a:
                min_ratio_seg23_actual = ratio_actual.a
            if ratio_actual.a < min_ratio_by_seg[seg_name].a:
                min_ratio_by_seg[seg_name] = ratio_actual.a
            if u.b <= u_R0_max.a:
                assert_gt_iv(seg_depth_actual_R2, iv.mpf(400) * cstar_R2_ub, f"Case B {seg_name} actual depth > 400*c_*(R) for R>=4.004 on u={u}")
                if ratio_actual.a < min_ratio_seg23_R0.a:
                    min_ratio_seg23_R0 = ratio_actual.a
                if ratio_actual.a < min_ratio_by_seg_R0[seg_name].a:
                    min_ratio_by_seg_R0[seg_name] = ratio_actual.a

        # --- Auxiliary global R >= 1.24 bounds (Gamma ratio, Case 0, Maria-split H1) ---
        # (1 + 2*R*D_max)/(1 - D_max/g0) <= (1 + 0.06*u/D_u) / 0.97 < 1.035
        gam_ratio_ub = (ONE + iv_dec("0.06") * u / D_u) / iv_dec("0.97")
        assert_lt_iv(gam_ratio_ub, iv_dec("1.035"), f"Gamma ratio < 1.035 on u={u}")

        # Case 0: (2*D + D^2) + 8*(R+1)^2*D < 0.55 with D <= 0.03*g0
        D_u_cap = iv_dec("0.03") * g0_u
        case0_ub = TWO * D_u_cap + D_u_cap * D_u_cap + iv_dec("0.24") * ((ONE + u) ** 2) / D_u
        assert_lt_iv(case0_ub, V_CUT, f"Case 0 < 0.55 on u={u}")

        # Maria-split H1: -R * log(1 - (1 + 0.03*g0)/(1.538*R)) <= 1.00
        # Since x -> -log(1 - x)/x = sum_{k>=1} x^{k-1}/k is strictly increasing on (0, 1),
        # for x_h1 = coeff_h1 * u <= x_ub < 1 we have -log(1 - x_h1)/u <= coeff_h1.b * (-log(1 - x_ub) / x_ub).
        coeff_h1 = (ONE + D_u_cap) / iv_dec("1.538")
        x_ub = (coeff_h1 * u).b
        assert_lt_iv(x_ub, ONE, f"Maria-split x_ub < 1 on u={u}")
        if x_ub > ZERO.b:
            h1_scaled_ub = coeff_h1.b * (-iv.log(ONE - x_ub) / x_ub)
        else:
            h1_scaled_ub = coeff_h1.b
        assert_le_iv(h1_scaled_ub, ONE, f"Maria-split H1 <= 1/R on u={u}")

    print(f"  2b. Covered ALL R in [1.24, inf) ({len(u_boxes)} contiguous u=1/R boxes in [0, 25/31]):")
    print(f"      Tier-1 & Tier-2 AM-GM unimodality & Case II y^2-negativity    [CERTIFIED]")
    print(f"      Case B1 max LHS <= {fmt_hi(max_lhs_B1, 7)} < 0.53 < 0.55              [CERTIFIED]")
    print(f"      Case B2 min p_ok >= {fmt_lo(min_p_ok, 7)} > 0.90, min seg margin >= {fmt_lo(min_seg_margin, 6)}  [CERTIFIED]")
    print(f"      Path depths vs c_*(R) (z0=1/R^2, mf_sc <= 0.18*C_SP < 0.070):             [CERTIFIED]")
    print(f"        Seg 1a >= {fmt_lo(min_ratio_seg1a, 5)}x, Seg 1b (Jensen) >= {fmt_lo(min_ratio_seg1b, 5)}x, Base [1/R1l,1/R^2] >= {fmt_lo(min_ratio_base, 5)}x")
    print(f"        Segs 2/3L/3R ACTUAL depth (all R >= 1.24): >= {fmt_lo(min_ratio_seg23_actual, 5)}x  "
          f"(Seg2 >= {fmt_lo(min_ratio_by_seg['Seg2'], 5)}x, Seg3L >= {fmt_lo(min_ratio_by_seg['Seg3L'], 5)}x, Seg3R >= {fmt_lo(min_ratio_by_seg['Seg3R'], 5)}x)")
    print(f"        Segs 2/3L/3R ACTUAL depth (all R_0 >= 4.004): >= {fmt_lo(min_ratio_seg23_R0, 5)}x  "
          f"(Seg2 >= {fmt_lo(min_ratio_by_seg_R0['Seg2'], 5)}x, Seg3L >= {fmt_lo(min_ratio_by_seg_R0['Seg3L'], 5)}x, Seg3R >= {fmt_lo(min_ratio_by_seg_R0['Seg3R'], 5)}x)")

    # 2c. Certify Delta_tilde_*(32.032) >= 3.268e-10 across all 7 branches
    R0_32 = iv_dec("32.032")
    dt_32, branches_32, _ = delta_tilde_iv(
        R0_32, mf_1=s1_res["mf_t1"], mf_2=s1_res["mf_t2"], mf_l=s1_res["mf_l"]
    )
    assert_ge_iv(dt_32, iv_dec("3.268e-10"), "Delta_tilde_*(32.032) >= 3.268e-10")

    dt = time.perf_counter() - t0
    print(f"  2c. Certified Delta_tilde_*(32.032) >= {fmt_lo(dt_32, 8)} >= 3.268e-10 (all 7 branches):")
    for bname, bval in branches_32.items():
        print(f"      {bname:10s} >= {fmt_lo(bval, 7)}")
    print(f"      Suite IV-2 completed in {dt:.2f}s  [CERTIFIED]\n")
    return {
        "Delta_tilde_32": dt_32,
        "branches_32": branches_32,
        "sup_map": sup_map,
    }


# ===========================================================================
# Suite IV-3: Section 4 -- 4-Band Valley Bridge, 2D Case 2 & Case 4, C_4(R)
# ===========================================================================
def _s1_kappa_float(u2: float, u3: float, r_inv3: float) -> float:
    """Fast untrusted float bisection for s_1 root of u2/s + u3/s^2 + 1/(s^2*(s-r_inv3)) = 0.89."""
    kappa = 0.89
    lo = r_inv3 + 1e-12
    hi = max(lo + 1.0, 2.0 * u2 / kappa + 2.0 * math.sqrt(max(0.0, u3) / kappa) + 4.0)
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if u2 / mid + u3 / (mid * mid) + 1.0 / ((mid * mid) * (mid - r_inv3)) > kappa:
            lo = mid
        else:
            hi = mid
    return hi


def s1_kappa_upper_iv(u2_hi_iv, u3_hi_iv, R_iv=None):
    """
    100% outward-rounded UPPER bound on s_1(u2, u3; R), certified by verifying
        F(s_cand).b <= 0.89
    in 50-digit mpmath.iv (where R_iv=None represents the R -> inf limit R^{-1/3} = 0).
    """
    if R_iv is None:
        r_inv3_ub = ZERO
        r_inv3_f = 0.0
    else:
        r_inv3_ub = (R_iv.a ** (-iv_rat(1, 3))).b
        r_inv3_f = float(r_inv3_ub.b)

    u2_ub = u2_hi_iv.b
    u3_ub = u3_hi_iv.b
    s_f = _s1_kappa_float(float(u2_ub.b), float(u3_ub.b), r_inv3_f)
    scale = 10 ** 12
    num = int(math.ceil(s_f * scale)) + 2
    for bump in range(25):
        s_cand = iv_rat(num, scale)
        if s_cand.a > r_inv3_ub.b:
            F_val = u2_ub / s_cand + u3_ub / (s_cand * s_cand) + ONE / ((s_cand * s_cand) * (s_cand - r_inv3_ub))
            if F_val.b <= KAPPA.a:
                return s_cand.b
        num += max(1, int(num * (10 ** (-10)) * (2 ** bump)))
    raise AssertionError(f"s1_kappa_upper_iv failed for u2={u2_ub}, u3={u3_ub}, R={R_iv}")


def s1_kappa_lower_iv(u2_lo_iv, u3_lo_iv, R_iv):
    """
    100% outward-rounded LOWER bound on s_1(u2, u3; R), certified by verifying
        F(s_cand).a >= 0.89
    in 50-digit mpmath.iv.
    """
    r_inv3_lb = (R_iv.b ** (-iv_rat(1, 3))).a
    u2_lb = u2_lo_iv.a
    u3_lb = u3_lo_iv.a
    s_f = _s1_kappa_float(float(u2_lb.a), float(u3_lb.a), float(r_inv3_lb.a))
    scale = 10 ** 12
    num = max(1, int(math.floor(s_f * scale)) - 2)
    for bump in range(25):
        s_cand = iv_rat(num, scale)
        if s_cand.a > r_inv3_lb.b:
            F_val = u2_lb / s_cand + u3_lb / (s_cand * s_cand) + ONE / ((s_cand * s_cand) * (s_cand - r_inv3_lb))
            if F_val.a >= KAPPA.b:
                return s_cand.a
        num = max(1, num - max(1, int(num * (10 ** (-10)) * (2 ** bump))))
    raise AssertionError(f"s1_kappa_lower_iv failed for u2={u2_lb}, u3={u3_lb}, R={R_iv}")


def _certify_case2_sectors_2d_iv():
    """
    Continuous 2D outward-rounded mpmath.iv certification of ALL Case 2 angular
    sector bounds over the ENTIRE continuous domain
        (phi_2, D) in [0 deg, 180 deg] x [0 deg, 60 deg], sgn in {-1, +1}.

    Returns exact outward-rounded (cos_lb, c2p_ub) sector lists used in C4_2_iv
    so the sector certification and C4_2_iv share the EXACT same outward bounds.
    """
    rad = iv.pi / iv.mpf(180)
    cos60_lb = iv.cos(iv.mpf(60) * rad).a
    cos45_lb = iv.cos(iv.mpf(45) * rad).a
    cos30_lb = iv.cos(iv.mpf(30) * rad).a
    cos20_lb = iv.cos(iv.mpf(20) * rad).a

    c2p60_ub = max((-iv.cos(iv.mpf(120) * rad)).b, (-iv.cos(iv.mpf(240) * rad)).b)
    c2p30_ub = (-iv.cos(iv.mpf(210) * rad)).b
    c2p20_ub = (-iv.cos(iv.mpf(160) * rad)).b
    c2p40_ub = (-iv.cos(iv.mpf(140) * rad)).b

    # Exact outward-rounded sector parameters: (cos_lb, c2p_ub)
    # where cos_lb <= cos(theta_3*) and |cos(2*(theta_3* - theta_2))| <= c2p_ub
    case2_configs_iv = [
        # 0: Band 0-1 (D in [0, 40]), phi2 in [0, 150]
        ([(cos60_lb, ONE.b)], iv_dec("1.14")),
        # 1: Band 0-1 (D in [0, 40]), phi2 in [150, 180]
        ([(cos30_lb, ONE.b), (cos45_lb, c2p30_ub), (cos60_lb, c2p60_ub)], iv_dec("1.44")),
        # 2: Band 2 (D in [40, 50]), phi2 in [0, 150]
        ([(cos60_lb, c2p20_ub)], iv_dec("1.20")),
        # 3: Band 2 (D in [40, 50]), phi2 in [150, 180]
        ([(cos20_lb, c2p20_ub), (cos60_lb, c2p60_ub)], iv_dec("1.52")),
        # 4: Band 3 (D in [50, 60]), phi2 in [0, 150]
        ([(cos60_lb, c2p40_ub)], iv_dec("1.36")),
        # 5: Band 3 (D in [50, 60]), phi2 in [150, 180]
        ([(cos30_lb, c2p40_ub), (cos60_lb, c2p60_ub)], iv_dec("1.74")),
    ]

    def check_branch_sectors(th3_rad, diff_rad, sectors):
        """
        Verify that on the interval (th3_rad, diff_rad), either c2p >= 0 everywhere
        or at least one (cos_lb, c2p_ub) in sectors holds everywhere on the box.
        """
        c2p = iv.cos(TWO * diff_rad)
        if c2p.a >= ZERO.b:
            return True
        ct = iv.cos(th3_rad)
        neg_c2p = -c2p  # upper bound on |c2p| when c2p < 0
        for cos_lb, c2p_ub in sectors:
            if ct.a >= cos_lb.b and neg_c2p.b <= c2p_ub.a:
                return True
        return False

    # Cover all 6 (phi2_regime, Delta_band) rectangles x 2 signs = 12 continuous 2D domains
    regimes = [
        (0, 0,   150, 0,  40),
        (1, 150, 180, 0,  40),
        (2, 0,   150, 40, 50),
        (3, 150, 180, 40, 50),
        (4, 0,   150, 50, 60),
        (5, 150, 180, 50, 60),
    ]
    total_regions_verified = 0
    for cfg_idx, p_lo, p_hi, d_lo, d_hi in regimes:
        sectors = case2_configs_iv[cfg_idx][0]
        phi_iv = iv_box(iv.mpf(p_lo), iv.mpf(p_hi))
        th2_iv = -HALF * phi_iv                  # in [-90, 0] deg
        D_iv = iv_box(iv.mpf(d_lo), iv.mpf(d_hi))

        for sgn in (-1, 1):
            S_deg = th2_iv + iv.mpf(sgn) * D_iv  # in [-150, 60] deg

            # Branch A: S_deg in [-60, 60] deg => th3* = S_deg, diff = sgn * D
            if S_deg.b >= iv.mpf(-60).a:
                th3A_deg = iv_box(max(S_deg.a, iv.mpf(-60).a), min(S_deg.b, iv.mpf(60).b))
                diffA_deg = iv.mpf(sgn) * D_iv
                # On Branch A, c2p = cos(2*D) < 0 only when D in [45, 60]; split at 45 if straddling
                if D_iv.a < iv.mpf(45).a and D_iv.b > iv.mpf(45).b:
                    for d_sub in (iv_box(D_iv.a, iv.mpf(45)), iv_box(iv.mpf(45), D_iv.b)):
                        assert check_branch_sectors(th3A_deg * rad, iv.mpf(sgn) * d_sub * rad, sectors), (
                            f"Case 2 Branch A failed cfg={cfg_idx} sgn={sgn} d_sub={d_sub}"
                        )
                        total_regions_verified += 1
                else:
                    assert check_branch_sectors(th3A_deg * rad, diffA_deg * rad, sectors), (
                        f"Case 2 Branch A failed cfg={cfg_idx} sgn={sgn}"
                    )
                    total_regions_verified += 1

            # Branch B: S_deg in [-150, -60] deg => th3* = S_deg + 120 in [-30, 60], diff = th3* - th2 = 120 + sgn*D
            if S_deg.a <= iv.mpf(-60).b:
                th3B_lo = max((S_deg.a + iv.mpf(120)).a, iv.mpf(-30).a)
                th3B_hi = min((S_deg.b + iv.mpf(120)).b, iv.mpf(60).b)
                th3B_deg = iv_box(th3B_lo, th3B_hi)
                diffB_from_D = iv.mpf(120) + iv.mpf(sgn) * D_iv

                if cfg_idx == 1:
                    # Band 0-1, phi2 in [150, 180] => th2 in [-90, -75].
                    # Cover th3* in [-30, 60] by 3 exact contiguous intervals [-30,30], [30,45], [45,60],
                    # using exact identity diff = th3* - th2 (tighter than 120 + sgn*D!).
                    for t_lo_i, t_hi_i in [(-30, 30), (30, 45), (45, 60)]:
                        sub_lo = max(th3B_deg.a, iv.mpf(t_lo_i).a)
                        sub_hi = min(th3B_deg.b, iv.mpf(t_hi_i).b)
                        if sub_lo <= sub_hi:
                            th3_sub = iv_box(sub_lo, sub_hi)
                            diff_sub = th3_sub - th2_iv
                            assert check_branch_sectors(th3_sub * rad, diff_sub * rad, sectors), (
                                f"Case 2 Branch B cfg=1 failed on [{t_lo_i}, {t_hi_i}]"
                            )
                            total_regions_verified += 1
                else:
                    assert check_branch_sectors(th3B_deg * rad, diffB_from_D * rad, sectors), (
                        f"Case 2 Branch B failed cfg={cfg_idx} sgn={sgn}"
                    )
                    total_regions_verified += 1

    return case2_configs_iv, total_regions_verified


def _case4_params_iv(b_max_iv):
    """Outward-rounded Case 4 two-zone E_4 parameters (g3_d, q_b)."""
    u_turn = iv_rat(9, 8)
    xi4 = iv_rat(1, 5)
    g3_end = iv_rat(1, 3) - xi4 / (FOUR * (ONE - xi4))  # 13/48
    s_dir = HALF / g3_end                                # 24/13
    s_br = iv_dec("1.35")

    eps4_d = (s_dir / (b_max_iv ** 2)) / (FOUR * (ONE - s_dir / b_max_iv))
    g3_d = iv_rat(1, 3) - eps4_d
    eps4_a = (u_turn / (b_max_iv ** 2)) / (FOUR * (ONE - u_turn / b_max_iv))
    eps4_s = (s_br / (b_max_iv ** 2)) / (FOUR * (ONE - s_br / b_max_iv))
    g3_s = iv_rat(1, 3) - eps4_s
    q_b = iv_min(
        iv_min(iv_rat(1, 8) - eps4_a * u_turn, g3_s * u_turn - QUARTER),
        (g3_end * (s_br ** 2) - QUARTER * s_br) / u_turn,
    )
    return g3_d, q_b, u_turn


def _certify_case4_band23_2d_iv(d_lo_deg: int, d_hi_deg: int, g3_db, q_bb, u_turn, target_margin_str: str):
    """
    Adaptive 2D mpmath.iv branch-and-bound over the FULL continuous rectangle
        (u, Delta) in [0, 1] x [d_lo_deg, d_hi_deg],
    with exact reparameterization:
        theta_3^near = -pi/2 + u*Delta  =>  -cos(theta_3^near) = sin(-u*Delta) >= 0,
        theta_3*     =  pi/6 + u*Delta,
        cos(2*(120 deg + Delta)) = cos(4*pi/3 + 2*Delta).
    Certifies min_{(u, Delta)} (c2_dir - c2_br) > target_margin strictly!
    """
    rad = iv.pi / iv.mpf(180)
    target = iv_dec(target_margin_str)
    stack = [(ZERO, ONE, iv.mpf(d_lo_deg) * rad, iv.mpf(d_hi_deg) * rad)]
    boxes_checked = 0
    global_min_lb = iv.mpf(10)

    while stack:
        u_lo, u_hi, d_lo, d_hi = stack.pop()
        U = iv_box(u_lo, u_hi)
        D = iv_box(d_lo, d_hi)
        th3s = iv.pi / iv.mpf(6) + U * D
        c2D = iv.cos(FOUR * iv.pi / THREE + TWO * D)
        c2_dir = iv.sqrt((iv.mpf(16) * g3_db) * iv.cos(th3s) / (c2D * c2D))
        # -cos(-pi/2 + U*D) = sin(-U*D) >= 0 on U in [0,1], D in [-60,-40] deg
        neg_cos_near = iv_pos(iv.sin(-U * D))
        c2_br = iv.sqrt(neg_cos_near / (q_bb * u_turn))
        margin = c2_dir - c2_br
        if margin.a > target.b:
            boxes_checked += 1
            if margin.a < global_min_lb.a:
                global_min_lb = margin.a
        else:
            # Subdivide along the wider normalized axis
            assert boxes_checked + len(stack) < 2000, "Branch-and-bound box limit exceeded!"
            u_w = float((u_hi - u_lo).b)
            d_w = float(((d_hi - d_lo) / ((iv.mpf(d_hi_deg - d_lo_deg)) * rad)).b)
            if u_w >= d_w:
                um = (HALF * (u_lo + u_hi)).a
                stack.append((u_lo, um, d_lo, d_hi))
                stack.append((um, u_hi, d_lo, d_hi))
            else:
                dm = (HALF * (d_lo + d_hi)).a
                stack.append((u_lo, u_hi, d_lo, dm))
                stack.append((u_lo, u_hi, dm, d_hi))

    assert_gt_iv(global_min_lb, target, f"Case 4 2D overlap > {target_margin_str}")
    return global_min_lb, boxes_checked


def _geom_partition_iv(lo_iv, hi_iv, n_bins: int):
    """
    Constructs n_bins strictly contiguous intervals covering [lo_iv.a, hi_iv.b]
    with exact rational interior breakpoints (geometric spacing for tightness).
    """
    lo_f = float(lo_iv.a)
    hi_f = float(hi_iv.b)
    ratio = (hi_f / lo_f) ** (1.0 / n_bins)
    pts = [lo_iv.a]
    scale = 10 ** 9
    for j in range(1, n_bins):
        val = lo_f * (ratio ** j)
        pt = iv_rat(int(round(val * scale)), scale)
        if pt.a > pts[-1].b and pt.b < hi_iv.b:
            pts.append(pt)
    pts.append(hi_iv.b)
    return [(pts[j].a, pts[j + 1].b) for j in range(len(pts) - 1)]


def _best_xi_case2_float(sectors_f, c2_cap_f, u3_lo_f, u3_hi_f, u3_cap_f):
    """Fast pure-Python untrusted witness finder for best xi in [0.02, 0.42]."""
    best_val = -1.0
    best_k = None
    for idx in range(45):
        # Rational xi = (200 + idx * 400 / 44) / 10000 -> use clean grid in [0.02, 0.42]
        k_num = 200 + int(round(idx * 4000 / 44))
        xi = k_num / 10000.0
        Rr_ub = xi * (u3_hi_f / u3_cap_f) if u3_cap_f is not None else 0.0
        if Rr_ub >= 0.99:
            continue
        g3_xi = (1.0 / 3.0) - xi / (4.0 * (1.0 - Rr_ub))
        if g3_xi <= 0.055:
            continue
        u_a = xi * (u3_lo_f ** 1.5)
        u_b = xi * (u3_hi_f ** 1.5)
        q_sec_min = 1e9
        valid = True
        for cos_lb_f, c2p_ub_f in sectors_f:
            B_lin = 0.5 * c2_cap_f * c2p_ub_f
            disc_min = cos_lb_f - (B_lin * B_lin) / (4.0 * g3_xi)
            if disc_min <= 0.042:
                valid = False
                break
            u_v = B_lin / (2.0 * g3_xi)
            qa = cos_lb_f - B_lin * u_a + g3_xi * u_a * u_a
            qb = cos_lb_f - B_lin * u_b + g3_xi * u_b * u_b
            qm = min(qa, qb)
            if u_a <= u_v <= u_b:
                qm = min(qm, disc_min)
            if qm < q_sec_min:
                q_sec_min = qm
        if valid:
            val = xi * u3_lo_f * q_sec_min
            if val > best_val:
                best_val = val
                best_k = k_num
    return best_k


def _best_xi_case3_float(b_eff_f, lin_c_f, u2_hi_f, scale_f):
    """Fast pure-Python untrusted witness finder for best xi in (0, xi_max] on m2-ray."""
    xi_max = min(0.80, 0.65 / max(scale_f, 1e-12)) if scale_f > 0.0 else 0.80
    # Keep strictly inside [0.004, xi_max]
    xi_hi = xi_max * (1.0 - 1e-7)
    n_grid = 400
    best_val = -1e9
    best_xi = 0.004
    lin_coeff = lin_c_f / (u2_hi_f ** 1.5)
    for j in range(n_grid):
        xi = 0.004 + (xi_hi - 0.004) * j / (n_grid - 1)
        Rr = xi * scale_f
        val = lin_coeff * xi + 0.5 * xi * xi - (b_eff_f / 3.0) * (xi ** 3) - (xi ** 4) / (4.0 * (1.0 - Rr))
        if val > best_val:
            best_val = val
            best_xi = xi
    # Convert to clean rational strictly <= xi_max
    denom = 10 ** 7
    num = min(int(math.floor(xi_hi * denom)), max(1, int(round(best_xi * denom))))
    return num, denom


def C4_valley_bridge_iv(R_iv, case2_configs_iv):
    """
    100% outward-rounded mpmath.iv certification of C_4(R) = min(C4_1, C4_2, C4_3a, C4_3b, C4_4)
    for finite R_iv >= 1.24, OR for the asymptotic R -> inf limit when R_iv is None!
    """
    U2_s = iv_dec("1.40")
    U3_s = iv_dec("1.40")
    DELTA_BANDS_IV = [
        ("Band0[0,30]",  ZERO,                    iv_dec("1.14"), iv_dec("1.44"), iv_dec("6.00")),
        ("Band1[30,40]", HALF,                    iv_dec("1.14"), iv_dec("1.44"), iv_dec("6.00")),
        ("Band2[40,50]", iv.sqrt(THREE) / TWO,    iv_dec("1.20"), iv_dec("1.52"), iv_dec("5.50")),
        ("Band3[50,60]", ONE,                     iv_dec("1.36"), iv_dec("1.74"), iv_dec("4.40")),
    ]
    is_inf = (R_iv is None)
    if is_inf:
        u3_cap = None
        u2_cap = None
    else:
        u3_cap = R_iv ** iv_rat(1, 3)
        u2_cap = R_iv ** iv_rat(2, 3)

    # --- Case 1 (Linear): u2 <= U2_s, u3 <= U3_s ---
    u2_c1 = U2_s if is_inf else iv_min(U2_s, u2_cap)
    u3_c1 = U3_s if is_inf else iv_min(U3_s, u3_cap)
    s1_c1 = s1_kappa_upper_iv(u2_c1.b, u3_c1.b, R_iv)
    C4_1 = ((ONE - HALF * KAPPA) / (s1_c1 ** 3)).a

    # --- Case 2 (Phase-free Direct m_3-ray) ---
    C4_2 = iv.mpf(10 ** 9)
    if is_inf or u3_cap.b > U3_s.a:
        u3_top_grid = iv.mpf(1000) if is_inf else u3_cap
        u3_bins = _geom_partition_iv(U3_s, u3_top_grid, 80)
        u3_cap_f = None if is_inf else float(u3_cap.a)
        for sectors, c2_cap in case2_configs_iv:
            sectors_f = [(float(a.a), float(b.b)) for a, b in sectors]
            c2_cap_f = float(c2_cap.b)
            for u3_lo, u3_hi in u3_bins:
                u2_hi_raw = (c2_cap * iv.sqrt(u3_hi)).b
                u2_hi = u2_hi_raw if is_inf else iv_min(u2_hi_raw, u2_cap).b
                s1_hi = s1_kappa_upper_iv(u2_hi, u3_hi, R_iv)
                d_best = ((ONE - HALF * KAPPA) / s1_hi).a

                k_xi = _best_xi_case2_float(sectors_f, c2_cap_f, float(u3_lo.a), float(u3_hi.b), u3_cap_f)
                if k_xi is not None:
                    xi_iv = iv_rat(k_xi, 10000)
                    Rr_ub = ZERO if is_inf else (xi_iv * (u3_hi / u3_cap.a)).b
                    assert_lt_iv(Rr_ub, iv_dec("0.45"), "Case 2 Rr_ub < 0.45")
                    g3_xi = (iv_rat(1, 3) - xi_iv / (FOUR * (ONE - Rr_ub))).a
                    if g3_xi > iv_dec("0.05").b:
                        u_a = xi_iv * (u3_lo ** iv_rat(3, 2))
                        u_b = xi_iv * (u3_hi ** iv_rat(3, 2))
                        q_sec_min = iv.mpf(10 ** 9)
                        valid_xi = True
                        for cos_lb, c2p_ub in sectors:
                            B_lin = (HALF * c2_cap * c2p_ub).b
                            disc_min = (cos_lb - (B_lin * B_lin) / (FOUR * g3_xi)).a
                            if disc_min <= iv_dec("0.04").b:
                                valid_xi = False
                                break
                            u_v = B_lin / (TWO * g3_xi)
                            qa = (cos_lb - B_lin * u_a + g3_xi * (u_a * u_a)).a
                            qb = (cos_lb - B_lin * u_b + g3_xi * (u_b * u_b)).a
                            qm = min(qa, qb)
                            if u_v.b >= u_a.a and u_v.a <= u_b.b:
                                qm = min(qm, disc_min)
                            if qm < q_sec_min:
                                q_sec_min = qm
                        if valid_xi:
                            d_ray = (xi_iv * u3_lo * q_sec_min).a
                            if d_ray > d_best:
                                d_best = d_ray
                val_bin = (d_best / (s1_hi * s1_hi)).a
                if val_bin < C4_2:
                    C4_2 = val_bin

        # Asymptotic tail u3 >= 1000 when R -> inf:
        # s1 / sqrt(u3) <= sigma2 solving c2_cap/s + 1/s^2 + 1/(s^3 * 1000^(3/2)) = 0.89.
        # At xi = 1/5, u = 0.2 * u3^(3/2) >= 0.2 * 1000^(3/2) > 6324;
        # q(u) = cos_lb - B_lin*u + g3*u^2 >= (g3 - B_lin/u_min) * u^2 => d/s1^2 >= ...
        if is_inf:
            xi_t = iv_rat(1, 5)
            g3_t = iv_rat(1, 3) - xi_t / FOUR
            u3_tail_lo = iv.mpf(1000)
            u_min_t = (xi_t * (u3_tail_lo ** iv_rat(3, 2))).a
            for sectors, c2_cap in case2_configs_iv:
                # Upper bound on sigma2 = s1 / sqrt(u3) for u3 >= 1000
                sig2_ub = iv_dec("2.60")
                F_sig2 = c2_cap / sig2_ub + ONE / (sig2_ub ** 2) + ONE / ((sig2_ub ** 3) * (u3_tail_lo ** iv_rat(3, 2)))
                assert_le_iv(F_sig2, KAPPA, "Asymptotic Case 2 sigma2 upper bound")
                for cos_lb, c2p_ub in sectors:
                    B_lin = (HALF * c2_cap * c2p_ub).b
                    # d / s1^2 = xi * u3 * q(u) / (sigma2^2 * u3) = xi * q(u) / sigma2^2
                    q_lb = (cos_lb + (g3_t - B_lin / u_min_t) * (u_min_t ** 2)).a
                    val_t = (xi_t * q_lb / (sig2_ub ** 2)).a
                    if val_t < C4_2:
                        C4_2 = val_t

    # --- Case 3 (|Delta|-Coupled m_2-ray) ---
    C4_3a = iv.mpf(10 ** 9)
    C4_3b = iv.mpf(10 ** 9)
    if is_inf or u2_cap.b > U2_s.a:
        u2_top_grid = iv.mpf(10000) if is_inf else u2_cap
        u2_bins = _geom_partition_iv(U2_s, u2_top_grid, 80)
        lin_150 = iv.cos(iv.mpf(75) * iv.pi / iv.mpf(180)).a
        lin_150_f = float(lin_150.a)

        for _, b_fac, c2a, c2n, b_cap in DELTA_BANDS_IV:
            for u2_lo, u2_hi in u2_bins:
                for is_3a, c2_lim, lin_c, lin_c_f in [
                    (True,  c2a, lin_150, lin_150_f),
                    (False, c2n, ZERO,    0.0),
                ]:
                    u3_quad = iv_max(U3_s, (u2_hi * u2_hi) / (c2_lim * c2_lim))
                    u3_top = iv_min(b_cap * iv.sqrt(u2_hi), u3_quad)
                    if not is_inf:
                        u3_top = iv_min(u3_cap, u3_top)
                    u3_top_ub = u3_top.b
                    b_eff_ub = (b_fac * u3_top_ub / iv.sqrt(u2_lo)).b
                    s1_hi = s1_kappa_upper_iv(u2_hi, u3_top_ub, R_iv)

                    scale_ub = ZERO if is_inf else iv.sqrt(iv_min(ONE, u2_hi / u2_cap.a)).b
                    xi_num, xi_den = _best_xi_case3_float(
                        float(b_eff_ub.b), lin_c_f, float(u2_hi.b), float(scale_ub.b)
                    )
                    xi_iv = iv_rat(xi_num, xi_den)
                    Rr_ub = (xi_iv * scale_ub).b
                    assert_le_iv(Rr_ub, iv_dec("0.65"), "Case 3 R*r <= 0.65 (|w_deep| >= 1.538 R)")
                    g2_iv = (
                        (lin_c / (u2_hi ** iv_rat(3, 2))) * xi_iv
                        + HALF * (xi_iv ** 2)
                        - (b_eff_ub / THREE) * (xi_iv ** 3)
                        - (xi_iv ** 4) / (FOUR * (ONE - Rr_ub))
                    )
                    v_lin = ((ONE - HALF * KAPPA) / (s1_hi ** 3)).a
                    v_ray = (((u2_lo / s1_hi) ** 2) * g2_iv).a
                    v_best = v_lin if v_lin >= v_ray else v_ray
                    if is_3a:
                        if v_best < C4_3a:
                            C4_3a = v_best
                    else:
                        if v_best < C4_3b:
                            C4_3b = v_best

        # Asymptotic tail u2 >= 10000 when R -> inf:
        # u3 <= b_cap * sqrt(u2) => b_eff <= b_fac * b_cap <= 4.7632 (Band 2: sqrt(3)/2*5.5)
        # s1 / u2 <= sigma3 solving 1/s + b_cap/(s^2*10000^(3/2)) + 1/(s^3*10000^3) = 0.89.
        if is_inf:
            u2_tail_lo = iv.mpf(10000)
            for _, b_fac, _, _, b_cap in DELTA_BANDS_IV:
                b_eff_ub = (b_fac * b_cap).b
                sig3_ub = iv_dec("1.13")
                F_sig3 = (
                    ONE / sig3_ub
                    + b_cap / ((sig3_ub ** 2) * (u2_tail_lo ** iv_rat(3, 2)))
                    + ONE / ((sig3_ub ** 3) * (u2_tail_lo ** 3))
                )
                assert_le_iv(F_sig3, KAPPA, "Asymptotic Case 3 sigma3 upper bound")
                xi_num, xi_den = _best_xi_case3_float(float(b_eff_ub.b), 0.0, 1e4, 0.0)
                xi_iv = iv_rat(xi_num, xi_den)
                g2_tail = HALF * (xi_iv ** 2) - (b_eff_ub / THREE) * (xi_iv ** 3) - (xi_iv ** 4) / FOUR
                v_tail = (g2_tail / (sig3_ub ** 2)).a
                if v_tail < C4_3a:
                    C4_3a = v_tail
                if v_tail < C4_3b:
                    C4_3b = v_tail

    # --- Case 4 (Phase-Coupled Direct m_3-ray / 3-Segment Valley Bridge) ---
    C4_4 = iv.mpf(10 ** 9)
    xi4 = iv_rat(1, 5)
    g3_end = iv_rat(1, 3) - xi4 / (FOUR * (ONE - xi4))
    for _, _, c2a, _, b_cap in DELTA_BANDS_IV:
        u3_min4 = ((b_cap * b_cap) * c2a) ** iv_rat(2, 3)
        if is_inf or u3_cap.b > u3_min4.a:
            s_end_min = xi4 * (b_cap * b_cap)
            coeff4 = (g3_end - HALF / s_end_min) * (xi4 ** 3)
            u2_min4 = (u3_min4 / b_cap) ** 2
            s1_c4 = s1_kappa_upper_iv(u2_min4.b, u3_min4.b, R_iv)
            v4 = (coeff4 * (u3_min4.a ** 4) / (s1_c4 * s1_c4)).a
            if v4 < C4_4:
                C4_4 = v4

    C4_val = min(C4_1, C4_2, C4_3a, C4_3b, C4_4)
    return C4_val, (C4_1, C4_2, C4_3a, C4_3b, C4_4)


def c_star_iv(R_iv, C4_lb, mf_sc_lb, R1_2_iv, R1_min_lb):
    """
    100% outward-rounded lower bound on c_*(R) (Eq. (eq:cstar-def)).
    """
    depth_over_R1sq = iv_min(
        HALF / ((R_iv ** 2) * (R1_2_iv ** 2)),
        C4_lb / (R_iv ** 4),
    )
    H1_ub = ONE / R_iv
    mf_eff_ub = iv_dec("0.37") / (R1_min_lb ** 2)
    return ((depth_over_R1sq * mf_sc_lb) / (LOG2 + mf_eff_ub + H1_ub)).a


def suite_iv_3(s1_res):
    t0 = time.perf_counter()
    print("=== SUITE IV-3: Section 4 -- 4-Band Valley Bridge, 2D Case 2 & Case 4, C_4(R) ===")

    # 3a. Turning-arc cubic P(c; 9/8) <= -1/8 on ALL c in [1/2, 1] via contiguous intervals
    u_t = iv_rat(9, 8)
    for j in range(20):
        c_box = iv_box(HALF + HALF * iv_rat(j, 20), HALF + HALF * iv_rat(j + 1, 20))
        # Exact factorization P(c) = -1/8 + (1/8)*(c - 1)*(2*c - 1)*(6*c + 5)
        P_fact = -iv_rat(1, 8) + iv_rat(1, 8) * (c_box - ONE) * (TWO * c_box - ONE) * (iv.mpf(6) * c_box + iv.mpf(5))
        assert_le_iv(P_fact, -iv_rat(1, 8), f"P(c) <= -1/8 on {c_box}")
    print("  3a. Turning-arc cubic P(c; 9/8) <= -1/8 certified over ALL c in [1/2, 1]  [CERTIFIED]")

    # 3b. Continuous 2D Case 2 angular sector bounds over [0, 180 deg] x [0, 60 deg]
    case2_configs_iv, n_c2_reg = _certify_case2_sectors_2d_iv()
    print(f"  3b. Continuous 2D Case 2 angular sectors certified ({n_c2_reg} exact branch regions)  [CERTIFIED]")

    # 3c. Continuous 2D Case 4 overlaps across Bands 0-3 (ZERO linspace!)
    rad = iv.pi / iv.mpf(180)
    g3_d6, q_b6, u_turn = _case4_params_iv(iv_dec("6.00"))
    g3_d55, q_b55, _ = _case4_params_iv(iv_dec("5.50"))
    g3_d44, q_b44, _ = _case4_params_iv(iv_dec("4.40"))
    assert_gt_iv(q_b6, iv_dec("0.110"), "q_b(6.00) > 0.110")
    assert_gt_iv(q_b55, iv_dec("0.095"), "q_b(5.50) > 0.095")
    assert_gt_iv(q_b44, iv_dec("0.095"), "q_b(4.40) > 0.095")

    # Bands 0-1 (beta_max = 6.00): 11 exact subintervals covering theta_3* in [-30, 30 deg]
    subintervals = [(0, 30, 30, ONE)]
    for k_iv in range(10):
        b_deg = -3 * k_iv
        a_deg = -3 * (k_iv + 1)
        subintervals.append((a_deg, b_deg, abs(a_deg), iv.cos(iv.mpf(2 * abs(b_deg)) * rad).b))
    min_b01_marg = iv.mpf(10)
    for a_deg, b_deg, max_abs_th3, cos2D_ub in subintervals:
        c2_dir_lb = iv.sqrt((iv.mpf(16) * g3_d6) * iv.cos(iv.mpf(max_abs_th3) * rad) / (cos2D_ub ** 2))
        c2_br_ub = iv.sqrt(iv.sin(iv.mpf(30 - a_deg) * rad) / (q_b6 * u_turn))
        marg = c2_dir_lb - c2_br_ub
        assert_gt_iv(marg, iv_dec("0.020"), f"Case 4 Bands 0-1 on [{a_deg}, {b_deg}]")
        if marg.a < min_b01_marg.a:
            min_b01_marg = marg.a

    # Band 2 & Band 3: full continuous 2D adaptive branch-and-bound over (u, Delta)
    b2_min, b2_boxes = _certify_case4_band23_2d_iv(-50, -40, g3_d55, q_b55, u_turn, "0.055")
    b3_min, b3_boxes = _certify_case4_band23_2d_iv(-60, -50, g3_d44, q_b44, u_turn, "0.080")
    print(f"  3c. Case 4 two-zone E_4 & continuous 2D overlaps:")
    print(f"      q_b(6.00) >= {fmt_lo(q_b6, 7)} > 0.110, q_b(5.50) >= {fmt_lo(q_b55, 7)} > 0.095, q_b(4.40) >= {fmt_lo(q_b44, 7)} > 0.095  [CERTIFIED]")
    print(f"      Bands 0-1 (11 exact subintervals): min margin >= {fmt_lo(min_b01_marg, 6)} > 0.020  [CERTIFIED]")
    print(f"      Band 2 (2D B&B, {b2_boxes:2d} boxes):        min margin >= {fmt_lo(b2_min, 6)} > 0.055  [CERTIFIED]")
    print(f"      Band 3 (2D B&B, {b3_boxes:2d} boxes):        min margin >= {fmt_lo(b3_min, 6)} > 0.080  [CERTIFIED]")

    # 3d. C_4(R) at R = 32.032, benchmark R >= 1.24, and asymptotic R -> inf (u = 0)
    R0_32 = iv_dec("32.032")
    C4_32, parts_32 = C4_valley_bridge_iv(R0_32, case2_configs_iv)
    assert_ge_iv(C4_32, iv_dec("0.013566"), "C4(32.032) >= 0.013566")

    R1_2_32 = R1_t2_iv(R0_32)
    R1_min_32 = R1_T1_FLOOR  # certified equal to R_{1,min}(32.032) in Suite IV-1
    c_star_32 = c_star_iv(R0_32, C4_32, s1_res["mf_sc_32"], R1_2_32, R1_min_32)
    assert_ge_iv(c_star_32, iv_dec("1.057e-9"), "c_*(32.032) >= 1.057e-9")

    bench_Rs = ["1.24", "64.064", "160.16", "512.512", "2562.56"]
    bench_C4 = {}
    for R_str in bench_Rs:
        R_v = iv_dec(R_str)
        c4_v, _ = C4_valley_bridge_iv(R_v, case2_configs_iv)
        assert_gt_iv(c4_v, iv_dec("0.0024"), f"C4({R_str}) > 0.0024")
        bench_C4[R_str] = c4_v

    C4_inf, parts_inf = C4_valley_bridge_iv(None, case2_configs_iv)
    assert_gt_iv(C4_inf, iv_dec("0.0024"), "C4(inf) > 0.0024")

    dt = time.perf_counter() - t0
    print(f"  3d. Outward-rounded Valley Bridge C_4(R) & c_*(32.032):")
    print(f"      C_4(32.032) >= {fmt_lo(C4_32, 8)} >= 0.013566 (parts: {[fmt_lo(p, 6) for p in parts_32]})  [CERTIFIED]")
    print(f"      c_*(32.032) >= {fmt_lo(c_star_32, 8)} >= 1.057e-9  [CERTIFIED]")
    for R_str in bench_Rs:
        print(f"      C_4({R_str:7s}) >= {fmt_lo(bench_C4[R_str], 8)} > 0.0024  [CERTIFIED]")
    print(f"      C_4(inf)    >= {fmt_lo(C4_inf, 8)} > 0.0024  [CERTIFIED]  ({dt:.2f}s)\n")
    return {
        "case2_configs_iv": case2_configs_iv,
        "C4_32": C4_32,
        "c_star_32": c_star_32,
        "bench_C4": bench_C4,
        "C4_inf": C4_inf,
    }


# ===========================================================================
# Suite IV-4: Section 5 -- Threshold Certification at 7.85e10, 8.0e10, & Table 2
# ===========================================================================
def verify_all_locks_iv(delta_iv, eta_iv, R0_iv, c_star_lb, Delta_tilde_lb, N_int: int):
    """
    Certifies in 50-digit outward-rounded mpmath.iv at n = N_int:
      - Lock 3 (exact-exponential Rouche conditions),
      - Lock 2 (n >= ceil(140 R_0^4) + 60000 and all Branch 1b/2.1/2.2 bounds),
      - Lock 1 (all 4 Theorem 1.1 inequalities + 0.98-allocation margin).
    Returns dict of certified margins.
    """
    N_iv = iv.mpf(N_int)
    Nm1 = iv.mpf(N_int - 1)

    # --- Lock 3 ---
    prod_l3 = (S_L3 - EPS_L3) * C0_L3
    assert_gt_iv(prod_l3, ONE, "Lock 3 (s - eps)*c_0 > 1")
    assert_ge_iv(N_iv, iv.mpf(75000) * (R0_iv ** 2) + iv.mpf(1000), "N >= N_L3_a")
    assert_ge_iv(N_iv, iv.log(FOUR) / (eta_iv * iv.log(prod_l3)) + TWO, "N >= N_L3_b")
    ratio = R0_iv * M_L3 / Nm1
    assert_lt_iv(ratio, ONE, "Lock 3 ratio < 1")
    psi_ub = (R0_iv ** 2) * (M_L3 ** 2) / (TWO * Nm1 * (ONE - ratio))
    assert_lt_iv(S_L3 * (iv.exp(psi_ub) - ONE), EPS_L3, "Lock 3 exp(psi) - 1 bound")
    lhs_l3 = delta_iv * (N_iv / Nm1) * (S_L3 - EPS_L3) * R0_iv
    rhs_l3 = FOUR ** (N_iv / (eta_iv * Nm1))
    assert_gt_iv(lhs_l3, rhs_l3, "Lock 3 Rouche inequality")

    # --- Lock 2 ---
    assert_ge_iv(N_iv, iv.mpf(140) * (R0_iv ** 4) + iv.mpf(60000), "N >= N_Lock2")
    t0_b1 = iv_dec("0.08")
    C0_b1 = HALF * iv.exp(TWO * t0_b1 / (ONE - t0_b1))
    beta_R2 = HALF * (TWO * TAU1 - t0_b1) - C0_b1 * V_CUT * t0_b1 / ((ONE - t0_b1) ** 2)
    C_w_b1 = TWO * C0_b1 * V_CUT / (((ONE - t0_b1) ** 2) * (beta_R2 ** 3))
    w_b1 = C_w_b1 * (R0_iv ** 4) * N_iv / (Nm1 ** 2)
    bdry_b1 = R0_iv * iv.exp(-HALF * (TWO * TAU1 - t0_b1) * t0_b1 * N_iv / (R0_iv ** 2))
    d1 = (TWO * TAU1 - ONE - V_CUT) / (TWO * (R0_iv ** 2))
    amgm_b1 = (ONE - t0_b1) * N_iv * iv.exp(-d1 * t0_b1 * Nm1)
    assert_le_iv(w_b1, iv_dec("0.02"), "Lock 2 Branch 1b w_b1")
    assert_le_iv(bdry_b1 + amgm_b1, iv_dec("0.01"), "Lock 2 Branch 1b tail")

    c_tail = TWO * TAU2 - ONE - V_CUT
    C0_22 = HALF * iv.exp(iv_rat(2, 11))
    a22 = HALF * (TWO * TAU2 - iv_rat(1, 12))
    beta22 = a22 - C0_22 * V_CUT * iv_rat(1, 12) / (iv_rat(11, 12) ** 2)
    C_w_22 = TWO * C0_22 * V_CUT / ((iv_rat(11, 12) ** 2) * (beta22 ** 3))
    w21 = iv.mpf(28) * ((R0_iv + ONE) ** 2) * N_iv / (Nm1 ** 2)
    t21_b = iv_dec("1.05") * iv.exp(-iv_dec("0.715") * N_iv / (iv.mpf(12) * R0_iv))
    t21_a = N_iv * iv.exp(-c_tail * Nm1 / (iv_dec("26.5") * R0_iv))
    assert_le_iv(w21, QUARTER, "Lock 2 Branch 2.1 w21")
    assert_lt_iv(t21_b + t21_a, QUARTER / (iv.mpf(143) * Nm1), "Lock 2 Branch 2.1 tail")
    w22 = C_w_22 * (R0_iv ** 4) * N_iv / (Nm1 ** 2)
    t22_b = R0_iv * iv.exp(-a22 * N_iv / (iv.mpf(12) * (R0_iv ** 2)))
    t22_a = N_iv * iv.exp(-c_tail * Nm1 / (iv.mpf(24) * (R0_iv ** 2)))
    assert_le_iv(w22, iv_dec("0.02"), "Lock 2 Branch 2.2 w22")
    assert_le_iv(t22_b + t22_a, iv_dec("0.01"), "Lock 2 Branch 2.2 tail")

    # --- Lock 1 (All 4 Inequalities in Theorem 1.1) ---
    e1 = ONE / Nm1
    e2 = (iv_dec("3.08") * (R0_iv ** 4) + iv_dec("2.07") * (R0_iv ** 3)) / (Nm1 ** 2)
    e3 = iv_dec("3.05") * iv.exp(-Nm1 / (iv.mpf(200) * (R0_iv ** 2)))
    e4 = iv_dec("6.5") * R0_iv * (N_iv ** 2) * iv.exp(-iv_dec("0.999") * c_star_lb * Nm1)

    rhs1 = iv_dec("0.98") * Delta_tilde_lb
    rhs2 = iv_dec("0.008") * Delta_tilde_lb
    rhs3 = iv_dec("0.004") * Delta_tilde_lb
    rhs4 = iv_dec("0.004") * Delta_tilde_lb

    assert_le_iv(e1, rhs1, "Lock 1 ineq (1)")
    assert_le_iv(e2, rhs2, "Lock 1 ineq (2)")
    assert_le_iv(e3, rhs3, "Lock 1 ineq (3)")
    assert_lt_iv(e4, rhs4, "Lock 1 ineq (4) outer contour tail")

    # Allocation margin for all Delta_0 in (0, 0.002]: (1+D)(1-0.992D) - 0.004D = 1 + D*(0.004 - 0.992*D) > 1
    assert_gt_iv(iv_dec("0.004") - iv_dec("0.992") * iv_box(ZERO, iv_dec("0.002")), iv_dec("0.002"), "0.98-allocation margin")

    # Outward-rounded tail margin: 1 - e4.b / rhs4.a
    tail_margin_lb = (ONE - e4.b / rhs4.a).a
    return {
        "e4_ub": e4.b,
        "rhs4_lb": rhs4.a,
        "tail_margin_lb": tail_margin_lb,
    }


def _find_min_N_cert_iv(delta_iv, eta_iv, R0_iv, c_star_lb, Delta_tilde_lb):
    """
    Finds a certified integer N_0(delta, eta) and verifies ALL Lock 1/2/3
    inequalities in 50-digit outward-rounded mpmath.iv.
    """
    # Compute lower-bound candidates for Lock 3, Lock 2, Lock 1 alg, Lock 1 exp1
    prod_l3 = (S_L3 - EPS_L3) * C0_L3
    N_l3 = max(
        int(mp.ceil(mp.mpf((iv.mpf(75000) * (R0_iv ** 2) + iv.mpf(1000)).b.b))),
        int(mp.ceil(mp.mpf((iv.log(FOUR) / (eta_iv * iv.log(prod_l3)) + TWO).b.b))),
        20,
    )
    N_l2 = int(mp.ceil(mp.mpf((iv.mpf(140) * (R0_iv ** 4) + iv.mpf(60000)).b.b)))
    N_alg1 = int(mp.ceil(mp.mpf((ONE / (iv_dec("0.98") * Delta_tilde_lb)).b.b))) + 2
    N_alg2 = int(mp.ceil(mp.mpf(iv.sqrt((iv_dec("3.08") * (R0_iv ** 4) + iv_dec("2.07") * (R0_iv ** 3)) / (iv_dec("0.008") * Delta_tilde_lb)).b.b))) + 2
    N_exp1 = int(mp.ceil(mp.mpf((iv.mpf(200) * (R0_iv ** 2) * iv.log(iv_dec("3.05") / (iv_dec("0.004") * Delta_tilde_lb))).b.b))) + 2

    # Fixed-point solve in 50-digit mpmath for N_exp2 using strictly certified c_star_lb & Delta_tilde_lb
    mp.mp.dps = 50
    R_mp = mp.mpf(R0_iv.b.b)
    c_mp = mp.mpf(c_star_lb.a.a)
    D_mp = mp.mpf(Delta_tilde_lb.a.a)
    rhs_exp = mp.mpf("0.004") * D_mp
    n_t = int(mp.ceil((1 / (mp.mpf("0.999") * c_mp)) * mp.log(mp.mpf("6.5") * R_mp / rhs_exp))) + 10
    for _ in range(30):
        n_next = int(mp.ceil((1 / (mp.mpf("0.999") * c_mp)) * mp.log(mp.mpf("6.5") * R_mp * (mp.mpf(n_t) ** 2) / rhs_exp))) + 2
        if n_next <= n_t:
            break
        n_t = n_next
    while mp.mpf("6.5") * R_mp * (mp.mpf(n_t) ** 2) * mp.exp(-mp.mpf("0.999") * c_mp * (n_t - 1)) >= rhs_exp:
        n_t = int(n_t * 1.0005) + 10
    N_exp2 = n_t

    N_alg = max(N_alg1, N_alg2)
    N_exp = max(N_exp1, N_exp2)
    N_tot = max(N_l3, N_l2, N_alg, N_exp)
    # Outward-rounded 50-digit mpmath.iv certification of every single Lock 1/2/3 inequality!
    res = verify_all_locks_iv(delta_iv, eta_iv, R0_iv, c_star_lb, Delta_tilde_lb, N_tot)
    return N_tot, N_alg, N_exp, res


def suite_iv_4(s1_res, s2_res, s3_res):
    t0 = time.perf_counter()
    print("=== SUITE IV-4: Section 5 -- Outward-Rounded Threshold Certification (7.85e10, 8.00e10, Table 2) ===")

    # Strictly use ONLY certified lower bounds computed in Suites IV-1..3 (ZERO hardcoded shortcuts!)
    d_half = iv_rat(1, 2)
    e_half = iv_rat(1, 2)
    R0_32 = C0_L3 * (FOUR ** (ONE / e_half)) / d_half   # exact 32.032
    c_star_32 = s3_res["c_star_32"]
    Delta_tilde_32 = s2_res["Delta_tilde_32"]

    # 4a. Certify N = 7.85e10
    res_785 = verify_all_locks_iv(d_half, e_half, R0_32, c_star_32, Delta_tilde_32, 78_500_000_000)
    assert_gt_iv(res_785["tail_margin_lb"], iv_dec("0.01"), "N=7.85e10 margin > 1%")
    pct_785 = float((res_785["tail_margin_lb"] * iv.mpf(100)).a)
    print(f"  4a. N = 7.85e10 at (0.50, 0.50): ALL Lock 1 (4/4) + Lock 2 + Lock 3 PASSED!")
    print(f"      tail <= {fmt_hi(res_785['e4_ub'], 8)} < 0.004*Delta_tilde >= {fmt_lo(res_785['rhs4_lb'], 8)} "
          f"(certified margin >= {pct_785:.3f}%)  [CERTIFIED]")

    # 4b. Certify N = 8.00e10 with > 15% safety margin (tail.b < 0.85 * 0.004 * Delta.a)
    res_800 = verify_all_locks_iv(d_half, e_half, R0_32, c_star_32, Delta_tilde_32, 80_000_000_000)
    assert_lt_iv(res_800["e4_ub"], iv_dec("0.85") * res_800["rhs4_lb"], "N=8.00e10 tail < 0.85 * 0.004 * Delta")
    pct_800 = float((res_800["tail_margin_lb"] * iv.mpf(100)).a)
    print(f"  4b. N = 8.00e10 at (0.50, 0.50): ALL Lock 1 (4/4) + Lock 2 + Lock 3 PASSED!")
    print(f"      tail <= {fmt_hi(res_800['e4_ub'], 8)} < 0.85*0.004*Delta_tilde "
          f"(certified margin >= {pct_800:.3f}% > 15%)  [CERTIFIED]")

    # 4c. Certify ALL 5 (delta, eta) pairs from Table 2 of paper/effective_lock1.pdf
    table2_pairs = [
        ("0.50", "0.50", 78_500_000_000),
        ("0.25", "0.50", 1_460_000_000_000),
        ("0.10", "0.50", 93_000_000_000_000),
        ("0.50", "0.25", 18_000_000_000_000_000),
        ("0.10", "0.25", 25_700_000_000_000_000_000),
    ]
    print("  4c. Table 2 Complete Outward-Rounded Certification across all 5 (delta, eta) pairs:")
    print(f"      {'(delta,eta)':11s} | {'R_0':8s} | {'C_4 >= ':9s} | {'c_* >= ':11s} | {'Delta_t >= ':11s} | {'N_0 cert':12s}")
    print("      " + "-" * 78)

    table2_results = []
    for d_str, e_str, N_ref_cap in table2_pairs:
        d_iv = iv_dec(d_str)
        e_iv = iv_dec(e_str)
        R0 = C0_L3 * (FOUR ** (ONE / e_iv)) / d_iv

        if d_str == "0.50" and e_str == "0.50":
            c4_lb = s3_res["C4_32"]
            cs_lb = c_star_32
            dt_lb = Delta_tilde_32
        else:
            R_str = mp.nstr(mp.mpf(R0.a.a), 8)
            # Match key in s3_res["bench_C4"]
            c4_lb = None
            for k_str, v_c4 in s3_res["bench_C4"].items():
                if abs(float(k_str) - float(R0.a)) < 1e-6:
                    c4_lb = v_c4
                    break
            assert c4_lb is not None, f"Missing bench C4 for R0={R_str}"
            dt_lb, _, (R1_1, R1_2, R1_l, _, mf_1, mf_2, _) = delta_tilde_iv(R0)
            # Verify R_{1,min}(R0) = R_{1,t1}(R0)
            s1_00_lo = s1_kappa_lower_iv(ZERO, ZERO, R0)
            assert_gt_iv(s1_00_lo * (R0 ** iv_rat(4, 3)), R1_1, f"R1_min == R1_t1 at R0={R_str}")
            cands_sc = [
                ((ONE - THETA_T1_HI) * mf_1[0][1]).a,
                ((ONE - THETA_T2_HI) * mf_2[0][1]).a,
                ((ONE - THETA_LG_HI) * mf_1[0][1]).a,
            ]
            for k in range(1, 15):
                cands_sc.append(((ONE - THETA_LOW_TIERS_IV[k]) * mf_1[k][1]).a)
            mf_sc_lb = min(cands_sc)
            cs_lb = c_star_iv(R0, c4_lb, mf_sc_lb, R1_2, R1_1)

        N_tot, N_alg, N_exp, _ = _find_min_N_cert_iv(d_iv, e_iv, R0, cs_lb, dt_lb)
        assert N_tot <= N_ref_cap, f"N_tot={N_tot} exceeded cap {N_ref_cap} for ({d_str}, {e_str})"
        # Also verify directly at the clean Table-2 cap N_ref_cap!
        verify_all_locks_iv(d_iv, e_iv, R0, cs_lb, dt_lb, N_ref_cap)
        print(f"      ({d_str},{e_str}) | {float(R0.a):8.3f} | {fmt_lo(c4_lb, 6):9s} | "
              f"{fmt_lo(cs_lb, 6):11s} | {fmt_lo(dt_lb, 6):11s} | {N_tot:.4e}  [CERTIFIED]")
        table2_results.append((d_str, e_str, R0, c4_lb, cs_lb, dt_lb, N_tot))

    dt = time.perf_counter() - t0
    print(f"      Suite IV-4 completed in {dt:.2f}s  [CERTIFIED]\n")
    return {
        "res_785": res_785,
        "res_800": res_800,
        "table2_results": table2_results,
    }


def main():
    t_start = time.perf_counter()
    print("====================================================================================")
    print(" 50-DIGIT OUTWARD-ROUNDED mpmath.iv CERTIFICATION OF EFFECTIVE LOCK 1")
    print("====================================================================================\n")
    s1 = suite_iv_1()
    s2 = suite_iv_2(s1)
    s3 = suite_iv_3(s1)
    s4 = suite_iv_4(s1, s2, s3)
    total_s = time.perf_counter() - t_start
    print("====================================================================================")
    print(f" ALL 4 OUTWARD-ROUNDED 50-DIGIT mpmath.iv SUITES PASSED IN {total_s:.2f}s (0 VIOLATIONS)")
    print("====================================================================================")


if __name__ == "__main__":
    main()
