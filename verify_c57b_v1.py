"""
Zero-float exact rational & binary fixed-point verifier (V1) for Landau's constant (C_57b).

Algorithmic architecture (V1):
- Exact rational parsing via fractions.Fraction (strict integer/fraction grammar, zero floats).
- Guard precision G = 2^84 (Stormer pi, binary-reduced atanh log, Taylor sin/cos with exact remainders).
- Working precision S = 2^60 with lazy monotone radial-arc table (q_tab + array('q')).
- Decoupled conditional multi-disk sector trees (depth 0/1/2+) with exact active-arc emptiness
  certification and edge-refined sub-binning.
- 4x4 block-interval pair acceleration across all three Fourier channels (j = 0, 1, 2).
- Strictly zero float literals, zero ast.Div ('/'), zero assert, zero external/math imports.
- Runnable under: python -B -O -I -S -W error verify_c57b_v1.py <cert.json>
"""

import array
import hashlib
import json
import os
import re
import sys
import time
from fractions import Fraction

# ---------------------------------------------------------------------------
# Precision constants: Working scale S = 2^60, Guard scale G = 2^84
# ---------------------------------------------------------------------------
V1_SHIFT = 60
V1_S = 1 << V1_SHIFT
V1_GSHIFT = 84
V1_G = 1 << V1_GSHIFT
V1_G2S = V1_GSHIFT - V1_SHIFT

V1_RAT_RE = re.compile(r"^[+-]?[0-9]+(?:/[1-9][0-9]*)?$")


def v1_ceil_div(a: int, b: int) -> int:
    if b <= 0:
        raise ValueError("v1_ceil_div: non-positive denominator")
    return -((-a) // b)


def v1_ceil_rshift(a: int, sh: int) -> int:
    return -((-a) >> sh)


def v1_isqrt_lo(n: int) -> int:
    if n < 0:
        raise ValueError("v1_isqrt_lo: negative input")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def v1_isqrt_hi(n: int) -> int:
    r = v1_isqrt_lo(n)
    return r if r * r == n else r + 1


def v1_parse_rat(val, label: str = "rat") -> Fraction:
    if isinstance(val, bool):
        raise ValueError(f"{label}: boolean not allowed")
    if isinstance(val, int):
        return Fraction(val, 1)
    if not isinstance(val, str) or not V1_RAT_RE.match(val):
        raise ValueError(f"{label}: invalid rational literal {val!r}")
    if "/" in val:
        p_s, q_s = val.split("/")
        return Fraction(int(p_s), int(q_s))
    return Fraction(int(val), 1)


def v1_parse_pos_int(val, label: str, lo: int = 1, hi: int = 1000000) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise ValueError(f"{label}: expected int, got {val!r}")
    if val < lo or val > hi:
        raise ValueError(f"{label}: {val} out of [{lo}, {hi}]")
    return val


def v1_frac_to_g(f: Fraction) -> tuple[int, int]:
    num = f.numerator << V1_GSHIFT
    den = f.denominator
    lo = num // den
    hi = v1_ceil_div(num, den)
    return (lo, hi)


def v1_frac_to_s(f: Fraction) -> tuple[int, int]:
    num = f.numerator << V1_SHIFT
    den = f.denominator
    lo = num // den
    hi = v1_ceil_div(num, den)
    return (lo, hi)


def v1_g_to_s_lo(x: int) -> int:
    return x >> V1_G2S


def v1_g_to_s_hi(x: int) -> int:
    return v1_ceil_rshift(x, V1_G2S)


# ---------------------------------------------------------------------------
# Guard-Scale Transcendentals (Stormer pi, atanh log, Taylor sin/cos)
# ---------------------------------------------------------------------------
def _v1_atan_inv_g(m: int) -> tuple[int, int]:
    """Enclosure of arctan(1/m) at guard scale G = 2^84 via alternating series."""
    m2 = m * m
    pow_d = m
    lo = 0
    hi = 0
    k = 0
    while True:
        denom = (2 * k + 1) * pow_d
        t_lo = V1_G // denom
        t_hi = v1_ceil_div(V1_G, denom)
        if k & 1 == 0:
            lo += t_lo
            hi += t_hi
        else:
            lo -= t_hi
            hi -= t_lo
        if t_hi <= 1:
            if k & 1 == 0:
                lo -= 2
            else:
                hi += 2
            return (lo, hi)
        pow_d *= m2
        k += 1


def _v1_compute_pi_g() -> tuple[int, int]:
    """Stormer formula: pi = 4 * (6*atan(1/8) + 2*atan(1/57) + atan(1/239))."""
    a8 = _v1_atan_inv_g(8)
    a57 = _v1_atan_inv_g(57)
    a239 = _v1_atan_inv_g(239)
    lo = 4 * (6 * a8[0] + 2 * a57[0] + a239[0])
    hi = 4 * (6 * a8[1] + 2 * a57[1] + a239[1])
    return (lo, hi)


V1_PI_G = _v1_compute_pi_g()
V1_TWO_PI_G = (V1_PI_G[0] << 1, V1_PI_G[1] << 1)
V1_HALF_PI_G = (V1_PI_G[0] >> 1, v1_ceil_rshift(V1_PI_G[1], 1))
V1_QTR_PI_G = (V1_PI_G[0] >> 2, v1_ceil_rshift(V1_PI_G[1], 2))

V1_PI_S = (v1_g_to_s_lo(V1_PI_G[0]), v1_g_to_s_hi(V1_PI_G[1]))
V1_TWO_PI_S = (v1_g_to_s_lo(V1_TWO_PI_G[0]), v1_g_to_s_hi(V1_TWO_PI_G[1]))
V1_HALF_PI_S = (v1_g_to_s_lo(V1_HALF_PI_G[0]), v1_g_to_s_hi(V1_HALF_PI_G[1]))


def _v1_atanh_rat_g(p: int, q: int) -> tuple[int, int]:
    """Enclosure of 2 * atanh(p/q) = log((q+p)/(q-p)) for 0 <= p < q at scale G."""
    if p == 0:
        return (0, 0)
    neg = p < 0
    if neg:
        p = -p
    p2 = p * p
    q2 = q * q
    num0 = (2 * p) << V1_GSHIFT
    u_lo = num0 // q
    u_hi = -((-num0) // q)
    lo = 0
    hi = 0
    k = 0
    while True:
        dk = (k << 1) + 1
        t_lo = u_lo // dk
        t_hi = -((-u_hi) // dk)
        lo += t_lo
        hi += t_hi
        if t_hi <= 1:
            rem_hi = -((-((t_hi + 1) * q2)) // (q2 - p2)) + 2
            hi += rem_hi
            break
        u_lo = (u_lo * p2) // q2
        u_hi = -((-(u_hi * p2)) // q2)
        k += 1
    return (-hi, -lo) if neg else (lo, hi)


V1_LN2_G = _v1_atanh_rat_g(1, 3)


def v1_log_ratio_g(num: int, den: int) -> tuple[int, int]:
    """Rigorous enclosure of log(num/den) at guard scale G = 2^84."""
    if num <= 0 or den <= 0:
        raise ValueError("v1_log_ratio_g: non-positive ratio")
    # Binary reduce num/den into [2/3, 4/3] so |t| = |(r-1)/(r+1)| <= 1/5
    k = num.bit_length() - den.bit_length()
    if k > 0:
        a = num
        b = den << k
    elif k < 0:
        a = num << (-k)
        b = den
    else:
        a = num
        b = den
    while 3 * a > 4 * b:
        b <<= 1
        k += 1
    while 3 * a < 2 * b:
        a <<= 1
        k -= 1
    r_lo, r_hi = _v1_atanh_rat_g(a - b, a + b)
    if k >= 0:
        lo = r_lo + k * V1_LN2_G[0]
        hi = r_hi + k * V1_LN2_G[1]
    else:
        lo = r_lo + k * V1_LN2_G[1]
        hi = r_hi + k * V1_LN2_G[0]
    return (lo, hi)


def _v1_sin_cos_small_pt_g(x: int) -> tuple[int, int, int, int]:
    """Rigorous enclosure (s_lo, s_hi, c_lo, c_hi) for |x| <= pi/4 + eps at scale G."""
    ax = -x if x < 0 else x
    g = V1_G
    gs = V1_GSHIFT
    xx = x * x
    x2_lo = xx >> gs
    x2_hi = -((-xx) >> gs)

    # Cosine: 1 - x^2/2! + x^4/4! - ... + x^20/20!
    c_lo = g
    c_hi = g
    t_lo = g
    t_hi = g
    for m in range(1, 11):
        d = (2 * m - 1) * (2 * m)
        t_lo = ((t_lo * x2_lo) >> gs) // d
        t_hi = -((-(-((-(t_hi * x2_hi)) >> gs))) // d)
        if m & 1 == 1:
            c_lo -= t_hi
            c_hi -= t_lo
        else:
            c_lo += t_lo
            c_hi += t_hi
        if t_hi <= 2:
            break
    rem_c = (-((-(-((-(t_hi * x2_hi)) >> gs))) // (21 * 22))) + 4
    c_lo -= rem_c
    c_hi += rem_c

    # Sine: ax - ax^3/3! + ...
    s_lo = ax
    s_hi = ax
    t_lo = ax
    t_hi = ax
    for m in range(1, 11):
        d = (2 * m) * (2 * m + 1)
        t_lo = ((t_lo * x2_lo) >> gs) // d
        t_hi = -((-(-((-(t_hi * x2_hi)) >> gs))) // d)
        if m & 1 == 1:
            s_lo -= t_hi
            s_hi -= t_lo
        else:
            s_lo += t_lo
            s_hi += t_hi
        if t_hi <= 2:
            break
    rem_s = (-((-(-((-(t_hi * x2_hi)) >> gs))) // (22 * 23))) + 4
    s_lo -= rem_s
    s_hi += rem_s

    if x < 0:
        s_lo, s_hi = -s_hi, -s_lo
    if s_lo < -g:
        s_lo = -g
    if s_hi > g:
        s_hi = g
    if c_lo < -g:
        c_lo = -g
    if c_hi > g:
        c_hi = g
    return (s_lo, s_hi, c_lo, c_hi)


def v1_sin_cos_pt_g(x: int) -> tuple[int, int, int, int]:
    """Rigorous (s_lo, s_hi, c_lo, c_hi) for a single point x at scale G."""
    hpi_mid = (V1_HALF_PI_G[0] + V1_HALF_PI_G[1]) >> 1
    if x >= 0:
        q = (x + (hpi_mid >> 1)) // hpi_mid
    else:
        q = -(((-x) + (hpi_mid >> 1)) // hpi_mid)
    if q >= 0:
        r_lo = x - q * V1_HALF_PI_G[1]
        r_hi = x - q * V1_HALF_PI_G[0]
    else:
        r_lo = x - q * V1_HALF_PI_G[0]
        r_hi = x - q * V1_HALF_PI_G[1]
    # 1-Lipschitzness of sin and cos gives exact hull over [r_lo, r_hi] from single evaluation
    s0l, s0h, c0l, c0h = _v1_sin_cos_small_pt_g(r_lo)
    dr = r_hi - r_lo
    if dr > 0:
        sl = s0l - dr
        sh = s0h + dr
        cl = c0l - dr
        ch = c0h + dr
    else:
        sl, sh, cl, ch = s0l, s0h, c0l, c0h
    quad = q & 3
    if quad == 0:
        out = (sl, sh, cl, ch)
    elif quad == 1:
        out = (cl, ch, -sh, -sl)
    elif quad == 2:
        out = (-sh, -sl, -ch, -cl)
    else:
        out = (-ch, -cl, sl, sh)
    return (
        -V1_G if out[0] < -V1_G else out[0],
        V1_G if out[1] > V1_G else out[1],
        -V1_G if out[2] < -V1_G else out[2],
        V1_G if out[3] > V1_G else out[3],
    )


def v1_sin_cos_iv_g(a: int, b: int) -> tuple[int, int, int, int]:
    """Rigorous enclosure of (sin, cos) over interval [a, b] at guard scale G."""
    if a > b:
        raise ValueError("v1_sin_cos_iv_g: inverted interval")
    if b - a >= V1_TWO_PI_G[0]:
        return (-V1_G, V1_G, -V1_G, V1_G)
    s0l, s0h, c0l, c0h = v1_sin_cos_pt_g(a)
    if a == b:
        return (s0l, s0h, c0l, c0h)
    s1l, s1h, c1l, c1h = v1_sin_cos_pt_g(b)
    sl = s0l if s0l < s1l else s1l
    sh = s0h if s0h > s1h else s1h
    cl = c0l if c0l < c1l else c1l
    ch = c0h if c0h > c1h else c1h

    # Check critical points k*(pi/2) inside [a, b] conservatively using wide pi/2 bounds
    # Find all integers m such that [m*HPI_lo, m*HPI_hi] could intersect [a, b]
    h_lo, h_hi = V1_HALF_PI_G
    m_min = (a // h_hi) - 1 if a >= 0 else -(((-a) // h_lo) + 2)
    m_max = (b // h_lo) + 1 if b >= 0 else -(((-b) // h_hi) - 1)
    for m in range(m_min, m_max + 1):
        pt_lo = m * h_lo if m >= 0 else m * h_hi
        pt_hi = m * h_hi if m >= 0 else m * h_lo
        if pt_hi >= a and pt_lo <= b:
            r4 = m & 3
            if r4 == 0:
                ch = V1_G
            elif r4 == 1:
                sh = V1_G
            elif r4 == 2:
                cl = -V1_G
            else:
                sl = -V1_G
    return (sl, sh, cl, ch)


def v1_sin_cos_iv_s(a_s: int, b_s: int) -> tuple[int, int, int, int]:
    """Rigorous enclosure (s_lo, s_hi, c_lo, c_hi) over [a_s, b_s] at scale S = 2^60."""
    sl, sh, cl, ch = v1_sin_cos_iv_g(a_s << V1_G2S, b_s << V1_G2S)
    return (v1_g_to_s_lo(sl), v1_g_to_s_hi(sh), v1_g_to_s_lo(cl), v1_g_to_s_hi(ch))


def v1_q_lo_pt_g(d_g: int, k_num: int, k_den: int) -> int:
    """Rigorous lower bound on Q(d) = max(0, -log H(d) - K*(H(d)^-2 - 1)) at scale G."""
    if d_g >= V1_G:
        return 0
    ld_lo, ld_hi = v1_log_ratio_g(d_g, V1_G)
    # H(d) = d * (1 - log d)
    h_lo = (d_g * (V1_G - ld_hi)) >> V1_GSHIFT
    h_hi = v1_ceil_rshift(d_g * (V1_G - ld_lo), V1_GSHIFT)
    if h_hi >= V1_G or h_lo <= 0:
        return 0
    # -log(H) >= -log(h_hi / G)
    lh_hi = v1_log_ratio_g(h_hi, V1_G)[1]
    # H^-2 <= G^2 / h_lo^2
    inv_h2_hi = v1_ceil_div(V1_G * V1_G * V1_G, h_lo * h_lo)
    pen_hi = v1_ceil_div(k_num * (inv_h2_hi - V1_G), k_den)
    val = -lh_hi - pen_hi
    return val if val > 0 else 0


def v1_q_hi_iv_g(d_lo_g: int, d_hi_g: int, k_num: int, k_den: int) -> int:
    """Rigorous upper bound on Q(d) over [d_lo_g, d_hi_g] at scale G."""
    if d_lo_g >= V1_G:
        return 0
    ld_lo, ld_hi = v1_log_ratio_g(d_lo_g, V1_G)
    h_lo = (d_lo_g * (V1_G - ld_hi)) >> V1_GSHIFT
    if d_hi_g >= V1_G:
        h_hi = V1_G
    else:
        ld2_lo, _ = v1_log_ratio_g(d_hi_g, V1_G)
        h_hi = v1_ceil_rshift(d_hi_g * (V1_G - ld2_lo), V1_GSHIFT)
        if h_hi > V1_G:
            h_hi = V1_G
    lh_lo = v1_log_ratio_g(h_lo, V1_G)[0]
    inv_h2_lo = (V1_G * V1_G * V1_G) // (h_hi * h_hi)
    pen_lo = (k_num * (inv_h2_lo - V1_G)) // k_den
    val = -lh_lo - pen_lo
    return val if val > 0 else 0


# ---------------------------------------------------------------------------
# Layer 1A: Exact Lemma 1 Verification
# ---------------------------------------------------------------------------
def v1_verify_lemma1(cert: dict) -> tuple[Fraction, Fraction, Fraction, Fraction, Fraction]:
    r = v1_parse_rat(cert["r"], "r")
    m_k = v1_parse_pos_int(cert["M_K"], "M_K", 1, 1000)
    k_rat = v1_parse_rat(cert["K"], "K")
    t0 = v1_parse_rat(cert["T0"], "T0")
    t1 = v1_parse_rat(cert["T1"], "T1")
    t2 = v1_parse_rat(cert["T2"], "T2")

    if not (Fraction(0) < r < Fraction(1)):
        raise ValueError("Lemma 1: r out of (0, 1)")
    if k_rat != r * r * Fraction(1, 4 * m_k):
        raise ValueError("Lemma 1: K != r^2 / (4*M_K)")
    if m_k > 35:
        raise ValueError("Lemma 1: M_K > 35 breaks n>=7 tail cancellation n*(n-2) >= M_K")

    d_min = Fraction(1) - r
    d_lo_g, d_hi_g = v1_frac_to_g(d_min)
    _, ld_hi = v1_log_ratio_g(d_min.numerator, d_min.denominator)
    hmin_lo = (d_lo_g * (V1_G - ld_hi)) >> V1_GSHIFT
    if not (2 * k_rat.numerator * V1_G * V1_G < k_rat.denominator * hmin_lo * hmin_lo):
        raise ValueError("Lemma 1: chi = 2K / H(1-r)^2 < 1 FAILED")

    one_m_r2 = Fraction(1) - r * r
    xstar = Fraction(2 * one_m_r2.denominator, one_m_r2.numerator)
    lx_lo, _ = v1_log_ratio_g(xstar.numerator, xstar.denominator)
    pen_x = k_rat * (xstar * xstar - Fraction(1))
    fx_lo = lx_lo - v1_ceil_div(pen_x.numerator * V1_G, pen_x.denominator)
    qmin_hi = v1_q_hi_iv_g(d_lo_g, d_hi_g, k_rat.numerator, k_rat.denominator)
    if not (fx_lo > qmin_hi):
        raise ValueError("Lemma 1: F(2/(1-r^2)) > Q(1-r) FAILED")

    l_specs = cert.get("l_specs")
    if not isinstance(l_specs, list) or len(l_specs) != 3:
        raise ValueError("Lemma 1: invalid l_specs")
    l_map = {2: Fraction(1)}
    for entry in l_specs:
        if not isinstance(entry, list) or len(entry) != 3:
            raise ValueError("Lemma 1: malformed l_spec entry")
        n = v1_parse_pos_int(entry[0], "l_spec.n", 3, 5)
        sf = v1_parse_rat(entry[1], f"l_spec.s_{n}")
        bf = v1_parse_rat(entry[2], f"l_spec.b_{n}")
        if not (Fraction(0) < sf < Fraction(1)) or bf <= 0:
            raise ValueError(f"Lemma 1: invalid s_{n}/b_{n}")
        oms2 = Fraction(1) - sf * sf
        ll_lo, _ = v1_log_ratio_g(oms2.numerator, oms2.denominator)
        lhs_hi = -2 * ll_lo
        rhs_f = bf * (sf ** n)
        rhs_lo = (rhs_f.numerator << V1_GSHIFT) // rhs_f.denominator
        if not (lhs_hi < rhs_lo):
            raise ValueError(f"Lemma 1: |l_{n}| bound FAILED")
        l_map[n] = bf
    if set(l_map.keys()) != {2, 3, 4, 5}:
        raise ValueError("Lemma 1: must provide n in {3, 4, 5}")

    l2, l3, l4, l5 = l_map[2], l_map[3], l_map[4], l_map[5]
    c3 = l2 * Fraction(1, 24)
    c4 = l3 * Fraction(1, 64)
    c5 = Fraction(7, 960) * l2 * l2 + l4 * Fraction(1, 160)
    c6 = Fraction(5, 768) * l2 * l3 + l5 * Fraction(1, 384)
    p = [Fraction(0), Fraction(1, 2), Fraction(0), c3, c4, c5, c6]

    def pmul6(pa: list[Fraction], pb: list[Fraction]) -> list[Fraction]:
        res = [Fraction(0)] * 7
        for i in range(7):
            for j in range(7 - i):
                res[i + j] += pa[i] * pb[j]
        return res

    pows = [None, p]
    for _ in range(3):
        pows.append(pmul6(pows[-1], p))

    x = r * r * Fraction(1, 4)
    u_val = Fraction(1) - x
    inv_u = Fraction(u_val.denominator, u_val.numerator)
    s_val = x * inv_u - Fraction(1, m_k) * (
        x * (Fraction(1) + x) * (inv_u ** 3) + Fraction(2) * x * (inv_u ** 2)
    )
    if s_val <= 0:
        raise ValueError("Lemma 1: S <= 0")

    e0 = Fraction(0)
    for k in range(1, 5):
        for n in range(k + 2, 7):
            d_coef = Fraction(1) - Fraction(n * n, m_k)
            if d_coef > 0:
                e0 += d_coef * Fraction(1, k) * (r ** (2 * n)) * (pows[k][n] ** 2)

    ej = {}
    for j in (1, 2):
        acc = Fraction(0)
        for k in range(1, 5):
            for n in range(k + 2, 7):
                d_coef = Fraction(1) - Fraction(n * n, m_k)
                if n + j >= 7:
                    d_coef += Fraction(abs(m_k - n * (n + j)), 2 * m_k)
                if d_coef > 0:
                    acc += d_coef * Fraction(1, k) * (r ** (2 * n)) * (pows[k][n] ** 2)
            for n in range(k + 2, 7 - j):
                c_cr = Fraction(abs(m_k - n * (n + j)), m_k)
                acc += c_cr * Fraction(1, k) * (r ** (2 * n + j)) * pows[k][n] * pows[k][n + j]
        ej[j] = acc

    lu_lo, _ = v1_log_ratio_g(u_val.numerator, u_val.denominator)
    b_pen = k_rat * (inv_u * inv_u - Fraction(1))
    b_hi = -lu_lo - ((b_pen.numerator << V1_GSHIFT) // b_pen.denominator)

    for label, add_f, t_f in (
        ("T0", e0, t0),
        ("T1", ej[1], t1),
        ("T2", r * r * Fraction(1, 8) + r * r * s_val * Fraction(1, 12) + ej[2], t2),
    ):
        add_hi = v1_ceil_div(add_f.numerator << V1_GSHIFT, add_f.denominator)
        sum_hi = b_hi + add_hi
        if not (2 * V1_PI_G[1] * sum_hi * t_f.denominator < t_f.numerator * V1_G * V1_G):
            raise ValueError(f"Lemma 1: 2*pi*(B + ...) < {label} FAILED")

    return (r, k_rat, t0, t1, t2)


# ---------------------------------------------------------------------------
# Lazy Exact-Monotone Cumulative Arc Table (Scale S = 2^60)
# ---------------------------------------------------------------------------
V1_ZERO_VEC = (0, 0, 0, 0, 0, 0, 0, 0, 0)


class V1ArcTable:
    def __init__(self, r: Fraction, k_rat: Fraction, nc: int, nt: int, nt_nz: int,
                 c_min: Fraction, dc: Fraction, q_tab_n: int):
        if nt_nz > nt or c_min < 1 or dc <= 0:
            raise ValueError("V1ArcTable: invalid table parameters")
        self.r = r
        self.k_rat = k_rat
        self.nc = nc
        self.nt = nt
        self.nt_nz = nt_nz
        self.c_min = c_min
        self.dc = dc
        self.cmin_n = c_min.numerator
        self.cmin_d = c_min.denominator
        self.dc_n = dc.numerator
        self.dc_d = dc.denominator
        self.c_max_hi_s = v1_frac_to_s(c_min + nc * dc)[0]
        self.dt_g = (V1_PI_G[0] // nt, v1_ceil_div(V1_PI_G[1], nt))
        self.dt_s = (v1_g_to_s_lo(self.dt_g[0]), v1_g_to_s_hi(self.dt_g[1]))

        self.cos_tb_lo_g = [0] * nt_nz
        self.ic1_lo = [0] * nt_nz
        self.ic1_hi = [0] * nt_nz
        self.is1_lo = [0] * nt_nz
        self.is1_hi = [0] * nt_nz
        self.ic2_lo = [0] * nt_nz
        self.ic2_hi = [0] * nt_nz
        self.is2_lo = [0] * nt_nz
        self.is2_hi = [0] * nt_nz

        s1l = [0] * (nt_nz + 1)
        s1h = [0] * (nt_nz + 1)
        c1l = [0] * (nt_nz + 1)
        c1h = [0] * (nt_nz + 1)
        s2l = [0] * (nt_nz + 1)
        s2h = [0] * (nt_nz + 1)
        c2l = [0] * (nt_nz + 1)
        c2h = [0] * (nt_nz + 1)
        dtl, dth = self.dt_g
        for m in range(nt_nz + 1):
            t_lo = m * dtl
            t_hi = m * dth
            sl, sh, cl, ch = v1_sin_cos_iv_g(t_lo, t_hi)
            s1l[m] = sl
            s1h[m] = sh
            c1l[m] = cl
            c1h[m] = ch
            sl2, sh2, cl2, ch2 = v1_sin_cos_iv_g(t_lo << 1, t_hi << 1)
            s2l[m] = sl2
            s2h[m] = sh2
            c2l[m] = cl2
            c2h[m] = ch2

        for m in range(nt_nz):
            self.cos_tb_lo_g[m] = c1l[m + 1]
            self.ic1_lo[m] = v1_g_to_s_lo(s1l[m + 1] - s1h[m])
            self.ic1_hi[m] = v1_g_to_s_hi(s1h[m + 1] - s1l[m])
            self.is1_lo[m] = v1_g_to_s_lo(c1l[m] - c1h[m + 1])
            self.is1_hi[m] = v1_g_to_s_hi(c1h[m] - c1l[m + 1])
            self.ic2_lo[m] = v1_g_to_s_lo((s2l[m + 1] - s2h[m]) >> 1)
            self.ic2_hi[m] = v1_g_to_s_hi(v1_ceil_rshift(s2h[m + 1] - s2l[m], 1))
            self.is2_lo[m] = v1_g_to_s_lo((c2l[m] - c2h[m + 1]) >> 1)
            self.is2_hi[m] = v1_g_to_s_hi(v1_ceil_rshift(c2h[m] - c2l[m + 1], 1))

        self.q_tab_n = q_tab_n
        d_min_f = Fraction(1) - r
        d_min_g = (d_min_f.numerator << V1_GSHIFT) // d_min_f.denominator
        self.d_min_g = d_min_g
        span_d_g = V1_G - d_min_g
        self.q_tab_span_d_g = span_d_g
        k_n = k_rat.numerator
        k_d = k_rat.denominator
        q_tab = [0] * (q_tab_n + 1)
        for j in range(q_tab_n):
            d_pt_g = d_min_g + v1_ceil_div(j * span_d_g, q_tab_n)
            if d_pt_g < V1_G:
                ql = v1_q_lo_pt_g(d_pt_g, k_n, k_d) >> V1_G2S
                q_tab[j] = ql if ql > 0 else 0
        self.q_tab = array.array("q", q_tab)
        self.rows_arr: list = [None] * nc
        self.unique_rows = 0
        self.r_s = v1_frac_to_s(r)[0]
        # 4096-entry integer cosine LUT on [0, pi] for deterministic Voronoi cut placement
        lut_n = 4096
        cos_lut = [0] * (lut_n + 1)
        for idx in range(lut_n + 1):
            ang_g = (idx * V1_PI_G[0]) // lut_n
            _, _, cl_g, ch_g = v1_sin_cos_pt_g(ang_g)
            cos_lut[idx] = v1_g_to_s_lo((cl_g + ch_g) >> 1)
        self.cos_lut = cos_lut
        self.cos_lut_n = lut_n
        self.sc_cache: dict = {}

    def grid_index(self, c_hi_s: int) -> int:
        diff_n = c_hi_s * self.cmin_d - (self.cmin_n << V1_SHIFT)
        if diff_n <= 0:
            return 0
        ic = v1_ceil_div(diff_n * self.dc_d, (self.cmin_d << V1_SHIFT) * self.dc_n)
        if ic < 0:
            raise ValueError("V1ArcTable: negative ic")
        if ic >= self.nc:
            return -1
        if ((self.cmin_n * self.dc_d + ic * self.cmin_d * self.dc_n) << V1_SHIFT) < c_hi_s * self.cmin_d * self.dc_d:
            raise ValueError("V1ArcTable: grid dominance violated")
        return ic

    def get_row(self, ic: int) -> tuple:
        if ic < 0 or ic >= self.nc:
            raise ValueError(f"V1ArcTable.get_row: ic={ic} out of range")
        row = self.rows_arr[ic]
        if row is not None:
            return row
        self.unique_rows += 1
        c_f = self.c_min + ic * self.dc
        r_f = self.r
        c2r2 = c_f * c_f + r_f * r_f
        twocr = 2 * c_f * r_f
        c2r2_hi_g = v1_ceil_div(c2r2.numerator << V1_GSHIFT, c2r2.denominator)
        twocr_lo_g = (twocr.numerator << V1_GSHIFT) // twocr.denominator
        twocr_hi_g = v1_ceil_div(twocr.numerator << V1_GSHIFT, twocr.denominator)
        dt_s_lo = self.dt_s[0]
        nt_nz = self.nt_nz
        cos_tb = self.cos_tb_lo_g
        d_min_g = self.d_min_g
        q_tab = self.q_tab
        q_tab_n = self.q_tab_n
        span_d_g = self.q_tab_span_d_g
        sh = V1_SHIFT

        a0 = [0]
        ac1l = [0]
        ac1h = [0]
        as1l = [0]
        as1h = [0]
        ac2l = [0]
        ac2h = [0]
        as2l = [0]
        as2h = [0]
        ic1l = self.ic1_lo
        ic1h = self.ic1_hi
        is1l = self.is1_lo
        is1h = self.is1_hi
        ic2l = self.ic2_lo
        ic2h = self.ic2_hi
        is2l = self.is2_lo
        is2h = self.is2_hi

        for m in range(nt_nz):
            ctb = cos_tb[m]
            sub_lo = ((twocr_lo_g if ctb >= 0 else twocr_hi_g) * ctb) >> V1_GSHIFT
            d2_hi_g = c2r2_hi_g - sub_lo
            if d2_hi_g >= V1_G:
                break
            d_hi_g = v1_isqrt_hi(d2_hi_g << V1_GSHIFT)
            if d_hi_g >= V1_G:
                q_s = 0
            elif d_hi_g <= d_min_g:
                q_s = q_tab[0]
            else:
                j = v1_ceil_div((d_hi_g - d_min_g) * q_tab_n, span_d_g)
                q_s = 0 if j >= q_tab_n else q_tab[j]
            if q_s <= 0:
                a0.append(a0[-1])
                ac1l.append(ac1l[-1])
                ac1h.append(ac1h[-1])
                as1l.append(as1l[-1])
                as1h.append(as1h[-1])
                ac2l.append(ac2l[-1])
                ac2h.append(ac2h[-1])
                as2l.append(as2l[-1])
                as2h.append(as2h[-1])
            else:
                a0.append(a0[-1] + ((q_s * dt_s_lo) >> sh))
                ac1l.append(ac1l[-1] + ((q_s * ic1l[m]) >> sh))
                ac1h.append(ac1h[-1] + v1_ceil_rshift(q_s * ic1h[m], sh))
                as1l.append(as1l[-1] + ((q_s * is1l[m]) >> sh))
                as1h.append(as1h[-1] + v1_ceil_rshift(q_s * is1h[m], sh))
                ac2l.append(ac2l[-1] + ((q_s * ic2l[m]) >> sh))
                ac2h.append(ac2h[-1] + v1_ceil_rshift(q_s * ic2h[m], sh))
                as2l.append(as2l[-1] + ((q_s * is2l[m]) >> sh))
                as2h.append(as2h[-1] + v1_ceil_rshift(q_s * is2h[m], sh))
        row = (
            array.array("q", a0),
            array.array("q", ac1l), array.array("q", ac1h),
            array.array("q", as1l), array.array("q", as1h),
            array.array("q", ac2l), array.array("q", ac2h),
            array.array("q", as2l), array.array("q", as2h),
            len(a0) - 1,
        )
        self.rows_arr[ic] = row
        return row


# ---------------------------------------------------------------------------
# Layer 1B: Exact Sector Geometry, Active-Arc Emptiness & Multi-Point Leaf
# ---------------------------------------------------------------------------
def v1_iv_mul_s(al: int, ah: int, bl: int, bh: int) -> tuple[int, int]:
    p1 = al * bl
    p2 = al * bh
    p3 = ah * bl
    p4 = ah * bh
    lo = p1 if p1 < p2 else p2
    if p3 < lo:
        lo = p3
    if p4 < lo:
        lo = p4
    hi = p1 if p1 > p2 else p2
    if p3 > hi:
        hi = p3
    if p4 > hi:
        hi = p4
    return (lo >> V1_SHIFT, v1_ceil_rshift(hi, V1_SHIFT))


def v1_min_abs(lo: int, hi: int) -> int:
    if lo > 0:
        return lo
    if hi < 0:
        return -hi
    return 0


def v1_arc_eval_s(tbl: V1ArcTable, c_hi_s: int, phi_lo_s: int, phi_hi_s: int,
                  ell_lo_s: int, ee_lo_s: int) -> tuple:
    ic = tbl.grid_index(c_hi_s)
    if ic < 0:
        return V1_ZERO_VEC
    row = tbl.get_row(ic)
    a0, ac1l, ac1h, as1l, as1h, ac2l, ac2h, as2l, as2h, m_stop = row
    dt_hi = tbl.dt_s[1]
    kl = ell_lo_s // dt_hi if ell_lo_s > 0 else 0
    if kl > m_stop:
        kl = m_stop
    ke = ee_lo_s // dt_hi if ee_lo_s > 0 else 0
    if ke > m_stop:
        ke = m_stop
    if kl == 0 and ke == 0:
        return V1_ZERO_VEC

    s0 = a0[kl] + a0[ke]
    c1l = ac1l[kl] + ac1l[ke]
    c1h = ac1h[kl] + ac1h[ke]
    s1l = as1l[ke] - as1h[kl]
    s1h = as1h[ke] - as1l[kl]
    c2l = ac2l[kl] + ac2l[ke]
    c2h = ac2h[kl] + ac2h[ke]
    s2l = as2l[ke] - as2h[kl]
    s2h = as2h[ke] - as2l[kl]

    sc_key = (phi_lo_s, phi_hi_s)
    sc_val = tbl.sc_cache.get(sc_key)
    if sc_val is None:
        if len(tbl.sc_cache) >= 16384:
            tbl.sc_cache.clear()
        sn1l, sn1h, cs1l, cs1h = v1_sin_cos_iv_s(phi_lo_s, phi_hi_s)
        sn2l, sn2h, cs2l, cs2h = v1_sin_cos_iv_s(phi_lo_s << 1, phi_hi_s << 1)
        sc_val = (sn1l, sn1h, cs1l, cs1h, sn2l, sn2h, cs2l, cs2h)
        tbl.sc_cache[sc_key] = sc_val
    sn1l, sn1h, cs1l, cs1h, sn2l, sn2h, cs2l, cs2h = sc_val

    p1l, p1h = v1_iv_mul_s(c1l, c1h, cs1l, cs1h)
    p2l, p2h = v1_iv_mul_s(-s1h, -s1l, sn1l, sn1h)
    q1l, q1h = v1_iv_mul_s(c1l, c1h, sn1l, sn1h)
    q2l, q2h = v1_iv_mul_s(s1l, s1h, cs1l, cs1h)

    r1l, r1h = v1_iv_mul_s(c2l, c2h, cs2l, cs2h)
    r2l, r2h = v1_iv_mul_s(-s2h, -s2l, sn2l, sn2h)
    w1l, w1h = v1_iv_mul_s(c2l, c2h, sn2l, sn2h)
    w2l, w2h = v1_iv_mul_s(s2l, s2h, cs2l, cs2h)

    return (
        s0,
        p1l + p2l, p1h + p2h,
        q1l + q2l, q1h + q2h,
        r1l + r2l, r1h + r2h,
        w1l + w2l, w1h + w2h,
    )


def v1_bmax_hi_s(r_cap: Fraction, a0: Fraction, delta0: Fraction) -> int:
    d0_lo, d0_hi = v1_frac_to_g(delta0)
    sl_g, _, cl_g, _ = v1_sin_cos_iv_g(d0_lo, d0_hi)
    sin_lo = v1_g_to_s_lo(sl_g)
    cos_lo = v1_g_to_s_lo(cl_g)
    if sin_lo < 0 or cos_lo < 0:
        raise ValueError("v1_bmax_hi_s: delta0 out of (0, pi/2)")
    r_hi = v1_frac_to_s(r_cap)[1]
    a0_lo = v1_frac_to_s(a0)[0]
    asin_lo = (a0_lo * sin_lo) >> V1_SHIFT
    disc_hi = r_hi * r_hi - asin_lo * asin_lo
    if disc_hi < 0:
        raise ValueError("v1_bmax_hi_s: negative discriminant")
    root_hi = v1_isqrt_hi(disc_hi)
    acos_lo = (a0_lo * cos_lo) >> V1_SHIFT
    return r_hi + root_hi - acos_lo


def v1_overlaps_cone(p0_lo: int, p1_hi: int, h0_lo: int, h1_hi: int, d0_hi: int) -> bool:
    """Conservative check: True if [p0_lo, p1_hi] could overlap [-h1-d0, -h0+d0] mod 2*pi."""
    c_lo = -h1_hi - d0_hi
    c_hi = -h0_lo + d0_hi
    for sh in (-1, 0, 1):
        if sh >= 0:
            a = p0_lo + sh * V1_TWO_PI_S[0]
            b = p1_hi + sh * V1_TWO_PI_S[1]
        else:
            a = p0_lo + sh * V1_TWO_PI_S[1]
            b = p1_hi + sh * V1_TWO_PI_S[0]
        if b >= c_lo and a <= c_hi:
            return True
    return False


def v1_disk_c_hi_s(yx_lo: int, yx_hi: int, yy_lo: int, yy_hi: int,
                   y2_lo: int, y2_hi: int, r_hi_s: int,
                   p0_lo: int, p0_hi: int, p1_lo: int, p1_hi: int) -> int:
    """
    Rigorous upper bound on max_{phi in [p0, p1]} c_y(phi) for |y| < R, width(p0..p1) < pi.
    Uses exact identity c_y(phi) = t + sqrt(R^2 - |y|^2 + t^2), strictly increasing in t = y . e_phi.
    """
    if p1_hi - p0_lo >= V1_PI_S[0]:
        return v1_isqrt_hi(y2_hi) + r_hi_s
    s0l, s0h, c0l, c0h = v1_sin_cos_iv_s(p0_lo, p0_hi)
    s1l, s1h, c1l, c1h = v1_sin_cos_iv_s(p1_lo, p1_hi)

    # Check if ray of y could lie inside [p0, p1]: e_0 x y >= 0 AND y x e_1 >= 0
    # e_0 x y = c0*yy - s0*yx
    _, cr0_a_hi = v1_iv_mul_s(c0l, c0h, yy_lo, yy_hi)
    cr0_b_lo, _ = v1_iv_mul_s(s0l, s0h, yx_lo, yx_hi)
    cr0_hi = cr0_a_hi - cr0_b_lo
    # y x e_1 = yx*s1 - yy*c1
    _, cr1_a_hi = v1_iv_mul_s(yx_lo, yx_hi, s1l, s1h)
    cr1_b_lo, _ = v1_iv_mul_s(yy_lo, yy_hi, c1l, c1h)
    cr1_hi = cr1_a_hi - cr1_b_lo

    if cr0_hi >= 0 and cr1_hi >= 0:
        return v1_isqrt_hi(y2_hi) + r_hi_s

    # Otherwise t = y . e_phi is maximized at one of the two endpoints p0 or p1!
    _, t0a = v1_iv_mul_s(yx_lo, yx_hi, c0l, c0h)
    _, t0b = v1_iv_mul_s(yy_lo, yy_hi, s0l, s0h)
    t0_hi = t0a + t0b

    _, t1a = v1_iv_mul_s(yx_lo, yx_hi, c1l, c1h)
    _, t1b = v1_iv_mul_s(yy_lo, yy_hi, s1l, s1h)
    t1_hi = t1a + t1b

    t_hi = t0_hi if t0_hi >= t1_hi else t1_hi
    # f(t) = t + sqrt(R^2 - |y|^2 + t^2) is strictly increasing for all t in R
    # (note: R^2 - |y|^2 > 0, so sqrt(R^2 - y2_lo + t^2) is valid; for negative t,
    #  f(t) = (R^2 - |y|^2) / (sqrt(R^2 - |y|^2 + t^2) - t) is still strictly increasing in t!)
    # Use t_hi directly since f(t_hi) >= f(t) for ALL t <= t_hi!
    disc_hi = r_hi_s * r_hi_s - y2_lo + t_hi * t_hi
    if disc_hi < 0:
        disc_hi = 0
    return t_hi + v1_isqrt_hi(disc_hi)


def v1_prove_arc_empty(yx_lo: int, yx_hi: int, yy_lo: int, yy_hi: int,
                       y2_lo: int, y2_hi: int, r_hi_s: int,
                       a_lo: int, a_hi: int,
                       h0_lo: int, h1_hi: int, a0_lo: int, b_eff_lo: int, d0_hi: int) -> None:
    """Strictly verify that NO valid point of P in B(y, R) can lie in angular interval [a_lo, a_hi]."""
    if a_hi <= a_lo:
        return
    # Build split points: uniform pieces of width < 1.2 rad + delta0 cone boundaries
    step_lim = V1_S + (V1_S >> 2)  # 1.25 rad < pi/2
    span = a_hi - a_lo
    n_sub = (span // step_lim) + 1
    if n_sub < 1:
        n_sub = 1
    pts = [a_lo, a_hi]
    for i in range(1, n_sub):
        pts.append(a_lo + (span * i) // n_sub)
    # Cone boundaries: -h1_hi - d0_hi and -h0_lo + d0_hi shifted by multiples of 2*pi
    for c_ang in (-h1_hi - d0_hi, -h0_lo + d0_hi):
        for sh in (-1, 0, 1, 2):
            val = c_ang + sh * (V1_TWO_PI_S[0] if sh >= 0 else V1_TWO_PI_S[1])
            if a_lo < val < a_hi:
                pts.append(val)
    pts.sort()
    for i in range(len(pts) - 1):
        p0 = pts[i]
        p1 = pts[i + 1]
        if p1 <= p0:
            continue
        r_min = a0_lo if v1_overlaps_cone(p0, p1, h0_lo, h1_hi, d0_hi) else b_eff_lo
        c_hi = v1_disk_c_hi_s(yx_lo, yx_hi, yy_lo, yy_hi, y2_lo, y2_hi, r_hi_s, p0, p0, p1, p1)
        if not (c_hi <= r_min):
            raise ValueError("Sector emptiness check FAILED: active-arc complement is not empty")


def v1_voronoi_cut_s(tbl: V1ArcTable, c_l: int, th_l: int, c_r: int, th_r: int, lo_s: int, hi_s: int) -> int:
    """Pure-integer 6-step Voronoi bisection cut in [lo_s, hi_s] (sound for ANY cut in [lo_s, hi_s])."""
    if lo_s >= hi_s:
        return lo_s
    lut = tbl.cos_lut
    ln = tbl.cos_lut_n
    pi_s = V1_PI_S[0]
    tp_s = V1_TWO_PI_S[0]
    sh = V1_SHIFT
    cl2 = (c_l * c_l) >> sh
    cr2 = (c_r * c_r) >> sh
    twor_l = (tbl.r_s * c_l) >> (sh - 1)
    twor_r = (tbl.r_s * c_r) >> (sh - 1)

    # Check lo_s
    dl = lo_s - th_l
    if dl < 0:
        dl = -dl
    if dl >= tp_s:
        dl %= tp_s
    if dl > pi_s:
        dl = tp_s - dl
        if dl < 0:
            dl = 0
    il = (dl * ln) // pi_s
    dr = lo_s - th_r
    if dr < 0:
        dr = -dr
    if dr >= tp_s:
        dr %= tp_s
    if dr > pi_s:
        dr = tp_s - dr
        if dr < 0:
            dr = 0
    ir = (dr * ln) // pi_s
    if (cl2 - ((twor_l * lut[ln if il > ln else il]) >> sh)) - (cr2 - ((twor_r * lut[ln if ir > ln else ir]) >> sh)) >= 0:
        return lo_s

    # Check hi_s
    dl = hi_s - th_l
    if dl < 0:
        dl = -dl
    if dl >= tp_s:
        dl %= tp_s
    if dl > pi_s:
        dl = tp_s - dl
        if dl < 0:
            dl = 0
    il = (dl * ln) // pi_s
    dr = hi_s - th_r
    if dr < 0:
        dr = -dr
    if dr >= tp_s:
        dr %= tp_s
    if dr > pi_s:
        dr = tp_s - dr
        if dr < 0:
            dr = 0
    ir = (dr * ln) // pi_s
    if (cl2 - ((twor_l * lut[ln if il > ln else il]) >> sh)) - (cr2 - ((twor_r * lut[ln if ir > ln else ir]) >> sh)) <= 0:
        return hi_s

    a = lo_s
    b = hi_s
    for _ in range(6):
        mid = (a + b) >> 1
        dl = mid - th_l
        if dl < 0:
            dl = -dl
        if dl >= tp_s:
            dl %= tp_s
        if dl > pi_s:
            dl = tp_s - dl
            if dl < 0:
                dl = 0
        il = (dl * ln) // pi_s
        dr = mid - th_r
        if dr < 0:
            dr = -dr
        if dr >= tp_s:
            dr %= tp_s
        if dr > pi_s:
            dr = tp_s - dr
            if dr < 0:
                dr = 0
        ir = (dr * ln) // pi_s
        if (cl2 - ((twor_l * lut[ln if il > ln else il]) >> sh)) - (cr2 - ((twor_r * lut[ln if ir > ln else ir]) >> sh)) < 0:
            a = mid
        else:
            b = mid
    return (a + b) >> 1


def v1_eval_subset(tbl: V1ArcTable, sec_lo: int, sec_hi: int,
                   left_lo: int, left_hi: int, left_c: int,
                   right_lo: int, right_hi: int, right_c: int,
                   sub: list[tuple[int, int, int]]) -> tuple:
    m = len(sub)
    cuts = [0] * (m + 1)
    left_mid = (left_lo + left_hi) >> 1
    right_mid = (right_lo + right_hi) >> 1
    for i in range(m + 1):
        p_hi = sec_lo if i == 0 else sub[i - 1][1]
        n_lo = sec_hi if i == m else sub[i][0]
        c_l = left_c if i == 0 else sub[i - 1][2]
        c_r = right_c if i == m else sub[i][2]
        th_l = left_mid if i == 0 else ((sub[i - 1][0] + sub[i - 1][1]) >> 1)
        th_r = right_mid if i == m else ((sub[i][0] + sub[i][1]) >> 1)
        cuts[i] = v1_voronoi_cut_s(tbl, c_l, th_l, c_r, th_r, p_hi, n_lo)

    # Left anchor: [left_lo, left_hi], right arc up to cuts[0]
    ee0 = cuts[0] - sec_lo if cuts[0] > sec_lo else 0
    v = v1_arc_eval_s(tbl, left_c, left_lo, left_hi, 0, ee0)
    s0, c1l, c1h, s1l, s1h, c2l, c2h, s2l, s2h = v

    for i in range(m):
        pt_lo, pt_hi, pt_c = sub[i]
        ell = pt_lo - cuts[i] if pt_lo > cuts[i] else 0
        ee = cuts[i + 1] - pt_hi if cuts[i + 1] > pt_hi else 0
        vi = v1_arc_eval_s(tbl, pt_c, pt_lo, pt_hi, ell, ee)
        s0 += vi[0]
        c1l += vi[1]
        c1h += vi[2]
        s1l += vi[3]
        s1h += vi[4]
        c2l += vi[5]
        c2h += vi[6]
        s2l += vi[7]
        s2h += vi[8]

    ell_r = sec_hi - cuts[m] if sec_hi > cuts[m] else 0
    vr = v1_arc_eval_s(tbl, right_c, right_lo, right_hi, ell_r, 0)
    return (
        s0 + vr[0],
        c1l + vr[1], c1h + vr[2],
        s1l + vr[3], s1h + vr[4],
        c2l + vr[5], c2h + vr[6],
        s2l + vr[7], s2h + vr[8],
    )


def v1_eval_sector_leaf(tbl: V1ArcTable, ctx: tuple, known: list[tuple[int, int, int]],
                        empty_vec: tuple | None = None) -> tuple:
    sec_lo, sec_hi, left_lo, left_hi, left_c, right_lo, right_hi, right_c = ctx
    if sec_lo >= sec_hi:
        return V1_ZERO_VEC

    # Keep known points strictly contained in [sec_lo, sec_hi] (shifting by 0, +2*pi, -2*pi)
    inner = []
    for p0_lo, p1_hi, c_hi in known:
        if tbl.grid_index(c_hi) < 0:
            continue
        for sh in (0, 1, -1):
            if sh == 0:
                a = p0_lo
                b = p1_hi
            elif sh == 1:
                a = p0_lo + V1_TWO_PI_S[0]
                b = p1_hi + V1_TWO_PI_S[1]
            else:
                a = p0_lo - V1_TWO_PI_S[1]
                b = p1_hi - V1_TWO_PI_S[0]
            if a >= sec_lo and b <= sec_hi:
                inner.append((a, b, c_hi))
                break

    inner.sort(key=lambda t: (t[0], t[2]))
    clean: list[tuple[int, int, int]] = []
    for pt in inner:
        if not clean:
            clean.append(pt)
        elif pt[0] >= clean[-1][1]:
            clean.append(pt)
        elif pt[2] < clean[-1][2]:
            if len(clean) < 2 or pt[0] >= clean[-2][1]:
                clean[-1] = pt

    best = empty_vec if empty_vec is not None else v1_eval_subset(tbl, sec_lo, sec_hi, left_lo, left_hi, left_c, right_lo, right_hi, right_c, [])
    m = len(clean)
    if m == 0:
        return best
    if m > 4:
        raise ValueError("v1_eval_sector_leaf: sector point depth exceeded 4")
    for mask in range(1, 1 << m):
        sub = [clean[i] for i in range(m) if (mask & (1 << i))]
        cand = v1_eval_subset(tbl, sec_lo, sec_hi, left_lo, left_hi, left_c, right_lo, right_hi, right_c, sub)
        if cand[0] > best[0]:
            best = cand
    return best


def v1_eval_sector_tree(
    tbl: V1ArcTable,
    nd: dict,
    ctx: tuple,
    box_s: tuple,
    r_cap: Fraction,
    r_hi_s: int,
    known: list[tuple[int, int, int]],
    depth: int,
    empty_vec: tuple | None = None,
) -> list[tuple]:
    if not isinstance(nd, dict):
        raise ValueError("Sector node must be a dict")
    if depth > 4:
        raise ValueError("Sector tree depth exceeded limit 4")
    t_tag = nd.get("t")
    if t_tag == "0":
        return [v1_eval_sector_leaf(tbl, ctx, known, empty_vec)]
    if t_tag != "D":
        raise ValueError(f"Unknown sector node type {t_tag!r}")

    sec_lo, sec_hi = ctx[0], ctx[1]
    if sec_lo >= sec_hi:
        return [v1_eval_sector_leaf(tbl, ctx, known, empty_vec)]
    if empty_vec is None:
        empty_vec = v1_eval_subset(tbl, ctx[0], ctx[1], ctx[2], ctx[3], ctx[4], ctx[5], ctx[6], ctx[7], [])

    y_arr = nd.get("y")
    th_arr = nd.get("th")
    if not isinstance(y_arr, list) or len(y_arr) != 2:
        raise ValueError("Disk node missing valid y")
    if not isinstance(th_arr, list) or len(th_arr) != 2:
        raise ValueError("Disk node missing valid th")
    yx_f = v1_parse_rat(y_arr[0], "y[0]")
    yy_f = v1_parse_rat(y_arr[1], "y[1]")
    y2_f = yx_f * yx_f + yy_f * yy_f
    if not (y2_f < r_cap * r_cap):
        raise ValueError(f"Test center ({yx_f}, {yy_f}) violates |y| < R = {r_cap}")

    k_bins = v1_parse_pos_int(nd.get("K"), "K", 1, 1024)
    f_edge = v1_parse_pos_int(nd.get("f", 1), "f", 1, 16)
    th0_f = v1_parse_rat(th_arr[0], "th[0]")
    th1_f = v1_parse_rat(th_arr[1], "th[1]")
    if th0_f > th1_f:
        raise ValueError("Disk node th[0] > th[1]")

    th0_lo, th0_hi = v1_frac_to_s(th0_f)
    th1_lo, th1_hi = v1_frac_to_s(th1_f)
    # Require active arc [th0, th1] strictly inside guaranteed sector [sec_lo, sec_hi]
    if th0_lo < sec_lo or th1_hi > sec_hi:
        raise ValueError("Disk active arc [th0, th1] extends outside [sec_lo, sec_hi]")

    yx_lo, yx_hi = v1_frac_to_s(yx_f)
    yy_lo, yy_hi = v1_frac_to_s(yy_f)
    # Scale y^2 at S^2 to match r_hi_s * r_hi_s in v1_disk_c_hi_s
    y2_num_s2 = y2_f.numerator << (2 * V1_SHIFT)
    y2_lo = y2_num_s2 // y2_f.denominator
    y2_hi = v1_ceil_div(y2_num_s2, y2_f.denominator)

    h0_lo, h1_hi, a0_lo, b_eff_lo, d0_hi = box_s
    # Soundness check: ALL THREE complement arcs must be proved empty!
    # 1) Outside sector: [sec_hi_lo, sec_lo_hi + 2*pi_hi] -> conservatively [sec_hi, sec_lo + TWO_PI_S[1]]
    #    Wait: sec_lo = -h0_lo (upper) or pi_hi + h1_hi (lower); sec_hi = pi_lo + h0_lo (upper) or 2pi_lo - h1_hi (lower).
    #    Use wide endpoints: [sec_hi, sec_lo + TWO_PI_S[1]] covers all angles outside [sec_lo, sec_hi]!
    v1_prove_arc_empty(yx_lo, yx_hi, yy_lo, yy_hi, y2_lo, y2_hi, r_hi_s,
                       sec_hi, sec_lo + V1_TWO_PI_S[1], h0_lo, h1_hi, a0_lo, b_eff_lo, d0_hi)
    # 2) Left tail inside sector: [sec_lo, th0_hi]
    v1_prove_arc_empty(yx_lo, yx_hi, yy_lo, yy_hi, y2_lo, y2_hi, r_hi_s,
                       sec_lo, th0_hi, h0_lo, h1_hi, a0_lo, b_eff_lo, d0_hi)
    # 3) Right tail inside sector: [th1_lo, sec_hi]
    v1_prove_arc_empty(yx_lo, yx_hi, yy_lo, yy_hi, y2_lo, y2_hi, r_hi_s,
                       th1_lo, sec_hi, h0_lo, h1_hi, a0_lo, b_eff_lo, d0_hi)

    if th0_f == th1_f:
        # Entire circle proved empty -> disk B(y, R) contains no valid omitted point -> box refuted!
        return []

    # Build exact rational sub-bin endpoints covering [th0_f, th1_f] with edge refinement f on first/last 3 bins
    span_f = th1_f - th0_f
    bins_f: list[tuple[Fraction, Fraction]] = []
    for k in range(k_bins):
        p0_f = th0_f + span_f * Fraction(k, k_bins)
        p1_f = th0_f + span_f * Fraction(k + 1, k_bins)
        if f_edge > 1 and (k < 3 or k >= k_bins - 3):
            sub_span = p1_f - p0_f
            for j in range(f_edge):
                bins_f.append((p0_f + sub_span * Fraction(j, f_edge),
                               p0_f + sub_span * Fraction(j + 1, f_edge)))
        else:
            bins_f.append((p0_f, p1_f))

    ch_map = nd.get("ch", {})
    if not isinstance(ch_map, dict):
        raise ValueError("Disk node ch must be a dict")
    n_bins = len(bins_f)
    parsed_ch: dict[int, dict] = {}
    for k_str, ch_nd in ch_map.items():
        if not isinstance(k_str, str) or not k_str.isdigit():
            raise ValueError(f"Invalid ch key {k_str!r}")
        ki = int(k_str)
        if ki < 0 or ki >= n_bins:
            raise ValueError(f"ch index {ki} out of [0, {n_bins})")
        parsed_ch[ki] = ch_nd

    out: list[tuple] = []
    for idx, (p0_f, p1_f) in enumerate(bins_f):
        p0_lo, p0_hi = v1_frac_to_s(p0_f)
        p1_lo, p1_hi = v1_frac_to_s(p1_f)
        r_min = a0_lo if v1_overlaps_cone(p0_lo, p1_hi, h0_lo, h1_hi, d0_hi) else b_eff_lo
        c_hi = v1_disk_c_hi_s(yx_lo, yx_hi, yy_lo, yy_hi, y2_lo, y2_hi, r_hi_s, p0_lo, p0_hi, p1_lo, p1_hi)
        if c_hi <= r_min:
            continue
        known.append((p0_lo, p1_hi, c_hi))
        ch_nd = parsed_ch.get(idx)
        if ch_nd is not None:
            out.extend(v1_eval_sector_tree(tbl, ch_nd, ctx, box_s, r_cap, r_hi_s, known, depth + 1, empty_vec))
        else:
            out.append(v1_eval_sector_leaf(tbl, ctx, known, empty_vec))
        known.pop()
    return out


# ---------------------------------------------------------------------------
# Layer 1C: 4x4 Block-Interval Pair Checker (j = 0, 1, 2)
# ---------------------------------------------------------------------------
def v1_pair_ok(u: tuple, l: tuple, t0_hi: int, t1_hi: int, t2_hi: int) -> bool:
    s0 = u[0] + l[0]
    if s0 > t0_hi:
        return True
    if s0 > t1_hi:
        return True
    d1 = t1_hi - s0
    c1a = v1_min_abs(u[1] + l[1], u[2] + l[2])
    s1a = v1_min_abs(u[3] + l[3], u[4] + l[4])
    if c1a * c1a + s1a * s1a > d1 * d1:
        return True
    if s0 > t2_hi:
        return True
    d2 = t2_hi - s0
    c2a = v1_min_abs(u[5] + l[5], u[6] + l[6])
    s2a = v1_min_abs(u[7] + l[7], u[8] + l[8])
    if c2a * c2a + s2a * s2a > d2 * d2:
        return True
    return False


def v1_build_blocks(vecs: list[tuple], blk: int = 4) -> list[tuple]:
    blocks = []
    n = len(vecs)
    for i in range(0, n, blk):
        end = i + blk if i + blk < n else n
        v0 = vecs[i]
        s0, c1l, c1h, s1l, s1h, c2l, c2h, s2l, s2h = v0
        for j in range(i + 1, end):
            v = vecs[j]
            if v[0] < s0: s0 = v[0]
            if v[1] < c1l: c1l = v[1]
            if v[2] > c1h: c1h = v[2]
            if v[3] < s1l: s1l = v[3]
            if v[4] > s1h: s1h = v[4]
            if v[5] < c2l: c2l = v[5]
            if v[6] > c2h: c2h = v[6]
            if v[7] < s2l: s2l = v[7]
            if v[8] > s2h: s2h = v[8]
        blocks.append((i, end, (s0, c1l, c1h, s1l, s1h, c2l, c2h, s2l, s2h)))
    return blocks


def v1_check_pairs(u_list: list[tuple], l_list: list[tuple],
                   t0_hi: int, t1_hi: int, t2_hi: int, stats: dict) -> None:
    if not u_list or not l_list:
        return
    if len(u_list) <= 4 and len(l_list) <= 4:
        for u in u_list:
            for l in l_list:
                stats["pairs_checked"] += 1
                if not v1_pair_ok(u, l, t0_hi, t1_hi, t2_hi):
                    raise ValueError("Leaf pair failed all three Fourier channels (j=0,1,2)")
        return
    u_blks = v1_build_blocks(u_list, 4)
    l_blks = v1_build_blocks(l_list, 4)
    for ui0, ui1, ub in u_blks:
        for li0, li1, lb in l_blks:
            if v1_pair_ok(ub, lb, t0_hi, t1_hi, t2_hi):
                stats["pairs_skipped_block"] += (ui1 - ui0) * (li1 - li0)
                continue
            for i in range(ui0, ui1):
                u = u_list[i]
                for j in range(li0, li1):
                    stats["pairs_checked"] += 1
                    if not v1_pair_ok(u, l_list[j], t0_hi, t1_hi, t2_hi):
                        raise ValueError("Leaf pair failed all three Fourier channels (j=0,1,2)")


# ---------------------------------------------------------------------------
# Layer 1D: Full 3D Tree Certificate Verification
# ---------------------------------------------------------------------------
def v1_verify_certificate(cert: dict, tbl: V1ArcTable) -> dict:
    if not isinstance(cert, dict):
        raise ValueError("Certificate must be a JSON object")
    if cert.get("schema") != "col2026-57b-depth2-v1":
        raise ValueError(f"Unsupported schema {cert.get('schema')!r}")

    target_l = v1_parse_rat(cert["target_L"], "target_L")
    r_cap = v1_parse_rat(cert["R"], "R")
    if r_cap != 2 * target_l:
        raise ValueError("R != 2 * target_L")
    if r_cap <= 1:
        raise ValueError("R <= 1 trivial")

    delta0 = v1_parse_rat(cert["delta0"], "delta0")
    if not (Fraction(0) < delta0 < Fraction(1)):
        raise ValueError("delta0 out of (0, 1)")

    r_f, k_f, t0, t1, t2 = v1_verify_lemma1(cert)
    if r_f != tbl.r or k_f != tbl.k_rat:
        raise ValueError("Table (r, K) mismatch with certificate")

    h_top = v1_parse_rat(cert["h_top"], "h_top")
    b_top = v1_parse_rat(cert["b_top"], "b_top")

    # Verify h_top > (pi - delta0) / 2 strictly
    d0_lo_g, _ = v1_frac_to_g(delta0)
    htop_lo_g, _ = v1_frac_to_g(h_top)
    if not (2 * htop_lo_g > V1_PI_G[1] - d0_lo_g):
        raise ValueError("h_top <= (pi - delta0)/2: domain coverage incomplete")

    # Verify b_top > b_max(R, 1, delta0) strictly
    btop_lo_s = v1_frac_to_s(b_top)[0]
    bmax1_hi_s = v1_bmax_hi_s(r_cap, Fraction(1), delta0)
    if not (btop_lo_s > bmax1_hi_s):
        raise ValueError("b_top <= b_max(R, 1, delta0): domain coverage incomplete")

    h_cuts_raw = cert.get("h_cuts")
    trees = cert.get("trees")
    if not isinstance(h_cuts_raw, list) or not isinstance(trees, list):
        raise ValueError("Missing h_cuts or trees")
    if len(h_cuts_raw) < 2 or len(trees) != len(h_cuts_raw) - 1:
        raise ValueError("h_cuts / trees length mismatch")
    h_cuts = [v1_parse_rat(x, f"h_cuts[{i}]") for i, x in enumerate(h_cuts_raw)]
    if h_cuts[0] != 0 or h_cuts[-1] != h_top:
        raise ValueError("h_cuts must span [0, h_top]")
    for i in range(len(h_cuts) - 1):
        if not (h_cuts[i] < h_cuts[i + 1]):
            raise ValueError("h_cuts must be strictly increasing")

    r_hi_s = v1_frac_to_s(r_cap)[1]
    d0_hi_s = v1_frac_to_s(delta0)[1]
    t0_hi_s = v1_frac_to_s(t0)[1]
    t1_hi_s = v1_frac_to_s(t1)[1]
    t2_hi_s = v1_frac_to_s(t2)[1]

    stats = {
        "nodes": 0, "splits": 0, "prunes": 0, "leaves": 0,
        "d0": 0, "d1": 0, "d2": 0,
        "pairs_checked": 0, "pairs_skipped_block": 0,
        "unique_ic_rows": 0,
    }

    def check_node(nd: dict, h0: Fraction, h1: Fraction,
                   a0: Fraction, a1: Fraction, b0: Fraction, b1: Fraction, depth: int) -> None:
        if not isinstance(nd, dict):
            raise ValueError("Tree node must be a dict")
        if depth > 40:
            raise ValueError("3D tree depth limit exceeded")
        stats["nodes"] += 1
        tag = nd.get("t")
        if tag == "prune":
            stats["prunes"] += 1
            if b1 < a0:
                return
            b0_lo_s = v1_frac_to_s(b0)[0]
            bm_hi_s = v1_bmax_hi_s(r_cap, a0, delta0)
            if b0_lo_s > bm_hi_s:
                return
            raise ValueError(f"Invalid prune on feasible box a=[{a0},{a1}] b=[{b0},{b1}]")

        if tag == "split":
            stats["splits"] += 1
            ax = nd.get("ax")
            mid = v1_parse_rat(nd.get("m"), "split.m")
            left = nd.get("L")
            right = nd.get("R")
            if ax == "h":
                if not (h0 < mid < h1):
                    raise ValueError("split.m outside [h0, h1]")
                check_node(left, h0, mid, a0, a1, b0, b1, depth + 1)
                check_node(right, mid, h1, a0, a1, b0, b1, depth + 1)
            elif ax == "a":
                if not (a0 < mid < a1):
                    raise ValueError("split.m outside [a0, a1]")
                check_node(left, h0, h1, a0, mid, b0, b1, depth + 1)
                check_node(right, h0, h1, mid, a1, b0, b1, depth + 1)
            elif ax == "b":
                if not (b0 < mid < b1):
                    raise ValueError("split.m outside [b0, b1]")
                check_node(left, h0, h1, a0, a1, b0, mid, depth + 1)
                check_node(right, h0, h1, a0, a1, mid, b1, depth + 1)
            else:
                raise ValueError(f"Invalid split axis {ax!r}")
            return

        if tag != "leaf":
            raise ValueError(f"Unknown tree node type {tag!r}")
        stats["leaves"] += 1
        u_nd = nd.get("U")
        l_nd = nd.get("L")
        if not isinstance(u_nd, dict) or not isinstance(l_nd, dict):
            raise ValueError("Leaf missing U or L sector node")

        h0_lo, _ = v1_frac_to_s(h0)
        _, h1_hi = v1_frac_to_s(h1)
        a0_lo = v1_frac_to_s(a0)[0]
        a1_hi = v1_frac_to_s(a1)[1]
        b0_lo = v1_frac_to_s(b0)[0]
        b1_hi = v1_frac_to_s(b1)[1]
        bm_hi = v1_bmax_hi_s(r_cap, a0, delta0)
        if b1_hi > bm_hi:
            b1_hi = bm_hi
        b_eff_lo = a0_lo if a0_lo >= b0_lo else b0_lo
        box_s = (h0_lo, h1_hi, a0_lo, b_eff_lo, d0_hi_s)

        ctx_u = (
            -h0_lo, V1_PI_S[0] + h0_lo,
            -h1_hi, -h0_lo, a1_hi,
            V1_PI_S[0] + h0_lo, V1_PI_S[1] + h1_hi, b1_hi,
        )
        ctx_l = (
            V1_PI_S[1] + h1_hi, V1_TWO_PI_S[0] - h1_hi,
            V1_PI_S[0] + h0_lo, V1_PI_S[1] + h1_hi, b1_hi,
            V1_TWO_PI_S[0] - h1_hi, V1_TWO_PI_S[1] - h0_lo, a1_hi,
        )

        u_list = v1_eval_sector_tree(tbl, u_nd, ctx_u, box_s, r_cap, r_hi_s, [], 0)
        l_list = v1_eval_sector_tree(tbl, l_nd, ctx_l, box_s, r_cap, r_hi_s, [], 0)
        v1_check_pairs(u_list, l_list, t0_hi_s, t1_hi_s, t2_hi_s, stats)

        u_ch = bool(u_nd.get("ch"))
        l_ch = bool(l_nd.get("ch"))
        if u_ch or l_ch:
            stats["d2"] += 1
        elif u_nd.get("t") == "D" or l_nd.get("t") == "D":
            stats["d1"] += 1
        else:
            stats["d0"] += 1

    for idx in range(len(trees)):
        check_node(trees[idx], h_cuts[idx], h_cuts[idx + 1],
                   Fraction(1), r_cap, Fraction(1), b_top, 0)

    stats["unique_ic_rows"] = tbl.unique_rows
    return stats


# ---------------------------------------------------------------------------
# Layer 2: Five Independent Analytical Positive Controls
# ---------------------------------------------------------------------------
def v1_run_positive_controls(tbl: V1ArcTable, r: Fraction, k_rat: Fraction,
                             t0: Fraction, t1: Fraction, t2: Fraction) -> dict:
    # P1: Trig Pythagorean & log homomorphism at guard scale G
    for k in range(-10, 11):
        xg = (k * V1_PI_G[0]) // 7
        sl, sh, cl, ch = v1_sin_cos_iv_g(xg, xg)
        s2l = min(sl * sl, sh * sh) if (sl > 0 or sh < 0) else 0
        s2h = max(sl * sl, sh * sh)
        c2l = min(cl * cl, ch * ch) if (cl > 0 or ch < 0) else 0
        c2h = max(cl * cl, ch * ch)
        if not (s2l + c2l <= V1_G * V1_G <= s2h + c2h):
            raise RuntimeError("P1 failed: sin^2 + cos^2 does not bracket 1")
    la = v1_log_ratio_g(7, 13)
    lb = v1_log_ratio_g(19, 11)
    lab = v1_log_ratio_g(133, 143)
    if not (la[0] + lb[0] <= lab[1] and lab[0] <= la[1] + lb[1]):
        raise RuntimeError("P1 failed: log(a*b) != log(a) + log(b)")

    # P2: Disk B(0, 2) integral < T0
    u_val = Fraction(1) - r * r * Fraction(1, 4)
    lu_lo, _ = v1_log_ratio_g(u_val.numerator, u_val.denominator)
    inv_u2 = Fraction(u_val.denominator * u_val.denominator, u_val.numerator * u_val.numerator)
    pen = k_rat * (inv_u2 - Fraction(1))
    b_hi = -lu_lo - ((pen.numerator << V1_GSHIFT) // pen.denominator)
    t0_lo_g = v1_frac_to_g(t0)[0]
    if not (2 * V1_PI_G[1] * b_hi < t0_lo_g * V1_G):
        raise RuntimeError("P2 failed: Disk B(0, 2) exceeded T0")

    # P3: Vertical strip |Re w| < pi/2 (rho = sec(Re w), inradius pi/2)
    m_strip = 2048
    r_g = v1_frac_to_g(r)
    i0_hi = 0
    i2_hi = 0
    dt_hi = v1_ceil_div(V1_TWO_PI_G[1], m_strip)
    for m in range(m_strip):
        u_lo = (2 * m * V1_PI_G[0]) // m_strip
        u_hi = v1_ceil_div((2 * m + 2) * V1_PI_G[1], m_strip)
        _, _, cul, cuh = v1_sin_cos_iv_g(u_lo, u_hi)
        p_vals = (r_g[0] * cul, r_g[0] * cuh, r_g[1] * cul, r_g[1] * cuh)
        rc_lo = min(p_vals) >> V1_GSHIFT
        rc_hi = v1_ceil_rshift(max(p_vals), V1_GSHIFT)
        _, _, crl, crh = v1_sin_cos_iv_g(rc_lo, rc_hi)
        sec_hi = v1_ceil_div(V1_G * V1_G, crl)
        sec_lo = (V1_G * V1_G) // crh
        lsec_hi = v1_log_ratio_g(sec_hi, V1_G)[1]
        sec2_lo = (sec_lo * sec_lo) >> V1_GSHIFT
        pen_lo = (k_rat.numerator * (sec2_lo - V1_G)) // k_rat.denominator
        val_hi = lsec_hi - pen_lo
        i0_hi += v1_ceil_rshift(val_hi * dt_hi, V1_GSHIFT)
        _, _, _, c2uh = v1_sin_cos_iv_g(u_lo << 1, u_hi << 1)
        w2_hi = V1_G + c2uh
        i2_hi += v1_ceil_rshift(v1_ceil_rshift(val_hi * w2_hi, V1_GSHIFT) * dt_hi, V1_GSHIFT)
    if not (i0_hi < v1_frac_to_g(t0)[0] and i2_hi < v1_frac_to_g(t2)[0]):
        raise RuntimeError("P3 failed: vertical strip exceeded T0 or T2")

    # P4: Rademacher extremal 3-gon at |p_k| = 108652/100000 cannot be refuted
    rad_c_hi = v1_frac_to_s(Fraction(108652, 100000))[1]
    ic_rad = tbl.grid_index(rad_c_hi)
    row_rad = tbl.get_row(ic_rad)
    rad_s0 = 3 * (2 * row_rad[0][row_rad[9]])
    if not (rad_s0 < v1_frac_to_s(t0)[0]):
        raise RuntimeError("P4 failed: Rademacher 3-gon lower bound exceeded T0")

    # P5: q_tab & A0 monotonicity
    for j in range(tbl.q_tab_n):
        if tbl.q_tab[j] < tbl.q_tab[j + 1]:
            raise RuntimeError("P5 failed: q_tab non-monotone")
    for ic_chk in (0, 50, 150, 300):
        if ic_chk < tbl.nc:
            row = tbl.get_row(ic_chk)
            a0 = row[0]
            for m in range(row[9]):
                if a0[m + 1] < a0[m]:
                    raise RuntimeError("P5 failed: A0 non-monotone")

    return {"P1": True, "P2": True, "P3": True, "P4": True, "P5": True}


def v1_build_table(cert: dict) -> V1ArcTable:
    tcfg = cert.get("table")
    if not isinstance(tcfg, dict):
        raise ValueError("Missing table config")
    r = v1_parse_rat(cert["r"], "r")
    k_rat = v1_parse_rat(cert["K"], "K")
    return V1ArcTable(
        r, k_rat,
        v1_parse_pos_int(tcfg.get("NC"), "table.NC", 10, 50000),
        v1_parse_pos_int(tcfg.get("NT"), "table.NT", 32, 16384),
        v1_parse_pos_int(tcfg.get("NT_NZ"), "table.NT_NZ", 8, 16384),
        v1_parse_rat(tcfg.get("C_MIN"), "table.C_MIN"),
        v1_parse_rat(tcfg.get("DC"), "table.DC"),
        max(65536, v1_parse_pos_int(tcfg.get("Q_TAB_N", 65536), "table.Q_TAB_N", 64, 131072)),
    )


def main() -> int:
    t0_ns = time.perf_counter_ns()
    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "c57b_certificate.json")
    with open(cert_path, "rb") as fh:
        raw = fh.read()
    cert_sha = hashlib.sha256(raw).hexdigest()
    cert = json.loads(raw.decode("utf-8"))

    tbl = v1_build_table(cert)
    stats = v1_verify_certificate(cert, tbl)
    pos = v1_run_positive_controls(
        tbl, tbl.r, tbl.k_rat,
        v1_parse_rat(cert["T0"], "T0"),
        v1_parse_rat(cert["T1"], "T1"),
        v1_parse_rat(cert["T2"], "T2"),
    )
    elapsed_ms = (time.perf_counter_ns() - t0_ns) // 1000000
    payload = {
        "verifier": "V1-Fraction-Binary2p60",
        "schema": cert["schema"],
        "target_L": cert["target_L"],
        "R": cert["R"],
        "cert_sha256": cert_sha,
        "stats": stats,
        "positive_controls": pos,
    }
    canon_sha = hashlib.sha256(json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()
    print(f"V1 PASS | L >= {cert['target_L']} (R >= {cert['R']}) | nodes={stats['nodes']} "
          f"(leaves={stats['leaves']}: d0={stats['d0']} d1={stats['d1']} d2={stats['d2']}, "
          f"prunes={stats['prunes']}) | pairs={stats['pairs_checked']} skip={stats['pairs_skipped_block']} "
          f"| rows={stats['unique_ic_rows']} | pos=5/5 | elapsed_ms={elapsed_ms}")
    print(f"CERT_SHA256={cert_sha}")
    print(f"V1_CANONICAL_SHA256={canon_sha}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
