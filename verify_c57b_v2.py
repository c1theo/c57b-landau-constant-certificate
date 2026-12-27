"""
Zero-float orthogonal pure-integer & decimal fixed-point verifier (V2) for Landau's constant (C_57b).

Algorithmic architecture (V2 - strictly orthogonal to V1):
- Zero fractions, zero math, zero array imports (stdlib: hashlib, json, os, re, sys, time only).
- Raw reduced integer-pair rationals (p, q) implemented from scratch.
- Decimal guard scale DG = 10^26 and working scale D = 10^18 (vs V1 binary 2^84 / 2^60).
- Machin pi formula: pi = 16*atan(1/5) - 4*atan(1/239) (vs V1 Stormer).
- Direct alternating log(1+u) series with (2, 5/4) range reduction into [7/8, 9/8] (vs V1 atanh).
- Direct per-(ic, m) Q(d) radial evaluation in plain Python lists (no q_tab, no array('q')).
- Direct element-wise pair verification across Fourier channels j = 0, 1, 2 (no block aggregation).
- Strictly zero float literals, zero ast.Div ('/'), zero assert, zero shared non-main defs with V1.
- Runnable under: python -B -O -I -S -W error verify_c57b_v2.py <cert.json>
"""

import hashlib
import json
import os
import re
import sys
import time

Z2_D = 1000000000000000000
Z2_DG = 100000000000000000000000000
Z2_G2D = 100000000
Z2_D2 = Z2_D * Z2_D
Z2_DG2 = Z2_DG * Z2_DG

Z2_RAT_RE = re.compile(r"^[+-]?[0-9]+(?:/[1-9][0-9]*)?$")


def z2_cdiv(a: int, b: int) -> int:
    if b <= 0:
        raise ValueError("z2_cdiv: non-positive denominator")
    return -((-a) // b)


def z2_gcd(a: int, b: int) -> int:
    if a < 0:
        a = -a
    if b < 0:
        b = -b
    while b:
        a, b = b, a % b
    return a


def z2_isqrt_lo(n: int) -> int:
    if n < 0:
        raise ValueError("z2_isqrt_lo: negative input")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def z2_isqrt_hi(n: int) -> int:
    r = z2_isqrt_lo(n)
    return r if r * r == n else r + 1


# ---------------------------------------------------------------------------
# Pure Integer-Pair Rational Arithmetic (Zero fractions module)
# ---------------------------------------------------------------------------
def z2_qmake(p: int, q: int = 1) -> tuple[int, int]:
    if q == 0:
        raise ValueError("z2_qmake: zero denominator")
    if q < 0:
        p = -p
        q = -q
    if p == 0:
        return (0, 1)
    g = z2_gcd(p, q)
    return (p // g, q // g)


def z2_qadd(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return z2_qmake(a[0] * b[1] + b[0] * a[1], a[1] * b[1])


def z2_qsub(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return z2_qmake(a[0] * b[1] - b[0] * a[1], a[1] * b[1])


def z2_qmul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return z2_qmake(a[0] * b[0], a[1] * b[1])


def z2_qinv(a: tuple[int, int]) -> tuple[int, int]:
    if a[0] == 0:
        raise ValueError("z2_qinv: division by zero")
    return z2_qmake(a[1], a[0])


def z2_qpow(a: tuple[int, int], n: int) -> tuple[int, int]:
    if n < 0:
        raise ValueError("z2_qpow: negative exponent")
    return (a[0] ** n, a[1] ** n)


def z2_qlt(a: tuple[int, int], b: tuple[int, int]) -> bool:
    return a[0] * b[1] < b[0] * a[1]


def z2_qle(a: tuple[int, int], b: tuple[int, int]) -> bool:
    return a[0] * b[1] <= b[0] * a[1]


def z2_qeq(a: tuple[int, int], b: tuple[int, int]) -> bool:
    return a[0] * b[1] == b[0] * a[1]


def z2_parse_q(val, label: str = "q") -> tuple[int, int]:
    if isinstance(val, bool):
        raise ValueError(f"{label}: boolean forbidden")
    if isinstance(val, int):
        return (val, 1)
    if not isinstance(val, str) or not Z2_RAT_RE.match(val):
        raise ValueError(f"{label}: invalid rational literal {val!r}")
    if "/" in val:
        ps, qs = val.split("/")
        return z2_qmake(int(ps), int(qs))
    return (int(val), 1)


def z2_parse_int(val, label: str, lo: int = 1, hi: int = 1000000) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise ValueError(f"{label}: expected int, got {val!r}")
    if val < lo or val > hi:
        raise ValueError(f"{label}: {val} out of [{lo}, {hi}]")
    return val


def z2_q_to_dg(q: tuple[int, int]) -> tuple[int, int]:
    num = q[0] * Z2_DG
    den = q[1]
    return (num // den, z2_cdiv(num, den))


def z2_q_to_d(q: tuple[int, int]) -> tuple[int, int]:
    num = q[0] * Z2_D
    den = q[1]
    return (num // den, z2_cdiv(num, den))


def z2_dg_to_d_lo(x: int) -> int:
    return x // Z2_G2D


def z2_dg_to_d_hi(x: int) -> int:
    return z2_cdiv(x, Z2_G2D)


# ---------------------------------------------------------------------------
# Orthogonal Decimal Guard-Scale Transcendentals (Machin pi, log(1+u))
# ---------------------------------------------------------------------------
def _z2_atan_unit_dg(m: int) -> tuple[int, int]:
    """Rigorous enclosure of arctan(1/m) at scale DG = 10^26."""
    m2 = m * m
    p_den = m
    lo = 0
    hi = 0
    k = 0
    while True:
        den = (2 * k + 1) * p_den
        t_lo = Z2_DG // den
        t_hi = z2_cdiv(Z2_DG, den)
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
        p_den *= m2
        k += 1


def _z2_machin_pi_dg() -> tuple[int, int]:
    """Machin formula: pi = 16*atan(1/5) - 4*atan(1/239)."""
    a5 = _z2_atan_unit_dg(5)
    a239 = _z2_atan_unit_dg(239)
    lo = 16 * a5[0] - 4 * a239[1]
    hi = 16 * a5[1] - 4 * a239[0]
    return (lo, hi)


Z2_PI_DG = _z2_machin_pi_dg()
Z2_TWO_PI_DG = (2 * Z2_PI_DG[0], 2 * Z2_PI_DG[1])
Z2_HALF_PI_DG = (Z2_PI_DG[0] // 2, z2_cdiv(Z2_PI_DG[1], 2))

Z2_PI_D = (z2_dg_to_d_lo(Z2_PI_DG[0]), z2_dg_to_d_hi(Z2_PI_DG[1]))
Z2_TWO_PI_D = (z2_dg_to_d_lo(Z2_TWO_PI_DG[0]), z2_dg_to_d_hi(Z2_TWO_PI_DG[1]))


def _z2_log1p_rat_dg(p: int, q: int, tol: int = 1) -> tuple[int, int]:
    """
    Direct power series for log(1 + p/q) at scale DG = 10^26 for |p/q| <= 1/4.
    Uses bounded fixed-point running powers at scale DG (zero bigint blowup).
    For p >= 0: alternating series sum_{k>=1} (-1)^(k-1) (p/q)^k / k.
    For p < 0: negative monotonic series -sum_{k>=1} (|p|/q)^k / k with geometric tail.
    """
    if p == 0:
        return (0, 0)
    dg = Z2_DG
    if p > 0:
        num0 = p * dg
        u_lo = num0 // q
        u_hi = -((-num0) // q)
        lo = 0
        hi = 0
        k = 1
        while True:
            t_lo = u_lo // k
            t_hi = -((-u_hi) // k)
            if k & 1 == 1:
                lo += t_lo
                hi += t_hi
            else:
                lo -= t_hi
                hi -= t_lo
            if t_hi <= tol:
                if k & 1 == 1:
                    lo -= t_hi + 2
                else:
                    hi += t_hi + 2
                return (lo, hi)
            u_lo = (u_lo * p) // q
            u_hi = -((-(u_hi * p)) // q)
            k += 1
    else:
        ap = -p
        num0 = ap * dg
        u_lo = num0 // q
        u_hi = -((-num0) // q)
        lo = 0
        hi = 0
        k = 1
        while True:
            t_lo = u_lo // k
            t_hi = -((-u_hi) // k)
            lo += t_lo
            hi += t_hi
            if t_hi <= tol:
                rem = -((-((t_hi + 1) * q)) // (q - ap)) + 2
                hi += rem
                return (-hi, -lo)
            u_lo = (u_lo * ap) // q
            u_hi = -((-(u_hi * ap)) // q)
            k += 1


# Exact identities: (5/4)^3 * (128/125) = 2 -> ln(2) = 3*ln(1+1/4) + ln(1+3/125)
Z2_LN54_DG = _z2_log1p_rat_dg(1, 4)
_Z2_LN128_125_DG = _z2_log1p_rat_dg(3, 125)
Z2_LN2_DG = (
    3 * Z2_LN54_DG[0] + _Z2_LN128_125_DG[0],
    3 * Z2_LN54_DG[1] + _Z2_LN128_125_DG[1],
)


def _z2_build_ln_anchors() -> dict[int, tuple[int, int]]:
    """Exact decimal enclosures of ln(m / 32) for m in [24..48] via direct log(1+u) series."""
    out: dict[int, tuple[int, int]] = {}
    for m in range(24, 49):
        a = m
        b = 32
        k54 = 0
        while 8 * a > 9 * b:
            a *= 4
            b *= 5
            k54 += 1
        while 8 * a < 7 * b:
            a *= 5
            b *= 4
            k54 -= 1
        rl, rh = _z2_log1p_rat_dg(a - b, b, 1)
        if k54 >= 0:
            rl += k54 * Z2_LN54_DG[0]
            rh += k54 * Z2_LN54_DG[1]
        else:
            rl += k54 * Z2_LN54_DG[1]
            rh += k54 * Z2_LN54_DG[0]
        out[m] = (rl, rh)
    return out


Z2_LN_ANCHORS_DG = _z2_build_ln_anchors()


def z2_log_ratio_dg(num: int, den: int, tol: int = 1) -> tuple[int, int]:
    """Rigorous enclosure of log(num/den) at decimal guard scale DG = 10^26."""
    if num <= 0 or den <= 0:
        raise ValueError("z2_log_ratio_dg: non-positive argument")
    k2 = num.bit_length() - den.bit_length()
    if k2 > 0:
        a = num
        b = den << k2
    elif k2 < 0:
        a = num << (-k2)
        b = den
    else:
        a = num
        b = den
    while 2 * a > 3 * b:
        b <<= 1
        k2 += 1
    while 4 * a < 3 * b:
        a <<= 1
        k2 -= 1
    # Now a/b in [3/4, 3/2] = [24/32, 48/32]; anchor at nearest m/32 so |u| <= 1/48
    m = (64 * a + b) // (2 * b)
    if m < 24:
        m = 24
    elif m > 48:
        m = 48
    anc_l, anc_h = Z2_LN_ANCHORS_DG[m]
    rl, rh = _z2_log1p_rat_dg(32 * a - m * b, m * b, tol)
    rl += anc_l
    rh += anc_h
    if k2 >= 0:
        rl += k2 * Z2_LN2_DG[0]
        rh += k2 * Z2_LN2_DG[1]
    else:
        rl += k2 * Z2_LN2_DG[1]
        rh += k2 * Z2_LN2_DG[0]
    return (rl, rh)


def _z2_sincos_reduced_dg(x: int) -> tuple[int, int, int, int]:
    """Direct Taylor enclosure of (sin, cos) for |x| <= pi/4 + eps at scale DG = 10^26."""
    ax = -x if x < 0 else x
    dg = Z2_DG
    xx = x * x
    x2_lo = xx // dg
    x2_hi = -((-xx) // dg)

    # Cosine up to x^22/22!
    c_lo = dg
    c_hi = dg
    t_lo = dg
    t_hi = dg
    for m in range(1, 12):
        fac = (2 * m - 1) * (2 * m)
        den = fac * dg
        t_lo = (t_lo * x2_lo) // den
        t_hi = -((-(t_hi * x2_hi)) // den)
        if m & 1 == 1:
            c_lo -= t_hi
            c_hi -= t_lo
        else:
            c_lo += t_lo
            c_hi += t_hi
        if t_hi <= 2:
            break
    rem_c = -((-(t_hi * x2_hi)) // (23 * 24 * dg)) + 4
    c_lo -= rem_c
    c_hi += rem_c

    # Sine up to x^23/23!
    s_lo = ax
    s_hi = ax
    t_lo = ax
    t_hi = ax
    for m in range(1, 12):
        fac = (2 * m) * (2 * m + 1)
        den = fac * dg
        t_lo = (t_lo * x2_lo) // den
        t_hi = -((-(t_hi * x2_hi)) // den)
        if m & 1 == 1:
            s_lo -= t_hi
            s_hi -= t_lo
        else:
            s_lo += t_lo
            s_hi += t_hi
        if t_hi <= 2:
            break
    rem_s = -((-(t_hi * x2_hi)) // (24 * 25 * dg)) + 4
    s_lo -= rem_s
    s_hi += rem_s

    if x < 0:
        s_lo, s_hi = -s_hi, -s_lo
    if s_lo < -dg:
        s_lo = -dg
    if s_hi > dg:
        s_hi = dg
    if c_lo < -dg:
        c_lo = -dg
    if c_hi > dg:
        c_hi = dg
    return (s_lo, s_hi, c_lo, c_hi)


def z2_sincos_pt_dg(x: int) -> tuple[int, int, int, int]:
    hmid = (Z2_HALF_PI_DG[0] + Z2_HALF_PI_DG[1]) // 2
    if x >= 0:
        q = (x + hmid // 2) // hmid
    else:
        q = -(((-x) + hmid // 2) // hmid)
    if q >= 0:
        rl = x - q * Z2_HALF_PI_DG[1]
        rh = x - q * Z2_HALF_PI_DG[0]
    else:
        rl = x - q * Z2_HALF_PI_DG[0]
        rh = x - q * Z2_HALF_PI_DG[1]
    s0l, s0h, c0l, c0h = _z2_sincos_reduced_dg(rl)
    dr = rh - rl
    if dr > 0:
        sl = s0l - dr
        sh = s0h + dr
        cl = c0l - dr
        ch = c0h + dr
    else:
        sl, sh, cl, ch = s0l, s0h, c0l, c0h
    quad = q & 3
    if quad == 0:
        res = (sl, sh, cl, ch)
    elif quad == 1:
        res = (cl, ch, -sh, -sl)
    elif quad == 2:
        res = (-sh, -sl, -ch, -cl)
    else:
        res = (-ch, -cl, sl, sh)
    return (
        -Z2_DG if res[0] < -Z2_DG else res[0],
        Z2_DG if res[1] > Z2_DG else res[1],
        -Z2_DG if res[2] < -Z2_DG else res[2],
        Z2_DG if res[3] > Z2_DG else res[3],
    )


def z2_sincos_iv_dg(a: int, b: int) -> tuple[int, int, int, int]:
    if a > b:
        raise ValueError("z2_sincos_iv_dg: inverted interval")
    if b - a >= Z2_TWO_PI_DG[0]:
        return (-Z2_DG, Z2_DG, -Z2_DG, Z2_DG)
    s0l, s0h, c0l, c0h = z2_sincos_pt_dg(a)
    if a == b:
        return (s0l, s0h, c0l, c0h)
    s1l, s1h, c1l, c1h = z2_sincos_pt_dg(b)
    sl = s0l if s0l < s1l else s1l
    sh = s0h if s0h > s1h else s1h
    cl = c0l if c0l < c1l else c1l
    ch = c0h if c0h > c1h else c1h

    hlo, hhi = Z2_HALF_PI_DG
    m_min = (a // hhi) - 1 if a >= 0 else -(((-a) // hlo) + 2)
    m_max = (b // hlo) + 1 if b >= 0 else -(((-b) // hhi) - 1)
    for m in range(m_min, m_max + 1):
        plo = m * hlo if m >= 0 else m * hhi
        phi = m * hhi if m >= 0 else m * hlo
        if phi >= a and plo <= b:
            r4 = m & 3
            if r4 == 0:
                ch = Z2_DG
            elif r4 == 1:
                sh = Z2_DG
            elif r4 == 2:
                cl = -Z2_DG
            else:
                sl = -Z2_DG
    return (sl, sh, cl, ch)


def z2_sincos_iv_d(a_d: int, b_d: int) -> tuple[int, int, int, int]:
    sl, sh, cl, ch = z2_sincos_iv_dg(a_d * Z2_G2D, b_d * Z2_G2D)
    return (z2_dg_to_d_lo(sl), z2_dg_to_d_hi(sh), z2_dg_to_d_lo(cl), z2_dg_to_d_hi(ch))


def z2_q_lo_dg(d_dg: int, kn: int, kd: int, tol: int = 1) -> int:
    if d_dg >= Z2_DG:
        return 0
    ldl, ldh = z2_log_ratio_dg(d_dg, Z2_DG, tol)
    h_lo = (d_dg * (Z2_DG - ldh)) // Z2_DG
    h_hi = -((-(d_dg * (Z2_DG - ldl))) // Z2_DG)
    if h_hi >= Z2_DG or h_lo <= 0:
        return 0
    lh_hi = z2_log_ratio_dg(h_hi, Z2_DG, tol)[1]
    inv_h2_hi = -((-(Z2_DG * Z2_DG2)) // (h_lo * h_lo))
    pen_hi = -((-(kn * (inv_h2_hi - Z2_DG))) // kd)
    v = -lh_hi - pen_hi
    return v if v > 0 else 0


def z2_q_hi_dg(d_lo_dg: int, d_hi_dg: int, kn: int, kd: int) -> int:
    if d_lo_dg >= Z2_DG:
        return 0
    ldl, ldh = z2_log_ratio_dg(d_lo_dg, Z2_DG)
    h_lo = (d_lo_dg * (Z2_DG - ldh)) // Z2_DG
    if d_hi_dg >= Z2_DG:
        h_hi = Z2_DG
    else:
        ld2l, _ = z2_log_ratio_dg(d_hi_dg, Z2_DG)
        h_hi = z2_cdiv(d_hi_dg * (Z2_DG - ld2l), Z2_DG)
        if h_hi > Z2_DG:
            h_hi = Z2_DG
    lh_lo = z2_log_ratio_dg(h_lo, Z2_DG)[0]
    inv_h2_lo = (Z2_DG * Z2_DG2) // (h_hi * h_hi)
    pen_lo = (kn * (inv_h2_lo - Z2_DG)) // kd
    v = -lh_lo - pen_lo
    return v if v > 0 else 0


# ---------------------------------------------------------------------------
# Layer 1A: Pure Integer-Pair Lemma 1 Verification
# ---------------------------------------------------------------------------
def z2_check_lemma1(cert: dict) -> tuple:
    rq = z2_parse_q(cert["r"], "r")
    mk = z2_parse_int(cert["M_K"], "M_K", 1, 1000)
    kq = z2_parse_q(cert["K"], "K")
    t0q = z2_parse_q(cert["T0"], "T0")
    t1q = z2_parse_q(cert["T1"], "T1")
    t2q = z2_parse_q(cert["T2"], "T2")

    q0 = (0, 1)
    q1 = (1, 1)
    if not (z2_qlt(q0, rq) and z2_qlt(rq, q1)):
        raise ValueError("Lemma 1: r out of (0, 1)")
    r2 = z2_qmul(rq, rq)
    if not z2_qeq(kq, z2_qmul(r2, (1, 4 * mk))):
        raise ValueError("Lemma 1: K != r^2 / (4*M_K)")
    if mk > 35:
        raise ValueError("Lemma 1: M_K > 35 violates tail cancellation")

    dmin = z2_qsub(q1, rq)
    dlo, dhi = z2_q_to_dg(dmin)
    _, ld_hi = z2_log_ratio_dg(dmin[0], dmin[1])
    hmin_lo = (dlo * (Z2_DG - ld_hi)) // Z2_DG
    if not (2 * kq[0] * Z2_DG2 < kq[1] * hmin_lo * hmin_lo):
        raise ValueError("Lemma 1: chi < 1 FAILED")

    omr2 = z2_qsub(q1, r2)
    xstar = z2_qmake(2 * omr2[1], omr2[0])
    lx_lo, _ = z2_log_ratio_dg(xstar[0], xstar[1])
    penx = z2_qmul(kq, z2_qsub(z2_qmul(xstar, xstar), q1))
    fx_lo = lx_lo - z2_cdiv(penx[0] * Z2_DG, penx[1])
    qmin_hi = z2_q_hi_dg(dlo, dhi, kq[0], kq[1])
    if not (fx_lo > qmin_hi):
        raise ValueError("Lemma 1: F(2/(1-r^2)) > Q(1-r) FAILED")

    specs = cert.get("l_specs")
    if not isinstance(specs, list) or len(specs) != 3:
        raise ValueError("Lemma 1: invalid l_specs")
    lmap = {2: q1}
    for row in specs:
        if not isinstance(row, list) or len(row) != 3:
            raise ValueError("Lemma 1: malformed l_spec row")
        n = z2_parse_int(row[0], "l_spec.n", 3, 5)
        sq = z2_parse_q(row[1], f"l_spec.s_{n}")
        bq = z2_parse_q(row[2], f"l_spec.b_{n}")
        if not (z2_qlt(q0, sq) and z2_qlt(sq, q1)) or z2_qle(bq, q0):
            raise ValueError(f"Lemma 1: invalid s_{n}/b_{n}")
        oms2 = z2_qsub(q1, z2_qmul(sq, sq))
        ll_lo, _ = z2_log_ratio_dg(oms2[0], oms2[1])
        lhs_hi = -2 * ll_lo
        rhs_q = z2_qmul(bq, z2_qpow(sq, n))
        rhs_lo = (rhs_q[0] * Z2_DG) // rhs_q[1]
        if not (lhs_hi < rhs_lo):
            raise ValueError(f"Lemma 1: |l_{n}| bound FAILED")
        lmap[n] = bq
    if set(lmap.keys()) != {2, 3, 4, 5}:
        raise ValueError("Lemma 1: missing n in {3, 4, 5}")

    l2, l3, l4, l5 = lmap[2], lmap[3], lmap[4], lmap[5]
    c3 = z2_qmul(l2, (1, 24))
    c4 = z2_qmul(l3, (1, 64))
    c5 = z2_qadd(z2_qmul((7, 960), z2_qmul(l2, l2)), z2_qmul(l4, (1, 160)))
    c6 = z2_qadd(z2_qmul((5, 768), z2_qmul(l2, l3)), z2_qmul(l5, (1, 384)))
    poly = [q0, (1, 2), q0, c3, c4, c5, c6]

    def qpoly_mul(pa: list, pb: list) -> list:
        res = [q0] * 7
        for i in range(7):
            for j in range(7 - i):
                res[i + j] = z2_qadd(res[i + j], z2_qmul(pa[i], pb[j]))
        return res

    pows = [None, poly]
    for _ in range(3):
        pows.append(qpoly_mul(pows[-1], poly))

    xq = z2_qmul(r2, (1, 4))
    uq = z2_qsub(q1, xq)
    iu = z2_qinv(uq)
    iu2 = z2_qmul(iu, iu)
    iu3 = z2_qmul(iu2, iu)
    sq_val = z2_qsub(
        z2_qmul(xq, iu),
        z2_qmul(
            (1, mk),
            z2_qadd(
                z2_qmul(z2_qmul(xq, z2_qadd(q1, xq)), iu3),
                z2_qmul((2, 1), z2_qmul(xq, iu2)),
            ),
        ),
    )
    if z2_qle(sq_val, q0):
        raise ValueError("Lemma 1: S <= 0")

    e0 = q0
    for k in range(1, 5):
        for n in range(k + 2, 7):
            dc = z2_qsub(q1, (n * n, mk))
            if z2_qlt(q0, dc):
                term = z2_qmul(dc, z2_qmul((1, k), z2_qmul(z2_qpow(rq, 2 * n), z2_qmul(pows[k][n], pows[k][n]))))
                e0 = z2_qadd(e0, term)

    ej = {}
    for j in (1, 2):
        acc = q0
        for k in range(1, 5):
            for n in range(k + 2, 7):
                dc = z2_qsub(q1, (n * n, mk))
                if n + j >= 7:
                    diff = mk - n * (n + j)
                    if diff < 0:
                        diff = -diff
                    dc = z2_qadd(dc, (diff, 2 * mk))
                if z2_qlt(q0, dc):
                    term = z2_qmul(dc, z2_qmul((1, k), z2_qmul(z2_qpow(rq, 2 * n), z2_qmul(pows[k][n], pows[k][n]))))
                    acc = z2_qadd(acc, term)
            for n in range(k + 2, 7 - j):
                diff = mk - n * (n + j)
                if diff < 0:
                    diff = -diff
                term = z2_qmul(
                    (diff, mk),
                    z2_qmul((1, k), z2_qmul(z2_qpow(rq, 2 * n + j), z2_qmul(pows[k][n], pows[k][n + j]))),
                )
                acc = z2_qadd(acc, term)
        ej[j] = acc

    lu_lo, _ = z2_log_ratio_dg(uq[0], uq[1])
    bpen = z2_qmul(kq, z2_qsub(iu2, q1))
    b_hi = -lu_lo - ((bpen[0] * Z2_DG) // bpen[1])

    t2_add = z2_qadd(z2_qadd(z2_qmul(r2, (1, 8)), z2_qmul(z2_qmul(r2, sq_val), (1, 12))), ej[2])
    for name, addq, tq in (("T0", e0, t0q), ("T1", ej[1], t1q), ("T2", t2_add, t2q)):
        add_hi = z2_cdiv(addq[0] * Z2_DG, addq[1])
        sum_hi = b_hi + add_hi
        if not (2 * Z2_PI_DG[1] * sum_hi * tq[1] < tq[0] * Z2_DG2):
            raise ValueError(f"Lemma 1: 2*pi*(B + ...) < {name} FAILED")

    return (rq, kq, t0q, t1q, t2q)


# ---------------------------------------------------------------------------
# Orthogonal Direct Radial Table (Decimal Scale D = 10^18, No q_tab/array)
# ---------------------------------------------------------------------------
Z2_ZERO9 = (0, 0, 0, 0, 0, 0, 0, 0, 0)


class Z2RadialTable:
    def __init__(self, rq: tuple[int, int], kq: tuple[int, int], nc: int, nt: int, nt_nz: int,
                 cmin_q: tuple[int, int], dc_q: tuple[int, int]):
        if nt_nz > nt or z2_qlt(cmin_q, (1, 1)) or z2_qle(dc_q, (0, 1)):
            raise ValueError("Z2RadialTable: invalid parameters")
        self.rq = rq
        self.kq = kq
        self.nc = nc
        self.nt = nt
        self.nt_nz = nt_nz
        self.cmin_q = cmin_q
        self.dc_q = dc_q
        self.dt_dg = (Z2_PI_DG[0] // nt, z2_cdiv(Z2_PI_DG[1], nt))
        self.dt_d = (z2_dg_to_d_lo(self.dt_dg[0]), z2_dg_to_d_hi(self.dt_dg[1]))

        self.cos_tb_lo_dg = [0] * nt_nz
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
        dtl, dth = self.dt_dg
        for m in range(nt_nz + 1):
            tl = m * dtl
            th = m * dth
            sl, sh, cl, ch = z2_sincos_iv_dg(tl, th)
            s1l[m] = sl
            s1h[m] = sh
            c1l[m] = cl
            c1h[m] = ch
            sl2, sh2, cl2, ch2 = z2_sincos_iv_dg(2 * tl, 2 * th)
            s2l[m] = sl2
            s2h[m] = sh2
            c2l[m] = cl2
            c2h[m] = ch2

        for m in range(nt_nz):
            self.cos_tb_lo_dg[m] = c1l[m + 1]
            self.ic1_lo[m] = z2_dg_to_d_lo(s1l[m + 1] - s1h[m])
            self.ic1_hi[m] = z2_dg_to_d_hi(s1h[m + 1] - s1l[m])
            self.is1_lo[m] = z2_dg_to_d_lo(c1l[m] - c1h[m + 1])
            self.is1_hi[m] = z2_dg_to_d_hi(c1h[m] - c1l[m + 1])
            self.ic2_lo[m] = z2_dg_to_d_lo((s2l[m + 1] - s2h[m]) // 2)
            self.ic2_hi[m] = z2_dg_to_d_hi(z2_cdiv(s2h[m + 1] - s2l[m], 2))
            self.is2_lo[m] = z2_dg_to_d_lo((c2l[m] - c2h[m + 1]) // 2)
            self.is2_hi[m] = z2_dg_to_d_hi(z2_cdiv(c2h[m] - c2l[m + 1], 2))

        self.cache: list = [None] * nc
        self.unique_rows = 0
        self.r_d = z2_q_to_d(rq)[0]
        # 4096-entry decimal integer cosine LUT on [0, pi] for Voronoi cut placement
        ln = 4096
        clut = [0] * (ln + 1)
        for idx in range(ln + 1):
            ang_dg = (idx * Z2_PI_DG[0]) // ln
            _, _, cl_dg, ch_dg = z2_sincos_pt_dg(ang_dg)
            clut[idx] = z2_dg_to_d_lo((cl_dg + ch_dg) // 2)
        self.clut = clut
        self.clut_n = ln
        self.sc_memo: dict = {}

    def locate_row(self, c_hi_d: int) -> int:
        cm_n, cm_d = self.cmin_q
        dc_n, dc_d = self.dc_q
        diff_n = c_hi_d * cm_d - cm_n * Z2_D
        if diff_n <= 0:
            return 0
        ic = z2_cdiv(diff_n * dc_d, cm_d * Z2_D * dc_n)
        if ic < 0:
            raise ValueError("Z2RadialTable: negative row index")
        if ic >= self.nc:
            return -1
        if (cm_n * dc_d + ic * cm_d * dc_n) * Z2_D < c_hi_d * cm_d * dc_d:
            raise ValueError("Z2RadialTable: dominance invariant violated")
        return ic

    def fetch_row(self, ic: int) -> tuple:
        if ic < 0 or ic >= self.nc:
            raise ValueError(f"Z2RadialTable: ic={ic} out of range")
        row = self.cache[ic]
        if row is not None:
            return row
        self.unique_rows += 1
        cf = z2_qadd(self.cmin_q, z2_qmul((ic, 1), self.dc_q))
        rf = self.rq
        c2r2 = z2_qadd(z2_qmul(cf, cf), z2_qmul(rf, rf))
        twocr = z2_qmul((2, 1), z2_qmul(cf, rf))
        c2r2_hi_dg = z2_cdiv(c2r2[0] * Z2_DG, c2r2[1])
        twocr_lo_dg = (twocr[0] * Z2_DG) // twocr[1]
        twocr_hi_dg = z2_cdiv(twocr[0] * Z2_DG, twocr[1])
        kn, kd = self.kq
        dt_lo = self.dt_d[0]

        a0 = [0]
        ac1l = [0]
        ac1h = [0]
        as1l = [0]
        as1h = [0]
        ac2l = [0]
        ac2h = [0]
        as2l = [0]
        as2h = [0]

        for m in range(self.nt_nz):
            ctb = self.cos_tb_lo_dg[m]
            sub_lo = ((twocr_lo_dg if ctb >= 0 else twocr_hi_dg) * ctb) // Z2_DG
            d2_hi_dg = c2r2_hi_dg - sub_lo
            if d2_hi_dg >= Z2_DG:
                break
            d_hi_dg = z2_isqrt_hi(d2_hi_dg * Z2_DG)
            if d_hi_dg >= Z2_DG:
                q_d = 0
            else:
                q_dg = z2_q_lo_dg(d_hi_dg, kn, kd, 100000)
                q_d = q_dg // Z2_G2D
            if q_d <= 0:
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
                a0.append(a0[-1] + (q_d * dt_lo) // Z2_D)
                ac1l.append(ac1l[-1] + (q_d * self.ic1_lo[m]) // Z2_D)
                ac1h.append(ac1h[-1] + z2_cdiv(q_d * self.ic1_hi[m], Z2_D))
                as1l.append(as1l[-1] + (q_d * self.is1_lo[m]) // Z2_D)
                as1h.append(as1h[-1] + z2_cdiv(q_d * self.is1_hi[m], Z2_D))
                ac2l.append(ac2l[-1] + (q_d * self.ic2_lo[m]) // Z2_D)
                ac2h.append(ac2h[-1] + z2_cdiv(q_d * self.ic2_hi[m], Z2_D))
                as2l.append(as2l[-1] + (q_d * self.is2_lo[m]) // Z2_D)
                as2h.append(as2h[-1] + z2_cdiv(q_d * self.is2_hi[m], Z2_D))

        row = (a0, ac1l, ac1h, as1l, as1h, ac2l, ac2h, as2l, as2h, len(a0) - 1)
        self.cache[ic] = row
        return row


# ---------------------------------------------------------------------------
# Layer 1B: Decimal Interval Geometry & Direct Sector Tree Evaluation
# ---------------------------------------------------------------------------
def z2_imul_d(al: int, ah: int, bl: int, bh: int) -> tuple[int, int]:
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
    return (lo // Z2_D, z2_cdiv(hi, Z2_D))


def z2_abs_lo(lo: int, hi: int) -> int:
    if lo > 0:
        return lo
    if hi < 0:
        return -hi
    return 0


def z2_eval_arc(tbl: Z2RadialTable, c_hi_d: int, phi_lo_d: int, phi_hi_d: int,
                ell_lo_d: int, ee_lo_d: int) -> tuple:
    ic = tbl.locate_row(c_hi_d)
    if ic < 0:
        return Z2_ZERO9
    a0, ac1l, ac1h, as1l, as1h, ac2l, ac2h, as2l, as2h, m_stop = tbl.fetch_row(ic)
    dt_hi = tbl.dt_d[1]
    kl = ell_lo_d // dt_hi if ell_lo_d > 0 else 0
    if kl > m_stop:
        kl = m_stop
    ke = ee_lo_d // dt_hi if ee_lo_d > 0 else 0
    if ke > m_stop:
        ke = m_stop
    if kl == 0 and ke == 0:
        return Z2_ZERO9

    s0 = a0[kl] + a0[ke]
    c1l = ac1l[kl] + ac1l[ke]
    c1h = ac1h[kl] + ac1h[ke]
    s1l = as1l[ke] - as1h[kl]
    s1h = as1h[ke] - as1l[kl]
    c2l = ac2l[kl] + ac2l[ke]
    c2h = ac2h[kl] + ac2h[ke]
    s2l = as2l[ke] - as2h[kl]
    s2h = as2h[ke] - as2l[kl]

    skey = (phi_lo_d, phi_hi_d)
    sval = tbl.sc_memo.get(skey)
    if sval is None:
        if len(tbl.sc_memo) >= 16384:
            tbl.sc_memo.clear()
        sn1l, sn1h, cs1l, cs1h = z2_sincos_iv_d(phi_lo_d, phi_hi_d)
        sn2l, sn2h, cs2l, cs2h = z2_sincos_iv_d(2 * phi_lo_d, 2 * phi_hi_d)
        sval = (sn1l, sn1h, cs1l, cs1h, sn2l, sn2h, cs2l, cs2h)
        tbl.sc_memo[skey] = sval
    sn1l, sn1h, cs1l, cs1h, sn2l, sn2h, cs2l, cs2h = sval

    p1l, p1h = z2_imul_d(c1l, c1h, cs1l, cs1h)
    p2l, p2h = z2_imul_d(-s1h, -s1l, sn1l, sn1h)
    q1l, q1h = z2_imul_d(c1l, c1h, sn1l, sn1h)
    q2l, q2h = z2_imul_d(s1l, s1h, cs1l, cs1h)

    r1l, r1h = z2_imul_d(c2l, c2h, cs2l, cs2h)
    r2l, r2h = z2_imul_d(-s2h, -s2l, sn2l, sn2h)
    w1l, w1h = z2_imul_d(c2l, c2h, sn2l, sn2h)
    w2l, w2h = z2_imul_d(s2l, s2h, cs2l, cs2h)

    return (
        s0,
        p1l + p2l, p1h + p2h,
        q1l + q2l, q1h + q2h,
        r1l + r2l, r1h + r2h,
        w1l + w2l, w1h + w2h,
    )


def z2_bmax_hi_d(r_cap_q: tuple[int, int], a0_q: tuple[int, int], d0_q: tuple[int, int]) -> int:
    d0_lo, d0_hi = z2_q_to_dg(d0_q)
    sl_dg, _, cl_dg, _ = z2_sincos_iv_dg(d0_lo, d0_hi)
    sin_lo = z2_dg_to_d_lo(sl_dg)
    cos_lo = z2_dg_to_d_lo(cl_dg)
    if sin_lo < 0 or cos_lo < 0:
        raise ValueError("z2_bmax_hi_d: delta0 out of (0, pi/2)")
    r_hi = z2_q_to_d(r_cap_q)[1]
    a0_lo = z2_q_to_d(a0_q)[0]
    asin_lo = (a0_lo * sin_lo) // Z2_D
    disc_hi = r_hi * r_hi - asin_lo * asin_lo
    if disc_hi < 0:
        raise ValueError("z2_bmax_hi_d: negative discriminant")
    root_hi = z2_isqrt_hi(disc_hi)
    acos_lo = (a0_lo * cos_lo) // Z2_D
    return r_hi + root_hi - acos_lo


def z2_hits_cone(p0_lo: int, p1_hi: int, h0_lo: int, h1_hi: int, d0_hi: int) -> bool:
    clo = -h1_hi - d0_hi
    chi = -h0_lo + d0_hi
    for sh in (-1, 0, 1):
        if sh >= 0:
            a = p0_lo + sh * Z2_TWO_PI_D[0]
            b = p1_hi + sh * Z2_TWO_PI_D[1]
        else:
            a = p0_lo + sh * Z2_TWO_PI_D[1]
            b = p1_hi + sh * Z2_TWO_PI_D[0]
        if b >= clo and a <= chi:
            return True
    return False


def z2_disk_radius_hi(yx_lo: int, yx_hi: int, yy_lo: int, yy_hi: int,
                      y2_lo: int, y2_hi: int, r_hi_d: int,
                      p0_lo: int, p0_hi: int, p1_lo: int, p1_hi: int) -> int:
    if p1_hi - p0_lo >= Z2_PI_D[0]:
        return z2_isqrt_hi(y2_hi) + r_hi_d
    s0l, s0h, c0l, c0h = z2_sincos_iv_d(p0_lo, p0_hi)
    s1l, s1h, c1l, c1h = z2_sincos_iv_d(p1_lo, p1_hi)

    _, cr0a = z2_imul_d(c0l, c0h, yy_lo, yy_hi)
    cr0b, _ = z2_imul_d(s0l, s0h, yx_lo, yx_hi)
    cr0_hi = cr0a - cr0b

    _, cr1a = z2_imul_d(yx_lo, yx_hi, s1l, s1h)
    cr1b, _ = z2_imul_d(yy_lo, yy_hi, c1l, c1h)
    cr1_hi = cr1a - cr1b

    if cr0_hi >= 0 and cr1_hi >= 0:
        return z2_isqrt_hi(y2_hi) + r_hi_d

    _, t0a = z2_imul_d(yx_lo, yx_hi, c0l, c0h)
    _, t0b = z2_imul_d(yy_lo, yy_hi, s0l, s0h)
    t0_hi = t0a + t0b

    _, t1a = z2_imul_d(yx_lo, yx_hi, c1l, c1h)
    _, t1b = z2_imul_d(yy_lo, yy_hi, s1l, s1h)
    t1_hi = t1a + t1b

    t_hi = t0_hi if t0_hi >= t1_hi else t1_hi
    disc_hi = r_hi_d * r_hi_d - y2_lo + t_hi * t_hi
    if disc_hi < 0:
        disc_hi = 0
    return t_hi + z2_isqrt_hi(disc_hi)


def z2_assert_arc_empty(yx_lo: int, yx_hi: int, yy_lo: int, yy_hi: int,
                        y2_lo: int, y2_hi: int, r_hi_d: int,
                        a_lo: int, a_hi: int,
                        h0_lo: int, h1_hi: int, a0_lo: int, b_eff_lo: int, d0_hi: int) -> None:
    if a_hi <= a_lo:
        return
    step_lim = Z2_D + (Z2_D // 4)
    span = a_hi - a_lo
    n_sub = (span // step_lim) + 1
    if n_sub < 1:
        n_sub = 1
    pts = [a_lo, a_hi]
    for i in range(1, n_sub):
        pts.append(a_lo + (span * i) // n_sub)
    for c_ang in (-h1_hi - d0_hi, -h0_lo + d0_hi):
        for sh in (-1, 0, 1, 2):
            v = c_ang + sh * (Z2_TWO_PI_D[0] if sh >= 0 else Z2_TWO_PI_D[1])
            if a_lo < v < a_hi:
                pts.append(v)
    pts.sort()
    for i in range(len(pts) - 1):
        p0 = pts[i]
        p1 = pts[i + 1]
        if p1 <= p0:
            continue
        rmin = a0_lo if z2_hits_cone(p0, p1, h0_lo, h1_hi, d0_hi) else b_eff_lo
        chi = z2_disk_radius_hi(yx_lo, yx_hi, yy_lo, yy_hi, y2_lo, y2_hi, r_hi_d, p0, p0, p1, p1)
        if not (chi <= rmin):
            raise ValueError("Z2 arc emptiness FAILED: complement arc not empty")


def z2_voronoi_cut(tbl: Z2RadialTable, c_l: int, th_l: int, c_r: int, th_r: int, lo_d: int, hi_d: int) -> int:
    """Pure decimal-integer 6-step Voronoi bisection cut in [lo_d, hi_d]."""
    if lo_d >= hi_d:
        return lo_d
    clut = tbl.clut
    ln = tbl.clut_n
    pi_d = Z2_PI_D[0]
    tp_d = Z2_TWO_PI_D[0]
    cl2 = (c_l * c_l) // Z2_D
    cr2 = (c_r * c_r) // Z2_D
    twor_l = (2 * tbl.r_d * c_l) // Z2_D
    twor_r = (2 * tbl.r_d * c_r) // Z2_D

    dl = lo_d - th_l
    if dl < 0:
        dl = -dl
    if dl >= tp_d:
        dl %= tp_d
    if dl > pi_d:
        dl = tp_d - dl
        if dl < 0:
            dl = 0
    il = (dl * ln) // pi_d
    dr = lo_d - th_r
    if dr < 0:
        dr = -dr
    if dr >= tp_d:
        dr %= tp_d
    if dr > pi_d:
        dr = tp_d - dr
        if dr < 0:
            dr = 0
    ir = (dr * ln) // pi_d
    if (cl2 - (twor_l * clut[ln if il > ln else il]) // Z2_D) - (cr2 - (twor_r * clut[ln if ir > ln else ir]) // Z2_D) >= 0:
        return lo_d

    dl = hi_d - th_l
    if dl < 0:
        dl = -dl
    if dl >= tp_d:
        dl %= tp_d
    if dl > pi_d:
        dl = tp_d - dl
        if dl < 0:
            dl = 0
    il = (dl * ln) // pi_d
    dr = hi_d - th_r
    if dr < 0:
        dr = -dr
    if dr >= tp_d:
        dr %= tp_d
    if dr > pi_d:
        dr = tp_d - dr
        if dr < 0:
            dr = 0
    ir = (dr * ln) // pi_d
    if (cl2 - (twor_l * clut[ln if il > ln else il]) // Z2_D) - (cr2 - (twor_r * clut[ln if ir > ln else ir]) // Z2_D) <= 0:
        return hi_d

    a = lo_d
    b = hi_d
    for _ in range(6):
        mid = (a + b) // 2
        dl = mid - th_l
        if dl < 0:
            dl = -dl
        if dl >= tp_d:
            dl %= tp_d
        if dl > pi_d:
            dl = tp_d - dl
            if dl < 0:
                dl = 0
        il = (dl * ln) // pi_d
        dr = mid - th_r
        if dr < 0:
            dr = -dr
        if dr >= tp_d:
            dr %= tp_d
        if dr > pi_d:
            dr = tp_d - dr
            if dr < 0:
                dr = 0
        ir = (dr * ln) // pi_d
        if (cl2 - (twor_l * clut[ln if il > ln else il]) // Z2_D) - (cr2 - (twor_r * clut[ln if ir > ln else ir]) // Z2_D) < 0:
            a = mid
        else:
            b = mid
    return (a + b) // 2


def z2_score_subset(tbl: Z2RadialTable, sec_lo: int, sec_hi: int,
                    left_lo: int, left_hi: int, left_c: int,
                    right_lo: int, right_hi: int, right_c: int,
                    sub: list) -> tuple:
    m = len(sub)
    cuts = [0] * (m + 1)
    lmid = (left_lo + left_hi) // 2
    rmid = (right_lo + right_hi) // 2
    for i in range(m + 1):
        phi_prev = sec_lo if i == 0 else sub[i - 1][1]
        phi_next = sec_hi if i == m else sub[i][0]
        cl = left_c if i == 0 else sub[i - 1][2]
        cr = right_c if i == m else sub[i][2]
        th_l = lmid if i == 0 else ((sub[i - 1][0] + sub[i - 1][1]) // 2)
        th_r = rmid if i == m else ((sub[i][0] + sub[i][1]) // 2)
        cuts[i] = z2_voronoi_cut(tbl, cl, th_l, cr, th_r, phi_prev, phi_next)

    ee0 = cuts[0] - sec_lo if cuts[0] > sec_lo else 0
    v = z2_eval_arc(tbl, left_c, left_lo, left_hi, 0, ee0)
    s0, c1l, c1h, s1l, s1h, c2l, c2h, s2l, s2h = v
    for i in range(m):
        pt_lo, pt_hi, pt_c = sub[i]
        ell = pt_lo - cuts[i] if pt_lo > cuts[i] else 0
        ee = cuts[i + 1] - pt_hi if cuts[i + 1] > pt_hi else 0
        vi = z2_eval_arc(tbl, pt_c, pt_lo, pt_hi, ell, ee)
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
    vr = z2_eval_arc(tbl, right_c, right_lo, right_hi, ell_r, 0)
    return (
        s0 + vr[0],
        c1l + vr[1], c1h + vr[2],
        s1l + vr[3], s1h + vr[4],
        c2l + vr[5], c2h + vr[6],
        s2l + vr[7], s2h + vr[8],
    )


def z2_eval_leaf(tbl: Z2RadialTable, ctx: tuple, known: list, base_vec: tuple | None = None) -> tuple:
    sec_lo, sec_hi, left_lo, left_hi, left_c, right_lo, right_hi, right_c = ctx
    if sec_lo >= sec_hi:
        return Z2_ZERO9

    inner = []
    for p0_lo, p1_hi, c_hi in known:
        if tbl.locate_row(c_hi) < 0:
            continue
        for sh in (0, 1, -1):
            if sh == 0:
                a = p0_lo
                b = p1_hi
            elif sh == 1:
                a = p0_lo + Z2_TWO_PI_D[0]
                b = p1_hi + Z2_TWO_PI_D[1]
            else:
                a = p0_lo - Z2_TWO_PI_D[1]
                b = p1_hi - Z2_TWO_PI_D[0]
            if a >= sec_lo and b <= sec_hi:
                inner.append((a, b, c_hi))
                break

    inner.sort(key=lambda t: (t[0], t[2]))
    clean = []
    for pt in inner:
        if not clean:
            clean.append(pt)
        elif pt[0] >= clean[-1][1]:
            clean.append(pt)
        elif pt[2] < clean[-1][2]:
            if len(clean) < 2 or pt[0] >= clean[-2][1]:
                clean[-1] = pt

    best = base_vec if base_vec is not None else z2_score_subset(tbl, sec_lo, sec_hi, left_lo, left_hi, left_c, right_lo, right_hi, right_c, [])
    m = len(clean)
    if m == 0:
        return best
    if m > 4:
        raise ValueError("z2_eval_leaf: sector depth exceeded 4")
    for mask in range(1, 1 << m):
        sub = [clean[i] for i in range(m) if (mask & (1 << i))]
        cand = z2_score_subset(tbl, sec_lo, sec_hi, left_lo, left_hi, left_c, right_lo, right_hi, right_c, sub)
        if cand[0] > best[0]:
            best = cand
    return best


def z2_eval_sector(
    tbl: Z2RadialTable,
    nd: dict,
    ctx: tuple,
    box_d: tuple,
    r_cap_q: tuple[int, int],
    r_hi_d: int,
    known: list,
    depth: int,
    base_vec: tuple | None = None,
) -> list:
    if not isinstance(nd, dict):
        raise ValueError("Sector node must be dict")
    if depth > 4:
        raise ValueError("Sector depth exceeded 4")
    tag = nd.get("t")
    if tag == "0":
        return [z2_eval_leaf(tbl, ctx, known, base_vec)]
    if tag != "D":
        raise ValueError(f"Unknown sector tag {tag!r}")

    sec_lo, sec_hi = ctx[0], ctx[1]
    if sec_lo >= sec_hi:
        return [z2_eval_leaf(tbl, ctx, known, base_vec)]
    if base_vec is None:
        base_vec = z2_score_subset(tbl, ctx[0], ctx[1], ctx[2], ctx[3], ctx[4], ctx[5], ctx[6], ctx[7], [])

    y_arr = nd.get("y")
    th_arr = nd.get("th")
    if not isinstance(y_arr, list) or len(y_arr) != 2:
        raise ValueError("Disk node missing y")
    if not isinstance(th_arr, list) or len(th_arr) != 2:
        raise ValueError("Disk node missing th")
    yx_q = z2_parse_q(y_arr[0], "y[0]")
    yy_q = z2_parse_q(y_arr[1], "y[1]")
    y2_q = z2_qadd(z2_qmul(yx_q, yx_q), z2_qmul(yy_q, yy_q))
    r2_q = z2_qmul(r_cap_q, r_cap_q)
    if not z2_qlt(y2_q, r2_q):
        raise ValueError("Test center violates |y| < R")

    k_bins = z2_parse_int(nd.get("K"), "K", 1, 1024)
    f_edge = z2_parse_int(nd.get("f", 1), "f", 1, 16)
    th0_q = z2_parse_q(th_arr[0], "th[0]")
    th1_q = z2_parse_q(th_arr[1], "th[1]")
    if z2_qlt(th1_q, th0_q):
        raise ValueError("Disk node th[0] > th[1]")

    th0_lo, th0_hi = z2_q_to_d(th0_q)
    th1_lo, th1_hi = z2_q_to_d(th1_q)
    if th0_lo < sec_lo or th1_hi > sec_hi:
        raise ValueError("Disk active arc extends outside [sec_lo, sec_hi]")

    yx_lo, yx_hi = z2_q_to_d(yx_q)
    yy_lo, yy_hi = z2_q_to_d(yy_q)
    y2_num = y2_q[0] * Z2_D2
    y2_lo = y2_num // y2_q[1]
    y2_hi = z2_cdiv(y2_num, y2_q[1])

    h0_lo, h1_hi, a0_lo, b_eff_lo, d0_hi = box_d
    z2_assert_arc_empty(yx_lo, yx_hi, yy_lo, yy_hi, y2_lo, y2_hi, r_hi_d,
                        sec_hi, sec_lo + Z2_TWO_PI_D[1], h0_lo, h1_hi, a0_lo, b_eff_lo, d0_hi)
    z2_assert_arc_empty(yx_lo, yx_hi, yy_lo, yy_hi, y2_lo, y2_hi, r_hi_d,
                        sec_lo, th0_hi, h0_lo, h1_hi, a0_lo, b_eff_lo, d0_hi)
    z2_assert_arc_empty(yx_lo, yx_hi, yy_lo, yy_hi, y2_lo, y2_hi, r_hi_d,
                        th1_lo, sec_hi, h0_lo, h1_hi, a0_lo, b_eff_lo, d0_hi)

    if z2_qeq(th0_q, th1_q):
        return []

    span_q = z2_qsub(th1_q, th0_q)
    bins_q = []
    for k in range(k_bins):
        p0_q = z2_qadd(th0_q, z2_qmul(span_q, (k, k_bins)))
        p1_q = z2_qadd(th0_q, z2_qmul(span_q, (k + 1, k_bins)))
        if f_edge > 1 and (k < 3 or k >= k_bins - 3):
            sub_sp = z2_qsub(p1_q, p0_q)
            for j in range(f_edge):
                bins_q.append((
                    z2_qadd(p0_q, z2_qmul(sub_sp, (j, f_edge))),
                    z2_qadd(p0_q, z2_qmul(sub_sp, (j + 1, f_edge))),
                ))
        else:
            bins_q.append((p0_q, p1_q))

    ch_map = nd.get("ch", {})
    if not isinstance(ch_map, dict):
        raise ValueError("Disk node ch must be dict")
    n_bins = len(bins_q)
    parsed_ch = {}
    for ks, ch_nd in ch_map.items():
        if not isinstance(ks, str) or not ks.isdigit():
            raise ValueError(f"Invalid ch key {ks!r}")
        ki = int(ks)
        if ki < 0 or ki >= n_bins:
            raise ValueError(f"ch index {ki} out of [0, {n_bins})")
        parsed_ch[ki] = ch_nd

    out = []
    for idx, (p0_q, p1_q) in enumerate(bins_q):
        p0_lo, p0_hi = z2_q_to_d(p0_q)
        p1_lo, p1_hi = z2_q_to_d(p1_q)
        rmin = a0_lo if z2_hits_cone(p0_lo, p1_hi, h0_lo, h1_hi, d0_hi) else b_eff_lo
        chi = z2_disk_radius_hi(yx_lo, yx_hi, yy_lo, yy_hi, y2_lo, y2_hi, r_hi_d, p0_lo, p0_hi, p1_lo, p1_hi)
        if chi <= rmin:
            continue
        known.append((p0_lo, p1_hi, chi))
        ch_nd = parsed_ch.get(idx)
        if ch_nd is not None:
            out.extend(z2_eval_sector(tbl, ch_nd, ctx, box_d, r_cap_q, r_hi_d, known, depth + 1, base_vec))
        else:
            out.append(z2_eval_leaf(tbl, ctx, known, base_vec))
        known.pop()
    return out


# ---------------------------------------------------------------------------
# Layer 1C: Direct Element-Wise Pair Checker (No Block Aggregation)
# ---------------------------------------------------------------------------
def z2_pair_passes(u: tuple, l: tuple, t0_hi: int, t1_hi: int, t2_hi: int) -> bool:
    s0 = u[0] + l[0]
    if s0 > t0_hi:
        return True
    if s0 > t1_hi:
        return True
    d1 = t1_hi - s0
    c1 = z2_abs_lo(u[1] + l[1], u[2] + l[2])
    s1 = z2_abs_lo(u[3] + l[3], u[4] + l[4])
    if c1 * c1 + s1 * s1 > d1 * d1:
        return True
    if s0 > t2_hi:
        return True
    d2 = t2_hi - s0
    c2 = z2_abs_lo(u[5] + l[5], u[6] + l[6])
    s2 = z2_abs_lo(u[7] + l[7], u[8] + l[8])
    if c2 * c2 + s2 * s2 > d2 * d2:
        return True
    return False


# ---------------------------------------------------------------------------
# Layer 1D: Full 3D Certificate Verification
# ---------------------------------------------------------------------------
def z2_verify_cert(cert: dict, tbl: Z2RadialTable) -> dict:
    if not isinstance(cert, dict):
        raise ValueError("Certificate must be JSON object")
    if cert.get("schema") != "col2026-57b-depth2-v1":
        raise ValueError(f"Unsupported schema {cert.get('schema')!r}")

    target_l = z2_parse_q(cert["target_L"], "target_L")
    r_cap = z2_parse_q(cert["R"], "R")
    if not z2_qeq(r_cap, z2_qmul((2, 1), target_l)):
        raise ValueError("R != 2 * target_L")
    if z2_qle(r_cap, (1, 1)):
        raise ValueError("R <= 1 trivial")

    delta0 = z2_parse_q(cert["delta0"], "delta0")
    if not (z2_qlt((0, 1), delta0) and z2_qlt(delta0, (1, 1))):
        raise ValueError("delta0 out of (0, 1)")

    rq, kq, t0q, t1q, t2q = z2_check_lemma1(cert)
    if not (z2_qeq(rq, tbl.rq) and z2_qeq(kq, tbl.kq)):
        raise ValueError("Table (r, K) mismatch")

    h_top = z2_parse_q(cert["h_top"], "h_top")
    b_top = z2_parse_q(cert["b_top"], "b_top")

    d0_lo_dg, _ = z2_q_to_dg(delta0)
    htop_lo_dg, _ = z2_q_to_dg(h_top)
    if not (2 * htop_lo_dg > Z2_PI_DG[1] - d0_lo_dg):
        raise ValueError("h_top <= (pi - delta0)/2")

    btop_lo_d = z2_q_to_d(b_top)[0]
    bmax1_hi_d = z2_bmax_hi_d(r_cap, (1, 1), delta0)
    if not (btop_lo_d > bmax1_hi_d):
        raise ValueError("b_top <= b_max(R, 1, delta0)")

    h_cuts_raw = cert.get("h_cuts")
    trees = cert.get("trees")
    if not isinstance(h_cuts_raw, list) or not isinstance(trees, list):
        raise ValueError("Missing h_cuts or trees")
    if len(h_cuts_raw) < 2 or len(trees) != len(h_cuts_raw) - 1:
        raise ValueError("h_cuts/trees mismatch")
    h_cuts = [z2_parse_q(x, f"h_cuts[{i}]") for i, x in enumerate(h_cuts_raw)]
    if not (z2_qeq(h_cuts[0], (0, 1)) and z2_qeq(h_cuts[-1], h_top)):
        raise ValueError("h_cuts must span [0, h_top]")
    for i in range(len(h_cuts) - 1):
        if not z2_qlt(h_cuts[i], h_cuts[i + 1]):
            raise ValueError("h_cuts not strictly increasing")

    r_hi_d = z2_q_to_d(r_cap)[1]
    d0_hi_d = z2_q_to_d(delta0)[1]
    t0_hi_d = z2_q_to_d(t0q)[1]
    t1_hi_d = z2_q_to_d(t1q)[1]
    t2_hi_d = z2_q_to_d(t2q)[1]

    stats = {
        "nodes": 0, "splits": 0, "prunes": 0, "leaves": 0,
        "d0": 0, "d1": 0, "d2": 0,
        "pairs_checked": 0, "unique_ic_rows": 0,
    }

    def walk(nd: dict, h0: tuple, h1: tuple, a0: tuple, a1: tuple, b0: tuple, b1: tuple, depth: int) -> None:
        if not isinstance(nd, dict):
            raise ValueError("Tree node must be dict")
        if depth > 40:
            raise ValueError("3D tree depth limit exceeded")
        stats["nodes"] += 1
        tag = nd.get("t")
        if tag == "prune":
            stats["prunes"] += 1
            if z2_qlt(b1, a0):
                return
            b0_lo_d = z2_q_to_d(b0)[0]
            bm_hi_d = z2_bmax_hi_d(r_cap, a0, delta0)
            if b0_lo_d > bm_hi_d:
                return
            raise ValueError("Invalid prune on feasible box")

        if tag == "split":
            stats["splits"] += 1
            ax = nd.get("ax")
            mid = z2_parse_q(nd.get("m"), "split.m")
            left = nd.get("L")
            right = nd.get("R")
            if ax == "h":
                if not (z2_qlt(h0, mid) and z2_qlt(mid, h1)):
                    raise ValueError("split.m outside [h0, h1]")
                walk(left, h0, mid, a0, a1, b0, b1, depth + 1)
                walk(right, mid, h1, a0, a1, b0, b1, depth + 1)
            elif ax == "a":
                if not (z2_qlt(a0, mid) and z2_qlt(mid, a1)):
                    raise ValueError("split.m outside [a0, a1]")
                walk(left, h0, h1, a0, mid, b0, b1, depth + 1)
                walk(right, h0, h1, mid, a1, b0, b1, depth + 1)
            elif ax == "b":
                if not (z2_qlt(b0, mid) and z2_qlt(mid, b1)):
                    raise ValueError("split.m outside [b0, b1]")
                walk(left, h0, h1, a0, a1, b0, mid, depth + 1)
                walk(right, h0, h1, a0, a1, mid, b1, depth + 1)
            else:
                raise ValueError(f"Invalid split axis {ax!r}")
            return

        if tag != "leaf":
            raise ValueError(f"Unknown node tag {tag!r}")
        stats["leaves"] += 1
        u_nd = nd.get("U")
        l_nd = nd.get("L")
        if not isinstance(u_nd, dict) or not isinstance(l_nd, dict):
            raise ValueError("Leaf missing U or L")

        h0_lo, _ = z2_q_to_d(h0)
        _, h1_hi = z2_q_to_d(h1)
        a0_lo = z2_q_to_d(a0)[0]
        a1_hi = z2_q_to_d(a1)[1]
        b0_lo = z2_q_to_d(b0)[0]
        b1_hi = z2_q_to_d(b1)[1]
        bm_hi = z2_bmax_hi_d(r_cap, a0, delta0)
        if b1_hi > bm_hi:
            b1_hi = bm_hi
        b_eff_lo = a0_lo if a0_lo >= b0_lo else b0_lo
        box_d = (h0_lo, h1_hi, a0_lo, b_eff_lo, d0_hi_d)

        ctx_u = (
            -h0_lo, Z2_PI_D[0] + h0_lo,
            -h1_hi, -h0_lo, a1_hi,
            Z2_PI_D[0] + h0_lo, Z2_PI_D[1] + h1_hi, b1_hi,
        )
        ctx_l = (
            Z2_PI_D[1] + h1_hi, Z2_TWO_PI_D[0] - h1_hi,
            Z2_PI_D[0] + h0_lo, Z2_PI_D[1] + h1_hi, b1_hi,
            Z2_TWO_PI_D[0] - h1_hi, Z2_TWO_PI_D[1] - h0_lo, a1_hi,
        )

        u_list = z2_eval_sector(tbl, u_nd, ctx_u, box_d, r_cap, r_hi_d, [], 0)
        l_list = z2_eval_sector(tbl, l_nd, ctx_l, box_d, r_cap, r_hi_d, [], 0)
        for u in u_list:
            for l in l_list:
                stats["pairs_checked"] += 1
                if not z2_pair_passes(u, l, t0_hi_d, t1_hi_d, t2_hi_d):
                    raise ValueError("Z2 leaf pair failed all three Fourier channels (j=0,1,2)")

        if bool(u_nd.get("ch")) or bool(l_nd.get("ch")):
            stats["d2"] += 1
        elif u_nd.get("t") == "D" or l_nd.get("t") == "D":
            stats["d1"] += 1
        else:
            stats["d0"] += 1

    for idx in range(len(trees)):
        walk(trees[idx], h_cuts[idx], h_cuts[idx + 1], (1, 1), r_cap, (1, 1), b_top, 0)

    stats["unique_ic_rows"] = tbl.unique_rows
    return stats


# ---------------------------------------------------------------------------
# Layer 2: Five Independent Analytical Positive Controls (Decimal Scale)
# ---------------------------------------------------------------------------
def z2_positive_controls(tbl: Z2RadialTable, rq: tuple, kq: tuple,
                         t0q: tuple, t1q: tuple, t2q: tuple) -> dict:
    # P1: sin^2 + cos^2 = 1 and log homomorphism
    for k in range(-10, 11):
        xg = (k * Z2_PI_DG[0]) // 7
        sl, sh, cl, ch = z2_sincos_iv_dg(xg, xg)
        s2l = min(sl * sl, sh * sh) if (sl > 0 or sh < 0) else 0
        s2h = max(sl * sl, sh * sh)
        c2l = min(cl * cl, ch * ch) if (cl > 0 or ch < 0) else 0
        c2h = max(cl * cl, ch * ch)
        if not (s2l + c2l <= Z2_DG2 <= s2h + c2h):
            raise RuntimeError("Z2 P1 failed: trig identity")
    la = z2_log_ratio_dg(7, 13)
    lb = z2_log_ratio_dg(19, 11)
    lab = z2_log_ratio_dg(133, 143)
    if not (la[0] + lb[0] <= lab[1] and lab[0] <= la[1] + lb[1]):
        raise RuntimeError("Z2 P1 failed: log homomorphism")

    # P2: Disk B(0, 2) < T0
    r2 = z2_qmul(rq, rq)
    uq = z2_qsub((1, 1), z2_qmul(r2, (1, 4)))
    iu = z2_qinv(uq)
    lu_lo, _ = z2_log_ratio_dg(uq[0], uq[1])
    pen = z2_qmul(kq, z2_qsub(z2_qmul(iu, iu), (1, 1)))
    b_hi = -lu_lo - ((pen[0] * Z2_DG) // pen[1])
    t0_lo_dg = z2_q_to_dg(t0q)[0]
    if not (2 * Z2_PI_DG[1] * b_hi < t0_lo_dg * Z2_DG):
        raise RuntimeError("Z2 P2 failed: Disk B(0, 2) >= T0")

    # P3: Vertical strip |Re w| < pi/2 < T0 and < T2
    m_strip = 2048
    r_dg = z2_q_to_dg(rq)
    i0_hi = 0
    i2_hi = 0
    dt_hi = z2_cdiv(Z2_TWO_PI_DG[1], m_strip)
    for m in range(m_strip):
        ulo = (2 * m * Z2_PI_DG[0]) // m_strip
        uhi = z2_cdiv((2 * m + 2) * Z2_PI_DG[1], m_strip)
        _, _, cul, cuh = z2_sincos_iv_dg(ulo, uhi)
        pvals = (r_dg[0] * cul, r_dg[0] * cuh, r_dg[1] * cul, r_dg[1] * cuh)
        rclo = min(pvals) // Z2_DG
        rchi = z2_cdiv(max(pvals), Z2_DG)
        _, _, crl, crh = z2_sincos_iv_dg(rclo, rchi)
        sec_hi = z2_cdiv(Z2_DG2, crl)
        sec_lo = Z2_DG2 // crh
        lsec_hi = z2_log_ratio_dg(sec_hi, Z2_DG)[1]
        sec2_lo = (sec_lo * sec_lo) // Z2_DG
        pen_lo = (kq[0] * (sec2_lo - Z2_DG)) // kq[1]
        val_hi = lsec_hi - pen_lo
        i0_hi += z2_cdiv(val_hi * dt_hi, Z2_DG)
        _, _, _, c2uh = z2_sincos_iv_dg(2 * ulo, 2 * uhi)
        w2_hi = Z2_DG + c2uh
        i2_hi += z2_cdiv(z2_cdiv(val_hi * w2_hi, Z2_DG) * dt_hi, Z2_DG)
    if not (i0_hi < z2_q_to_dg(t0q)[0] and i2_hi < z2_q_to_dg(t2q)[0]):
        raise RuntimeError("Z2 P3 failed: strip exceeded T0 or T2")

    # P4: Rademacher extremal 3-gon at |p_k| = 108652/100000
    rad_c = z2_q_to_d((108652, 100000))[1]
    ic_rad = tbl.locate_row(rad_c)
    row_rad = tbl.fetch_row(ic_rad)
    rad_s0 = 3 * (2 * row_rad[0][row_rad[9]])
    if not (rad_s0 < z2_q_to_d(t0q)[0]):
        raise RuntimeError("Z2 P4 failed: Rademacher 3-gon exceeded T0")

    # P5: Direct radial monotonicity
    for ic_chk in (0, 50, 150, 300):
        if ic_chk < tbl.nc:
            row = tbl.fetch_row(ic_chk)
            a0 = row[0]
            for m in range(row[9]):
                if a0[m + 1] < a0[m]:
                    raise RuntimeError("Z2 P5 failed: A0 non-monotone")

    return {"P1": True, "P2": True, "P3": True, "P4": True, "P5": True}


def z2_make_table(cert: dict) -> Z2RadialTable:
    tcfg = cert.get("table")
    if not isinstance(tcfg, dict):
        raise ValueError("Missing table config")
    rq = z2_parse_q(cert["r"], "r")
    kq = z2_parse_q(cert["K"], "K")
    return Z2RadialTable(
        rq, kq,
        z2_parse_int(tcfg.get("NC"), "table.NC", 10, 50000),
        z2_parse_int(tcfg.get("NT"), "table.NT", 32, 16384),
        z2_parse_int(tcfg.get("NT_NZ"), "table.NT_NZ", 8, 16384),
        z2_parse_q(tcfg.get("C_MIN"), "table.C_MIN"),
        z2_parse_q(tcfg.get("DC"), "table.DC"),
    )


def main() -> int:
    t0_ns = time.perf_counter_ns()
    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "c57b_certificate.json")
    with open(cert_path, "rb") as fh:
        raw = fh.read()
    cert_sha = hashlib.sha256(raw).hexdigest()
    cert = json.loads(raw.decode("utf-8"))

    tbl = z2_make_table(cert)
    stats = z2_verify_cert(cert, tbl)
    pos = z2_positive_controls(
        tbl, tbl.rq, tbl.kq,
        z2_parse_q(cert["T0"], "T0"),
        z2_parse_q(cert["T1"], "T1"),
        z2_parse_q(cert["T2"], "T2"),
    )
    elapsed_ms = (time.perf_counter_ns() - t0_ns) // 1000000
    payload = {
        "verifier": "V2-IntPair-Decimal10p18",
        "schema": cert["schema"],
        "target_L": cert["target_L"],
        "R": cert["R"],
        "cert_sha256": cert_sha,
        "stats": stats,
        "positive_controls": pos,
    }
    canon_sha = hashlib.sha256(json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()
    print(f"V2 PASS | L >= {cert['target_L']} (R >= {cert['R']}) | nodes={stats['nodes']} "
          f"(leaves={stats['leaves']}: d0={stats['d0']} d1={stats['d1']} d2={stats['d2']}, "
          f"prunes={stats['prunes']}) | pairs={stats['pairs_checked']} "
          f"| rows={stats['unique_ic_rows']} | pos=5/5 | elapsed_ms={elapsed_ms}")
    print(f"CERT_SHA256={cert_sha}")
    print(f"V2_CANONICAL_SHA256={canon_sha}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
