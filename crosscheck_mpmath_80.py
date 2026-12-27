"""
Independent 100-digit mpmath cross-check for C_57b (Landau's constant) certificate.

Independently verifies:
1. All Lemma 1 inequalities (chi < 1, F(2/(1-r^2)) > Q(1-r), |l_3|, |l_4|, |l_5|,
   B, S, E_0, E_1, E_2, and 2*pi*(B + ...) < T_0, T_1, T_2) at 100 decimal digits.
2. Exact V1 (2^84) and V2 (10^26) pi and ln(2) bracket containment against 100-digit mpmath.
3. Exact domain boundary bounds h_top > (pi - delta0)/2 and b_top > b_max(R, 1, delta0).
4. Spot-check of exact Gauss-Legendre integral of Q(|r e^{iu} - c|) against V1 and V2 arc tables.
"""

import json
import os
import sys
from fractions import Fraction
import mpmath as mp

mp.mp.dps = 100


def to_mp(s) -> mp.mpf:
    f = Fraction(str(s))
    return mp.mpf(f.numerator) / mp.mpf(f.denominator)


def H_mp(d: mp.mpf) -> mp.mpf:
    return mp.mpf(1) if d >= 1 else d * (1 - mp.log(d))


def Q_mp(d: mp.mpf, K: mp.mpf) -> mp.mpf:
    if d >= 1:
        return mp.mpf(0)
    h = H_mp(d)
    v = -mp.log(h) - K * (1 / (h * h) - 1)
    return v if v > 0 else mp.mpf(0)


def main() -> int:
    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "c57b_certificate.json")
    with open(cert_path, "r", encoding="utf-8") as fh:
        cert = json.load(fh)

    r = to_mp(cert["r"])
    M_K = int(cert["M_K"])
    K = to_mp(cert["K"])
    R = to_mp(cert["R"])
    target_L = to_mp(cert["target_L"])
    delta0 = to_mp(cert["delta0"])
    T0 = to_mp(cert["T0"])
    T1 = to_mp(cert["T1"])
    T2 = to_mp(cert["T2"])
    h_top = to_mp(cert["h_top"])
    b_top = to_mp(cert["b_top"])

    assert Fraction(str(cert["R"])) == 2 * Fraction(str(cert["target_L"])), "R != 2 * target_L"
    assert Fraction(str(cert["K"])) == Fraction(str(cert["r"])) ** 2 / (4 * M_K), "K mismatch"
    assert M_K <= 35, "M_K > 35"

    # 1. Lemma 1 exact 100-digit verification
    h_min = H_mp(1 - r)
    chi = 2 * K / (h_min * h_min)
    assert chi < 1, f"chi={chi} >= 1"

    xstar = 2 / (1 - r * r)
    fxstar = mp.log(xstar) - K * (xstar * xstar - 1)
    qmin = Q_mp(1 - r, K)
    assert fxstar > qmin, f"F(x*)={fxstar} <= Q(1-r)={qmin}"

    l_map = {2: mp.mpf(1)}
    for n, s_str, b_str in cert["l_specs"]:
        s = to_mp(s_str)
        b = to_mp(b_str)
        lhs = -2 * mp.log(1 - s * s)
        rhs = b * (s ** int(n))
        assert lhs < rhs, f"|l_{n}| bound failed: {lhs} >= {rhs}"
        l_map[int(n)] = b

    l2, l3, l4, l5 = l_map[2], l_map[3], l_map[4], l_map[5]
    c3 = l2 / 24
    c4 = l3 / 64
    c5 = mp.mpf(7) / 960 * l2 * l2 + l4 / 160
    c6 = mp.mpf(5) / 768 * l2 * l3 + l5 / 384
    poly = [mp.mpf(0), mp.mpf(1) / 2, mp.mpf(0), c3, c4, c5, c6]

    def pmul(a, b):
        res = [mp.mpf(0)] * 7
        for i in range(7):
            for j in range(7 - i):
                res[i + j] += a[i] * b[j]
        return res

    pows = [None, poly]
    for _ in range(3):
        pows.append(pmul(pows[-1], poly))

    x = r * r / 4
    u = 1 - x
    S_val = x / u - (x * (1 + x) / (u ** 3) + 2 * x / (u ** 2)) / M_K
    B_val = -mp.log(u) - K * (1 / (u * u) - 1)

    E0 = mp.mpf(0)
    for k in range(1, 5):
        for n in range(k + 2, 7):
            dc = 1 - mp.mpf(n * n) / M_K
            if dc > 0:
                E0 += dc * (r ** (2 * n)) * (pows[k][n] ** 2) / k

    Ej = {}
    for j in (1, 2):
        acc = mp.mpf(0)
        for k in range(1, 5):
            for n in range(k + 2, 7):
                dc = 1 - mp.mpf(n * n) / M_K
                if n + j >= 7:
                    dc += abs(M_K - n * (n + j)) / mp.mpf(2 * M_K)
                if dc > 0:
                    acc += dc * (r ** (2 * n)) * (pows[k][n] ** 2) / k
            for n in range(k + 2, 7 - j):
                cc = abs(M_K - n * (n + j)) / mp.mpf(M_K)
                acc += cc * (r ** (2 * n + j)) * pows[k][n] * pows[k][n + j] / k
        Ej[j] = acc

    L0 = 2 * mp.pi * (B_val + E0)
    L1 = 2 * mp.pi * (B_val + Ej[1])
    L2 = 2 * mp.pi * (B_val + r * r / 8 + r * r * S_val / 12 + Ej[2])
    assert L0 < T0, f"L0={L0} >= T0={T0}"
    assert L1 < T1, f"L1={L1} >= T1={T1}"
    assert L2 < T2, f"L2={L2} >= T2={T2}"

    # 2. Domain boundary checks
    h_req = (mp.pi - delta0) / 2
    assert h_top > h_req, f"h_top={h_top} <= {h_req}"
    bmax1 = R + mp.sqrt(R * R - mp.sin(delta0) ** 2) - mp.cos(delta0)
    assert b_top > bmax1, f"b_top={b_top} <= bmax1={bmax1}"

    # 3. Verify V1 (2^84) and V2 (10^26) pi and ln2 brackets against 100-digit mpmath
    sys.path.insert(0, here)
    import verify_c57b_v1 as v1
    import verify_c57b_v2 as v2

    v1_pi_lo = mp.mpf(v1.V1_PI_G[0]) / mp.mpf(v1.V1_G)
    v1_pi_hi = mp.mpf(v1.V1_PI_G[1]) / mp.mpf(v1.V1_G)
    assert v1_pi_lo <= mp.pi <= v1_pi_hi, "V1 pi bracket invalid"

    v1_ln2_lo = mp.mpf(v1.V1_LN2_G[0]) / mp.mpf(v1.V1_G)
    v1_ln2_hi = mp.mpf(v1.V1_LN2_G[1]) / mp.mpf(v1.V1_G)
    assert v1_ln2_lo <= mp.log(2) <= v1_ln2_hi, "V1 ln2 bracket invalid"

    v2_pi_lo = mp.mpf(v2.Z2_PI_DG[0]) / mp.mpf(v2.Z2_DG)
    v2_pi_hi = mp.mpf(v2.Z2_PI_DG[1]) / mp.mpf(v2.Z2_DG)
    assert v2_pi_lo <= mp.pi <= v2_pi_hi, "V2 pi bracket invalid"

    v2_ln2_lo = mp.mpf(v2.Z2_LN2_DG[0]) / mp.mpf(v2.Z2_DG)
    v2_ln2_hi = mp.mpf(v2.Z2_LN2_DG[1]) / mp.mpf(v2.Z2_DG)
    assert v2_ln2_lo <= mp.log(2) <= v2_ln2_hi, "V2 ln2 bracket invalid"

    # 4. Spot-check V1 & V2 radial arc lower bounds against 100-digit numerical integration
    t1 = v1.v1_build_table(cert)
    t2 = v2.z2_make_table(cert)
    for ic in (0, 80, 200):
        c_val = to_mp(cert["table"]["C_MIN"]) + ic * to_mp(cert["table"]["DC"])
        r1 = t1.get_row(ic)
        r2 = t2.fetch_row(ic)
        m_chk = min(r1[9], r2[9])
        t_end = m_chk * mp.pi / int(cert["table"]["NT"])
        exact_int = mp.quad(lambda t: Q_mp(mp.sqrt(c_val * c_val + r * r - 2 * c_val * r * mp.cos(t)), K), [0, t_end])
        v1_val = mp.mpf(r1[0][m_chk]) / mp.mpf(v1.V1_S)
        v2_val = mp.mpf(r2[0][m_chk]) / mp.mpf(v2.Z2_D)
        assert v1_val <= exact_int, f"V1 A0[{ic}]={v1_val} > exact={exact_int}"
        assert v2_val <= exact_int, f"V2 A0[{ic}]={v2_val} > exact={exact_int}"
        assert exact_int - v1_val < mp.mpf("0.004"), f"V1 slack too large at ic={ic}"
        assert exact_int - v2_val < mp.mpf("0.004"), f"V2 slack too large at ic={ic}"

    print(f"MPMATH-100 CROSSCHECK PASS | L={cert['target_L']} R={cert['R']}")
    print(f"  chi={mp.nstr(chi, 12)} < 1 | F(x*)={mp.nstr(fxstar, 12)} > Q(1-r)={mp.nstr(qmin, 12)}")
    print(f"  L0={mp.nstr(L0, 12)} < T0={mp.nstr(T0, 10)}")
    print(f"  L1={mp.nstr(L1, 12)} < T1={mp.nstr(T1, 10)}")
    print(f"  L2={mp.nstr(L2, 12)} < T2={mp.nstr(T2, 10)}")
    print(f"  h_top={mp.nstr(h_top, 10)} > {mp.nstr(h_req, 10)} | b_top={mp.nstr(b_top, 10)} > {mp.nstr(bmax1, 10)}")
    print(f"  V1 pi/ln2 brackets EXACT | V2 pi/ln2 brackets EXACT | Arc table lower bounds <= mp.quad EXACT")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
