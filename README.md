# Exact Dual-Verified Lower Bound for Landau's Constant ($C_{57b}$): $L \ge 263/500 = 0.5260$

This repository provides a complete, self-contained, zero-float computer-assisted proof and dual orthogonal verification suite establishing a new rigorous lower bound on Landau's constant ($C_{57b}$ in Terence Tao's [Optimization Problems](https://github.com/teorth/optimizationproblems) catalog):

$$
L \ge \frac{263}{500} = 0.5260 \qquad \bigl(\text{rescaled hyperbolic inradius } R = 2L \ge \frac{263}{250} = 1.0520\bigr).
$$

This improves the prior best lower bound $L \ge 5253/10000 = 0.52530$ (`[Tir2026-57b-v3]`) by $+7/10000 = +0.00070$, advancing the lower bound past $0.526$ for the first time.

## Key Mathematical Contributions

1. **Decoupled Conditional Multi-Disk Sector Trees (Depth 0, 1, 2):** On each 3D box $B = [h_0, h_1] \times [a_0, a_1] \times [b_0, b_1]$, upper and lower sector trees recursively branch on rational test disks $B(y, R)$ (`|y| < R`) with proved-empty complement arcs and adaptive edge-refined sub-bins. When a depth-1 sub-bin falls below the three-channel Fourier energy ceiling, a conditional depth-2 child disk $B(y_2, R)$ is deployed inside that sub-bin (`29` depth-2 leaves across the hard near-symmetric slabs `h in [0.04, 0.16]`). Because $V(u) \ge \max_{w \in S} Q(|r e^{iu} - w|)$ holds for any finite subset $S \subset P$ even if two forced points coincide, zero pairwise exclusion predicates are needed for soundness.
2. **Exact 6-Step Pure-Integer Voronoi Bisection Cuts:** Adjacent disjoint integration arcs between anchor and forced points are split by deterministic pure-integer bisection on $c_l^2 - 2 r c_l \cos(u - \theta_l) = c_r^2 - 2 r c_r \cos(u - \theta_r)$ clamped to $[\phi_{i-1}^{\mathrm{hi}}, \phi_i^{\mathrm{lo}}]$, recovering tight asymmetric-modulus margins while remaining 100% sound for any cut inside the gap.
3. **Exact Feasible $b_{\max}$ Box Clamping & High-Resolution Monotone Radial Tables:** Every feasible box clamps $b$ to $[\max(a_0, b_0), \min(b_1, b_{\max}(R, a_0, \delta_0))]$ and evaluates $Q$ on a $4\times$ finer angular grid ($N_T = 4096$, $N_{T,\mathrm{nz}} = 1840$, $\Delta c = 1/1600$). On the prior world record $L \ge 5253/10000$ (`c57b_positive_control_v3.json`), this architecture reduces the certificate to `1,359` leaves (50.5% fewer than `[Tir2026-57b-v3]`'s `2,747` leaves).

See [`PROOF.md`](PROOF.md) for the complete mathematical derivation of Lemma 1, the 3D domain reduction, and the soundness proof of both verifiers.

## Verification Quickstart (Pure Python 3 Stdlib, Zero External Packages)

Run both completely independent zero-float verifiers in strict isolated mode (`-B -O -I -S -W error`):

```bash
# 1. Static AST independence & zero-float audit
python -B audit_verifiers_ast.py

# 2. Primary world-record certificate (L >= 263/500 = 0.5260) via Verifier V1 (Fraction + Binary 2^60/2^84)
python -B -O -I -S -W error verify_c57b_v1.py c57b_certificate.json

# 3. Primary world-record certificate (L >= 263/500 = 0.5260) via Verifier V2 (Integer Pairs + Decimal 10^18/10^26)
python -B -O -I -S -W error verify_c57b_v2.py c57b_certificate.json

# 4. Prior-record positive control replay (L >= 5253/10000) via V1 and V2
python -B -O -I -S -W error verify_c57b_v1.py c57b_positive_control_v3.json
python -B -O -I -S -W error verify_c57b_v2.py c57b_positive_control_v3.json

# 5. Hostile negative-control suite (28/28 planted-error mutations rejected by BOTH V1 and V2)
python -B test_negative_controls.py c57b_certificate.json

# 6. Optional 100-digit mpmath cross-check (requires mpmath)
python -B crosscheck_mpmath_80.py c57b_certificate.json
```

## Dual Orthogonal Verification Architecture

| Dimension | `verify_c57b_v1.py` (V1) | `verify_c57b_v2.py` (V2) |
| :--- | :--- | :--- |
| Rational type | `fractions.Fraction` | Pure integer pairs `(p, q)` (zero `fractions`) |
| Fixed-point scale / guard | Binary `2^60` / `2^84` | Decimal `10^18` / `10^26` |
| $\pi$ constant | Stormer 3-term Machin-like formula | Classic 2-term Machin formula |
| Logarithm | Binary reduction + `atanh` series | Power-of-2 + `m/32` anchor + direct `log(1+u)` series |
| Radial kernel table | Precomputed `q_tab` (`65536` in $d$) + `array('q')` | Direct per-`(ic, m)` `Q(d)` in plain Python lists (zero `array`) |
| Pair checking | `4x4` block-interval pruning | Direct element-wise checking across all pairs |
| Imports | `array`, `fractions`, `hashlib`, `json`, `os`, `re`, `sys`, `time` | `hashlib`, `json`, `os`, `re`, `sys`, `time` (zero `math`/`fractions`/`array`) |
| Top-level `def`/`class` overlap | `39` defs (`0` shared non-`main` with V2) | `47` defs (`0` shared non-`main` with V1) |
| AST floats / `/` / `assert` | `0` / `0` / `0` | `0` / `0` / `0` |

## Verified Results Summary

- **AST Audit (`audit_verifiers_ast.py`):**
  `AST AUDIT PASS | V1_defs=39 V2_defs=47 shared_non_main=0 | floats=0 ast_Div=0 assert=0 banned_imports=0 CR=0 em=0 en=0`
- **World-Record Certificate (`c57b_certificate.json`, `716,693 B`, `L >= 263/500 = 0.5260`, `R >= 263/250 = 1.0520`):**
  - `CERT_SHA256 = 2c112b6900cc35568ed559182021ac477f1925b17c614b1fb15debe44ea9c084`
  - **V1:** `V1 PASS | nodes=6585 (leaves=3152: d0=27 d1=3096 d2=29, prunes=147) | pairs=179117 skip=51298610 | rows=1257 | pos=5/5` (`V1_CANONICAL_SHA256 = de7577adeea1c328a7207e57bd75442e8756256547723333250e778fe8d62794`)
  - **V2:** `V2 PASS | nodes=6585 (leaves=3152: d0=27 d1=3096 d2=29, prunes=147) | pairs=51477727 | rows=1257 | pos=5/5` (`V2_CANONICAL_SHA256 = 6b1d2868cef539ce5fd37b5b7ce42e982bc1d85aab112f907455067b9ae09c3d`)
  - Exact pair parity: `179,117 + 51,298,610 = 51,477,727` (`100%` agreement across V1 and V2).
- **Positive Control Replay (`c57b_positive_control_v3.json`, `297,851 B`, `L >= 5253/10000 = 0.52530`):**
  - `CERT_SHA256 = f304e34d5316711047b72599d72cfdd9c2e2fe19905dfeca0b0179ce54cde8a8`
  - **V1:** `V1 PASS | nodes=2811 (leaves=1359: d0=24 d1=1335 d2=0, prunes=53) | pairs=70346 skip=19339248 | rows=1178 | pos=5/5`
  - **V2:** `V2 PASS | nodes=2811 (leaves=1359: d0=24 d1=1335 d2=0, prunes=53) | pairs=19409594 | rows=1178 | pos=5/5`
- **Hostile Negative Controls (`test_negative_controls.py`):**
  `NEGATIVE CONTROLS PASS: 28/28 hostile mutations rejected by BOTH V1 and V2!`
- **100-Digit Numerical Cross-Check (`crosscheck_mpmath_80.py`):**
  `MPMATH-100 CROSSCHECK PASS | L=263/500 R=263/250` (`chi=0.188315137466 < 1`, `F(x*)=1.34716330575 > Q(1-r)=1.27401937407`, `L0=1.52362149302 < 1.52363`, `L1=1.53689629463 < 1.5369`, `L2=2.31931364959 < 2.31932`, `h_top=1.401 > 1.400796327`, `b_top=1.1075 > 1.106987966`).

## File Manifest

See [`SHA256SUMS.txt`](SHA256SUMS.txt) for exact 64-hex SHA-256 digests of all repository files.

## License

MIT License. See [`LICENSE`](LICENSE).
