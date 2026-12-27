"""
Hostile Negative-Control Test Suite for C_57b Dual Verifiers (V1 & V2).

Constructs 28 surgical planted-error mutations of a valid certificate (covering
Lemma 1, domain coverage, 3D tree pruning/splitting, disk center bounds,
active-arc emptiness, sub-bin parameters, depth-2 child tampering, type/grammar
injection, and table corruption) and verifies that BOTH verify_c57b_v1.py AND
verify_c57b_v2.py REJECT every single mutation under isolated mode:
  python -B -O -I -S verify_c57b_v{1,2}.py <mutated.json>
"""

import copy
import json
import os
import subprocess
import sys
import tempfile


def find_node(tree, pred):
    if pred(tree):
        return tree
    if tree.get("t") == "split":
        res = find_node(tree["L"], pred)
        if res is not None:
            return res
        return find_node(tree["R"], pred)
    return None


def find_first(cert, pred):
    for tr in cert["trees"]:
        res = find_node(tr, pred)
        if res is not None:
            return res
    return None


def build_mutations(base: dict) -> list[tuple[str, dict]]:
    muts: list[tuple[str, dict]] = []

    def add(name: str, fn):
        c = copy.deepcopy(base)
        fn(c)
        muts.append((name, c))

    # 1. Wrong schema
    add("M01_bad_schema", lambda c: c.__setitem__("schema", "col2026-57b-tampered"))
    # 2. Target L != R/2
    add("M02_target_L_mismatch", lambda c: c.__setitem__("target_L", "67/125"))
    # 3. Trivial R <= 1
    add("M03_R_le_1", lambda c: (c.__setitem__("R", "1"), c.__setitem__("target_L", "1/2")))
    # 4. Lemma 1: M_K = 36 breaks n >= 7 tail cancellation
    add("M04_MK_36", lambda c: (c.__setitem__("M_K", 36), c.__setitem__("K", "8649/1440000")))
    # 5. Lemma 1: K mismatch with r^2 / (4*M_K)
    add("M05_K_mismatch", lambda c: c.__setitem__("K", "8648/1400000"))
    # 6. Lemma 1: chi >= 1 via tiny M_K = 1
    add("M06_chi_ge_1", lambda c: (c.__setitem__("M_K", 1), c.__setitem__("K", "8649/40000")))
    # 7. Lemma 1: l_3 bound tampered below exact value
    add("M07_l3_too_small", lambda c: c["l_specs"][0].__setitem__(2, "3/1"))
    # 8. Lemma 1: l_4 bound tampered below exact value
    add("M08_l4_too_small", lambda c: c["l_specs"][1].__setitem__(2, "4/1"))
    # 9. Lemma 1: l_5 bound tampered below exact value
    add("M09_l5_too_small", lambda c: c["l_specs"][2].__setitem__(2, "5/1"))
    # 10. Lemma 1: T0 tightened below 2*pi*(B + E0)
    add("M10_T0_too_tight", lambda c: c.__setitem__("T0", "3/2"))
    # 11. Lemma 1: T1 tightened below 2*pi*(B + E1)
    add("M11_T1_too_tight", lambda c: c.__setitem__("T1", "3/2"))
    # 12. Lemma 1: T2 tightened below 2*pi*(B + ... + E2)
    add("M12_T2_too_tight", lambda c: c.__setitem__("T2", "23/10"))
    # 13. Domain coverage: h_top shrunk below (pi - delta0)/2
    def mut_htop(c):
        c["h_top"] = "139/100"
        c["h_cuts"][-1] = "139/100"
    add("M13_htop_incomplete", mut_htop)
    # 14. Domain coverage: b_top shrunk below b_max(R, 1, delta0)
    add("M14_btop_incomplete", lambda c: c.__setitem__("b_top", "11/10"))
    # 15. Domain coverage: h_cuts non-zero start
    add("M15_hcuts_nonzero_start", lambda c: c["h_cuts"].__setitem__(0, "1/1000"))
    # 16. Domain coverage: h_cuts non-monotone
    def mut_hcuts_order(c):
        c["h_cuts"][2] = c["h_cuts"][1]
    add("M16_hcuts_not_increasing", mut_hcuts_order)
    # 17. Bogus prune replacing entire slab 0 (contains feasible points!)
    add("M17_bogus_prune_slab0", lambda c: c["trees"].__setitem__(0, {"t": "prune"}))
    # 18. Bogus leaf with depth-0 on slab 0 (fails Fourier bounds!)
    add("M18_bogus_leaf_slab0", lambda c: c["trees"].__setitem__(0, {"t": "leaf", "U": {"t": "0"}, "L": {"t": "0"}}))
    # 19. Bad split midpoint outside box
    def mut_bad_split(c):
        nd = find_first(c, lambda n: n.get("t") == "split")
        assert nd is not None
        nd["m"] = "999/1"
    add("M19_split_mid_oob", mut_bad_split)
    # 20. Invalid split axis
    def mut_bad_axis(c):
        nd = find_first(c, lambda n: n.get("t") == "split")
        assert nd is not None
        nd["ax"] = "z"
    add("M20_bad_split_axis", mut_bad_axis)
    # 21. Disk center violates |y| < R
    def mut_y_oob(c):
        nd = find_first(c, lambda n: n.get("t") == "leaf" and n["U"].get("t") == "D")
        assert nd is not None
        nd["U"]["y"] = [c["R"], "0"]
    add("M21_disk_y_ge_R", mut_y_oob)
    # 22. Disk active arc th[0] > th[1]
    def mut_th_inv(c):
        nd = find_first(c, lambda n: n.get("t") == "leaf" and n["U"].get("t") == "D")
        assert nd is not None
        nd["U"]["th"] = [nd["U"]["th"][1], nd["U"]["th"][0]]
    add("M22_disk_th_inverted", mut_th_inv)
    # 23. Disk active arc narrowed so complement is NON-EMPTY!
    def mut_th_narrow(c):
        nd = find_first(c, lambda n: n.get("t") == "leaf" and n["U"].get("t") == "D")
        assert nd is not None
        nd["U"]["th"] = ["3/2", "16/10"]
    add("M23_complement_not_empty", mut_th_narrow)
    # 24. Disk active arc outside guaranteed sector [sec_lo, sec_hi]
    def mut_th_outside(c):
        nd = find_first(c, lambda n: n.get("t") == "leaf" and n["U"].get("t") == "D")
        assert nd is not None
        nd["U"]["th"] = ["-2", "4"]
    add("M24_active_arc_outside_sector", mut_th_outside)
    # 25. Out-of-range child bin index in ch
    def mut_ch_oob(c):
        nd = find_first(c, lambda n: n.get("t") == "leaf" and n["U"].get("t") == "D")
        assert nd is not None
        nd["U"]["ch"] = {"9999": {"t": "0"}}
    add("M25_ch_index_oob", mut_ch_oob)
    # 26. Float literal string injected into rational field
    add("M26_float_string_injected", lambda c: c.__setitem__("r", "0.93"))
    # 27. Boolean injected into integer field M_K
    add("M27_bool_injected", lambda c: c.__setitem__("M_K", True))
    # 28. Negative table.DC
    add("M28_negative_DC", lambda c: c["table"].__setitem__("DC", "-1/1600"))

    return muts


def main() -> int:
    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "c57b_certificate.json")
    v1_py = os.path.join(here, "verify_c57b_v1.py")
    v2_py = os.path.join(here, "verify_c57b_v2.py")

    with open(cert_path, "r", encoding="utf-8") as fh:
        base = json.load(fh)

    muts = build_mutations(base)
    passed = 0
    with tempfile.TemporaryDirectory() as tmpd:
        for name, mcert in muts:
            mpath = os.path.join(tmpd, f"{name}.json")
            with open(mpath, "w", encoding="utf-8", newline="\n") as fh:
                json.dump(mcert, fh, separators=(",", ":"))
            for tag, script in (("V1", v1_py), ("V2", v2_py)):
                proc = subprocess.run(
                    [sys.executable, "-B", "-O", "-I", "-S", script, mpath],
                    capture_output=True,
                    text=True,
                    timeout=120,
                )
                if proc.returncode == 0:
                    raise RuntimeError(f"NEGATIVE CONTROL FAILED: {tag} accepted {name}!\n{proc.stdout}")
            passed += 1
            print(f"  [PASS] {name}: rejected by BOTH V1 & V2 (-B -O -I -S)")

    print(f"NEGATIVE CONTROLS PASS: {passed}/{len(muts)} hostile mutations rejected by BOTH V1 and V2!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
