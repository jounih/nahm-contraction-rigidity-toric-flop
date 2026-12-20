"""Comprehensive verification test suite for Probe 1699:
Inverse Structure, Odd-Pseudoforest Matching-Complex Realization, Failure of
Confluence, Codimension-3 Rigidity, and Codimension-4 Toric-Flop Breakdown
of Positive-Definite Nahm Contractions and Quiver Linking.

Run with:
    python3 -B -W error -m pytest -q tests/test_1699_nahm_contraction_rigidity.py
"""

from __future__ import annotations

from fractions import Fraction as Q
import importlib.util
from itertools import product
from pathlib import Path
import re

import pytest
import sympy as sp

from papers.nahm_collapse.cases import D5, E7, E8
from papers.nahm_collapse.sieve import classify
from papers.nahm_collapse.test_sieve import check_slice

_REPO_ROOT = Path(__file__).resolve().parent.parent


def _load_p1699():
    path = _REPO_ROOT / "analysis" / "1699_nahm_contraction_rigidity_and_nonconfluence.py"
    spec = importlib.util.spec_from_file_location("probe1699", path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


p1699 = _load_p1699()


# ============================================================================
# Theorem 1: Inverse Characterization, Determinant Law, PD Monotonicity & Parity
# ============================================================================


def test_theorem1_sieve_parity_and_inverse_characterization():
    bench = p1699.benchmark_vs_sieve()
    assert bench["counts"] == {"D5": 0, "D5inv": 3, "E7": 3, "E8": 0, "E8inv": 0}
    assert all(bench["parity"].values())

    # Direct equivalence: G(e_b - e_i - e_j) = -(e_i + e_j) iff G^{-1} col-sum
    for G in (D5.inv(), E7, p1699.build_witness_matrices()["P4_3"]):
        via_inv = set(p1699.find_reverse_links_via_inverse(G))
        via_direct = {
            (i, b, j)
            for i in range(G.rows)
            for j in range(i + 1, G.rows)
            for b in range(G.rows)
            if p1699.is_reverse_link(G, i, b, j)
        }
        assert via_inv == via_direct
        for i, b, j in via_inv:
            w = sp.zeros(G.rows, 1)
            w[b] = 1
            w[i] = -1
            w[j] = -1
            assert (w.T * G * w)[0] == 2


def test_theorem1_block_congruence_determinant_law_and_pd_monotonicity():
    A = sp.Matrix([[5, 1, 0], [1, 6, -1], [0, -1, 7]])
    G = p1699.forward_link(A, 0, 2)
    u = sp.Matrix([1, 0, 1])
    v = sp.Matrix([1, 0, -1])
    # Exact block congruence U^T G U
    U = sp.eye(4)
    U[:3, 3] = -u
    rhs = sp.zeros(4)
    rhs[:3, :3] = A - sp.Rational(1, 2) * (v * v.T)
    vec = sp.Matrix([1, 0, 1, -2])
    rhs += sp.Rational(1, 2) * (vec * vec.T)
    assert U.T * G * U == rhs

    # Exact determinant law
    det_pred = A.det() * (2 - (v.T * A.inv() * v)[0])
    assert G.det() == det_pred
    assert p1699.is_pd_exact(G)

    # PD failure when (e_i - e_j)^T A^{-1} (e_i - e_j) >= 2
    B = sp.Matrix([[2, 1], [1, 2]])
    # (e0-e1)^T B^{-1} (e0-e1) = 2 -> det = 0 (non-PD)
    Gb = p1699.forward_link(B, 0, 1)
    assert Gb.det() == 0
    assert not p1699.is_pd_exact(Gb)

    # Universal PD monotonicity on reverse links
    for G_src in (D5.inv(), E7, p1699.build_witness_matrices()["G_and"]):
        for i, b, j in p1699.find_reverse_links_via_inverse(G_src):
            R = p1699.reverse_link_matrix(G_src, i, b, j)
            assert p1699.is_pd_exact(R)


# ============================================================================
# Theorem 2: Odd-Pseudoforest Obstruction & Sharp Matching-Complex Realization
# ============================================================================


def test_theorem2_odd_pseudoforest_kernel_and_bowtie():
    # Bowtie graph (two triangles sharing vertex 2): no simple even cycle, yet ker(B) != 0!
    edges_bowtie = [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 2)]
    G_bow = p1699.build_graph_matrix(5, edges_bowtie, 3 * sp.eye(5))
    assert G_bow.det() == 0  # singular because ker(B) != 0!

    # Even cycle C_4 with dedicated midpoints: ker(B) != 0 -> G_{C_4}(3) is singular!
    G_c4 = p1699.build_graph_matrix(4, [(0, 1), (1, 2), (2, 3), (3, 0)], 3 * sp.eye(4))
    assert G_c4.det() == 0

    # Odd cycle C_5 (odd-unicyclic): ker(B) = 0 -> strictly PD and exact M(C_5)!
    W = p1699.build_witness_matrices()
    G_c5 = W["C5_3"]
    assert p1699.is_pd_exact(G_c5)
    assert G_c5.det() == 128
    dag_c5 = p1699.enumerate_reverse_link_dag(G_c5)
    assert len(dag_c5) == 10  # 5 edges + 5 two-matchings of C_5


def test_theorem2_sharpness_a3_and_shared_midpoint_c4():
    W = p1699.build_witness_matrices()
    # K3(2) escapes M(K3) to rank 3 (12 contractions), while K3(3) locks strictly to 3 edges
    G_k3_2 = W["K3_2"]
    G_k3_3 = W["K3_3"]
    assert G_k3_2.det() == 4 and p1699.is_pd_exact(G_k3_2)
    assert G_k3_3.det() == 32 and p1699.is_pd_exact(G_k3_3)
    _, moves_2 = classify(G_k3_2)
    _, moves_3 = classify(G_k3_3)
    assert len(moves_2) == 12 and max(len(m) for m in moves_2) == 3
    assert len(moves_3) == 3 and max(len(m) for m in moves_3) == 1

    # Shared-midpoint C_4 realization (det = 1) realizes all 6 non-empty faces of M(C_4)
    G_c4s = W["C4_shared"]
    assert p1699.is_pd_exact(G_c4s) and G_c4s.det() == 1
    _, moves_c4s = classify(G_c4s)
    assert len(moves_c4s) == 6
    assert sum(1 for m in moves_c4s if len(m) == 1) == 4
    assert sum(1 for m in moves_c4s if len(m) == 2) == 2
    for seq in moves_c4s:
        check_slice(G_c4s, seq)


# ============================================================================
# Theorem 3: Non-Confluence, Rank-Gap Witnesses, Factor-2 Family & AND-Gate
# ============================================================================


def test_theorem3_nonunique_normal_forms_and_minimal_rank_gaps():
    W = p1699.build_witness_matrices()

    # 1. Rank-5 pure-integer non-unique normal form: P3 with diag(10, 11, 12)
    G_p3d = W["P3_diag"]
    assert p1699.is_pd_exact(G_p3d) and G_p3d.det() == 3269
    r1 = p1699.reverse_link_matrix(G_p3d, 0, 3, 1)
    r2 = p1699.reverse_link_matrix(G_p3d, 1, 4, 2)
    assert r1.det() == r2.det() == 2279
    assert [r1[k, k] for k in range(4)] == [10, 11, 12, 21]
    assert [r2[k, k] for k in range(4)] == [10, 11, 12, 19]
    assert classify(r1)[1] == [] and classify(r2)[1] == []

    # 2. Minimal 5x5 half-integer rank-gap matrix (det = 3/2)
    G5 = W["G5_half"]
    assert p1699.leading_minors(G5) == [2, 4, 3, 3, sp.Rational(3, 2)]
    _, moves_5 = classify(G5)
    assert moves_5 == [((0, 3, 1),), ((0, 3, 1), (2, 0, 4)), ((0, 4, 2),)]
    for seq in moves_5:
        check_slice(G5, seq)
    G5_stuck = p1699.reverse_link_matrix(G5, 0, 4, 2)
    assert classify(G5_stuck)[1] == []

    # 2b. Rank <= 4 impossibility over Q + minimal 5x5 pure-integer & unimodular witnesses!
    r4 = p1699.verify_r4_impossibility_symbolic()
    assert set(r4["nonstandard_moves"].keys()) == {(0, 3, 2), (1, 3, 2)}

    G5_Z6 = W["G5_Z6"]
    assert p1699.leading_minors(G5_Z6) == [2, 4, 8, 8, 6]
    _, moves_z6 = classify(G5_Z6)
    assert moves_z6 == [((0, 4, 3),), ((1, 4, 2),), ((1, 4, 2), (0, 3, 1))]
    for seq in moves_z6:
        check_slice(G5_Z6, seq)
    assert p1699.reverse_link_matrix(G5_Z6, 0, 4, 3).det() == 8
    assert classify(p1699.reverse_link_matrix(G5_Z6, 0, 4, 3))[1] == []

    G5_Z1 = W["G5_Z1"]
    assert p1699.leading_minors(G5_Z1) == [3, 2, 4, 2, 1]
    assert all(G5_Z1[i, j] > 0 for i in range(5) for j in range(5))
    _, moves_z1 = classify(G5_Z1)
    assert moves_z1 == [((0, 4, 3),), ((1, 4, 2),), ((1, 4, 2), (0, 3, 1))]
    for seq in moves_z1:
        check_slice(G5_Z1, seq)
    assert p1699.reverse_link_matrix(G5_Z1, 0, 4, 3).det() == 2
    assert classify(p1699.reverse_link_matrix(G5_Z1, 0, 4, 3))[1] == []

    # 3. Minimal 6x6 base-vertex pure-integer rank-gap matrix (det = 35)
    G6 = W["G6_int"]
    assert p1699.leading_minors(G6) == [3, 9, 24, 36, 45, 35]
    _, moves_6 = classify(G6)
    assert moves_6 == [((0, 4, 1),), ((0, 4, 1), (0, 5, 3)), ((0, 5, 2),)]
    for seq in moves_6:
        check_slice(G6, seq)
    G6_stuck = p1699.reverse_link_matrix(G6, 0, 5, 2)
    assert G6_stuck.det() == 33 and classify(G6_stuck)[1] == []

    # 4. 7x7 P4(3) and 14x14 P4(3) (+) P4(3) factor-2 rank-gap family
    G_p4 = W["P4_3"]
    assert p1699.leading_minors(G_p4) == [3, 9, 27, 81, 108, 108, 96]
    _, moves_p4 = classify(G_p4)
    assert moves_p4 == [
        ((0, 4, 1),),
        ((0, 4, 1), (2, 6, 3)),
        ((1, 5, 2),),
        ((2, 6, 3),),
    ]
    # Direct sum of 2 copies gives maximal reverse-link sequences of length 2 vs 4
    G_p4_2 = sp.diag(G_p4, G_p4)
    assert p1699.is_pd_exact(G_p4_2) and G_p4_2.det() == 96 * 96
    dag_p4_2 = p1699.enumerate_reverse_link_dag(G_p4_2)
    # Minimal maximal length = 2 (picking middle edge in each copy); max length = 4
    stuck_2 = p1699.reverse_link_matrix(
        p1699.reverse_link_matrix(G_p4_2, 1, 5, 2), 7, 11, 8
    )
    assert p1699.find_reverse_links_via_inverse(stuck_2) == []
    assert max(len(seq) for seq in dag_p4_2.values()) == 4


def test_theorem3_11x11_pd_and_gate():
    G_and = p1699.build_and_gate(M=4)
    assert p1699.is_pd_exact(G_and)
    assert G_and.det() == 2592
    # M = 3 is singular (M = 4 is minimal integer parameter)
    assert p1699.build_and_gate(M=3).det() == 0

    dag = p1699.enumerate_reverse_link_dag(G_and)
    assert len(dag) == 9
    by_depth = {d: [s for s in dag.values() if len(s) == d] for d in (1, 2, 3)}
    assert len(by_depth[1]) == 4
    assert len(by_depth[2]) == 4
    assert by_depth[3] == [((0, 6, 1), (3, 8, 4), (0, 10, 3))]

    # Independent exact rational q-series fiber check on the depth-3 (T,T)+AND contraction
    # Use small slice on the 11 -> 8 contraction directly via check_slice-like check on small m!
    seq = ((0, 6, 1), (3, 8, 4), (0, 10, 3))
    target = G_and.copy()
    T = sp.eye(11)
    for i, b, j in seq:
        T[i, :] += T[b, :]
        T[j, :] += T[b, :]
        target[i, j] -= 1
        target[j, i] -= 1
    keep = [k for k in range(11) if k not in (6, 8, 10)]
    deleted = [6, 8, 10]
    perm = keep + deleted
    T_red = T.extract(keep, perm)
    A_red = target.extract(keep, keep)
    H_red = G_and.extract(perm, perm) - T_red.T * A_red * T_red
    for m in [(1, 1, 0, 1, 1, 0, 0, 0), (1, 1, 1, 1, 1, 1, 0, 0), (2, 1, 0, 2, 1, 0, 0, 0)]:
        assert p1699.check_fiber_rational(H_red, T_red, m, qval=Q(1, 8))


# ============================================================================
# Theorem 4: Codimension-3 Converse, Triangle Obstruction, Atomic Codim-4 Flop
#            & 50-Digit Rogers Dilogarithm Equivalence
# ============================================================================


def test_theorem4_multi_edge_triangle_sweep_and_codim3_converse():
    tri = p1699.verify_multi_edge_triangle_sweep(max_len=7)
    assert sum(t for t, _ in tri.values()) == 846
    assert sum(p for _, p in tri.values()) == 0

    c3 = p1699.verify_codim3_exhaustive()
    assert len(c3["forbidden_verified"]) == 8
    assert c3["sols_1a"] == [(0, 0, 2, True)]
    assert c3["sols_2a"] == [(0, 1, 1, 0, 1, False), (0, 2, 0, 0, 1, True)]
    assert c3["sols_4a"] == [((0, 0, 0), (0, 0, 1), 0, 1, 0, True)]


def test_theorem4_atomic_codim4_c4_flop_counterexample():
    G_swap, T_swap, H_swap, H_link = p1699.build_codim4_c4_flop(3 * sp.eye(4))

    # 1. Strictly PD with exact Sylvester minors; minimal scalar a=3 (a=2 is non-PD)
    assert p1699.leading_minors(G_swap) == [3, 8, 21, 45, 54, 54, 48, 40]
    G_swap_2, _, _, _ = p1699.build_codim4_c4_flop(2 * sp.eye(4))
    assert not p1699.is_pd_exact(G_swap_2)

    # 2. ZERO reverse EKL linking moves
    assert p1699.find_reverse_links_via_inverse(G_swap) == []

    # 3. sieve.py fails to close it with iterated EKL linking
    with pytest.raises(NotImplementedError):
        classify(G_swap)

    # 4. Exact 2x2 contingency-table q-Chu-Vandermonde swap identity (symbolic!)
    q = sp.Symbol("q")

    def poch(k: int):
        out = 1
        for r in range(1, k + 1):
            out *= 1 - q**r
        return out

    for r0, r2, c1 in [(1, 1, 1), (2, 1, 1), (2, 2, 2), (3, 2, 2), (3, 2, 3)]:
        c3 = r0 + r2 - c1
        lo = max(0, c1 - r2)
        hi = min(r0, c1)
        s_swap = sum(
            q ** (t * (r2 - c1 + t))
            / (poch(t) * poch(r0 - t) * poch(c1 - t) * poch(r2 - c1 + t))
            for t in range(lo, hi + 1)
        )
        s_link = sum(
            q ** ((r0 - t) * (c1 - t))
            / (poch(t) * poch(r0 - t) * poch(c1 - t) * poch(r2 - c1 + t))
            for t in range(lo, hi + 1)
        )
        closed = poch(r0 + r2) / (poch(r0) * poch(r2) * poch(c1) * poch(c3))
        assert sp.simplify(s_swap - closed) == 0
        assert sp.simplify(s_link - closed) == 0

    # 5. Exact rational all-fiber check on all 625 fibers in {0..4}^4 at q = 1/8
    for m in product(range(5), repeat=4):
        assert p1699.check_fiber_rational(H_swap, T_swap, m, qval=Q(1, 8))

    # 6. Exact PD threshold M_* via Schur complement on ker(T)
    V = sp.Matrix(
        [
            [-1, 0, -1, 0],
            [-1, -1, 0, 0],
            [0, -1, 0, -1],
            [0, 0, -1, -1],
            [1, 0, 0, 0],
            [0, 1, 0, 0],
            [0, 0, 1, 0],
            [0, 0, 0, 1],
        ]
    )
    U = sp.eye(8)[:, :4].row_join(V)
    M = U.T * H_swap * U
    M_star = -(M[:4, :4] - M[:4, 4:] * M[4:, 4:].inv() * M[4:, :4])
    assert M_star == sp.Matrix(
        [
            [1, -sp.Rational(1, 2), sp.Rational(1, 2), -sp.Rational(1, 2)],
            [-sp.Rational(1, 2), 1, -sp.Rational(1, 2), sp.Rational(1, 2)],
            [sp.Rational(1, 2), -sp.Rational(1, 2), 1, 0],
            [-sp.Rational(1, 2), sp.Rational(1, 2), 0, 1],
        ]
    )


def test_theorem4_codim4_roof_golden_window_and_uniqueness():
    info = p1699.verify_codim4_roof_and_golden_window()
    assert info["G9_3_det"] == 20
    assert info["G_swap_52_det"] == 6
    assert info["sieve_survivors"] == 33 and info["closed_saturated"] == 31

    # Independent rational fiber check on G_swap(5/2*I_4) (same H_swap, T_swap)
    _, T_swap, H_swap, _ = p1699.build_codim4_c4_flop(sp.Rational(5, 2) * sp.eye(4))
    for m in [(1, 1, 1, 1), (2, 1, 2, 1), (2, 2, 2, 2)]:
        assert p1699.check_fiber_rational(H_swap, T_swap, m, qval=Q(1, 8))


def test_theorem4_rogers_dilogarithm_50_digits():
    H_2a, T_2a = p1699.get_linked_H_and_T(2, [(0, 1), (0, 1), (0, 2)])
    H_2b, T_2b = p1699.get_linked_H_and_T(3, [(0, 1), (1, 2), (2, 3)])
    _, T_swap, H_swap, H_link = p1699.build_codim4_c4_flop(3 * sp.eye(4))

    for H_m, T_m, Ys in [
        (H_2a, T_2a, ["0.37", "0.61"]),
        (H_2b, T_2b, ["0.29", "0.43", "0.58"]),
        (H_link, T_swap, ["0.23", "0.41", "0.53", "0.67"]),
        (H_swap, T_swap, ["0.23", "0.41", "0.53", "0.67"]),
    ]:
        rs, ry, rl = p1699.verify_rogers_variety(H_m, T_m, Ys, dps=60)
        assert rs < 1e-50
        assert ry < 1e-50
        assert rl < 1e-50


def test_lean_file_hygiene_and_sos_certificates():
    lean_path = _REPO_ROOT / "lean" / "NahmContractionRigidity1699.lean"
    src = lean_path.read_text(encoding="utf-8")
    # Strip block and line comments before checking forbidden tokens
    stripped = re.sub(r"/-.*?-/", "", src, flags=re.S)
    stripped = re.sub(r"--[^\n]*", "", stripped)
    for forbidden in ("sorry", "axiom ", "native_decide", "@[extern", "import Mathlib"):
        assert forbidden not in stripped, f"Forbidden token {forbidden!r} in Lean file"

    # Verify SOS certificates regenerate cleanly for every flagship witness
    W = p1699.build_witness_matrices()
    for name in (
        "P3_diag",
        "P3_3",
        "K3_2",
        "K3_3",
        "P4_3",
        "G5_num",
        "G5_Z6",
        "G5_Z1",
        "G6_int",
        "G_swap_3",
        "G9_roof_3",
        "G_and",
    ):
        c, p_int, L_int = p1699.exact_integer_sos_certificate(W[name])
        assert c > 0 and all(v > 0 for v in p_int)
        assert all(L_int[k][k] > 0 for k in range(len(p_int)))
