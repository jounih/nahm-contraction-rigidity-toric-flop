"""Probe 1699: Inverse Structure, Matching-Complex Realization, Failure of
Confluence, Codimension-3 Rigidity, and Codimension-4 Toric-Flop Breakdown
of Positive-Definite Nahm Contractions and Quiver Linking.

Run with:
    python3 -B -W error analysis/1699_nahm_contraction_rigidity_and_nonconfluence.py
"""

from __future__ import annotations

from fractions import Fraction as Q
from itertools import combinations, product
import math
from pathlib import Path
import sys
import time
from typing import Dict, Iterable, List, Sequence, Tuple

import mpmath as mp
import numpy as np
import sympy as sp

_REPO_ROOT = str(Path(__file__).resolve().parent.parent)
if _REPO_ROOT not in sys.path:
    sys.path.insert(0, _REPO_ROOT)

from papers.nahm_collapse.cases import D5, E7, E8
from papers.nahm_collapse.sieve import classify, close, survivors


# ============================================================================
# 1. Core Exact Matrix & EKL Linking Primitives (Theorem 1)
# ============================================================================


def forward_link(G: sp.Matrix, i: int, j: int) -> sp.Matrix:
    """Append the EKL forward-link column b for distinct indices (i, j)."""
    if i == j:
        raise ValueError("forward_link requires distinct indices i != j")
    n = G.rows
    w = sp.eye(n)[:, i] + sp.eye(n)[:, j]
    out = G.row_join(G * w)
    out = out.col_join(w.T * out)
    out[i, j] += 1
    out[j, i] += 1
    return out


def reverse_link_matrix(G: sp.Matrix, i: int, b: int, j: int) -> sp.Matrix:
    """Apply the reverse EKL link (i, b, j): subtract 1 from G[i,j] and delete b."""
    R = G.copy()
    R[i, j] -= 1
    R[j, i] -= 1
    keep = [k for k in range(G.rows) if k != b]
    return R.extract(keep, keep)


def is_reverse_link(G: sp.Matrix, i: int, b: int, j: int) -> bool:
    """Direct O(r) check of G(e_b - e_i - e_j) = -(e_i + e_j)."""
    if len({i, b, j}) != 3:
        return False
    n = G.rows
    for k in range(n):
        val = G[k, b] - G[k, i] - G[k, j]
        want = -1 if k in (i, j) else 0
        if val != want:
            return False
    return True


def find_reverse_links_via_inverse(G: sp.Matrix) -> List[Tuple[int, int, int]]:
    """O(r^3) single-inversion / O(r^2) column-sum reverse-link detector (Theorem 1).

    For invertible symmetric G, (i, b, j) with i < j is a reverse EKL link iff
        (G^{-1})_{:, i} + (G^{-1})_{:, j} = e_i + e_j - e_b.
    """
    Minv = G.inv()
    n = G.rows
    cols = [[Minv[k, c] for k in range(n)] for c in range(n)]
    out: List[Tuple[int, int, int]] = []
    for i in range(n):
        ci = cols[i]
        for j in range(i + 1, n):
            cj = cols[j]
            if ci[i] + cj[i] != 1 or ci[j] + cj[j] != 1:
                continue
            b_hit = -1
            ok = True
            for k in range(n):
                if k == i or k == j:
                    continue
                s = ci[k] + cj[k]
                if s == 0:
                    continue
                if s == -1 and b_hit == -1:
                    b_hit = k
                else:
                    ok = False
                    break
            if ok and b_hit != -1:
                out.append((i, b_hit, j))
    return out


def enumerate_reverse_link_dag(
    G: sp.Matrix,
) -> Dict[Tuple[Tuple[int, ...], Tuple[int, ...]], Tuple[Tuple[int, int, int], ...]]:
    """Enumerate all distinct contraction maps (keep, T) reachable via reverse links."""
    n = G.rows
    maps: Dict[
        Tuple[Tuple[int, ...], Tuple[int, ...]], Tuple[Tuple[int, int, int], ...]
    ] = {}

    def dfs(
        cur_G: sp.Matrix,
        labels: List[int],
        T_mat: sp.Matrix,
        seq: Tuple[Tuple[int, int, int], ...],
    ) -> None:
        for i_idx, b_idx, j_idx in find_reverse_links_via_inverse(cur_G):
            i_l, b_l, j_l = labels[i_idx], labels[b_idx], labels[j_idx]
            nxt_G = reverse_link_matrix(cur_G, i_idx, b_idx, j_idx)
            nxt_lbls = [labels[k] for k in range(len(labels)) if k != b_idx]
            nxt_T = T_mat.copy()
            nxt_T[i_idx, :] += nxt_T[b_idx, :]
            nxt_T[j_idx, :] += nxt_T[b_idx, :]
            keep = [k for k in range(len(labels)) if k != b_idx]
            nxt_T = nxt_T.extract(keep, range(n))
            key = (tuple(nxt_lbls), tuple(int(x) for x in nxt_T))
            nxt_seq = seq + ((i_l, b_l, j_l),)
            if key not in maps:
                maps[key] = nxt_seq
                dfs(nxt_G, nxt_lbls, nxt_T, nxt_seq)

    dfs(G, list(range(n)), sp.eye(n), ())
    return maps


def seq_to_contraction_key(
    n: int, seq: Sequence[Tuple[int, int, int]]
) -> Tuple[Tuple[int, ...], Tuple[int, ...]]:
    """Convert a reverse-link sequence on original indices into canonical (keep, T)."""
    T = sp.eye(n)
    for i, b, j in seq:
        T[i, :] += T[b, :]
        T[j, :] += T[b, :]
    deleted = {b for _, b, _ in seq}
    keep = [k for k in range(n) if k not in deleted]
    T = T.extract(keep, range(n))
    return (tuple(keep), tuple(int(x) for x in T))


def leading_minors(G: sp.Matrix) -> List[sp.Rational]:
    """Compute Sylvester leading principal minors using exact Bareiss determinant."""
    return [G[:k, :k].det(method="bareiss") for k in range(1, G.rows + 1)]


def is_pd_exact(G: sp.Matrix) -> bool:
    """Exact positive-definiteness check via Sylvester's criterion."""
    return G.is_symmetric() and all(m > 0 for m in leading_minors(G))


def exact_integer_sos_certificate(
    G_int: sp.Matrix,
) -> Tuple[int, List[int], List[List[int]]]:
    """Compute an exact integer upper-triangular SOS certificate:
        c * G_int = L^T * diag(p) * L
    with c > 0, p_k > 0, and L upper-triangular with L[k][k] > 0.

    Obtained by clearing denominators of the exact rational LDL^T decomposition
    G_int = U^T * diag(d) * U (U unit upper-triangular).
    """
    n = G_int.rows
    M = [[Q(int(G_int[i, j])) for j in range(n)] for i in range(n)]
    d_rat = [Q(0)] * n
    U_rat = [[Q(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for k in range(n):
        piv = M[k][k] - sum(d_rat[s] * U_rat[s][k] ** 2 for s in range(k))
        if piv <= 0:
            raise ValueError(f"Matrix is not positive definite at pivot {k}: {piv}")
        d_rat[k] = piv
        for j in range(k + 1, n):
            num = M[k][j] - sum(d_rat[s] * U_rat[s][k] * U_rat[s][j] for s in range(k))
            U_rat[k][j] = num / piv

    # Scale each row k of U_rat by the lcm of denominators in row k -> integer row L_k
    row_scales: List[int] = []
    L_int: List[List[int]] = []
    p_rat: List[Q] = []
    for k in range(n):
        s_k = 1
        for j in range(k, n):
            s_k = math.lcm(s_k, U_rat[k][j].denominator)
        row_scales.append(s_k)
        L_int.append([int(U_rat[k][j] * s_k) for j in range(n)])
        # d_rat[k] * (U_k x)^2 = (d_rat[k] / s_k^2) * (L_k x)^2
        p_rat.append(d_rat[k] / Q(s_k * s_k))

    # Clear denominators of p_rat via c = lcm of denominators
    c = 1
    for pr in p_rat:
        c = math.lcm(c, pr.denominator)
    p_int = [int(pr * c) for pr in p_rat]
    g_all = math.gcd(c, *p_int)
    c //= g_all
    p_int = [p // g_all for p in p_int]

    # Verify exact identity c * G_int == L^T diag(p) L
    for i in range(n):
        for j in range(n):
            lhs = c * int(G_int[i, j])
            rhs = sum(p_int[k] * L_int[k][i] * L_int[k][j] for k in range(n))
            assert lhs == rhs, f"SOS mismatch at ({i},{j}): {lhs} != {rhs}"
    return c, p_int, L_int


# ============================================================================
# 2. Graph / Matching-Complex & Witness Matrix Constructors (Theorems 2-4)
# ============================================================================


def build_graph_matrix(
    num_vertices: int, edges: Sequence[Tuple[int, int]], A: sp.Matrix
) -> sp.Matrix:
    """Build G_H(A) = [[A, (A-I)B], [B^T(A-I), B^T(A-I)B]] (Theorem 2)."""
    B = sp.zeros(num_vertices, len(edges))
    for col, (u, v) in enumerate(edges):
        B[u, col] = 1
        B[v, col] = 1
    I = sp.eye(num_vertices)
    return A.row_join((A - I) * B).col_join(
        (B.T * (A - I)).row_join(B.T * (A - I) * B)
    )


def build_witness_matrices() -> Dict[str, sp.Matrix]:
    """Return all canonical witness matrices for Theorems 2, 3, and 4."""
    G_P3_diag = build_graph_matrix(3, [(0, 1), (1, 2)], sp.diag(10, 11, 12))
    G_P3_3 = build_graph_matrix(3, [(0, 1), (1, 2)], 3 * sp.eye(3))
    G_K3_2 = build_graph_matrix(3, [(0, 1), (1, 2), (0, 2)], 2 * sp.eye(3))
    G_K3_3 = build_graph_matrix(3, [(0, 1), (1, 2), (0, 2)], 3 * sp.eye(3))
    G_P4_3 = build_graph_matrix(4, [(0, 1), (1, 2), (2, 3)], 3 * sp.eye(4))
    G_C5_3 = build_graph_matrix(
        5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], 3 * sp.eye(5)
    )

    # Shared-midpoint C4 matching-complex realization (det = 1, half-integer)
    M_C4_shared = sp.Matrix(
        [
            [1, 0, 0, 0, -sp.Rational(1, 2), -sp.Rational(1, 2)],
            [0, 1, 0, 0, -sp.Rational(1, 2), sp.Rational(1, 2)],
            [0, 0, 1, 0, -sp.Rational(1, 2), -sp.Rational(1, 2)],
            [0, 0, 0, 1, sp.Rational(1, 2), -sp.Rational(1, 2)],
            [
                -sp.Rational(1, 2),
                -sp.Rational(1, 2),
                -sp.Rational(1, 2),
                sp.Rational(1, 2),
                2,
                0,
            ],
            [
                -sp.Rational(1, 2),
                sp.Rational(1, 2),
                -sp.Rational(1, 2),
                -sp.Rational(1, 2),
                0,
                2,
            ],
        ]
    )
    G_C4_shared = M_C4_shared.inv()

    # Minimal 5x5 half-integer rank-gap witness (2 * G_num)
    G5_num = sp.Matrix(
        [
            [4, 0, 1, 2, 3],
            [0, 4, -1, 2, -1],
            [1, -1, 2, 0, 1],
            [2, 2, 0, 4, 2],
            [3, -1, 1, 2, 4],
        ]
    )
    G5_half = G5_num / 2

    # Minimal 5x5 pure-integer nonnegative rank-gap witness (det = 6)
    G5_Z6 = sp.Matrix(
        [
            [2, 0, 2, 1, 2],
            [0, 2, 0, 1, 1],
            [2, 0, 4, 1, 3],
            [1, 1, 1, 2, 2],
            [2, 1, 3, 2, 4],
        ]
    )

    # Minimal 5x5 strictly positive unimodular rank-gap witness (det = 1)
    G5_Z1 = sp.Matrix(
        [
            [3, 1, 4, 3, 5],
            [1, 1, 2, 1, 2],
            [4, 2, 8, 5, 9],
            [3, 1, 5, 4, 6],
            [5, 2, 9, 6, 11],
        ]
    )

    # Minimal 6x6 base-vertex pure-integer rank-gap witness (det = 35)
    G6_int = sp.Matrix(
        [
            [3, 0, 0, 0, 2, 2],
            [0, 3, -1, 0, 2, -1],
            [0, -1, 3, 2, -1, 2],
            [0, 0, 2, 3, 0, 2],
            [2, 2, -1, 0, 4, 1],
            [2, -1, 2, 2, 1, 4],
        ]
    )

    # 11x11 pure-integer PD 2-variable P3 + 2-input AND-gate (M=4, det=2592)
    G_and = build_and_gate(M=4)

    # Atomic Codimension-4 C4 q-Chu-Vandermonde Flop (A = 3*I_4, det = 40) & 9x9 PD roof
    G_swap_3, T_swap, H_swap, H_link = build_codim4_c4_flop(3 * sp.eye(4))
    G9_roof_3 = forward_link(G_swap_3, 5, 6)
    G_swap_52, _, _, _ = build_codim4_c4_flop(sp.Rational(5, 2) * sp.eye(4))

    return {
        "P3_diag": G_P3_diag,
        "P3_3": G_P3_3,
        "K3_2": G_K3_2,
        "K3_3": G_K3_3,
        "P4_3": G_P4_3,
        "C5_3": G_C5_3,
        "C4_shared": G_C4_shared,
        "G5_num": G5_num,
        "G5_half": G5_half,
        "G5_Z6": G5_Z6,
        "G5_Z1": G5_Z1,
        "G6_int": G6_int,
        "G_and": G_and,
        "G_swap_3": G_swap_3,
        "G9_roof_3": G9_roof_3,
        "G_swap_52": G_swap_52,
        "T_swap": T_swap,
        "H_swap": H_swap,
        "H_link": H_link,
    }


def build_and_gate(M: int = 4) -> sp.Matrix:
    """11x11 pure-integer PD 2-variable P3 + 2-input AND-gate.

    Var 1: center 0, True=(0,6,1), False=(0,7,2).
    Var 2: center 3, True=(3,8,4), False=(3,9,5).
    Output gate c=10 unlocks (0, 10, 3) iff both True moves fire.
    """
    G10 = build_graph_matrix(6, [(0, 1), (0, 2), (3, 4), (3, 5)], M * sp.eye(6))
    c = sp.zeros(11, 1)
    c[0] = G10[0, 0] + G10[0, 3] - 1
    c[3] = G10[3, 0] + G10[3, 3] - 1
    c[1] = (G10[0, 1] - 1) + G10[3, 1]
    c[2] = G10[0, 2] + G10[3, 2]
    c[4] = G10[0, 4] + (G10[3, 4] - 1)
    c[5] = G10[0, 5] + G10[3, 5]
    c[6] = c[0] + c[1]
    c[7] = c[0] + c[2]
    c[8] = c[3] + c[4]
    c[9] = c[3] + c[5]
    c[10] = G10[0, 0] + G10[3, 3] + 2 * (G10[0, 3] - 1)
    return G10.row_join(c[:10, :]).col_join(c.T)


def build_codim4_c4_flop(
    A: sp.Matrix,
) -> Tuple[sp.Matrix, sp.Matrix, sp.Matrix, sp.Matrix]:
    """Construct the 8x8 atomic codimension-4 C4 toric-flop contraction G_swap(A).

    Obtained from the 4-link C4 model (0,1),(1,2),(3,0),(2,3) by flipping the
    2x2 contingency-table pairing H[b01, b23]: 0 -> 1 and H[b12, b30]: 1 -> 0.
    """
    T = sp.Matrix(
        [
            [1, 0, 0, 0, 1, 0, 1, 0],
            [0, 1, 0, 0, 1, 1, 0, 0],
            [0, 0, 1, 0, 0, 1, 0, 1],
            [0, 0, 0, 1, 0, 0, 1, 1],
        ]
    )
    H_link = sp.Matrix(
        [
            [0, 1, 0, 1, 0, 1, 0, 1],
            [1, 0, 1, 0, 0, 0, 1, 1],
            [0, 1, 0, 1, 0, 0, 0, 0],
            [1, 0, 1, 0, 0, 0, 0, 0],
            [0, 0, 0, 0, 0, 0, 0, 0],
            [1, 0, 0, 0, 0, 0, 1, 0],
            [0, 1, 0, 0, 0, 1, 0, 0],
            [1, 1, 0, 0, 0, 0, 0, 0],
        ]
    )
    H_swap = H_link.copy()
    H_swap[4, 7] = H_swap[7, 4] = 1
    H_swap[5, 6] = H_swap[6, 5] = 0
    G_swap = T.T * A * T + H_swap
    return G_swap, T, H_swap, H_link


# ============================================================================
# 3. Exact Rational Fiber Checks & Codimension-3 Exhaustive Verification
# ============================================================================


def get_linked_H_and_T(
    d: int, seq: Sequence[Tuple[int, int]]
) -> Tuple[sp.Matrix, sp.Matrix]:
    """Compute H = G - T^T A T and T for a sequence of forward links starting at A=0."""
    G = sp.zeros(d)
    T = sp.eye(d)
    for u, v in seq:
        G = forward_link(G, u, v)
        T = T.row_join(T[:, u] + T[:, v])
    return G, T


def check_fiber_rational(
    H: sp.Matrix, T: sp.Matrix, m: Sequence[int], qval: Q = Q(1, 8)
) -> bool:
    """Exact rational verification of sum_{Tn=m} q^{n^T H n / 2} / D(n) = 1 / D(m)."""
    d, r = T.shape
    max_n = sum(m) + 1
    poch = [Q(1)]
    for k in range(1, max_n + 1):
        poch.append(poch[-1] * (1 - qval**k))
    extra_cols = [[int(T[i, j]) for i in range(d)] for j in range(d, r)]
    bounds = [
        min(m[i] // c[i] for i in range(d) if c[i] > 0) for c in extra_cols
    ]
    H_int = [[int(H[i, j]) for j in range(r)] for i in range(r)]
    total = Q(0)
    for ext in product(*(range(b + 1) for b in bounds)):
        rem = [
            m[i] - sum(extra_cols[j][i] * ext[j] for j in range(r - d))
            for i in range(d)
        ]
        if min(rem) < 0:
            continue
        n = rem + list(ext)
        ex2 = 0
        for a in range(r):
            na = n[a]
            if na:
                ex2 += na * na * H_int[a][a]
                for b in range(a + 1, r):
                    nb = n[b]
                    if nb:
                        ex2 += 2 * na * nb * H_int[a][b]
        if ex2 % 2 != 0 or ex2 < 0:
            return False
        den = Q(1)
        for v in n:
            den *= poch[v]
        total += (qval ** (ex2 // 2)) / den
    rhs = Q(1)
    for v in m:
        rhs /= poch[v]
    return total == rhs


def kernel_gram_pd(H: sp.Matrix, T: sp.Matrix) -> bool:
    """Check strict positive definiteness of H restricted to ker(T)."""
    V = sp.Matrix.hstack(*T.nullspace())
    K = V.T * H * V
    return is_pd_exact(K)


def verify_multi_edge_triangle_sweep(max_len: int = 7) -> Dict[int, Tuple[int, int]]:
    """Fast NumPy check across all multi-edge triangle linking sequences up to L."""
    edges = [(0, 1), (1, 2), (0, 2)]
    A = 100.0 * np.eye(3)

    def fwd_np(G: np.ndarray, i: int, j: int) -> np.ndarray:
        n = G.shape[0]
        col = G[:, i] + G[:, j]
        diag = float(col[i] + col[j])
        out = np.empty((n + 1, n + 1), dtype=np.float64)
        out[:n, :n] = G
        out[:n, n] = col
        out[n, :n] = col
        out[n, n] = diag
        out[i, j] += 1.0
        out[j, i] += 1.0
        return out

    stats: Dict[int, Tuple[int, int]] = {}
    for L in range(3, max_len + 1):
        tested = 0
        pd_hits = 0
        for seq in product(edges, repeat=L):
            if seq[0] != (0, 1) or len(set(seq)) < 3:
                continue
            tested += 1
            G = A
            for u, v in seq:
                G = fwd_np(G, u, v)
            if float(np.linalg.eigvalsh(G)[0]) > 1e-9:
                pd_hits += 1
        stats[L] = (tested, pd_hits)
    return stats


def verify_codim3_exhaustive() -> Dict[str, object]:
    """Exhaustively verify all 6 codimension-3 weight patterns and 8 forbidden PD kills."""
    # 1. All 8 forbidden formal codim-3 linked models have explicit integer z in ker(T) with z^T H z = 0
    forbidden_models = [
        ("triangle_K3", 3, [(0, 1), (1, 2), (0, 2)], [1, 0, -1, -1, 1, 0]),
        ("2a_01_01_0b1", 2, [(0, 1), (0, 1), (0, 3)], [2, 1, 1, -1, -1]),
        ("2a_01_0b0_01", 2, [(0, 1), (0, 2), (0, 1)], [0, 0, -1, 0, 1]),
        ("3a_01_01_b0b1", 2, [(0, 1), (0, 1), (2, 3)], [1, 1, 2, -1, -1]),
        ("3b_01_12_b01b12", 3, [(0, 1), (1, 2), (3, 4)], [1, 0, -1, -1, 1, 0]),
        ("5a_01_2b_0c1", 3, [(0, 1), (2, 3), (0, 4)], [1, 1, 1, 0, -1, 0]),
        ("5b_01_2b_2c1", 3, [(0, 1), (2, 3), (2, 4)], [0, 0, 1, 1, -1, 0]),
        ("5d_01_2b_bc1", 3, [(0, 1), (2, 3), (3, 4)], [0, 0, 1, 1, -1, 0]),
    ]
    forbidden_verified = []
    for name, d, seq, z_vec in forbidden_models:
        H, T = get_linked_H_and_T(d, seq)
        z = sp.Matrix(z_vec)
        assert T * z == sp.zeros(d, 1), f"{name}: z not in ker(T)"
        assert any(v != 0 for v in z_vec), f"{name}: z is zero"
        quad_val = int((z.T * H * z)[0])
        assert quad_val <= 0, f"{name}: z^T H z = {quad_val} > 0"
        assert not kernel_gram_pd(H, T), f"{name}: unexpectedly PD"
        forbidden_verified.append((name, z_vec, quad_val))

    # 2. Exhaustive uniqueness checks on non-trivial codim-3 multi-parameter branches
    # 1(a) Triple edge d01=3 (widened to z in range(-2, 6) to cover copositive negative off-diagonals)
    H_1a, T_1a = get_linked_H_and_T(2, [(0, 1), (0, 1), (0, 1)])
    sols_1a = []
    for x in range(5):
        for y in range(5):
            for z in range(-2, 6):
                H = H_1a.copy()
                H[2, 3] = H[3, 2] = x
                H[2, 4] = H[4, 2] = y
                H[3, 4] = H[4, 3] = z
                if (
                    check_fiber_rational(H, T_1a, (2, 2))
                    and check_fiber_rational(H, T_1a, (3, 2))
                    and check_fiber_rational(H, T_1a, (3, 3))
                ):
                    sols_1a.append((x, y, z, kernel_gram_pd(H, T_1a)))
    assert sols_1a == [(0, 0, 2, True)]
    # Confirm copositive candidate (4, 0, -2) passes (2,2) yet fails (3,2) and fails ker(T) PD
    H_1a_neg = H_1a.copy()
    H_1a_neg[2, 3] = H_1a_neg[3, 2] = 4
    H_1a_neg[2, 4] = H_1a_neg[4, 2] = 0
    H_1a_neg[3, 4] = H_1a_neg[4, 3] = -2
    assert check_fiber_rational(H_1a_neg, T_1a, (2, 2))
    assert not check_fiber_rational(H_1a_neg, T_1a, (3, 2))
    assert not kernel_gram_pd(H_1a_neg, T_1a)

    # 1(b) Candidate 3 (H_b0,2=2, H_b1,2=0, H_b2,0=0) ruled out by (1,2,1) and (2,2,1)
    T_1b = sp.Matrix([[1, 0, 0, 1, 1, 0], [0, 1, 0, 1, 1, 1], [0, 0, 1, 0, 0, 1]])
    H_1b_c3 = sp.Matrix(
        [
            [0, 2, 0, 0, 1, 0],
            [2, 0, 1, 0, 1, 0],
            [0, 1, 0, 2, 0, 0],
            [0, 0, 2, 0, 1, 0],
            [1, 1, 0, 1, 2, 0],
            [0, 0, 0, 0, 0, 0],
        ]
    )
    sols_1b_c3 = []
    for u, v in product(range(4), repeat=2):
        H = H_1b_c3.copy()
        H[3, 5] = H[5, 3] = u
        H[4, 5] = H[5, 4] = v
        if check_fiber_rational(H, T_1b, (1, 2, 1)) and check_fiber_rational(
            H, T_1b, (2, 2, 1)
        ):
            sols_1b_c3.append((u, v))
    assert sols_1b_c3 == []

    # 2(a) Repeated-endpoint triple T_c = 2e0 + e1 over d01=2
    H_2a, T_2a = get_linked_H_and_T(2, [(0, 1), (0, 1), (0, 2)])
    sols_2a = []
    for hc0, hc1, h01 in product(range(4), repeat=3):
        H = H_2a.copy()
        H[0, 4] = H[4, 0] = hc0
        H[1, 4] = H[4, 1] = hc1
        H[2, 3] = H[3, 2] = h01
        if not (
            check_fiber_rational(H, T_2a, (3, 1))
            and check_fiber_rational(H, T_2a, (2, 2))
        ):
            continue
        for h0c, h1c in product(range(4), repeat=2):
            H2 = H.copy()
            H2[2, 4] = H2[4, 2] = h0c
            H2[3, 4] = H2[4, 3] = h1c
            if check_fiber_rational(H2, T_2a, (3, 2)) and check_fiber_rational(
                H2, T_2a, (4, 2)
            ):
                sols_2a.append((hc0, hc1, h01, h0c, h1c, kernel_gram_pd(H2, T_2a)))
    assert sols_2a == [(0, 1, 1, 0, 1, False), (0, 2, 0, 0, 1, True)]

    # 2(a)-triple: d01=2 + T_c = e0+e1+e2
    T_2at = sp.Matrix(
        [[1, 0, 0, 1, 1, 1], [0, 1, 0, 1, 1, 1], [0, 0, 1, 0, 0, 1]]
    )
    sols_2at = {}
    for u0, u1, hc in [(0, 1, 1), (1, 0, 0)]:
        found = []
        for h01 in range(3):
            H = sp.zeros(6)
            H[0, 1] = H[1, 0] = 2
            H[4, 4] = 2
            H[4, 0] = H[0, 4] = 1
            H[4, 1] = H[1, 4] = 1
            H[3, 2] = H[2, 3] = u0
            H[4, 2] = H[2, 4] = u1
            H[5, 5] = 2 * hc
            H[3, 4] = H[4, 3] = h01
            if not check_fiber_rational(H, T_2at, (2, 2, 0)):
                continue
            for hc0, hc1, hc2 in product(range(3), repeat=3):
                H[5, 0] = H[0, 5] = hc0
                H[5, 1] = H[1, 5] = hc1
                H[5, 2] = H[2, 5] = hc2
                if not (
                    check_fiber_rational(H, T_2at, (2, 1, 1))
                    and check_fiber_rational(H, T_2at, (1, 2, 1))
                    and check_fiber_rational(H, T_2at, (1, 1, 2))
                ):
                    continue
                for h0c in range(4):
                    for h1c in range(-2, 5):
                        H[3, 5] = H[5, 3] = h0c
                        H[4, 5] = H[5, 4] = h1c
                        if check_fiber_rational(H, T_2at, (2, 2, 1)) and check_fiber_rational(
                            H, T_2at, (2, 2, 2)
                        ):
                            found.append(
                                (hc0, hc1, hc2, h01, h0c, h1c, kernel_gram_pd(H, T_2at))
                            )
        sols_2at[(u0, u1, hc)] = found
    assert sols_2at[(0, 1, 1)] == [(1, 1, 0, 0, 0, 2, True)]
    assert sols_2at[(1, 0, 0)] == [(0, 0, 0, 0, 0, 0, True)]
    # Explicitly confirm the copositive negative off-diagonal branch (h0c=3, h1c=-1)
    # is killed both by ker(T) PD (z1^T H z1 = 0, z2^T H z2 = -10) and by fiber (2,2,2)
    H_2at_neg = sp.Matrix(
        [
            [0, 2, 0, 0, 1, 1],
            [2, 0, 0, 0, 1, 1],
            [0, 0, 0, 0, 1, 0],
            [0, 0, 0, 0, 0, 3],
            [1, 1, 1, 0, 2, -1],
            [1, 1, 0, 3, -1, 2],
        ]
    )
    z_neg1 = sp.Matrix([-2, -2, -1, 0, 1, 1])
    z_neg2 = sp.Matrix([-1, -1, -1, -1, 1, 1])
    assert T_2at * z_neg1 == sp.zeros(3, 1) and (z_neg1.T * H_2at_neg * z_neg1)[0] == 0
    assert T_2at * z_neg2 == sp.zeros(3, 1) and (z_neg2.T * H_2at_neg * z_neg2)[0] == -10
    assert check_fiber_rational(H_2at_neg, T_2at, (2, 2, 1))
    assert not check_fiber_rational(H_2at_neg, T_2at, (2, 2, 2))

    # 2(b)-triple: P3 + T_c = e0+e1+e2
    T_2b = sp.Matrix(
        [[1, 0, 0, 1, 0, 1], [0, 1, 0, 1, 1, 1], [0, 0, 1, 0, 1, 1]]
    )
    sols_2b = {}
    for u0, u1, hc in [(0, 2, 1), (1, 1, 0)]:
        found = []
        for hc0, hc1, hc2 in product(range(3), repeat=3):
            H = sp.zeros(6)
            H[0, 1] = H[1, 0] = 1
            H[1, 2] = H[2, 1] = 1
            H[3, 2] = H[2, 3] = u0
            H[4, 0] = H[0, 4] = u1
            H[5, 5] = 2 * hc
            H[5, 0] = H[0, 5] = hc0
            H[5, 1] = H[1, 5] = hc1
            H[5, 2] = H[2, 5] = hc2
            if not (
                check_fiber_rational(H, T_2b, (2, 1, 1))
                and check_fiber_rational(H, T_2b, (1, 1, 2))
            ):
                continue
            for h01 in range(3):
                H[3, 4] = H[4, 3] = h01
                if not check_fiber_rational(H, T_2b, (1, 2, 1)):
                    continue
                for h0c, h1c in product(range(3), repeat=2):
                    H[3, 5] = H[5, 3] = h0c
                    H[4, 5] = H[5, 4] = h1c
                    if check_fiber_rational(H, T_2b, (2, 2, 1)) and check_fiber_rational(
                        H, T_2b, (1, 2, 2)
                    ):
                        found.append(
                            (hc0, hc1, hc2, h01, h0c, h1c, kernel_gram_pd(H, T_2b))
                        )
        sols_2b[(u0, u1, hc)] = found
    assert sols_2b[(0, 2, 1)] == [(1, 1, 0, 0, 0, 1, True)]
    assert sols_2b[(1, 1, 0)] == [
        (0, 0, 0, 1, 0, 0, True),
        (0, 1, 0, 0, 0, 0, True),
    ]

    # 4(a): d01=1 + two identical triples e0+e1+e2
    H_4a, T_4a = get_linked_H_and_T(3, [(0, 1), (2, 3), (2, 3)])
    sols_4a = []
    for c1_0, c1_1, c1_2, c2_0, c2_1, c2_2 in product(range(2), repeat=6):
        H = H_4a.copy()
        H[4, 0] = H[0, 4] = c1_0
        H[4, 1] = H[1, 4] = c1_1
        H[4, 2] = H[2, 4] = c1_2
        H[5, 0] = H[0, 5] = c2_0
        H[5, 1] = H[1, 5] = c2_1
        H[5, 2] = H[2, 5] = c2_2
        if not (
            check_fiber_rational(H, T_4a, (2, 1, 1))
            and check_fiber_rational(H, T_4a, (1, 2, 1))
            and check_fiber_rational(H, T_4a, (1, 1, 2))
        ):
            continue
        for hb1, hb2 in product(range(3), repeat=2):
            H[3, 4] = H[4, 3] = hb1
            H[3, 5] = H[5, 3] = hb2
            if not check_fiber_rational(H, T_4a, (2, 2, 1)):
                continue
            for h12 in range(3):
                H[4, 5] = H[5, 4] = h12
                if check_fiber_rational(H, T_4a, (2, 2, 2)):
                    sols_4a.append(
                        (
                            (c1_0, c1_1, c1_2),
                            (c2_0, c2_1, c2_2),
                            hb1,
                            hb2,
                            h12,
                            kernel_gram_pd(H, T_4a),
                        )
                    )
    assert sols_4a == [((0, 0, 0), (0, 0, 1), 0, 1, 0, True)]

    return {
        "forbidden_verified": forbidden_verified,
        "sols_1a": sols_1a,
        "sols_2a": sols_2a,
        "sols_2at": sols_2at,
        "sols_2b": sols_2b,
        "sols_4a": sols_4a,
    }


def verify_r4_impossibility_symbolic() -> Dict[str, object]:
    """Verify symbolically that no r <= 4 rational symmetric PD matrix has a rank gap.

    The only codim-2 PD topology on d=2 is G_double(a, b, c) = link(link(A, 0, 1), 0, 1).
    Non-standard reverse links occur ONLY at (a,c)=(2,-1) via (0,3,2) or (b,c)=(2,-1) via
    (1,3,2), and in both cases a second reverse link survives identically to reach rank 2.
    """
    a, b, c = sp.symbols("a b c")
    A2 = sp.Matrix([[a, c], [c, b]])
    G_dbl = forward_link(forward_link(A2, 0, 1), 0, 1)
    nonstd = {}
    for i in range(4):
        for j in range(i + 1, 4):
            for bi in range(4):
                if bi in (i, j) or (i, bi, j) == (0, 3, 1):
                    continue
                w = sp.zeros(4, 1)
                w[bi] = 1
                w[i] = -1
                w[j] = -1
                t = sp.zeros(4, 1)
                t[i] = -1
                t[j] = -1
                sol = sp.solve([sp.simplify((G_dbl * w - t)[k]) for k in range(4)], [a, b, c])
                if sol != []:
                    nonstd[(i, bi, j)] = sol
    assert set(nonstd.keys()) == {(0, 3, 2), (1, 3, 2)}
    # Check that at (a,c)=(2,-1) after (0,3,2), (0,1,2) survives identically in b!
    R = reverse_link_matrix(G_dbl.subs({a: 2, c: -1}), 0, 3, 2)
    w3 = sp.Matrix([-1, 1, -1])
    t3 = sp.Matrix([-1, 0, -1])
    assert sp.simplify(R * w3 - t3) == sp.zeros(3, 1)
    R2 = reverse_link_matrix(R, 0, 1, 2)
    assert R2 == sp.Matrix([[2, -1], [-1, b]])
    return {"nonstandard_moves": nonstd, "final_after_032_012": R2}


def verify_codim4_roof_and_golden_window() -> Dict[str, object]:
    """Verify the 9x9 PD roof G_9(a*I_4), golden-ratio window, and uniqueness of G_swap(3*I_4)."""
    a = sp.Symbol("a")
    G_swap_a, T_swap, _, H_link = build_codim4_c4_flop(a * sp.eye(4))
    G_link_a = T_swap.T * (a * sp.eye(4)) * T_swap + H_link
    G9_from_swap = forward_link(G_swap_a, 5, 6)
    G9_from_link = forward_link(G_link_a, 4, 7)
    assert G9_from_swap == G9_from_link

    det_swap = sp.factor(G_swap_a.det())
    det_link = sp.factor(G_link_a.det())
    det_roof = sp.factor(G9_from_swap.det())
    assert sp.expand(det_swap - (a - 1) * (2 * a - 1) * (2 * a**2 - 5 * a + 1)) == 0
    assert sp.expand(det_link - 4 * a * (a - 1) * (a**2 - 3 * a + 1)) == 0
    assert sp.expand(det_roof - 2 * (a - 1) * (2 * a - 1) * (a**2 - 3 * a + 1)) == 0

    G9_3 = G9_from_swap.subs(a, 3)
    assert is_pd_exact(G9_3) and G9_3.det() == 20
    assert leading_minors(G9_3) == [3, 8, 21, 45, 54, 54, 30, 31, 20]
    assert find_reverse_links_via_inverse(G9_3) == [(4, 8, 7), (5, 8, 6)]

    # Golden-ratio window at a = 5/2 in ((5+sqrt(17))/4, (3+sqrt(5))/2]
    G_swap_52 = G_swap_a.subs(a, sp.Rational(5, 2))
    G_link_52 = G_link_a.subs(a, sp.Rational(5, 2))
    G9_52 = G9_from_swap.subs(a, sp.Rational(5, 2))
    assert is_pd_exact(G_swap_52) and G_swap_52.det() == 6
    assert find_reverse_links_via_inverse(G_swap_52) == []
    assert (not is_pd_exact(G_link_52)) and G_link_52.det() == sp.Rational(-15, 4)
    assert (not is_pd_exact(G9_52)) and G9_52.det() == -3

    # Verify G_swap(3*I_4) has ZERO other proper contractions in ANY codimension 1..7!
    G_swap_3 = G_swap_a.subs(a, 3)
    _, survs = survivors(G_swap_3)
    closed_saturated = 0
    unclosed = []
    for S, mapping, extra in survs:
        if close(G_swap_3, S, mapping) is not None:
            assert extra, f"Unexpected proper linked contraction: {S}, {mapping}"
            closed_saturated += 1
        else:
            unclosed.append((S, mapping, extra))
    assert len(survs) == 33 and closed_saturated == 31 and len(unclosed) == 2
    # Branch 32: S=[0,1,2,3], {6:(0,3), 5:(1,2), 7:(2,3)}, extra=[4] fails n^T H n >= 0 at e_5+e_6!
    A32 = sp.Matrix([[3, 1, 0, 0], [1, 3, 0, 0], [0, 0, 3, 0], [0, 0, 0, 3]])
    T32 = sp.Matrix(
        [[1, 0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 1, 0, 0], [0, 0, 1, 0, 1, 0, 1], [0, 0, 0, 1, 0, 1, 1]]
    )
    H32 = G_swap_3.extract([0, 1, 2, 3, 5, 6, 7], [0, 1, 2, 3, 5, 6, 7]) - T32.T * A32 * T32
    assert H32[4, 5] == -1  # (e_5 + e_6)^T H32 (e_5 + e_6) = -2 < 0!
    return {
        "det_swap": det_swap,
        "det_link": det_link,
        "det_roof": det_roof,
        "G9_3_det": int(G9_3.det()),
        "G_swap_52_det": int(G_swap_52.det()),
        "sieve_survivors": len(survs),
        "closed_saturated": closed_saturated,
    }


# ============================================================================
# 4. Classical Saddle Variety & 50-Digit Rogers Dilogarithm Verification
# ============================================================================


def rogers_L(x: mp.mpf) -> mp.mpf:
    """Rogers dilogarithm L(x) = Li_2(x) + (1/2) log(x) log(1 - x) on (0, 1)."""
    return mp.polylog(2, x) + mp.mpf("0.5") * mp.log(x) * mp.log(1 - x)


def verify_rogers_variety(
    H: sp.Matrix, T: sp.Matrix, Y_strs: Sequence[str], dps: int = 60
) -> Tuple[float, float, float]:
    """Verify the d-parameter saddle variety and Rogers dilogarithm identity."""
    with mp.workdps(dps):
        d, r = T.shape
        H_f = [[mp.mpf(int(H[i, j])) for j in range(r)] for i in range(r)]
        T_f = [[mp.mpf(int(T[a, j])) for j in range(r)] for a in range(d)]
        Y = [mp.mpf(y) for y in Y_strs]

        def F(X: List[mp.mpf]) -> List[mp.mpf]:
            out = []
            for j in range(r):
                pY = mp.mpf(1)
                for a in range(d):
                    if T_f[a][j] != 0:
                        pY *= (1 - Y[a]) ** T_f[a][j]
                pX = mp.mpf(1)
                for k in range(r):
                    if H_f[j][k] != 0:
                        pX *= X[k] ** H_f[j][k]
                out.append(1 - X[j] - pY * pX)
            return out

        X = [mp.mpf("0.5")] * r
        for _ in range(50):
            fv = F(X)
            if max(abs(v) for v in fv) < mp.mpf("1e-56"):
                break
            J = mp.matrix(r, r)
            for j in range(r):
                pY = mp.mpf(1)
                for a in range(d):
                    if T_f[a][j] != 0:
                        pY *= (1 - Y[a]) ** T_f[a][j]
                pX = mp.mpf(1)
                for k in range(r):
                    if H_f[j][k] != 0:
                        pX *= X[k] ** H_f[j][k]
                val = pY * pX
                for k in range(r):
                    J[j, k] = (-1 if j == k else 0) - (
                        val * H_f[j][k] / X[k] if H_f[j][k] != 0 else 0
                    )
            dx = mp.lu_solve(J, mp.matrix([-v for v in fv]))
            X = [X[j] + dx[j] for j in range(r)]

        res_saddle = float(max(abs(v) for v in F(X)))
        res_Y = float(
            max(
                abs(Y[a] - mp.fprod(X[j] ** T_f[a][j] for j in range(r)))
                for a in range(d)
            )
        )
        L_X = sum(rogers_L(1 - x) for x in X)
        L_Y = sum(rogers_L(1 - y) for y in Y)
        res_L = float(abs(L_X - L_Y))
        return res_saddle, res_Y, res_L


# ============================================================================
# 5. Benchmark vs papers/nahm_collapse/sieve.py & Main Driver
# ============================================================================


def benchmark_vs_sieve() -> Dict[str, object]:
    """Compare G^{-1} reverse-link detector vs sieve.py on D5, D5inv, E7, E8, E8inv."""
    cases = [
        ("D5", D5),
        ("D5inv", D5.inv()),
        ("E7", E7),
        ("E8", E8),
        ("E8inv", E8.inv()),
    ]
    # Warm up both
    sieve_results = {}
    inv_results = {}
    t0 = time.perf_counter()
    for name, G in cases:
        _, maps = classify(G)
        sieve_results[name] = {seq_to_contraction_key(G.rows, s) for s in maps}
    t_sieve_1 = time.perf_counter() - t0

    t0 = time.perf_counter()
    for name, G in cases:
        _, maps = classify(G)
        sieve_results[name] = {seq_to_contraction_key(G.rows, s) for s in maps}
    t_sieve_warm = time.perf_counter() - t0

    t0 = time.perf_counter()
    for name, G in cases:
        inv_results[name] = set(enumerate_reverse_link_dag(G).keys())
    t_inv_1 = time.perf_counter() - t0

    t0 = time.perf_counter()
    for name, G in cases:
        inv_results[name] = set(enumerate_reverse_link_dag(G).keys())
    t_inv_warm = time.perf_counter() - t0

    parity = {name: (sieve_results[name] == inv_results[name]) for name, _ in cases}
    counts = {name: len(inv_results[name]) for name, _ in cases}
    assert all(parity.values()), f"Parity failure: {parity}"
    return {
        "counts": counts,
        "parity": parity,
        "t_sieve_first_ms": 1000.0 * t_sieve_1,
        "t_sieve_warm_ms": 1000.0 * t_sieve_warm,
        "t_inv_first_ms": 1000.0 * t_inv_1,
        "t_inv_warm_ms": 1000.0 * t_inv_warm,
        "speedup_warm": t_sieve_warm / t_inv_warm if t_inv_warm > 0 else float("inf"),
    }


def main() -> None:
    print("=== Probe 1699: Nahm Contraction Rigidity, Non-Confluence & Codim-4 Flop ===\n")

    # Theorem 1: Benchmark & Determinant Law
    bench = benchmark_vs_sieve()
    print("[Theorem 1] G^{-1} Reverse-Link Detector vs papers/nahm_collapse/sieve.py:")
    print(f"  Counts: {bench['counts']}  (100% parity: {all(bench['parity'].values())})")
    print(
        f"  sieve.py warm: {bench['t_sieve_warm_ms']:.2f} ms | "
        f"G^-1 DAG warm: {bench['t_inv_warm_ms']:.2f} ms | "
        f"speedup: {bench['speedup_warm']:.2f}x"
    )

    # Check determinant law on sample forward links
    A_test = sp.diag(5, 6, 7)
    G_fwd = forward_link(A_test, 0, 1)
    v01 = sp.Matrix([1, -1, 0])
    det_pred = A_test.det() * (2 - (v01.T * A_test.inv() * v01)[0])
    assert G_fwd.det() == det_pred
    print(f"  Determinant law check: det(link(diag(5,6,7),0,1)) = {G_fwd.det()} == {det_pred}")

    # Theorems 2 & 3: Witness Matrices
    W = build_witness_matrices()
    print("\n[Theorem 2] Matching-Complex Realization & Sharpness:")
    for label in ("P3_3", "K3_2", "K3_3", "P4_3", "C5_3", "C4_shared"):
        G = W[label]
        dag = enumerate_reverse_link_dag(G)
        _, smaps = classify(G)
        assert len(dag) == len(smaps)
        print(
            f"  {label:10s} ({G.rows}x{G.rows}): PD={is_pd_exact(G)}, "
            f"det={G.det()}, contractions={len(dag)}, "
            f"max_depth={max(len(v) for v in dag.values())}"
        )

    print("\n[Theorem 3] Failure of Confluence, Rank Gaps & 11x11 AND-Gate:")
    G_p3d = W["P3_diag"]
    r1 = reverse_link_matrix(G_p3d, 0, 3, 1)
    r2 = reverse_link_matrix(G_p3d, 1, 4, 2)
    assert r1.det() == r2.det() == 2279
    assert [r1[k, k] for k in range(4)] == [10, 11, 12, 21]
    assert [r2[k, k] for k in range(4)] == [10, 11, 12, 19]
    assert find_reverse_links_via_inverse(r1) == []
    assert find_reverse_links_via_inverse(r2) == []
    print(
        f"  P3_diag (det={G_p3d.det()}): non-isomorphic rank-4 irreducible outputs "
        f"diag [10,11,12,21] vs [10,11,12,19], equal det={r1.det()}"
    )

    G5 = W["G5_half"]
    G5_Z6 = W["G5_Z6"]
    G5_Z1 = W["G5_Z1"]
    G6 = W["G6_int"]
    G6_stuck = reverse_link_matrix(G6, 0, 5, 2)
    r4_check = verify_r4_impossibility_symbolic()
    assert leading_minors(G5) == [2, 4, 3, 3, sp.Rational(3, 2)]
    assert leading_minors(G5_Z6) == [2, 4, 8, 8, 6]
    assert leading_minors(G5_Z1) == [3, 2, 4, 2, 1]
    assert leading_minors(G6) == [3, 9, 24, 36, 45, 35]
    assert classify(G6_stuck)[1] == []
    print(f"  r <= 4 impossibility over Q: non-standard G_double moves = {list(r4_check['nonstandard_moves'].keys())} (both still reach rank 2)")
    print(f"  G5_half (5x5, det={G5.det()}): minors={leading_minors(G5)}, moves={classify(G5)[1]}")
    print(f"  G5_Z6   (5x5, det={G5_Z6.det()}): minors={leading_minors(G5_Z6)}, moves={classify(G5_Z6)[1]}")
    print(f"  G5_Z1   (5x5, det={G5_Z1.det()}): minors={leading_minors(G5_Z1)}, moves={classify(G5_Z1)[1]}")
    print(
        f"  G6_int  (6x6 base-vertex, det={G6.det()}): minors={leading_minors(G6)}, "
        f"moves={classify(G6)[1]}, stuck det={G6_stuck.det()}"
    )

    G_and = W["G_and"]
    dag_and = enumerate_reverse_link_dag(G_and)
    assert G_and.det() == 2592
    assert len(dag_and) == 9
    depth3 = [seq for seq in dag_and.values() if len(seq) == 3]
    assert depth3 == [((0, 6, 1), (3, 8, 4), (0, 10, 3))]
    print(
        f"  G_and  (11x11, det={G_and.det()}): PD={is_pd_exact(G_and)}, "
        f"total DAG states={len(dag_and)}, unique depth-3={(depth3[0])}"
    )

    # Theorem 4: Codimension-3 Converse, Triangle Sweep, Codimension-4 Atomic C4 Flop, & Rogers Dilog
    print("\n[Theorem 4] Multi-Edge Triangle Sweep, Codim-3 Rigidity, & Codim-4 Atomic Flop:")
    tri_stats = verify_multi_edge_triangle_sweep(max_len=7)
    tot_tri = sum(t for t, _ in tri_stats.values())
    tot_pd = sum(p for _, p in tri_stats.values())
    assert tot_pd == 0
    print(f"  Multi-edge triangle sweep (L=3..7): {tot_tri} sequences tested, {tot_pd} PD")

    c3 = verify_codim3_exhaustive()
    print(
        f"  Codimension-3 exhaustive check: {len(c3['forbidden_verified'])}/8 forbidden "
        f"formal models killed by explicit ker(T) witnesses; all 6 weight patterns closed"
    )

    G_swap = W["G_swap_3"]
    T_swap = W["T_swap"]
    H_swap = W["H_swap"]
    assert is_pd_exact(G_swap)
    assert leading_minors(G_swap) == [3, 8, 21, 45, 54, 54, 48, 40]
    assert find_reverse_links_via_inverse(G_swap) == []
    # Check sieve.py raises NotImplementedError on G_swap_3!
    sieve_raised = False
    try:
        classify(G_swap)
    except NotImplementedError:
        sieve_raised = True
    assert sieve_raised
    # Check ALL 625 fibers in {0..4}^4 at q = 1/8!
    for m in product(range(5), repeat=4):
        assert check_fiber_rational(H_swap, T_swap, m, qval=Q(1, 8)), f"Failed at {m}"
    roof_info = verify_codim4_roof_and_golden_window()
    print(
        f"  ATOMIC CODIM-4 C4 FLOP G_swap(3*I_4) (8x8, det={G_swap.det()}): "
        f"PD=True, rlinks=0, sieve=NotImplementedError, 625/625 fibers in {{0..4}}^4 EXACT, "
        f"unique across all codim 1..7 ({roof_info['closed_saturated']}/33 saturated + 1 neg-H)!"
    )
    print(
        f"  9x9 PD ROOF G_9(3*I_4) (det={roof_info['G9_3_det']}) & GOLDEN-RATIO WINDOW (a=5/2): "
        f"G_swap(5/2*I_4) PD (det={roof_info['G_swap_52_det']}), while G_link (det=-15/4) & G_9 (det=-3) FAIL PD!"
    )

    # 50-digit Rogers dilogarithm equivalence
    print("\n[Theorem 4] 50-Digit Classical Saddle Variety & Rogers Dilogarithm Equivalence:")
    H_2a, T_2a = get_linked_H_and_T(2, [(0, 1), (0, 1), (0, 2)])
    H_2b, T_2b = get_linked_H_and_T(3, [(0, 1), (1, 2), (2, 3)])
    for name, H_m, T_m, Ys in [
        ("Codim-3 2(a) (2e0+e1)", H_2a, T_2a, ["0.37", "0.61"]),
        ("Codim-3 2(b) P3+triple", H_2b, T_2b, ["0.29", "0.43", "0.58"]),
        ("Codim-4 C4 linked", W["H_link"], T_swap, ["0.23", "0.41", "0.53", "0.67"]),
        ("Codim-4 C4 ATOMIC FLOP", H_swap, T_swap, ["0.23", "0.41", "0.53", "0.67"]),
    ]:
        rs, ry, rl = verify_rogers_variety(H_m, T_m, Ys)
        assert rs < 1e-50 and ry < 1e-50 and rl < 1e-50
        print(f"  {name:24s} | saddle={rs:.2e} | Y={ry:.2e} | Rogers_L={rl:.2e}")

    # Verify exact integer SOS certificates exist for all Lean witnesses
    print("\n[Lean SOS Certificates] Exact c * G = L^T diag(p) L summary:")
    for label, M in [
        ("P3_3", W["P3_3"]),
        ("P3_diag", W["P3_diag"]),
        ("K3_2", W["K3_2"]),
        ("K3_3", W["K3_3"]),
        ("P4_3", W["P4_3"]),
        ("2*C4_shared", 2 * W["C4_shared"]),
        ("G5_num", W["G5_num"]),
        ("G5_Z6", W["G5_Z6"]),
        ("G5_Z1", W["G5_Z1"]),
        ("G6_int", W["G6_int"]),
        ("G6_stuck", G6_stuck),
        ("G_swap_3", W["G_swap_3"]),
        ("G9_roof_3", W["G9_roof_3"]),
        ("2*G_swap_52", 2 * W["G_swap_52"]),
        ("G_and", W["G_and"]),
    ]:
        c, p_int, _ = exact_integer_sos_certificate(M)
        print(f"  {label:12s} ({M.rows:2d}x{M.rows:2d}): c={c}, p={p_int}")


if __name__ == "__main__":
    main()
