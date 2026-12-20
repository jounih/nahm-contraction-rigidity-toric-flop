# Inverse Structure, Matching-Complex Realization, Failure of Confluence, Codimension-3 Rigidity, and Codimension-4 Toric-Flop Breakdown of Positive-Definite Nahm Contractions

## Highlights

- **Exact Inverse Characterization & Universal PD Monotonicity:** $(i, b, j)$ is a reverse EKL linking move iff $G(e_b - e_i - e_j) = -(e_i + e_j)$, yielding an $O(r^3)$ detector ($18.1\times$ warm speedup over exact fiber sieving).
- **Odd-Pseudoforest Matching-Complex Realization:** For every odd-pseudoforest $H$ and $A \succeq 3 I_V$, the reverse-linking DAG of $G_H(A)$ is isomorphic to the face poset of the matching complex $\mathcal{M}(H)$.
- **Sharp $r = 5$ Failure of Confluence & Integer PD AND-Gate:** Zero rank gaps for $r \le 4$; explicit unimodular/integer rank-gap witnesses at $r = 5$ and an $11 \times 11$ integer PD 2-input AND-gate ($\det = 2592$).
- **Codimension-3 Rigidity & Sharp Codimension-4 Toric-Flop Breakdown:** Complete converse for $r - d \le 3$ across all $d \ge 1$, proved best possible by an $8 \times 8$ pure-integer PD contraction $G_{\mathrm{swap}}(3I_4)$ ($\det = 40$) with zero reverse EKL links (via a $2 \times 2$ $q$-Chu–Vandermonde toric flop on $C_4$) and an explicit golden-ratio PD window where even the $9 \times 9$ roof fails positive definiteness.
- **84 Zero-Mathlib Lean 4.37.1 Theorems** (`lean/NahmContractionRigidity1699.lean`, `leanchecker --fresh` clean).

## Verification

```bash
lean -DwarningAsError=true lean/NahmContractionRigidity1699.lean
pytest -q tests/test_1699_nahm_contraction_rigidity.py
```
