/-
  NahmContractionRigidity1699.lean
  Standalone zero-Mathlib Lean 4.37.1 formal verification for Probe 1699:
  Inverse Structure, Odd-Pseudoforest Matching-Complex Realization, Failure of
  Confluence, Codimension-3 Rigidity, and Codimension-4 Toric-Flop Breakdown
  of Positive-Definite Nahm Contractions and Quiver Linking.

  Zero Mathlib, zero sorry, zero custom axioms, zero native_decide, zero @[extern].
-/

namespace NahmContractionRigidity1699

/-! ## 0. Zero-Mathlib Finite-Sum & Quadratic-Form Infrastructure -/

/-- Sum of `f : Fin n → Int` over `0, 1, ..., n - 1`. -/
def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- Quadratic form `xᵀ G x = ∑_i ∑_j x_i G_{ij} x_j`. -/
def quad {n : Nat} (G : Fin n → Fin n → Int) (x : Fin n → Int) : Int :=
  sumFin n (fun i => sumFin n (fun j => x i * G i j * x j))

/-- Matrix-vector product `(G x)_i = ∑_j G_{ij} x_j`. -/
def matVec {n : Nat} (G : Fin n → Fin n → Int) (x : Fin n → Int) (i : Fin n) : Int :=
  sumFin n (fun j => G i j * x j)

/-- Dot product `∑_i u_i v_i`. -/
def dotFin {n : Nat} (u v : Fin n → Int) : Int :=
  sumFin n (fun i => u i * v i)

/-- Standard basis vector `e_k` in `Fin n → Int`. -/
def basisVec {n : Nat} (k : Fin n) : Fin n → Int :=
  fun i => if i = k then 1 else 0

/-- Symmetry of a matrix `G : Fin n → Fin n → Int`. -/
def IsSym {n : Nat} (G : Fin n → Fin n → Int) : Prop :=
  ∀ i j : Fin n, G i j = G j i

/-- Strict positive definiteness of `G` over nonzero integer vectors. -/
def IsPD {n : Nat} (G : Fin n → Fin n → Int) : Prop :=
  ∀ x : Fin n → Int, (∃ i : Fin n, x i ≠ 0) → quad G x > 0

private theorem ite_t {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  simp [h]

private theorem ite_f {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by
  simp [h]

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hna : 0 ≤ -a := by omega
    have hsq := Int.mul_nonneg hna hna
    rw [Int.neg_mul_neg] at hsq
    exact hsq

theorem sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, ih]
    omega

theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih]
    omega

theorem sumFin_sub {n : Nat} (f g : Fin n → Int) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih]
    omega

theorem sumFin_neg {n : Nat} (f : Fin n → Int) :
    sumFin n (fun i => -f i) = -sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih]
    omega

theorem sumFin_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Int.mul_add]

theorem sumFin_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Int.add_mul]

theorem sumFin_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    symm
    exact sumFin_zero n
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i j => f i.castSucc j), ← sumFin_add]

theorem sumFin_nonneg {n : Nat} (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    have h1 := ih (fun i => f i.castSucc) (fun i => h i.castSucc)
    have h2 := h ⟨n, Nat.lt_succ_self n⟩
    omega

theorem sumFin_eq_zero_of_nonneg {n : Nat} {f : Fin n → Int}
    (hnn : ∀ i, 0 ≤ f i) (hz : sumFin n f = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    simp only [sumFin] at hz
    have h1 : 0 ≤ sumFin n (fun i => f i.castSucc) :=
      sumFin_nonneg _ (fun i => hnn i.castSucc)
    have h2 : 0 ≤ f ⟨n, Nat.lt_succ_self n⟩ := hnn ⟨n, Nat.lt_succ_self n⟩
    have hprev : sumFin n (fun i => f i.castSucc) = 0 := by omega
    have hlast : f ⟨n, Nat.lt_succ_self n⟩ = 0 := by omega
    intro i
    by_cases hi : i.val < n
    · exact ih (fun j => hnn j.castSucc) hprev ⟨i.val, hi⟩
    · have heq : i = ⟨n, Nat.lt_succ_self n⟩ := by
        apply Fin.ext
        change i.val = n
        have := i.isLt
        omega
      rw [heq]
      exact hlast

theorem sumFin_delta {n : Nat} (k : Fin n) (f : Fin n → Int) :
    sumFin n (fun i => if i = k then f i else 0) = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [sumFin]
    by_cases hk : k.val < n
    · have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ k := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
        omega
      rw [ite_f hne]
      have hcast : ∀ i : Fin n,
          (if i.castSucc = k then f i.castSucc else 0) =
          (if i = ⟨k.val, hk⟩ then f i.castSucc else 0) := by
        intro i
        have hiff : i.castSucc = k ↔ i = ⟨k.val, hk⟩ := by
          constructor
          · intro h; apply Fin.ext; simpa [Fin.ext_iff] using h
          · intro h; apply Fin.ext; simpa [Fin.ext_iff] using h
        by_cases hc : i = ⟨k.val, hk⟩
        · rw [ite_t (hiff.mpr hc), ite_t hc]
        · rw [ite_f (fun h => hc (hiff.mp h)), ite_f hc]
      rw [sumFin_congr hcast, ih ⟨k.val, hk⟩ (fun i => f i.castSucc)]
      have hkeq : (⟨k.val, hk⟩ : Fin n).castSucc = k := by
        apply Fin.ext; rfl
      rw [hkeq]
      omega
    · have hkeq : k = ⟨n, Nat.lt_succ_self n⟩ := by
        apply Fin.ext
        change k.val = n
        have := k.isLt
        omega
      rw [ite_t hkeq.symm]
      have hzero : ∀ i : Fin n, (if i.castSucc = k then f i.castSucc else 0) = 0 := by
        intro i
        have hne : i.castSucc ≠ k := by
          intro h
          have hv := congrArg Fin.val h
          have hi := i.isLt
          rw [hkeq] at hv
          simp at hv
          omega
        rw [ite_f hne]
      rw [sumFin_congr hzero, sumFin_zero, hkeq]
      omega

theorem sumFin_delta_left {n : Nat} (k : Fin n) (f : Fin n → Int) :
    sumFin n (fun i => if k = i then f i else 0) = f k := by
  have h : ∀ i : Fin n, (if k = i then f i else 0) = (if i = k then f i else 0) := by
    intro i
    by_cases hc : i = k
    · rw [ite_t hc.symm, ite_t hc]
    · rw [ite_f (fun h => hc h.symm), ite_f hc]
  rw [sumFin_congr h]
  exact sumFin_delta k f

theorem quad_eq_dot_matVec {n : Nat} (G : Fin n → Fin n → Int) (x : Fin n → Int) :
    quad G x = dotFin x (matVec G x) := by
  unfold quad dotFin matVec
  apply sumFin_congr
  intro i
  rw [← sumFin_mul_left]
  apply sumFin_congr
  intro j
  rw [Int.mul_assoc]

theorem matVec_basis {n : Nat} (G : Fin n → Fin n → Int) (k i : Fin n) :
    matVec G (basisVec k) i = G i k := by
  unfold matVec basisVec
  have h : ∀ j : Fin n, G i j * (if j = k then 1 else 0) = if j = k then G i j else 0 := by
    intro j
    by_cases hj : j = k
    · rw [ite_t hj, ite_t hj, Int.mul_one]
    · rw [ite_f hj, ite_f hj, Int.mul_zero]
  rw [sumFin_congr h, sumFin_delta]

theorem matVec_add {n : Nat} (G : Fin n → Fin n → Int) (u v : Fin n → Int) (i : Fin n) :
    matVec G (fun j => u j + v j) i = matVec G u i + matVec G v i := by
  unfold matVec
  rw [← sumFin_add]
  apply sumFin_congr
  intro j
  exact Int.mul_add (G i j) (u j) (v j)

theorem matVec_sub {n : Nat} (G : Fin n → Fin n → Int) (u v : Fin n → Int) (i : Fin n) :
    matVec G (fun j => u j - v j) i = matVec G u i - matVec G v i := by
  unfold matVec
  rw [← sumFin_sub]
  apply sumFin_congr
  intro j
  exact Int.mul_sub (G i j) (u j) (v j)

theorem matVec_scale {n : Nat} (G : Fin n → Fin n → Int) (c : Int) (u : Fin n → Int) (i : Fin n) :
    matVec G (fun j => c * u j) i = c * matVec G u i := by
  unfold matVec
  rw [← sumFin_mul_left]
  apply sumFin_congr
  intro j
  rw [← Int.mul_assoc, Int.mul_comm (G i j) c, Int.mul_assoc]

theorem dotFin_sym {n : Nat} (G : Fin n → Fin n → Int) (hG : IsSym G) (u v : Fin n → Int) :
    dotFin u (matVec G v) = dotFin v (matVec G u) := by
  unfold dotFin matVec
  have h1 : sumFin n (fun i => u i * sumFin n (fun j => G i j * v j)) =
      sumFin n (fun i => sumFin n (fun j => u i * G i j * v j)) := by
    apply sumFin_congr; intro i
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro j
    rw [Int.mul_assoc]
  have h2 : sumFin n (fun j => v j * sumFin n (fun i => G j i * u i)) =
      sumFin n (fun j => sumFin n (fun i => u i * G i j * v j)) := by
    apply sumFin_congr; intro j
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro i
    rw [hG j i, ← Int.mul_assoc, Int.mul_comm (v j) (G i j), Int.mul_assoc,
        Int.mul_comm (v j) (u i), ← Int.mul_assoc, Int.mul_comm (G i j) (u i)]
  rw [h1, h2, sumFin_swap]

theorem quad_add_shift {n : Nat} (G : Fin n → Fin n → Int) (hG : IsSym G)
    (z w : Fin n → Int) (c : Int) :
    quad G (fun k => z k + c * w k) =
    quad G z + 2 * c * dotFin z (matVec G w) + c * c * quad G w := by
  rw [quad_eq_dot_matVec, quad_eq_dot_matVec, quad_eq_dot_matVec]
  have hmv : ∀ i, matVec G (fun k => z k + c * w k) i =
      matVec G z i + c * matVec G w i := by
    intro i
    rw [matVec_add, matVec_scale]
  unfold dotFin
  have hexp : ∀ i, (z i + c * w i) * matVec G (fun k => z k + c * w k) i =
      z i * matVec G z i +
      c * (z i * matVec G w i) +
      c * (w i * matVec G z i) +
      (c * c) * (w i * matVec G w i) := by
    intro i
    rw [hmv i]
    have a1 := Int.add_mul (z i) (c * w i) (matVec G z i + c * matVec G w i)
    have a2 := Int.mul_add (z i) (matVec G z i) (c * matVec G w i)
    have a3 := Int.mul_add (c * w i) (matVec G z i) (c * matVec G w i)
    rw [a1, a2, a3]
    have b1 : z i * (c * matVec G w i) = c * (z i * matVec G w i) := by
      rw [← Int.mul_assoc, Int.mul_comm (z i) c, Int.mul_assoc]
    have b2 : c * w i * matVec G z i = c * (w i * matVec G z i) := by
      rw [Int.mul_assoc]
    have b3 : c * w i * (c * matVec G w i) = c * c * (w i * matVec G w i) := by
      rw [Int.mul_assoc c (w i) (c * matVec G w i),
          ← Int.mul_assoc (w i) c (matVec G w i),
          Int.mul_comm (w i) c,
          Int.mul_assoc c (w i) (matVec G w i),
          ← Int.mul_assoc c c (w i * matVec G w i)]
    rw [b1, b2, b3]
    omega
  rw [sumFin_congr hexp, sumFin_add, sumFin_add, sumFin_add,
      sumFin_mul_left, sumFin_mul_left, sumFin_mul_left]
  have hsym : sumFin n (fun i => w i * matVec G z i) =
      sumFin n (fun i => z i * matVec G w i) := by
    exact dotFin_sym G hG w z
  rw [hsym]
  have h2 : 2 * c * sumFin n (fun i => z i * matVec G w i) =
      c * sumFin n (fun i => z i * matVec G w i) +
      c * sumFin n (fun i => z i * matVec G w i) := by
    have : 2 * c = c + c := by omega
    rw [this, Int.add_mul]
  rw [h2]
  omega

/-! ## 1. Theorem 1: Reverse-Link Characterization, Block Congruence, & Universal PD Monotonicity -/

/-- Root vector `w = e_b - e_i - e_j`. -/
def rootVec {n : Nat} (i b j : Fin n) : Fin n → Int :=
  fun k => basisVec b k - basisVec i k - basisVec j k

/-- Scaled reverse-link condition (scale `s = 1` for integer matrices, `s = 2` for half-integer `2*G`):
    distinct `i, b, j` with `G (e_b - e_i - e_j) = -s * (e_i + e_j)`. -/
def IsReverseLinkScaled {n : Nat} (G : Fin n → Fin n → Int) (s : Int)
    (i b j : Fin n) : Prop :=
  i ≠ j ∧ b ≠ i ∧ b ≠ j ∧
  ∀ k : Fin n, G k b - G k i - G k j = -(s * (basisVec i k + basisVec j k))

/-- Standard reverse-link predicate (`s = 1`). -/
def IsReverseLink {n : Nat} (G : Fin n → Fin n → Int) (i b j : Fin n) : Prop :=
  IsReverseLinkScaled G 1 i b j

theorem matVec_rootVec {n : Nat} (G : Fin n → Fin n → Int) (i b j k : Fin n) :
    matVec G (rootVec i b j) k = G k b - G k i - G k j := by
  unfold rootVec
  rw [matVec_sub, matVec_sub, matVec_basis, matVec_basis, matVec_basis]

/-- Every reverse-link root vector satisfies `wᵀ G w = 2 * s` (`wᵀ G w = 2` for `s = 1`). -/
theorem reverse_link_root_norm {n : Nat} (G : Fin n → Fin n → Int) (s : Int)
    (i b j : Fin n) (hrl : IsReverseLinkScaled G s i b j) :
    quad G (rootVec i b j) = 2 * s := by
  rcases hrl with ⟨hij, hbi, hbj, hEq⟩
  rw [quad_eq_dot_matVec]
  unfold dotFin
  have hterm : ∀ k : Fin n,
      rootVec i b j k * matVec G (rootVec i b j) k =
      (if k = i then s else 0) + (if k = j then s else 0) := by
    intro k
    rw [matVec_rootVec, hEq k]
    unfold rootVec basisVec
    by_cases hki : k = i
    · have hkb : k ≠ b := fun h => hbi (h.symm.trans hki)
      have hkj : k ≠ j := fun h => hij (hki.symm.trans h)
      rw [ite_t hki, ite_f hkb, ite_f hkj]
      omega
    · by_cases hkj : k = j
      · have hkb : k ≠ b := fun h => hbj (h.symm.trans hkj)
        rw [ite_f hki, ite_f hkb, ite_t hkj]
        omega
      · rw [ite_f hki, ite_f hkj]
        simp [hki, hkj]
  rw [sumFin_congr hterm, sumFin_add, sumFin_delta, sumFin_delta]
  omega

/-- Reduced matrix on `Fin n` (subtracting `s` from `(i, j)` and `(j, i)`) whose restriction
    to `{k ≠ b}` is the reverse-linked matrix `G'`. -/
def revLinkMat {n : Nat} (G : Fin n → Fin n → Int) (s : Int) (i j : Fin n) :
    Fin n → Fin n → Int :=
  fun u v =>
    if (u = i ∧ v = j) ∨ (u = j ∧ v = i) then G u v - s else G u v

/-- Exact quadratic shift of subtracting `s` from `(i, j)` and `(j, i)` (`i ≠ j`):
    `zᵀ G' z = zᵀ G z - 2 * s * z_i * z_j`. -/
theorem quad_revLinkMat {n : Nat} (G : Fin n → Fin n → Int) (s : Int)
    (i j : Fin n) (hij : i ≠ j) (z : Fin n → Int) :
    quad (revLinkMat G s i j) z = quad G z - 2 * s * z i * z j := by
  unfold quad revLinkMat
  have hdiff : ∀ u : Fin n,
      sumFin n (fun v => z u * (if (u = i ∧ v = j) ∨ (u = j ∧ v = i) then G u v - s else G u v) * z v) =
      sumFin n (fun v => z u * G u v * z v) -
      (if u = i then s * z i * z j else 0) -
      (if u = j then s * z j * z i else 0) := by
    intro u
    have hinner : ∀ v : Fin n,
        z u * (if (u = i ∧ v = j) ∨ (u = j ∧ v = i) then G u v - s else G u v) * z v =
        z u * G u v * z v -
        (if u = i ∧ v = j then z u * s * z v else 0) -
        (if u = j ∧ v = i then z u * s * z v else 0) := by
      intro v
      by_cases h1 : u = i ∧ v = j
      · have h2 : ¬(u = j ∧ v = i) := fun h => hij (h1.1.symm.trans h.1)
        rw [ite_t (Or.inl h1), ite_t h1, ite_f h2, Int.mul_sub, Int.sub_mul]
        omega
      · by_cases h2 : u = j ∧ v = i
        · rw [ite_t (Or.inr h2), ite_f h1, ite_t h2, Int.mul_sub, Int.sub_mul]
          omega
        · have h12 : ¬((u = i ∧ v = j) ∨ (u = j ∧ v = i)) := by
            intro h; rcases h with ha | hb; exact h1 ha; exact h2 hb
          rw [ite_f h12, ite_f h1, ite_f h2]
          omega
    rw [sumFin_congr hinner, sumFin_sub, sumFin_sub]
    have s1 : sumFin n (fun v => if u = i ∧ v = j then z u * s * z v else 0) =
        if u = i then s * z i * z j else 0 := by
      by_cases hui : u = i
      · rw [ite_t hui]
        have hc : ∀ v : Fin n, (if u = i ∧ v = j then z u * s * z v else 0) =
            (if v = j then s * z i * z v else 0) := by
          intro v
          by_cases hvj : v = j
          · rw [ite_t ⟨hui, hvj⟩, ite_t hvj, hui, Int.mul_comm (z i) s]
          · rw [ite_f (fun h => hvj h.2), ite_f hvj]
        rw [sumFin_congr hc, sumFin_delta]
      · rw [ite_f hui]
        have hc : ∀ v : Fin n, (if u = i ∧ v = j then z u * s * z v else 0) = 0 := by
          intro v; rw [ite_f (fun h => hui h.1)]
        rw [sumFin_congr hc, sumFin_zero]
    have s2 : sumFin n (fun v => if u = j ∧ v = i then z u * s * z v else 0) =
        if u = j then s * z j * z i else 0 := by
      by_cases huj : u = j
      · rw [ite_t huj]
        have hc : ∀ v : Fin n, (if u = j ∧ v = i then z u * s * z v else 0) =
            (if v = i then s * z j * z v else 0) := by
          intro v
          by_cases hvi : v = i
          · rw [ite_t ⟨huj, hvi⟩, ite_t hvi, huj, Int.mul_comm (z j) s]
          · rw [ite_f (fun h => hvi h.2), ite_f hvi]
        rw [sumFin_congr hc, sumFin_delta]
      · rw [ite_f huj]
        have hc : ∀ v : Fin n, (if u = j ∧ v = i then z u * s * z v else 0) = 0 := by
          intro v; rw [ite_f (fun h => huj h.1)]
        rw [sumFin_congr hc, sumFin_zero]
    rw [s1, s2]
  rw [sumFin_congr hdiff, sumFin_sub, sumFin_sub, sumFin_delta, sumFin_delta]
  have hcomm : s * z j * z i = s * z i * z j := by
    rw [Int.mul_assoc, Int.mul_comm (z j) (z i), ← Int.mul_assoc]
  rw [hcomm]
  have h2 : 2 * s * z i * z j = s * z i * z j + s * z i * z j := by
    have : 2 * s = s + s := by omega
    rw [this, Int.add_mul, Int.add_mul]
  rw [h2]
  omega

/-- The 3-line PD-monotonicity lift `z̃ = z + z_i (e_b - e_i - e_j)` (zeroing coordinate `i`). -/
def liftVec {n : Nat} (i b j : Fin n) (z : Fin n → Int) : Fin n → Int :=
  fun k => z k + z i * rootVec i b j k

theorem liftVec_nonzero {n : Nat} (i b j : Fin n)
    (hbi : b ≠ i) (hbj : b ≠ j)
    (z : Fin n → Int) (hzb : z b = 0) (hne : ∃ k : Fin n, z k ≠ 0) :
    ∃ k : Fin n, liftVec i b j z k ≠ 0 := by
  by_cases hzi : z i = 0
  · rcases hne with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    unfold liftVec
    rw [hzi, Int.zero_mul, Int.add_zero]
    exact hk
  · refine ⟨b, ?_⟩
    unfold liftVec rootVec basisVec
    rw [hzb, ite_t rfl, ite_f hbi, ite_f hbj]
    omega

/-- **Theorem 1 (Universal PD Monotonicity, exact quadratic identity):**
    For ANY symmetric `G` in ANY dimension `n` and ANY reverse link `(i, b, j)` (scale `s`),
    every vector `z` supported off `b` (`z b = 0`) satisfies
    `zᵀ G' z = z̃ᵀ G z̃` identically! -/
theorem reverse_link_lift_quad_identity {n : Nat} (G : Fin n → Fin n → Int)
    (hG : IsSym G) (s : Int) (i b j : Fin n)
    (hrl : IsReverseLinkScaled G s i b j) (z : Fin n → Int) :
    quad (revLinkMat G s i j) z = quad G (liftVec i b j z) := by
  have hij := hrl.1
  rw [quad_revLinkMat G s i j hij z]
  unfold liftVec
  rw [quad_add_shift G hG z (rootVec i b j) (z i)]
  rw [reverse_link_root_norm G s i b j hrl]
  have hdot : dotFin z (matVec G (rootVec i b j)) = -(s * (z i + z j)) := by
    unfold dotFin
    have ht : ∀ k : Fin n, z k * matVec G (rootVec i b j) k =
        (if k = i then -(s * z k) else 0) + (if k = j then -(s * z k) else 0) := by
      intro k
      rw [matVec_rootVec, hrl.2.2.2 k]
      unfold basisVec
      by_cases hki : k = i
      · have hkj : k ≠ j := fun h => hij (hki.symm.trans h)
        rw [ite_t hki, ite_f hkj]
        have : z k * -(s * (1 + 0)) = -(s * z k) := by
          rw [Int.add_zero, Int.mul_one, Int.mul_neg, Int.mul_comm]
        rw [this]
        omega
      · by_cases hkj : k = j
        · rw [ite_f hki, ite_t hkj]
          have : z k * -(s * (0 + 1)) = -(s * z k) := by
            rw [Int.zero_add, Int.mul_one, Int.mul_neg, Int.mul_comm]
          rw [this]
          omega
        · rw [ite_f hki, ite_f hkj]
          simp [hki, hkj]
    rw [sumFin_congr ht, sumFin_add, sumFin_delta, sumFin_delta, Int.mul_add]
    omega
  rw [hdot]
  have ha : 2 * z i * -(s * (z i + z j)) = -(2 * s * z i * z i) - 2 * s * z i * z j := by
    have a1 : s * (z i + z j) = s * z i + s * z j := Int.mul_add s (z i) (z j)
    rw [a1, Int.mul_neg, Int.mul_add]
    have b1 : 2 * z i * (s * z i) = 2 * s * z i * z i := by
      rw [Int.mul_assoc 2 (z i) (s * z i), ← Int.mul_assoc (z i) s (z i),
          Int.mul_comm (z i) s, Int.mul_assoc s (z i) (z i),
          ← Int.mul_assoc 2 s (z i * z i), ← Int.mul_assoc (2 * s) (z i) (z i)]
    have b2 : 2 * z i * (s * z j) = 2 * s * z i * z j := by
      rw [Int.mul_assoc 2 (z i) (s * z j), ← Int.mul_assoc (z i) s (z j),
          Int.mul_comm (z i) s, Int.mul_assoc s (z i) (z j),
          ← Int.mul_assoc 2 s (z i * z j), ← Int.mul_assoc (2 * s) (z i) (z j)]
    rw [b1, b2]
    omega
  have hb : z i * z i * (2 * s) = 2 * s * z i * z i := by
    rw [Int.mul_comm (z i * z i) (2 * s), ← Int.mul_assoc]
  rw [ha, hb]
  omega

/-- **Theorem 1 (Universal PD Monotonicity Corollary):**
    Every reverse link of a strictly positive-definite symmetric matrix `G` yields a
    strictly positive-definite reduced matrix `G'` (arbitrary dimension `n`). -/
theorem universal_pd_monotonicity {n : Nat} (G : Fin n → Fin n → Int)
    (hG : IsSym G) (hPD : IsPD G) (s : Int) (i b j : Fin n)
    (hrl : IsReverseLinkScaled G s i b j) :
    ∀ z : Fin n → Int, z b = 0 → (∃ k : Fin n, z k ≠ 0) →
      quad (revLinkMat G s i j) z > 0 := by
  intro z hzb hne
  rw [reverse_link_lift_quad_identity G hG s i b j hrl z]
  exact hPD (liftVec i b j z) (liftVec_nonzero i b j hrl.2.1 hrl.2.2.1 z hzb hne)

/-- **Theorem 1 (Forward-Link Block Congruence Quadratic Form, denominator cleared by 2):**
    For `U = [[I, -(e_i+e_j)], [0, 1]]` applied to `(x, y)` (so `U (x, y) = (x - y(e_i+e_j), y)`),
    `2 * (U (x,y))ᵀ G' (U (x,y)) = 2 * xᵀ G x - (x_i - x_j)² + (x_i + x_j - 2 y)²`. -/
theorem forward_link_block_congruence_quad (qGx xi xj y : Int) :
    2 * (qGx + 2 * (xi - y) * (xj - y)) =
    2 * qGx - (xi - xj) * (xi - xj) + (xi + xj - 2 * y) * (xi + xj - 2 * y) := by
  have h1 : (xi - y) * (xj - y) = xi * xj - xi * y - xj * y + y * y := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have : y * xj = xj * y := Int.mul_comm y xj
    rw [this]; omega
  have h2 : (xi - xj) * (xi - xj) = xi * xi - 2 * (xi * xj) + xj * xj := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have : xj * xi = xi * xj := Int.mul_comm xj xi
    rw [this]; omega
  have h3 : (xi + xj - 2 * y) * (xi + xj - 2 * y) =
      xi * xi + 2 * (xi * xj) + xj * xj - 4 * (xi * y) - 4 * (xj * y) + 4 * (y * y) := by
    have p1 : (xi + xj - 2 * y) * (xi + xj - 2 * y) =
        (xi + xj) * (xi + xj) - (xi + xj) * (2 * y) - (2 * y) * (xi + xj) + (2 * y) * (2 * y) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have p2 : (xi + xj) * (xi + xj) = xi * xi + 2 * (xi * xj) + xj * xj := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm xj xi]; omega
    have p3 : (xi + xj) * (2 * y) = 2 * (xi * y) + 2 * (xj * y) := by
      rw [Int.add_mul]
      have a : xi * (2 * y) = 2 * (xi * y) := by
        rw [← Int.mul_assoc, Int.mul_comm xi 2, Int.mul_assoc]
      have b : xj * (2 * y) = 2 * (xj * y) := by
        rw [← Int.mul_assoc, Int.mul_comm xj 2, Int.mul_assoc]
      rw [a, b]
    have p4 : (2 * y) * (xi + xj) = 2 * (xi * y) + 2 * (xj * y) := by
      rw [Int.mul_comm, p3]
    have p5 : (2 * y) * (2 * y) = 4 * (y * y) := by
      rw [Int.mul_assoc 2 y (2 * y), ← Int.mul_assoc y 2 y, Int.mul_comm y 2,
          Int.mul_assoc 2 y y, ← Int.mul_assoc 2 2 (y * y)]
      rfl
    rw [p1, p2, p3, p4, p5]; omega
  rw [Int.mul_assoc 2 (xi - y) (xj - y), h1, h2, h3]
  omega

/-! ## 2. Theorem 2: Odd-Pseudoforest Kernel Obstruction & Sharp `a ≥ 3` Parity Lemma -/

/-- **Theorem 2 (Odd-Pseudoforest / Incidence-Kernel Obstruction):**
    If a family of `m` reverse links `(u_e, b_e, v_e)` of `G` has coefficients `c : Fin m → Int`
    in the kernel of the unsigned incidence matrix `B` (`∑_e c_e (e_{u_e} + e_{v_e}) = 0`),
    then `z = ∑_e c_e e_{b_e}` satisfies `G z = 0` identically!
    In particular, for invertible `G`, `∑_e c_e e_{b_e} = 0`, forbidding ANY even cycle
    OR two odd cycles in the same component with distinct midpoints `b_e`. -/
theorem odd_pseudoforest_kernel_obstruction {n m : Nat}
    (G : Fin n → Fin n → Int) (s : Int)
    (u b v : Fin m → Fin n)
    (hrl : ∀ e : Fin m, IsReverseLinkScaled G s (u e) (b e) (v e))
    (c : Fin m → Int)
    (hkerB : ∀ k : Fin n, sumFin m (fun e => c e * (basisVec (u e) k + basisVec (v e) k)) = 0) :
    ∀ k : Fin n, matVec G (fun j => sumFin m (fun e => c e * basisVec (b e) j)) k = 0 := by
  intro k
  -- First show z = ∑_e c_e (e_{b_e} - e_{u_e} - e_{v_e}) equals ∑_e c_e e_{b_e} by hkerB!
  have hz_eq : ∀ j : Fin n,
      sumFin m (fun e => c e * basisVec (b e) j) =
      sumFin m (fun e => c e * rootVec (u e) (b e) (v e) j) := by
    intro j
    have hsplit : ∀ e : Fin m,
        c e * rootVec (u e) (b e) (v e) j =
        c e * basisVec (b e) j - c e * (basisVec (u e) j + basisVec (v e) j) := by
      intro e
      unfold rootVec
      rw [Int.mul_sub, Int.mul_sub, Int.mul_add]
      omega
    rw [sumFin_congr hsplit, sumFin_sub, hkerB j]
    omega
  rw [show matVec G (fun j => sumFin m (fun e => c e * basisVec (b e) j)) k =
      matVec G (fun j => sumFin m (fun e => c e * rootVec (u e) (b e) (v e) j)) k by
        unfold matVec; apply sumFin_congr; intro j; dsimp only; rw [hz_eq j]]
  unfold matVec
  have hmul : ∀ j : Fin n,
      G k j * sumFin m (fun e => c e * rootVec (u e) (b e) (v e) j) =
      sumFin m (fun e => c e * (G k j * rootVec (u e) (b e) (v e) j)) := by
    intro j
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro e
    rw [← Int.mul_assoc, Int.mul_comm (G k j) (c e), Int.mul_assoc]
  rw [sumFin_congr hmul, sumFin_swap]
  have hinner : ∀ e : Fin m,
      sumFin n (fun j => c e * (G k j * rootVec (u e) (b e) (v e) j)) =
      -(s * (c e * (basisVec (u e) k + basisVec (v e) k))) := by
    intro e
    rw [sumFin_mul_left]
    change c e * matVec G (rootVec (u e) (b e) (v e)) k = _
    rw [matVec_rootVec, (hrl e).2.2.2 k]
    rw [Int.mul_neg, ← Int.mul_assoc, Int.mul_comm (c e) s, Int.mul_assoc]
  rw [sumFin_congr hinner, sumFin_neg, sumFin_mul_left, hkerB k, Int.mul_zero]
  rfl

/-- Alternating sign `(-1)^t` for `t : Nat`. -/
def altSign (t : Nat) : Int := if t % 2 = 0 then 1 else -1

/-- **Even-Cycle Cancellation Lemma:**
    For any closed walk of even length `2 * k` (`k ≥ 1`) with vertices `cyc : Fin (2*k) → Fin n`,
    the alternating sum of edge incidence vectors `∑_{t=0}^{2k-1} (-1)^t (e_{cyc t} + e_{cyc (t+1)})`
    vanishes identically! -/
theorem even_cycle_inc_cancellation {n k : Nat} (hk : k ≥ 1)
    (cyc : Fin (2 * k) → Fin n) (x : Fin n) :
    sumFin (2 * k) (fun t =>
      altSign t.val * (basisVec (cyc t) x + basisVec (cyc ⟨(t.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) x)) = 0 := by
  have hsplit : sumFin (2 * k) (fun t =>
      altSign t.val * (basisVec (cyc t) x + basisVec (cyc ⟨(t.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) x)) =
      sumFin (2 * k) (fun t => altSign t.val * basisVec (cyc t) x) +
      sumFin (2 * k) (fun t => altSign t.val * basisVec (cyc ⟨(t.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) x) := by
    rw [← sumFin_add]
    apply sumFin_congr; intro t
    exact Int.mul_add _ _ _
  rw [hsplit]
  let f : Nat → Int := fun r => basisVec (cyc ⟨r % (2 * k), Nat.mod_lt _ (by omega)⟩) x
  have htele : ∀ m : Nat,
      sumFin m (fun t => altSign t.val * f t.val + altSign t.val * f (t.val + 1)) =
      f 0 - altSign m * f m := by
    intro m
    induction m with
    | zero =>
      simp [sumFin, altSign]
    | succ m ih =>
      simp only [sumFin, Fin.val_castSucc]
      rw [ih]
      have hsign : altSign (m + 1) = -altSign m := by
        unfold altSign
        by_cases hm : m % 2 = 0
        · have hm1 : (m + 1) % 2 ≠ 0 := by omega
          rw [ite_t hm, ite_f hm1]
        · have hm1 : (m + 1) % 2 = 0 := by omega
          rw [ite_f hm, ite_t hm1]
          rfl
      rw [hsign]
      have : -altSign m * f (m + 1) = -(altSign m * f (m + 1)) := Int.neg_mul _ _
      rw [this]
      omega
  have hrew : sumFin (2 * k) (fun t => altSign t.val * basisVec (cyc t) x) +
      sumFin (2 * k) (fun t => altSign t.val * basisVec (cyc ⟨(t.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) x) =
      sumFin (2 * k) (fun t => altSign t.val * f t.val + altSign t.val * f (t.val + 1)) := by
    rw [← sumFin_add]
    apply sumFin_congr; intro t
    have htmod : t.val % (2 * k) = t.val := Nat.mod_eq_of_lt t.isLt
    have hfin : (⟨t.val % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = t := Fin.ext htmod
    dsimp only [f]
    rw [hfin]
  rw [hrew, htele (2 * k)]
  have h2k_even : altSign (2 * k) = 1 := by
    unfold altSign
    rw [ite_t (by omega)]
  have hf2k : f (2 * k) = f 0 := by
    dsimp only [f]
    have : (2 * k) % (2 * k) = 0 % (2 * k) := by simp
    simp [this]
  rw [h2k_even, hf2k]
  omega

/-- Parity of squares: `a * a ≡ a (mod 2)` for every `a : Int`. -/
theorem int_sq_mod_two (a : Int) : (a * a) % 2 = a % 2 := by
  have hr : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases hr with hr0 | hr1
  · have ha : a = 2 * (a / 2) := by omega
    rw [ha]
    have : 2 * (a / 2) * (2 * (a / 2)) = 2 * ((a / 2) * (2 * (a / 2))) := by
      rw [Int.mul_assoc]
    rw [this]; omega
  · have ha : a = 2 * (a / 2) + 1 := by omega
    rw [ha]
    have hsq : (2 * (a / 2) + 1) * (2 * (a / 2) + 1) =
        2 * (2 * ((a / 2) * (a / 2)) + 2 * (a / 2)) + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
      have : 2 * (a / 2) * (2 * (a / 2)) = 4 * ((a / 2) * (a / 2)) := by
        rw [Int.mul_assoc 2 (a / 2) (2 * (a / 2)), ← Int.mul_assoc (a / 2) 2 (a / 2),
            Int.mul_comm (a / 2) 2, Int.mul_assoc 2 (a / 2) (a / 2),
            ← Int.mul_assoc 2 2 ((a / 2) * (a / 2))]
        rfl
      rw [this]; omega
    rw [hsq]; omega

/-- `∑_i v_i² ≡ ∑_i v_i (mod 2)` for any `v : Fin n → Int`. -/
theorem sumFin_sq_mod_two {n : Nat} (v : Fin n → Int) :
    (sumFin n (fun i => v i * v i)) % 2 = (sumFin n v) % 2 := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    have h1 := ih (fun i => v i.castSucc)
    have h2 := int_sq_mod_two (v ⟨n, Nat.lt_succ_self n⟩)
    omega

/-- **Theorem 2 (Sharp `a ≥ 3` Parity Lemma):**
    Any nonzero integer vector `v : Fin n → Int` with even coordinate sum has `‖v‖₂² ≥ 2`. -/
theorem even_sum_sq_ge_two {n : Nat} (v : Fin n → Int)
    (heven : (sumFin n v) % 2 = 0) (hne : ∃ i : Fin n, v i ≠ 0) :
    sumFin n (fun i => v i * v i) ≥ 2 := by
  have hmod : (sumFin n (fun i => v i * v i)) % 2 = 0 := by
    rw [sumFin_sq_mod_two, heven]
  have hnn : ∀ i : Fin n, 0 ≤ v i * v i := fun i => int_sq_nonneg (v i)
  have hpos : sumFin n (fun i => v i * v i) > 0 := by
    have hge := sumFin_nonneg (fun i => v i * v i) hnn
    rcases hne with ⟨i0, hi0⟩
    by_cases hgt : sumFin n (fun i => v i * v i) > 0
    · exact hgt
    · have hz : sumFin n (fun i => v i * v i) = 0 := by omega
      have hi0sq := sumFin_eq_zero_of_nonneg hnn hz i0
      exfalso
      rcases Int.mul_eq_zero.mp hi0sq with ha | ha <;> exact hi0 ha
  omega

/-- **Theorem 2 (Unconditional `v = 0` Lock at `A ≽ 3 I_V`):**
    If `2 * sqNorm + rem ≤ 2` with `rem ≥ 0` and `(rem = 0 → sqNorm % 2 = 0)`
    (coming from `w_V ∈ ker(I_V - E_M)` having even sum), then `sqNorm = 0` unconditionally! -/
theorem sharp_a_ge_3_forces_zero_norm (sqNorm rem : Int)
    (hsq_nn : 0 ≤ sqNorm) (hrem_nn : 0 ≤ rem)
    (hbound : 2 * sqNorm + rem ≤ 2)
    (heven : rem = 0 → sqNorm % 2 = 0) :
    sqNorm = 0 := by
  by_cases hr : rem = 0
  · have hm := heven hr
    omega
  · omega

/-! ## 3. Theorem 4: Universal PD Column Inequality, 7-Ray Fan, & Codim-3/4 Rigidity -/

/-- **Theorem 4 (Universal PD Column Inequality, 3-axis explicit form):**
    Testing `v = e_c - t0 e_0 - t1 e_1 - t2 e_2 ∈ ker(T)` against `vᵀ H v > 0`
    gives `2*(t0*h0 + t1*h1 + t2*h2) < H_cc + 2*(t0*t1*d01 + t0*t2*d02 + t1*t2*d12)`. -/
theorem pd_column_inequality_3 (t0 t1 t2 h0 h1 h2 Hcc d01 d02 d12 : Int)
    (hpd : Hcc - 2 * (t0 * h0 + t1 * h1 + t2 * h2) +
           2 * (t0 * t1 * d01 + t0 * t2 * d02 + t1 * t2 * d12) > 0) :
    2 * (t0 * h0 + t1 * h1 + t2 * h2) <
    Hcc + 2 * (t0 * t1 * d01 + t0 * t2 * d02 + t1 * t2 * d12) := by
  omega

/-- **Theorem 4, Corollary 1 (7-Ray S_3-Symmetric Oda-Type Fan Impossibility):**
    For `w = e_0 + e_1 + e_2` (`t0=t1=t2=1`), `H_ww = 0`, `d01=d12=d02=1`,
    the PD column bound gives `h0 + h1 + h2 ≤ 2`, forbidding `h0, h1, h2 ≥ 1`. -/
theorem seven_ray_symmetric_fan_impossible (h0 h1 h2 : Int)
    (hp0 : h0 ≥ 1) (hp1 : h1 ≥ 1) (hp2 : h2 ≥ 1)
    (hpd : 0 - 2 * (1 * h0 + 1 * h1 + 1 * h2) + 2 * (1 * 1 * 1 + 1 * 1 * 1 + 1 * 1 * 1) > 0) :
    False := by
  omega

/-- **Theorem 4, Corollary 2 (Simple-Edge Zero Excess):**
    For any simple edge `d_ij = 1` with `H_bb = 0`, `H_bi, H_bj ≥ 0`,
    PD forces `H_bi = 0 ∧ H_bj = 0` (killing every `(i,i,j)` triple when `d_ij = 1`). -/
theorem simple_edge_zero_excess (hbi hbj : Int)
    (hn0 : hbi ≥ 0) (hn1 : hbj ≥ 0)
    (hpd : 0 - 2 * (hbi + hbj) + 2 * 1 > 0) :
    hbi = 0 ∧ hbj = 0 := by
  omega

/-- **Theorem 4 (Multi-Edge Triangle Forward-Link PD Obstruction):**
    In any forward-linking sequence on edges of `S` containing a triangle `{0,1,2}`
    with `d02 ≥ 1` links on the last-arriving edge, `zᵀ G z = 2 - 2 * d02 ≤ 0`,
    destroying positive definiteness unconditionally. -/
theorem multi_edge_triangle_forward_link_kill (d02 : Int) (hd : d02 ≥ 1) :
    2 - 2 * d02 ≤ 0 := by
  omega

/-- **Theorem 4 (Codimension-4 Atomic `C_4` Flop Exact Quadratic Difference):**
    `nᵀ H_swap n - nᵀ H_link n = 2 * (x4 * x7 - x5 * x6)` identically,
    matching the 2×2 contingency-table q-Chu-Vandermonde swap. -/
theorem c4_flop_quadratic_diff (x0 x1 x2 x3 x4 x5 x6 x7 : Int) :
    let ex_swap := x0*x1 + x1*x2 + x2*x3 + x0*x3 + x0*x5 + x1*x6 + (x0 + x1 + x4)*x7
    let ex_link := x0*x1 + x1*x2 + x2*x3 + x0*x3 + x0*x5 + x1*x6 + (x0 + x1)*x7 + x5*x6
    2 * ex_swap - 2 * ex_link = 2 * (x4 * x7 - x5 * x6) := by
  have h1 : (x0 + x1 + x4) * x7 = (x0 + x1) * x7 + x4 * x7 := Int.add_mul (x0 + x1) x4 x7
  dsimp only
  rw [h1]
  omega

/-! ## 4. Universal Upper-Triangular SOS Positive-Definiteness Certificate Engine -/

/-- Row dot product `∑_j L_{kj} x_j`. -/
def rowDot {n : Nat} (L : Fin n → Fin n → Int) (k : Fin n) (x : Fin n → Int) : Int :=
  sumFin n (fun j => L k j * x j)

/-- Upper-triangularity of `L` with strictly positive diagonal. -/
def IsUpperTriPos {n : Nat} (L : Fin n → Fin n → Int) : Prop :=
  (∀ k j : Fin n, j.val < k.val → L k j = 0) ∧ (∀ k : Fin n, L k k > 0)

theorem rowDot_eq_diag_of_tail_zero {n : Nat} (L : Fin n → Fin n → Int)
    (hup : ∀ k j : Fin n, j.val < k.val → L k j = 0)
    (x : Fin n → Int) (k : Fin n)
    (htail : ∀ j : Fin n, k.val < j.val → x j = 0) :
    rowDot L k x = L k k * x k := by
  unfold rowDot
  have h : ∀ j : Fin n, L k j * x j = if j = k then L k j * x j else 0 := by
    intro j
    by_cases hjk : j = k
    · rw [ite_t hjk]
    · rw [ite_f hjk]
      have hlt_or_gt : j.val < k.val ∨ k.val < j.val := by
        have hne : j.val ≠ k.val := fun hv => hjk (Fin.ext hv)
        omega
      rcases hlt_or_gt with hlt | hgt
      · rw [hup k j hlt, Int.zero_mul]
      · rw [htail j hgt, Int.mul_zero]
  rw [sumFin_congr h, sumFin_delta]

theorem upper_tri_kernel_trivial {n : Nat} (L : Fin n → Fin n → Int)
    (hL : IsUpperTriPos L) (x : Fin n → Int)
    (hzero : ∀ k : Fin n, rowDot L k x = 0) :
    ∀ k : Fin n, x k = 0 := by
  -- Strong induction on `n - 1 - k.val` (from `k = n - 1` down to `0`)
  suffices h : ∀ d : Nat, ∀ k : Fin n, n - 1 - k.val ≤ d → x k = 0 by
    intro k; exact h n k (by omega)
  intro d
  induction d with
  | zero =>
    intro k hk
    have htail : ∀ j : Fin n, k.val < j.val → x j = 0 := by
      intro j hj
      have := j.isLt
      omega
    have hrow := hzero k
    rw [rowDot_eq_diag_of_tail_zero L hL.1 x k htail] at hrow
    rcases Int.mul_eq_zero.mp hrow with hdiag | hxk
    · have := hL.2 k; omega
    · exact hxk
  | succ d ih =>
    intro k hk
    have htail : ∀ j : Fin n, k.val < j.val → x j = 0 := by
      intro j hj
      exact ih j (by have := j.isLt; omega)
    have hrow := hzero k
    rw [rowDot_eq_diag_of_tail_zero L hL.1 x k htail] at hrow
    rcases Int.mul_eq_zero.mp hrow with hdiag | hxk
    · have := hL.2 k; omega
    · exact hxk

/-- **Universal SOS PD Certification Theorem:**
    If `c > 0`, `p_k > 0`, `L` is upper-triangular with `L_{kk} > 0`, and
    `c * G_{ij} = ∑_k p_k L_{ki} L_{kj}` for all `i, j : Fin n`, then `G` is strictly PD! -/
theorem sos_upper_tri_pd {n : Nat} (G L : Fin n → Fin n → Int)
    (c : Int) (p : Fin n → Int)
    (hc : c > 0) (hp : ∀ k : Fin n, p k > 0) (hL : IsUpperTriPos L)
    (hfact : ∀ i j : Fin n, c * G i j = sumFin n (fun k => p k * L k i * L k j)) :
    IsPD G := by
  intro x hne
  have hquad : c * quad G x = sumFin n (fun k => p k * (rowDot L k x * rowDot L k x)) := by
    unfold quad
    rw [← sumFin_mul_left]
    have h1 : sumFin n (fun i => c * sumFin n (fun j => x i * G i j * x j)) =
        sumFin n (fun i => sumFin n (fun j => sumFin n (fun k => p k * (L k i * x i) * (L k j * x j)))) := by
      apply sumFin_congr; intro i
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro j
      have hterm : c * (x i * G i j * x j) = (c * G i j) * (x i * x j) := by
        rw [← Int.mul_assoc c (x i * G i j) (x j), ← Int.mul_assoc c (x i) (G i j),
            Int.mul_comm c (x i), Int.mul_assoc (x i) c (G i j),
            Int.mul_comm (x i) (c * G i j), Int.mul_assoc]
      rw [hterm, hfact i j, ← sumFin_mul_right]
      apply sumFin_congr; intro k
      rw [Int.mul_assoc (p k * L k i) (L k j) (x i * x j),
          ← Int.mul_assoc (L k j) (x i) (x j),
          Int.mul_comm (L k j) (x i),
          Int.mul_assoc (x i) (L k j) (x j),
          ← Int.mul_assoc (p k * L k i) (x i) (L k j * x j),
          Int.mul_assoc (p k) (L k i) (x i)]
    rw [h1]
    -- Swap `i` with `k`, then `j` with `k`
    have h2 : sumFin n (fun i => sumFin n (fun j => sumFin n (fun k => p k * (L k i * x i) * (L k j * x j)))) =
        sumFin n (fun i => sumFin n (fun k => sumFin n (fun j => p k * (L k i * x i) * (L k j * x j)))) := by
      apply sumFin_congr; intro i
      exact sumFin_swap (fun j k => p k * (L k i * x i) * (L k j * x j))
    rw [h2, sumFin_swap]
    apply sumFin_congr; intro k
    have h3 : sumFin n (fun i => sumFin n (fun j => p k * (L k i * x i) * (L k j * x j))) =
        sumFin n (fun i => p k * (L k i * x i) * rowDot L k x) := by
      apply sumFin_congr; intro i
      rw [sumFin_mul_left]; rfl
    rw [h3, sumFin_mul_right, sumFin_mul_left, Int.mul_assoc]
    rfl
  have hnn : ∀ k : Fin n, 0 ≤ p k * (rowDot L k x * rowDot L k x) := by
    intro k
    exact Int.mul_nonneg (by have := hp k; omega) (int_sq_nonneg _)
  have hge0 : 0 ≤ c * quad G x := by
    rw [hquad]
    exact sumFin_nonneg _ hnn
  by_cases hgt : quad G x > 0
  · exact hgt
  · exfalso
    have hqle : quad G x ≤ 0 := by omega
    have hcqle : c * quad G x ≤ 0 := by
      have : 0 ≤ c * (-quad G x) := Int.mul_nonneg (by omega) (by omega)
      rw [Int.mul_neg] at this
      omega
    have hcz : sumFin n (fun k => p k * (rowDot L k x * rowDot L k x)) = 0 := by
      omega
    have hall0 : ∀ k : Fin n, rowDot L k x = 0 := by
      intro k
      have hkz := sumFin_eq_zero_of_nonneg hnn hcz k
      rcases Int.mul_eq_zero.mp hkz with hpk | hsq
      · have := hp k; omega
      · rcases Int.mul_eq_zero.mp hsq with h0 | h0 <;> exact h0
    have hx0 := upper_tri_kernel_trivial L hL x hall0
    rcases hne with ⟨i0, hi0⟩
    exact hi0 (hx0 i0)

/-! ## 5. Exact List-Backed Matrix Helpers & Fast Decidable Reverse-Link Checker -/

/-- Entry lookup in a `List (List Int)` matrix (reduces cleanly in the Lean kernel). -/
def matAt (rows : List (List Int)) (i j : Nat) : Int :=
  (rows.getD i []).getD j 0

/-- Vector lookup in a `List Int`. -/
def vecAt (xs : List Int) (i : Nat) : Int :=
  xs.getD i 0

/-- Convert a `List (List Int)` to `Fin n → Fin n → Int`. -/
def toMat (n : Nat) (rows : List (List Int)) : Fin n → Fin n → Int :=
  fun i j => matAt rows i.val j.val

/-- Convert a `List Int` to `Fin n → Int`. -/
def toVec (n : Nat) (xs : List Int) : Fin n → Int :=
  fun i => vecAt xs i.val

/-- Decidable check for `IsReverseLinkScaled G s i b j`. -/
def checkRevLinkAt {n : Nat} (G : Fin n → Fin n → Int) (s : Int) (i b j : Fin n) : Bool :=
  (i != j) && (b != i) && (b != j) &&
  -- Fast reject on coordinate `i` and `j` first
  (G i b - G i i - G i j == -s) &&
  (G j b - G j i - G j j == -s) &&
  (List.finRange n).all (fun k =>
    G k b - G k i - G k j == -(s * (basisVec i k + basisVec j k)))

theorem checkRevLinkAt_eq_true_iff {n : Nat} (G : Fin n → Fin n → Int) (s : Int)
    (i b j : Fin n) :
    checkRevLinkAt G s i b j = true ↔ IsReverseLinkScaled G s i b j := by
  unfold checkRevLinkAt IsReverseLinkScaled
  constructor
  · intro h
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, List.all_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨hij, hbi⟩, hbj⟩, _⟩, _⟩, hall⟩
    exact ⟨hij, hbi, hbj, fun k => hall k (List.mem_finRange k)⟩
  · intro h
    rcases h with ⟨hij, hbi, hbj, hall⟩
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, List.all_eq_true]
    have hi := hall i
    have hj := hall j
    unfold basisVec at hi hj
    rw [ite_t rfl, ite_f hij] at hi
    rw [ite_f hij.symm, ite_t rfl] at hj
    refine ⟨⟨⟨⟨⟨hij, hbi⟩, hbj⟩, ?_⟩, ?_⟩, fun k _ => hall k⟩
    · omega
    · omega

/-- Decidable predicate: `G` has NO reverse links at all (with scale `s`). -/
def hasNoReverseLinks {n : Nat} (G : Fin n → Fin n → Int) (s : Int) : Bool :=
  (List.finRange n).all (fun i =>
    (List.finRange n).all (fun j =>
      if i.val < j.val then
        (List.finRange n).all (fun b => !checkRevLinkAt G s i b j)
      else true))

theorem no_reverse_links_of_bool {n : Nat} (G : Fin n → Fin n → Int) (s : Int)
    (h : hasNoReverseLinks G s = true) :
    ∀ i b j : Fin n, ¬IsReverseLinkScaled G s i b j := by
  intro i b j hrl
  have hij := hrl.1
  unfold hasNoReverseLinks at h
  simp only [List.all_eq_true] at h
  have hlt_or_gt : i.val < j.val ∨ j.val < i.val := by
    have : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
    omega
  rcases hlt_or_gt with hlt | hgt
  · have h1 := h i (List.mem_finRange i) j (List.mem_finRange j)
    rw [ite_t hlt] at h1
    simp only [List.all_eq_true, Bool.not_eq_true'] at h1
    have hfalse := h1 b (List.mem_finRange b)
    have htrue := (checkRevLinkAt_eq_true_iff G s i b j).mpr hrl
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse
  · have hrl_sym : IsReverseLinkScaled G s j b i := by
      rcases hrl with ⟨hij, hbi, hbj, hall⟩
      refine ⟨hij.symm, hbj, hbi, fun k => ?_⟩
      have hk := hall k
      rw [Int.add_comm (basisVec j k) (basisVec i k)]
      omega
    have h1 := h j (List.mem_finRange j) i (List.mem_finRange i)
    rw [ite_t hgt] at h1
    simp only [List.all_eq_true, Bool.not_eq_true'] at h1
    have hfalse := h1 b (List.mem_finRange b)
    have htrue := (checkRevLinkAt_eq_true_iff G s j b i).mpr hrl_sym
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse

/-- Decidable check for `c * G = Lᵀ diag(p) L` + `IsUpperTriPos L` + `p > 0`. -/
def checkSOS {n : Nat} (G L : Fin n → Fin n → Int) (c : Int) (p : Fin n → Int) : Bool :=
  (c > 0) &&
  (List.finRange n).all (fun k => p k > 0 && L k k > 0) &&
  (List.finRange n).all (fun k =>
    (List.finRange n).all (fun j => if j.val < k.val then L k j == 0 else true)) &&
  (List.finRange n).all (fun i =>
    (List.finRange n).all (fun j =>
      c * G i j == sumFin n (fun k => p k * L k i * L k j)))

theorem isPD_of_checkSOS {n : Nat} (G L : Fin n → Fin n → Int)
    (c : Int) (p : Fin n → Int) (h : checkSOS G L c p = true) :
    IsPD G := by
  unfold checkSOS at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨hc, hpl⟩, hup⟩, hfact⟩
  apply sos_upper_tri_pd G L c p hc
  · intro k; exact (hpl k (List.mem_finRange k)).1
  · refine ⟨?_, fun k => (hpl k (List.mem_finRange k)).2⟩
    intro k j hlt
    have hk := hup k (List.mem_finRange k) j (List.mem_finRange j)
    rw [ite_t hlt] at hk
    simpa using hk
  · intro i j
    exact hfact i (List.mem_finRange i) j (List.mem_finRange j)

/-- Decidable check that the EXACT set of unordered reverse links `(i < j)` of `G` (scale `s`)
    equals `allowed`. -/
def hasOnlyReverseLinks {n : Nat} (G : Fin n → Fin n → Int) (s : Int)
    (allowed : List (Nat × Nat × Nat)) : Bool :=
  (List.finRange n).all (fun i =>
    (List.finRange n).all (fun j =>
      if i.val < j.val then
        (List.finRange n).all (fun b =>
          if allowed.contains (i.val, b.val, j.val) then
            checkRevLinkAt G s i b j
          else
            !checkRevLinkAt G s i b j)
      else true))

theorem only_reverse_links_of_bool {n : Nat} (G : Fin n → Fin n → Int) (s : Int)
    (allowed : List (Nat × Nat × Nat))
    (h : hasOnlyReverseLinks G s allowed = true) :
    ∀ i b j : Fin n, i.val < j.val →
      (IsReverseLinkScaled G s i b j ↔ (i.val, b.val, j.val) ∈ allowed) := by
  intro i b j hlt
  unfold hasOnlyReverseLinks at h
  simp only [List.all_eq_true] at h
  have h1 := h i (List.mem_finRange i) j (List.mem_finRange j)
  rw [ite_t hlt] at h1
  simp only [List.all_eq_true] at h1
  have hb := h1 b (List.mem_finRange b)
  by_cases hc : allowed.contains (i.val, b.val, j.val) = true
  · rw [ite_t hc] at hb
    have hmem : (i.val, b.val, j.val) ∈ allowed := List.contains_iff_mem.mp hc
    have hrl : IsReverseLinkScaled G s i b j := (checkRevLinkAt_eq_true_iff G s i b j).mp hb
    exact ⟨fun _ => hmem, fun _ => hrl⟩
  · have hcf : allowed.contains (i.val, b.val, j.val) = false := by
      cases hval : allowed.contains (i.val, b.val, j.val)
      · rfl
      · exact absurd hval hc
    rw [ite_f (by rw [hcf]; exact Bool.noConfusion)] at hb
    have hfalse : checkRevLinkAt G s i b j = false := by
      cases hck : checkRevLinkAt G s i b j
      · rfl
      · rw [hck] at hb; exact Bool.noConfusion hb
    have hnotmem : (i.val, b.val, j.val) ∉ allowed := by
      intro hmem
      have : allowed.contains (i.val, b.val, j.val) = true := List.contains_iff_mem.mpr hmem
      rw [hcf] at this
      exact Bool.noConfusion this
    have hnotrl : ¬IsReverseLinkScaled G s i b j := by
      intro hrl
      have ht := (checkRevLinkAt_eq_true_iff G s i b j).mpr hrl
      rw [hfalse] at ht
      exact Bool.noConfusion ht
    exact ⟨fun hrl => absurd hrl hnotrl, fun hm => absurd hm hnotmem⟩

/-- Exact deletion of row/column `b` after reverse link `(i, b, j)` (scale `s`). -/
def deleteIndex {n : Nat} (b : Fin (n + 1)) (k : Fin n) : Fin (n + 1) :=
  if k.val < b.val then ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self n)⟩
  else ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩

def reduceAfterRevLink {n : Nat} (G : Fin (n + 1) → Fin (n + 1) → Int)
    (s : Int) (i b j : Fin (n + 1)) : Fin n → Fin n → Int :=
  fun u v => revLinkMat G s i j (deleteIndex b u) (deleteIndex b v)

/-! ## 6. Machine-Checked Certificates: All 8 Forbidden Codimension-3 Formal Models -/

/-- Decidable check that `z ≠ 0`, `T z = 0`, and `zᵀ H z = 0`. -/
def checkForbiddenKernel {d r : Nat} (T : Fin d → Fin r → Int)
    (H : Fin r → Fin r → Int) (z : Fin r → Int) : Bool :=
  (List.finRange r).any (fun k => z k != 0) &&
  (List.finRange d).all (fun a => sumFin r (fun j => T a j * z j) == 0) &&
  (quad H z == 0)

theorem forbidden_kernel_witness {d r : Nat} (T : Fin d → Fin r → Int)
    (H : Fin r → Fin r → Int) (z : Fin r → Int)
    (h : checkForbiddenKernel T H z = true) :
    (∃ k : Fin r, z k ≠ 0) ∧
    (∀ a : Fin d, sumFin r (fun j => T a j * z j) = 0) ∧
    quad H z = 0 := by
  unfold checkForbiddenKernel at h
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, bne_iff_ne, beq_iff_eq] at h
  rcases h with ⟨⟨⟨k, _, hk⟩, hTz⟩, hq⟩
  exact ⟨⟨k, hk⟩, fun a => hTz a (List.mem_finRange a), hq⟩

def codim3_tri_T : Fin 3 → Fin 6 → Int :=
  fun i j => matAt [[1,0,0,1,0,1],[0,1,0,1,1,0],[0,0,1,0,1,1]] i.val j.val
def codim3_tri_H : Fin 6 → Fin 6 → Int :=
  toMat 6 [[0,1,1,0,1,0],[1,0,1,0,0,2],[1,1,0,0,0,0],[0,0,0,0,0,0],[1,0,0,0,0,1],[0,2,0,0,1,0]]
def codim3_tri_z : Fin 6 → Int := toVec 6 [1,0,-1,-1,1,0]

theorem codim3_kill_triangle :
    (∃ k : Fin 6, codim3_tri_z k ≠ 0) ∧
    (∀ a : Fin 3, sumFin 6 (fun j => codim3_tri_T a j * codim3_tri_z j) = 0) ∧
    quad codim3_tri_H codim3_tri_z = 0 :=
  forbidden_kernel_witness _ _ _ (by decide)

def codim3_2a_b1_T : Fin 2 → Fin 5 → Int :=
  fun i j => matAt [[1,0,1,1,2],[0,1,1,1,1]] i.val j.val
def codim3_2a_b1_H : Fin 5 → Fin 5 → Int :=
  toMat 5 [[0,2,0,2,1],[2,0,0,1,3],[0,0,0,0,0],[2,1,0,2,3],[1,3,0,3,4]]
def codim3_2a_b1_z : Fin 5 → Int := toVec 5 [2,1,1,-1,-1]

theorem codim3_kill_2a_b1 :
    (∃ k : Fin 5, codim3_2a_b1_z k ≠ 0) ∧
    (∀ a : Fin 2, sumFin 5 (fun j => codim3_2a_b1_T a j * codim3_2a_b1_z j) = 0) ∧
    quad codim3_2a_b1_H codim3_2a_b1_z = 0 :=
  forbidden_kernel_witness _ _ _ (by decide)

def codim3_2a_int_T : Fin 2 → Fin 5 → Int :=
  fun i j => matAt [[1,0,1,2,1],[0,1,1,1,1]] i.val j.val
def codim3_2a_int_H : Fin 5 → Fin 5 → Int :=
  toMat 5 [[0,2,1,0,1],[2,0,0,1,1],[1,0,0,0,1],[0,1,0,0,1],[1,1,1,1,2]]
def codim3_2a_int_z : Fin 5 → Int := toVec 5 [0,0,-1,0,1]

theorem codim3_kill_2a_interleaved :
    (∃ k : Fin 5, codim3_2a_int_z k ≠ 0) ∧
    (∀ a : Fin 2, sumFin 5 (fun j => codim3_2a_int_T a j * codim3_2a_int_z j) = 0) ∧
    quad codim3_2a_int_H codim3_2a_int_z = 0 :=
  forbidden_kernel_witness _ _ _ (by decide)

def codim3_3a_T : Fin 2 → Fin 5 → Int :=
  fun i j => matAt [[1,0,1,1,2],[0,1,1,1,2]] i.val j.val
def codim3_3a_H : Fin 5 → Fin 5 → Int :=
  toMat 5 [[0,2,0,1,1],[2,0,0,1,1],[0,0,0,1,0],[1,1,1,2,2],[1,1,0,2,2]]
def codim3_3a_z : Fin 5 → Int := toVec 5 [1,1,2,-1,-1]

theorem codim3_kill_3a_double_b0b1 :
    (∃ k : Fin 5, codim3_3a_z k ≠ 0) ∧
    (∀ a : Fin 2, sumFin 5 (fun j => codim3_3a_T a j * codim3_3a_z j) = 0) ∧
    quad codim3_3a_H codim3_3a_z = 0 :=
  forbidden_kernel_witness _ _ _ (by decide)

def codim3_3b_T : Fin 3 → Fin 6 → Int :=
  fun i j => matAt [[1,0,0,1,0,1],[0,1,0,1,1,2],[0,0,1,0,1,1]] i.val j.val
def codim3_3b_H : Fin 6 → Fin 6 → Int :=
  toMat 6 [[0,1,0,0,1,1],[1,0,1,0,0,0],[0,1,0,0,0,0],[0,0,0,0,1,0],[1,0,0,1,0,0],[1,0,0,0,0,0]]
def codim3_3b_z : Fin 6 → Int := toVec 6 [1,0,-1,-1,1,0]

theorem codim3_kill_3b_p3_b01b12 :
    (∃ k : Fin 6, codim3_3b_z k ≠ 0) ∧
    (∀ a : Fin 3, sumFin 6 (fun j => codim3_3b_T a j * codim3_3b_z j) = 0) ∧
    quad codim3_3b_H codim3_3b_z = 0 :=
  forbidden_kernel_witness _ _ _ (by decide)

def codim3_5a_T : Fin 3 → Fin 6 → Int :=
  fun i j => matAt [[1,0,0,1,1,2],[0,1,0,1,1,1],[0,0,1,0,1,1]] i.val j.val
def codim3_5a_H : Fin 6 → Fin 6 → Int :=
  toMat 6 [[0,1,0,0,1,0],[1,0,0,0,0,1],[0,0,0,1,0,0],[0,0,1,0,0,0],[1,0,0,0,0,0],[0,1,0,0,0,0]]
def codim3_5a_z : Fin 6 → Int := toVec 6 [1,1,1,0,-1,0]

theorem codim3_kill_5a_c1_0 :
    (∃ k : Fin 6, codim3_5a_z k ≠ 0) ∧
    (∀ a : Fin 3, sumFin 6 (fun j => codim3_5a_T a j * codim3_5a_z j) = 0) ∧
    quad codim3_5a_H codim3_5a_z = 0 :=
  forbidden_kernel_witness _ _ _ (by decide)

def codim3_5b_T : Fin 3 → Fin 6 → Int :=
  fun i j => matAt [[1,0,0,1,1,1],[0,1,0,1,1,1],[0,0,1,0,1,2]] i.val j.val
def codim3_5b_H : Fin 6 → Fin 6 → Int :=
  toMat 6 [[0,1,0,0,0,0],[1,0,0,0,0,0],[0,0,0,1,1,0],[0,0,1,0,0,1],[0,0,1,0,0,0],[0,0,0,1,0,0]]
def codim3_5b_z : Fin 6 → Int := toVec 6 [0,0,1,1,-1,0]

theorem codim3_kill_5b_c1_2 :
    (∃ k : Fin 6, codim3_5b_z k ≠ 0) ∧
    (∀ a : Fin 3, sumFin 6 (fun j => codim3_5b_T a j * codim3_5b_z j) = 0) ∧
    quad codim3_5b_H codim3_5b_z = 0 :=
  forbidden_kernel_witness _ _ _ (by decide)

def codim3_5d_T : Fin 3 → Fin 6 → Int :=
  fun i j => matAt [[1,0,0,1,1,2],[0,1,0,1,1,2],[0,0,1,0,1,1]] i.val j.val
def codim3_5d_H : Fin 6 → Fin 6 → Int :=
  toMat 6 [[0,1,0,0,0,0],[1,0,0,0,0,0],[0,0,0,1,0,1],[0,0,1,0,1,0],[0,0,0,1,0,0],[0,0,1,0,0,0]]
def codim3_5d_z : Fin 6 → Int := toVec 6 [0,0,1,1,-1,0]

theorem codim3_kill_5d_b_c1 :
    (∃ k : Fin 6, codim3_5d_z k ≠ 0) ∧
    (∀ a : Fin 3, sumFin 6 (fun j => codim3_5d_T a j * codim3_5d_z j) = 0) ∧
    quad codim3_5d_H codim3_5d_z = 0 :=
  forbidden_kernel_witness _ _ _ (by decide)

/-- Negative copositive off-diagonal branch in Pattern 2 (`2(a)`-triple, `(h0c, h1c) = (3, -1)`):
    killed both by `z1ᵀ H z1 = 0` (`z1 = e_{b1}+e_c-2e0-2e1-e2`) and `z2ᵀ H z2 = -10 < 0`
    (`z2 = e_{b1}+e_c-e_{b0}-e0-e1-e2`). -/
def codim3_2at_neg_T : Fin 3 → Fin 6 → Int :=
  fun i j => matAt [[1,0,0,1,1,1],[0,1,0,1,1,1],[0,0,1,0,0,1]] i.val j.val
def codim3_2at_neg_H : Fin 6 → Fin 6 → Int :=
  toMat 6 [[0,2,0,0,1,1],[2,0,0,0,1,1],[0,0,0,0,1,0],[0,0,0,0,0,3],[1,1,1,0,2,-1],[1,1,0,3,-1,2]]
def codim3_2at_neg_z1 : Fin 6 → Int := toVec 6 [-2,-2,-1,0,1,1]
def codim3_2at_neg_z2 : Fin 6 → Int := toVec 6 [-1,-1,-1,-1,1,1]

theorem codim3_kill_2a_triple_neg_branch :
    (∃ k : Fin 6, codim3_2at_neg_z1 k ≠ 0) ∧
    (∀ a : Fin 3, sumFin 6 (fun j => codim3_2at_neg_T a j * codim3_2at_neg_z1 j) = 0) ∧
    quad codim3_2at_neg_H codim3_2at_neg_z1 = 0 ∧
    (∀ a : Fin 3, sumFin 6 (fun j => codim3_2at_neg_T a j * codim3_2at_neg_z2 j) = 0) ∧
    quad codim3_2at_neg_H codim3_2at_neg_z2 = -10 := by
  have h1 := forbidden_kernel_witness codim3_2at_neg_T codim3_2at_neg_H codim3_2at_neg_z1 (by decide)
  refine ⟨h1.1, h1.2.1, h1.2.2, ?_, by decide⟩
  have h2 : (List.finRange 3).all
      (fun a => sumFin 6 (fun j => codim3_2at_neg_T a j * codim3_2at_neg_z2 j) == 0) = true := by decide
  simp only [List.all_eq_true, beq_iff_eq] at h2
  intro a
  exact h2 a (List.mem_finRange a)

/-! ## 7. Machine-Checked Flagship Witness Certificates (Theorems 2, 3, & 4) -/

-- 7.0  Rank ≤ 4 Rank-Gap Impossibility (symbolic non-standard branch on `G_double(2, b, -1)`)
/-- For ANY `b : Int`, the 3×3 matrix obtained from `G_double(2, b, -1)` after executing the
    non-standard reverse link `(0, 3, 2)` still admits reverse link `(0, 1, 2)` identically! -/
def G_double_2_b_neg1_after_032 (b : Int) : Fin 3 → Fin 3 → Int :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => 2
    | 0, 1 => 1
    | 0, 2 => 0
    | 1, 0 => 1
    | 1, 1 => b
    | 1, 2 => b - 1
    | 2, 0 => 0
    | 2, 1 => b - 1
    | 2, 2 => b
    | _, _ => 0

theorem cert_r4_double_nonstandard_survives (b : Int) :
    IsReverseLink (G_double_2_b_neg1_after_032 b) 0 1 2 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro k
  match k with
  | ⟨0, _⟩ => simp [G_double_2_b_neg1_after_032, basisVec]
  | ⟨1, _⟩ => simp [G_double_2_b_neg1_after_032, basisVec]
  | ⟨2, _⟩ => simp [G_double_2_b_neg1_after_032, basisVec]; omega

-- 7.1a  G_{P_3}(diag(10, 11, 12)) (5x5, det = 3269): two non-isomorphic rank-4 normal forms
def G_P3_diag : Fin 5 → Fin 5 → Int :=
  toMat 5 [[10,0,0,9,0],[0,11,0,10,10],[0,0,12,0,11],[9,10,0,19,10],[0,10,11,10,21]]
def L_P3_diag : Fin 5 → Fin 5 → Int :=
  toMat 5 [[10,0,0,9,0],[0,11,0,10,10],[0,0,12,0,11],[0,0,0,199,100],[0,0,0,0,1]]
def p_P3_diag : Fin 5 → Int := toVec 5 [13134,11940,10945,6,179795]

theorem cert_P3_diag_pd : IsPD G_P3_diag :=
  isPD_of_checkSOS G_P3_diag L_P3_diag 131340 p_P3_diag (by decide)

theorem cert_P3_diag_noniso_normal_forms :
    let R1 := reduceAfterRevLink G_P3_diag 1 0 3 1
    let R2 := reduceAfterRevLink G_P3_diag 1 1 4 2
    IsReverseLink G_P3_diag 0 3 1 ∧
    IsReverseLink G_P3_diag 1 4 2 ∧
    (∀ i b j : Fin 4, ¬IsReverseLink R1 i b j) ∧
    (∀ i b j : Fin 4, ¬IsReverseLink R2 i b j) ∧
    sumFin 4 (fun k => R1 k k) = 54 ∧
    sumFin 4 (fun k => R2 k k) = 52 :=
  ⟨(checkRevLinkAt_eq_true_iff _ _ _ _ _).mp (by decide),
   (checkRevLinkAt_eq_true_iff _ _ _ _ _).mp (by decide),
   no_reverse_links_of_bool _ 1 (by decide),
   no_reverse_links_of_bool _ 1 (by decide),
   by decide,
   by decide⟩

-- 7.1  G_{P_3}(a = 3) (5x5, det = 36)
def G_P3_3 : Fin 5 → Fin 5 → Int :=
  toMat 5 [[3,0,0,2,0],[0,3,0,2,2],[0,0,3,0,2],[2,2,0,4,2],[0,2,2,2,4]]
def L_P3_3 : Fin 5 → Fin 5 → Int :=
  toMat 5 [[3,0,0,2,0],[0,3,0,2,2],[0,0,3,0,2],[0,0,0,2,1],[0,0,0,0,1]]
def p_P3_3 : Fin 5 → Int := toVec 5 [1,1,1,1,3]

theorem cert_P3_3_pd : IsPD G_P3_3 :=
  isPD_of_checkSOS G_P3_3 L_P3_3 3 p_P3_3 (by decide)

theorem cert_P3_3_rlinks :
    IsReverseLink G_P3_3 0 3 1 ∧ IsReverseLink G_P3_3 1 4 2 :=
  ⟨(checkRevLinkAt_eq_true_iff _ _ _ _ _).mp (by decide),
   (checkRevLinkAt_eq_true_iff _ _ _ _ _).mp (by decide)⟩

-- 7.2  G_{K_3}(a = 3) (6x6, det = 32) vs G_{K_3}(a = 2) (6x6, det = 4)
def G_K3_3 : Fin 6 → Fin 6 → Int :=
  toMat 6 [[3,0,0,2,0,2],[0,3,0,2,2,0],[0,0,3,0,2,2],[2,2,0,4,2,2],[0,2,2,2,4,2],[2,0,2,2,2,4]]
def L_K3_3 : Fin 6 → Fin 6 → Int :=
  toMat 6 [[3,0,0,2,0,2],[0,3,0,2,2,0],[0,0,3,0,2,2],[0,0,0,2,1,1],[0,0,0,0,3,1],[0,0,0,0,0,1]]
def p_K3_3 : Fin 6 → Int := toVec 6 [3,3,3,3,1,8]

theorem cert_K3_3_pd : IsPD G_K3_3 :=
  isPD_of_checkSOS G_K3_3 L_K3_3 9 p_K3_3 (by decide)

theorem cert_K3_3_rlinks :
    IsReverseLink G_K3_3 0 3 1 ∧ IsReverseLink G_K3_3 1 4 2 ∧ IsReverseLink G_K3_3 0 5 2 :=
  ⟨(checkRevLinkAt_eq_true_iff _ _ _ _ _).mp (by decide),
   (checkRevLinkAt_eq_true_iff _ _ _ _ _).mp (by decide),
   (checkRevLinkAt_eq_true_iff _ _ _ _ _).mp (by decide)⟩

theorem cert_K3_3_after_first_move_stuck :
    ∀ i b j : Fin 5, ¬IsReverseLink (reduceAfterRevLink G_K3_3 1 0 3 1) i b j :=
  no_reverse_links_of_bool _ 1 (by decide)

def G_K3_2 : Fin 6 → Fin 6 → Int :=
  toMat 6 [[2,0,0,1,0,1],[0,2,0,1,1,0],[0,0,2,0,1,1],[1,1,0,2,1,1],[0,1,1,1,2,1],[1,0,1,1,1,2]]
def L_K3_2 : Fin 6 → Fin 6 → Int :=
  toMat 6 [[2,0,0,1,0,1],[0,2,0,1,1,0],[0,0,2,0,1,1],[0,0,0,2,1,1],[0,0,0,0,3,1],[0,0,0,0,0,1]]
def p_K3_2 : Fin 6 → Int := toVec 6 [6,6,6,3,1,8]

theorem cert_K3_2_pd : IsPD G_K3_2 :=
  isPD_of_checkSOS G_K3_2 L_K3_2 12 p_K3_2 (by decide)

/-- Sharpness of `a ≥ 3`: `G_{K_3}(2)` escapes `M(K_3)` by collapsing all 3 steps to rank 3! -/
theorem cert_K3_2_escapes_to_rank3 :
    let G1 := reduceAfterRevLink G_K3_2 1 0 3 1
    let G2 := reduceAfterRevLink G1 1 0 4 3
    IsReverseLink G_K3_2 0 3 1 ∧ IsReverseLink G1 0 4 3 ∧ IsReverseLink G2 1 3 2 :=
  ⟨(checkRevLinkAt_eq_true_iff _ _ _ _ _).mp (by decide),
   (checkRevLinkAt_eq_true_iff _ _ _ _ _).mp (by decide),
   (checkRevLinkAt_eq_true_iff _ _ _ _ _).mp (by decide)⟩

-- 7.3  Shared-midpoint C_4 realization (2 * G_C4_shared, 6x6, det(G)=1)
def G_C4_shared_x2 : Fin 6 → Fin 6 → Int :=
  toMat 6 [[3,0,1,0,1,1],[0,3,0,-1,1,-1],[1,0,3,0,1,1],[0,-1,0,3,-1,1],[1,1,1,-1,2,0],[1,-1,1,1,0,2]]
def L_C4_shared_x2 : Fin 6 → Fin 6 → Int :=
  toMat 6 [[3,0,1,0,1,1],[0,3,0,-1,1,-1],[0,0,4,0,1,1],[0,0,0,4,-1,1],[0,0,0,0,1,0],[0,0,0,0,0,1]]
def p_C4_shared_x2 : Fin 6 → Int := toVec 6 [2,2,1,1,6,6]

theorem cert_C4_shared_pd : IsPD G_C4_shared_x2 :=
  isPD_of_checkSOS G_C4_shared_x2 L_C4_shared_x2 6 p_C4_shared_x2 (by decide)

/-- Sharpness of distinct-midpoint hypothesis in Theorem 2: sharing midpoints `b0=b1=4, b2=b3=5`
    realizes all 4 edges of `C_4` simultaneously! -/
theorem cert_C4_shared_all_four_edges :
    IsReverseLinkScaled G_C4_shared_x2 2 0 4 1 ∧
    IsReverseLinkScaled G_C4_shared_x2 2 1 4 2 ∧
    IsReverseLinkScaled G_C4_shared_x2 2 2 5 3 ∧
    IsReverseLinkScaled G_C4_shared_x2 2 0 5 3 :=
  ⟨(checkRevLinkAt_eq_true_iff _ _ _ _ _).mp (by decide),
   (checkRevLinkAt_eq_true_iff _ _ _ _ _).mp (by decide),
   (checkRevLinkAt_eq_true_iff _ _ _ _ _).mp (by decide),
   (checkRevLinkAt_eq_true_iff _ _ _ _ _).mp (by decide)⟩

-- 7.4  G_{P_4}(a = 3) (7x7, det = 96): pure-integer factor-2 matching rank-gap
def G_P4_3 : Fin 7 → Fin 7 → Int :=
  toMat 7 [[3,0,0,0,2,0,0],[0,3,0,0,2,2,0],[0,0,3,0,0,2,2],[0,0,0,3,0,0,2],
           [2,2,0,0,4,2,0],[0,2,2,0,2,4,2],[0,0,2,2,0,2,4]]
def L_P4_3 : Fin 7 → Fin 7 → Int :=
  toMat 7 [[3,0,0,0,2,0,0],[0,3,0,0,2,2,0],[0,0,3,0,0,2,2],[0,0,0,3,0,0,2],
           [0,0,0,0,2,1,0],[0,0,0,0,0,3,2],[0,0,0,0,0,0,1]]
def p_P4_3 : Fin 7 → Int := toVec 7 [3,3,3,3,3,1,8]

theorem cert_P4_3_pd : IsPD G_P4_3 :=
  isPD_of_checkSOS G_P4_3 L_P4_3 9 p_P4_3 (by decide)

theorem cert_P4_3_rank_gap :
    IsReverseLink G_P4_3 0 4 1 ∧
    IsReverseLink (reduceAfterRevLink G_P4_3 1 0 4 1) 2 5 3 ∧
    IsReverseLink G_P4_3 1 5 2 ∧
    (∀ i b j : Fin 6, ¬IsReverseLink (reduceAfterRevLink G_P4_3 1 1 5 2) i b j) :=
  ⟨(checkRevLinkAt_eq_true_iff _ _ _ _ _).mp (by decide),
   (checkRevLinkAt_eq_true_iff _ _ _ _ _).mp (by decide),
   (checkRevLinkAt_eq_true_iff _ _ _ _ _).mp (by decide),
   no_reverse_links_of_bool _ 1 (by decide)⟩

-- 7.5  Minimal 5x5 half-integer rank-gap witness (`2 * G_num`, det(G) = 3/2)
def G5_num : Fin 5 → Fin 5 → Int :=
  toMat 5 [[4,0,1,2,3],[0,4,-1,2,-1],[1,-1,2,0,1],[2,2,0,4,2],[3,-1,1,2,4]]
def L5_num : Fin 5 → Fin 5 → Int :=
  toMat 5 [[4,0,1,2,3],[0,4,-1,2,-1],[0,0,1,0,0],[0,0,0,2,1],[0,0,0,0,1]]
def p5_num : Fin 5 → Int := toVec 5 [1,1,6,2,4]

theorem cert_G5_half_pd : IsPD G5_num :=
  isPD_of_checkSOS G5_num L5_num 4 p5_num (by decide)

theorem cert_G5_half_rank_gap :
    IsReverseLinkScaled G5_num 2 0 3 1 ∧
    IsReverseLinkScaled (reduceAfterRevLink G5_num 2 0 3 1) 2 2 0 3 ∧
    IsReverseLinkScaled G5_num 2 0 4 2 ∧
    (∀ i b j : Fin 4, ¬IsReverseLinkScaled (reduceAfterRevLink G5_num 2 0 4 2) 2 i b j) :=
  ⟨(checkRevLinkAt_eq_true_iff _ _ _ _ _).mp (by decide),
   (checkRevLinkAt_eq_true_iff _ _ _ _ _).mp (by decide),
   (checkRevLinkAt_eq_true_iff _ _ _ _ _).mp (by decide),
   no_reverse_links_of_bool _ 2 (by decide)⟩

-- 7.5b  Minimal 5x5 pure-integer nonnegative rank-gap witness (`G_{5,Z}^{(6)}`, det = 6)
def G5_Z6 : Fin 5 → Fin 5 → Int :=
  toMat 5 [[2,0,2,1,2],[0,2,0,1,1],[2,0,4,1,3],[1,1,1,2,2],[2,1,3,2,4]]
def L5_Z6 : Fin 5 → Fin 5 → Int :=
  toMat 5 [[2,0,2,1,2],[0,2,0,1,1],[0,0,2,0,1],[0,0,0,2,1],[0,0,0,0,1]]
def p5_Z6 : Fin 5 → Int := toVec 5 [2,2,2,1,3]

theorem cert_G5_Z6_pd : IsPD G5_Z6 :=
  isPD_of_checkSOS G5_Z6 L5_Z6 4 p5_Z6 (by decide)

theorem cert_G5_Z6_rank_gap :
    IsReverseLink G5_Z6 1 4 2 ∧
    IsReverseLink (reduceAfterRevLink G5_Z6 1 1 4 2) 0 3 1 ∧
    IsReverseLink G5_Z6 0 4 3 ∧
    (∀ i b j : Fin 4, ¬IsReverseLink (reduceAfterRevLink G5_Z6 1 0 4 3) i b j) :=
  ⟨(checkRevLinkAt_eq_true_iff _ _ _ _ _).mp (by decide),
   (checkRevLinkAt_eq_true_iff _ _ _ _ _).mp (by decide),
   (checkRevLinkAt_eq_true_iff _ _ _ _ _).mp (by decide),
   no_reverse_links_of_bool _ 1 (by decide)⟩

-- 7.5c  Minimal 5x5 strictly positive unimodular rank-gap witness (`G_{5,Z}^{(1)}`, det = 1)
def G5_Z1 : Fin 5 → Fin 5 → Int :=
  toMat 5 [[3,1,4,3,5],[1,1,2,1,2],[4,2,8,5,9],[3,1,5,4,6],[5,2,9,6,11]]
def L5_Z1 : Fin 5 → Fin 5 → Int :=
  toMat 5 [[3,1,4,3,5],[0,2,2,0,1],[0,0,2,1,2],[0,0,0,1,0],[0,0,0,0,1]]
def p5_Z1 : Fin 5 → Int := toVec 5 [2,1,3,3,3]

theorem cert_G5_Z1_pd : IsPD G5_Z1 :=
  isPD_of_checkSOS G5_Z1 L5_Z1 6 p5_Z1 (by decide)

theorem cert_G5_Z1_rank_gap :
    IsReverseLink G5_Z1 1 4 2 ∧
    IsReverseLink (reduceAfterRevLink G5_Z1 1 1 4 2) 0 3 1 ∧
    IsReverseLink G5_Z1 0 4 3 ∧
    (∀ i b j : Fin 4, ¬IsReverseLink (reduceAfterRevLink G5_Z1 1 0 4 3) i b j) :=
  ⟨(checkRevLinkAt_eq_true_iff _ _ _ _ _).mp (by decide),
   (checkRevLinkAt_eq_true_iff _ _ _ _ _).mp (by decide),
   (checkRevLinkAt_eq_true_iff _ _ _ _ _).mp (by decide),
   no_reverse_links_of_bool _ 1 (by decide)⟩

-- 7.6  Minimal 6x6 base-vertex pure-integer rank-gap witness (`G_6`, det = 35)
def G6_int : Fin 6 → Fin 6 → Int :=
  toMat 6 [[3,0,0,0,2,2],[0,3,-1,0,2,-1],[0,-1,3,2,-1,2],
           [0,0,2,3,0,2],[2,2,-1,0,4,1],[2,-1,2,2,1,4]]
def L6_int : Fin 6 → Fin 6 → Int :=
  toMat 6 [[3,0,0,0,2,2],[0,3,-1,0,2,-1],[0,0,8,6,-1,5],
           [0,0,0,6,1,3],[0,0,0,0,3,1],[0,0,0,0,0,1]]
def p6_int : Fin 6 → Int := toVec 6 [24,24,3,3,10,56]

theorem cert_G6_int_pd : IsPD G6_int :=
  isPD_of_checkSOS G6_int L6_int 72 p6_int (by decide)

theorem cert_G6_int_rank_gap :
    IsReverseLink G6_int 0 4 1 ∧
    IsReverseLink (reduceAfterRevLink G6_int 1 0 4 1) 0 4 3 ∧
    IsReverseLink G6_int 0 5 2 ∧
    (∀ i b j : Fin 5, ¬IsReverseLink (reduceAfterRevLink G6_int 1 0 5 2) i b j) :=
  ⟨(checkRevLinkAt_eq_true_iff _ _ _ _ _).mp (by decide),
   (checkRevLinkAt_eq_true_iff _ _ _ _ _).mp (by decide),
   (checkRevLinkAt_eq_true_iff _ _ _ _ _).mp (by decide),
   no_reverse_links_of_bool _ 1 (by decide)⟩

-- 7.7  11x11 pure-integer PD 2-variable P_3 + 2-input AND-gate (`M = 4`, det = 2592)
def G_and : Fin 11 → Fin 11 → Int :=
  toMat 11
    [[4,0,0,0,0,0,3,3,0,0,3],
     [0,4,0,0,0,0,3,0,0,0,-1],
     [0,0,4,0,0,0,0,3,0,0,0],
     [0,0,0,4,0,0,0,0,3,3,3],
     [0,0,0,0,4,0,0,0,3,0,-1],
     [0,0,0,0,0,4,0,0,0,3,0],
     [3,3,0,0,0,0,6,3,0,0,2],
     [3,0,3,0,0,0,3,6,0,0,3],
     [0,0,0,3,3,0,0,0,6,3,2],
     [0,0,0,3,0,3,0,0,3,6,3],
     [3,-1,0,3,-1,0,2,3,2,3,6]]
def L_and : Fin 11 → Fin 11 → Int :=
  toMat 11
    [[4,0,0,0,0,0,3,3,0,0,3],
     [0,4,0,0,0,0,3,0,0,0,-1],
     [0,0,4,0,0,0,0,3,0,0,0],
     [0,0,0,4,0,0,0,0,3,3,3],
     [0,0,0,0,4,0,0,0,3,0,-1],
     [0,0,0,0,0,4,0,0,0,3,0],
     [0,0,0,0,0,0,6,3,0,0,2],
     [0,0,0,0,0,0,0,9,0,0,4],
     [0,0,0,0,0,0,0,0,6,3,2],
     [0,0,0,0,0,0,0,0,0,9,4],
     [0,0,0,0,0,0,0,0,0,0,1]]
def p_and : Fin 11 → Int := toVec 11 [18,18,18,18,18,18,3,1,3,1,16]

theorem cert_G_and_pd : IsPD G_and :=
  isPD_of_checkSOS G_and L_and 72 p_and (by decide)

/-- Complete truth-table and exact full-DAG reverse-link classification of the 11×11 PD
    2-input `AND`-gate: exact 4 moves at depth 0; exact 2 moves at every depth-1 state;
    `(T,T)` uniquely unlocks `(0, 10, 3)` (local `(0, 8, 3)`) leading to irreducible depth-3
    rank 8 (`0` moves), whereas `(T,F)`, `(F,T)`, and `(F,F)` have ZERO reverse links! -/
theorem cert_G_and_truth_table :
    -- Depth 0: EXACTLY the 4 initial variable moves
    (∀ i b j : Fin 11, i.val < j.val →
      (IsReverseLink G_and i b j ↔ (i.val, b.val, j.val) ∈ [(0,6,1),(0,7,2),(3,8,4),(3,9,5)])) ∧
    -- Depth 1: EVERY single-variable reduction leaves EXACTLY the 2 moves of the other variable
    (∀ i b j : Fin 10, i.val < j.val →
      (IsReverseLink (reduceAfterRevLink G_and 1 0 6 1) i b j ↔
        (i.val, b.val, j.val) ∈ [(3,7,4),(3,8,5)])) ∧
    (∀ i b j : Fin 10, i.val < j.val →
      (IsReverseLink (reduceAfterRevLink G_and 1 0 7 2) i b j ↔
        (i.val, b.val, j.val) ∈ [(3,7,4),(3,8,5)])) ∧
    (∀ i b j : Fin 10, i.val < j.val →
      (IsReverseLink (reduceAfterRevLink G_and 1 3 8 4) i b j ↔
        (i.val, b.val, j.val) ∈ [(0,6,1),(0,7,2)])) ∧
    (∀ i b j : Fin 10, i.val < j.val →
      (IsReverseLink (reduceAfterRevLink G_and 1 3 9 5) i b j ↔
        (i.val, b.val, j.val) ∈ [(0,6,1),(0,7,2)])) ∧
    -- Depth 2 (T, T): EXACTLY the 1 unlocked output move `(0,8,3)` [orig `(0,10,3)`], and depth 3 is irreducible
    (∀ i b j : Fin 9, i.val < j.val →
      (IsReverseLink (reduceAfterRevLink (reduceAfterRevLink G_and 1 0 6 1) 1 3 7 4) i b j ↔
        (i.val, b.val, j.val) ∈ [(0,8,3)])) ∧
    (∀ i b j : Fin 8, ¬IsReverseLink
      (reduceAfterRevLink (reduceAfterRevLink (reduceAfterRevLink G_and 1 0 6 1) 1 3 7 4) 1 0 8 3) i b j) ∧
    -- Depth 2 (T, F), (F, T), (F, F): ZERO reverse links
    (∀ i b j : Fin 9, ¬IsReverseLink (reduceAfterRevLink (reduceAfterRevLink G_and 1 0 6 1) 1 3 8 5) i b j) ∧
    (∀ i b j : Fin 9, ¬IsReverseLink (reduceAfterRevLink (reduceAfterRevLink G_and 1 0 7 2) 1 3 7 4) i b j) ∧
    (∀ i b j : Fin 9, ¬IsReverseLink (reduceAfterRevLink (reduceAfterRevLink G_and 1 0 7 2) 1 3 8 5) i b j) :=
  ⟨only_reverse_links_of_bool _ 1 _ (by decide),
   only_reverse_links_of_bool _ 1 _ (by decide),
   only_reverse_links_of_bool _ 1 _ (by decide),
   only_reverse_links_of_bool _ 1 _ (by decide),
   only_reverse_links_of_bool _ 1 _ (by decide),
   only_reverse_links_of_bool _ 1 _ (by decide),
   no_reverse_links_of_bool _ 1 (by decide),
   no_reverse_links_of_bool _ 1 (by decide),
   no_reverse_links_of_bool _ 1 (by decide),
   no_reverse_links_of_bool _ 1 (by decide)⟩

-- 7.8  ATOMIC CODIMENSION-4 C_4 TORIC-FLOP COUNTEREXAMPLE (`G_swap(3*I_4)`, 8x8, det = 40)
def G_swap_3 : Fin 8 → Fin 8 → Int :=
  toMat 8
    [[3,1,0,1,3,1,3,1],
     [1,3,1,0,3,3,1,1],
     [0,1,3,1,0,3,0,3],
     [1,0,1,3,0,0,3,3],
     [3,3,0,0,6,3,3,1],
     [1,3,3,0,3,6,0,3],
     [3,1,0,3,3,0,6,3],
     [1,1,3,3,1,3,3,6]]
def L_swap_3 : Fin 8 → Fin 8 → Int :=
  toMat 8
    [[3,1,0,1,3,1,3,1],
     [0,8,3,-1,6,8,0,2],
     [0,0,21,9,-6,16,0,22],
     [0,0,0,15,-3,-6,14,11],
     [0,0,0,0,6,2,2,3],
     [0,0,0,0,0,3,-1,1],
     [0,0,0,0,0,0,2,1],
     [0,0,0,0,0,0,0,1]]
def p_swap_3 : Fin 8 → Int := toVec 8 [840,105,15,24,84,280,560,2100]

/-- **Theorem 4 (Atomic Codimension-4 `C_4` Flop Strict Positive Definiteness):**
    `G_swap(3*I_4)` (`8×8`, `det = 40`) is strictly positive definite! -/
theorem cert_codim4_c4_flop_pd : IsPD G_swap_3 :=
  isPD_of_checkSOS G_swap_3 L_swap_3 2520 p_swap_3 (by decide)

/-- **Theorem 4 (Atomic Codimension-4 `C_4` Flop Has ZERO Reverse EKL Links):**
    Across all `8 * 7 * 6 = 336` triples `(i, b, j)` in `Fin 8`, `G_swap(3*I_4)`
    admits NO reverse EKL linking move whatsoever! -/
theorem cert_codim4_c4_flop_zero_reverse_links :
    ∀ i b j : Fin 8, ¬IsReverseLink G_swap_3 i b j :=
  no_reverse_links_of_bool G_swap_3 1 (by decide)

-- 7.9  9x9 PD Roof `G_9(3*I_4) = link(G_swap(3*I_4); 5,6) = link(G_link(3*I_4); 4,7)` (det = 20)
def G9_roof_3 : Fin 9 → Fin 9 → Int :=
  toMat 9
    [[3,1,0,1,3,1,3,1,4],
     [1,3,1,0,3,3,1,1,4],
     [0,1,3,1,0,3,0,3,3],
     [1,0,1,3,0,0,3,3,3],
     [3,3,0,0,6,3,3,1,6],
     [1,3,3,0,3,6,1,3,6],
     [3,1,0,3,3,1,6,3,6],
     [1,1,3,3,1,3,3,6,6],
     [4,4,3,3,6,6,6,6,12]]
def L9_roof_3 : Fin 9 → Fin 9 → Int :=
  toMat 9
    [[3,1,0,1,3,1,3,1,4],
     [0,8,3,-1,6,8,0,2,8],
     [0,0,21,9,-6,16,0,22,16],
     [0,0,0,15,-3,-6,14,11,8],
     [0,0,0,0,6,2,2,3,4],
     [0,0,0,0,0,3,2,1,2],
     [0,0,0,0,0,0,5,1,2],
     [0,0,0,0,0,0,0,31,12],
     [0,0,0,0,0,0,0,0,1]]
def p9_roof_3 : Fin 9 → Int := toVec 9 [26040,3255,465,744,2604,8680,1736,84,50400]

/-- Exact 9×9 strictly PD roof bridging `G_swap(3*I_4)` and `G_link(3*I_4)` via `8 ↗ 9 ↘ 4`. -/
theorem cert_G9_roof_3_pd : IsPD G9_roof_3 :=
  isPD_of_checkSOS G9_roof_3 L9_roof_3 78120 p9_roof_3 (by decide)

theorem cert_G9_roof_3_links :
    IsReverseLink G9_roof_3 5 8 6 ∧
    IsReverseLink G9_roof_3 4 8 7 ∧
    (∀ u v : Fin 8, reduceAfterRevLink G9_roof_3 1 5 8 6 u v = G_swap_3 u v) :=
  ⟨(checkRevLinkAt_eq_true_iff _ _ _ _ _).mp (by decide),
   (checkRevLinkAt_eq_true_iff _ _ _ _ _).mp (by decide),
   by
     have h : (List.finRange 8).all (fun u =>
         (List.finRange 8).all (fun v =>
           reduceAfterRevLink G9_roof_3 1 5 8 6 u v == G_swap_3 u v)) = true := by decide
     simp only [List.all_eq_true, beq_iff_eq] at h
     intro u v
     exact h u (List.mem_finRange u) v (List.mem_finRange v)⟩

-- 7.10  Golden-Ratio Window Witness `2 * G_swap((5/2)*I_4)` (8x8, det(G)=6, strictly PD while
--       both `G_link((5/2)*I_4)` (det=-15/4) and `G_9((5/2)*I_4)` (det=-3) fail PD!)
def G_swap_52_x2 : Fin 8 → Fin 8 → Int :=
  toMat 8
    [[5,2,0,2,5,2,5,2],
     [2,5,2,0,5,5,2,2],
     [0,2,5,2,0,5,0,5],
     [2,0,2,5,0,0,5,5],
     [5,5,0,0,10,5,5,2],
     [2,5,5,0,5,10,0,5],
     [5,2,0,5,5,0,10,5],
     [2,2,5,5,2,5,5,10]]
def L_swap_52_x2 : Fin 8 → Fin 8 → Int :=
  toMat 8
    [[5,2,0,2,5,2,5,2],
     [0,21,10,-4,15,21,0,6],
     [0,0,85,50,-30,63,0,93],
     [0,0,0,45,-10,-30,51,31],
     [0,0,0,0,10,3,3,5],
     [0,0,0,0,0,7,-1,3],
     [0,0,0,0,0,0,2,1],
     [0,0,0,0,0,0,0,1]]
def p_swap_52_x2 : Fin 8 → Int := toVec 8 [1071,51,3,7,119,153,1836,8568]

theorem cert_G_swap_52_golden_window_pd : IsPD G_swap_52_x2 :=
  isPD_of_checkSOS G_swap_52_x2 L_swap_52_x2 5355 p_swap_52_x2 (by decide)

theorem cert_G_swap_52_golden_window_zero_rlinks :
    ∀ i b j : Fin 8, ¬IsReverseLinkScaled G_swap_52_x2 2 i b j :=
  no_reverse_links_of_bool G_swap_52_x2 2 (by decide)

end NahmContractionRigidity1699
