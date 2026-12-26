/-
UNCOMPILED DRAFT, PARTIAL (k = 3 only), NOT A VERIFIED RESULT.

No Lean, lake or Mathlib has been run on this file. It targets Lean v4.33.1 and
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

Contents: spectral tools for Hermitian complex matrices (ordered diagonalisation, both halves of
Courant-Fischer, counting above a level, comparison of two ordered spectra, the trace inequality),
and proofs of `lemmaT`, `weyl`, `spread_compression`, `lemmaA_k3` from `Foundations.lean` under the
names `<name>_proved`. The `sorry` versions are not used. Helper names start with `sp_`.
No `sorry`, no axioms and no `native_decide` are used.
-/
import Mathlib
import RitzK3.Foundations

namespace OMA.S_g_knyazev_argentati_sine.K3

open Matrix
open scoped ComplexOrder

/-! ## 1. Dimension counts with linear functionals -/

/-- Fewer functionals than dimensions have a common nonzero zero. -/
theorem sp_exists_ne_zero {E ι : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [Fintype ι] (φ : ι → E →ₗ[ℂ] ℂ) (h : Fintype.card ι < Module.finrank ℂ E) :
    ∃ x : E, x ≠ 0 ∧ ∀ i, φ i x = 0 := by
  have h1 : Module.finrank ℂ (ι → ℂ) < Module.finrank ℂ E := by
    rw [Module.finrank_pi]
    exact h
  have hker : LinearMap.ker (LinearMap.pi φ) ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt h1
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have h2 : LinearMap.pi φ x = 0 := LinearMap.mem_ker.1 hx
  exact ⟨x, hx0, fun i => congrFun h2 i⟩

/-- The same count with two families, each restricted to a set of indices. -/
theorem sp_exists_two {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {n m : ℕ} (c : Fin n → E →ₗ[ℂ] ℂ) (e : Fin m → E →ₗ[ℂ] ℂ)
    (S : Finset (Fin n)) (T : Finset (Fin m))
    (h : S.card + T.card < Module.finrank ℂ E) :
    ∃ x : E, x ≠ 0 ∧ (∀ j ∈ S, c j x = 0) ∧ ∀ j ∈ T, e j x = 0 := by
  have hcard : Fintype.card (S ⊕ T) < Module.finrank ℂ E := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    exact h
  obtain ⟨x, hx0, hx⟩ := sp_exists_ne_zero
    (Sum.elim (fun a : S => c a.1) (fun a : T => e a.1)) hcard
  exact ⟨x, hx0, fun j hj => hx (Sum.inl ⟨j, hj⟩), fun j hj => hx (Sum.inr ⟨j, hj⟩)⟩

/-! ## 2. Comparing two ordered families

`c` and `e` are the coordinates of a vector in two eigenbases, `N` is the squared norm. -/

theorem sp_window_lower {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (c : Fin n → E →ₗ[ℂ] ℂ) (lam : Fin n → ℝ) (hlam : Antitone lam) (x : E) (i : Fin n)
    (hx : ∀ j ∈ Finset.Ioi i, c j x = 0) :
    lam i * ∑ j, ‖c j x‖ ^ 2 ≤ ∑ j, lam j * ‖c j x‖ ^ 2 := by
  refine rayleigh_lower lam (fun j => ‖c j x‖ ^ 2) hlam (fun j => sq_nonneg _) i ?_
  intro j hj
  show ‖c j x‖ ^ 2 = 0
  rw [hx j (Finset.mem_Ioi.2 hj), norm_zero]
  norm_num

theorem sp_window_upper {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (c : Fin n → E →ₗ[ℂ] ℂ) (lam : Fin n → ℝ) (hlam : Antitone lam) (x : E) (i : Fin n)
    (hx : ∀ j ∈ Finset.Iio i, c j x = 0) :
    ∑ j, lam j * ‖c j x‖ ^ 2 ≤ lam i * ∑ j, ‖c j x‖ ^ 2 := by
  refine rayleigh_upper lam (fun j => ‖c j x‖ ^ 2) hlam (fun j => sq_nonneg _) i ?_
  intro j hj
  show ‖c j x‖ ^ 2 = 0
  rw [hx j (Finset.mem_Iio.2 hj), norm_zero]
  norm_num

/-- If the form of `lam` is at most the form of `mu` plus `r N`, then `lam i ≤ mu k + r` for
`k ≤ i`. Weyl and the upper half of Cauchy interlacing are special cases. -/
theorem sp_compare_upper {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {n m : ℕ} (hn : Module.finrank ℂ E = n)
    (c : Fin n → E →ₗ[ℂ] ℂ) (e : Fin m → E →ₗ[ℂ] ℂ) (lam : Fin n → ℝ) (mu : Fin m → ℝ)
    (hlam : Antitone lam) (hmu : Antitone mu) (N : E → ℝ) (hN : ∀ x, x ≠ 0 → 0 < N x)
    (hc : ∀ x, ∑ j, ‖c j x‖ ^ 2 = N x) (he : ∀ x, ∑ j, ‖e j x‖ ^ 2 = N x) (r : ℝ)
    (h : ∀ x, ∑ j, lam j * ‖c j x‖ ^ 2 ≤ ∑ j, mu j * ‖e j x‖ ^ 2 + r * N x)
    (i : Fin n) (k : Fin m) (hik : (k : ℕ) ≤ (i : ℕ)) : lam i ≤ mu k + r := by
  have hcard : (Finset.Ioi i).card + (Finset.Iio k).card < Module.finrank ℂ E := by
    rw [Fin.card_Ioi, Fin.card_Iio, hn]
    have hi := i.2
    omega
  obtain ⟨x, hx0, hxc, hxe⟩ := sp_exists_two c e _ _ hcard
  have h1 := sp_window_lower c lam hlam x i hxc
  have h2 := sp_window_upper e mu hmu x k hxe
  rw [hc x] at h1
  rw [he x] at h2
  have h3 := h x
  have h5 : lam i * N x ≤ (mu k + r) * N x := by
    rw [add_mul]
    linarith
  exact le_of_mul_le_mul_right h5 (hN x hx0)

/-- The mirror statement, counting from the bottom: `m - k ≤ n - i`. -/
theorem sp_compare_lower {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {n m : ℕ} (hn : Module.finrank ℂ E = n)
    (c : Fin n → E →ₗ[ℂ] ℂ) (e : Fin m → E →ₗ[ℂ] ℂ) (lam : Fin n → ℝ) (mu : Fin m → ℝ)
    (hlam : Antitone lam) (hmu : Antitone mu) (N : E → ℝ) (hN : ∀ x, x ≠ 0 → 0 < N x)
    (hc : ∀ x, ∑ j, ‖c j x‖ ^ 2 = N x) (he : ∀ x, ∑ j, ‖e j x‖ ^ 2 = N x) (r : ℝ)
    (h : ∀ x, ∑ j, mu j * ‖e j x‖ ^ 2 ≤ ∑ j, lam j * ‖c j x‖ ^ 2 + r * N x)
    (i : Fin n) (k : Fin m) (hik : (i : ℕ) + (m - 1 - (k : ℕ)) < n) : mu k ≤ lam i + r := by
  have hcard : (Finset.Iio i).card + (Finset.Ioi k).card < Module.finrank ℂ E := by
    rw [Fin.card_Ioi, Fin.card_Iio, hn]
    exact hik
  obtain ⟨x, hx0, hxc, hxe⟩ := sp_exists_two c e _ _ hcard
  have h1 := sp_window_upper c lam hlam x i hxc
  have h2 := sp_window_lower e mu hmu x k hxe
  rw [hc x] at h1
  rw [he x] at h2
  have h3 := h x
  have h5 : mu k * N x ≤ (lam i + r) * N x := by
    rw [add_mul]
    linarith
  exact le_of_mul_le_mul_right h5 (hN x hx0)

/-! ## 3. Ordered diagonalisation of a Hermitian matrix -/

theorem sp_star_mul (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) :=
  (Complex.conj_mul' z).trans (Complex.ofReal_pow _ _).symm

/-- Reordering the columns of a diagonalising unitary. -/
theorem sp_diag_reindex {n : ℕ} (A V : Matrix (Fin n) (Fin n) ℂ) (mu : Fin n → ℝ)
    (σ : Fin n ≃ Fin n) (h1 : Vᴴ * V = 1) (h2 : V * Vᴴ = 1)
    (h3 : A = V * diagonal (fun i => (mu i : ℂ)) * Vᴴ) :
    (V.submatrix id σ)ᴴ * V.submatrix id σ = 1 ∧ V.submatrix id σ * (V.submatrix id σ)ᴴ = 1 ∧
      A = V.submatrix id σ * diagonal (fun i => (mu (σ i) : ℂ)) * (V.submatrix id σ)ᴴ := by
  have hct : (V.submatrix id σ)ᴴ = Vᴴ.submatrix σ id := conjTranspose_submatrix V id σ
  have hd : diagonal (fun i => (mu (σ i) : ℂ)) =
      (diagonal (fun i => (mu i : ℂ))).submatrix σ σ :=
    (submatrix_diagonal_equiv (fun i => (mu i : ℂ)) σ).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hct]
    have h := submatrix_mul_equiv Vᴴ V σ (Equiv.refl (Fin n)) σ
    rw [h1, submatrix_one_equiv] at h
    exact h
  · rw [hct, submatrix_mul_equiv, h2, submatrix_id_id]
  · rw [hct, hd, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]
    exact h3

/-- **Ordered spectral theorem** for the registry list `eigs`. -/
theorem sp_diag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    ∃ (U : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℝ), Antitone lam ∧
      (∀ i : Fin n, (eigs A hA).getD (i : ℕ) 0 = lam i) ∧ Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      A = U * diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin n ≃ Fin n, ∀ i : Fin n, hA.eigenvalues (σ i) =
      hA.eigenvalues₀ ⟨(i : ℕ), by rw [Fintype.card_fin]; exact i.2⟩ := by
    refine ⟨(finCongr (Fintype.card_fin n).symm).trans
      (Fintype.equivOfCardEq (Fintype.card_fin _)), fun i => ?_⟩
    unfold Matrix.IsHermitian.eigenvalues
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  have h1 : (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have h2 : (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 :=
    Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have h3 : A = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ :=
    hA.spectral_theorem.trans (Unitary.conjStarAlgAut_apply _ _)
  obtain ⟨g1, g2, g3⟩ := sp_diag_reindex A _ hA.eigenvalues σ h1 h2 h3
  refine ⟨_, fun i => hA.eigenvalues (σ i), ?_, ?_, g1, g2, g3⟩
  · intro i j hij
    show hA.eigenvalues (σ j) ≤ hA.eigenvalues (σ i)
    rw [hσ i, hσ j]
    exact hA.eigenvalues₀_antitone (Fin.mk_le_mk.2 hij)
  · intro i
    show _ = hA.eigenvalues (σ i)
    rw [eigs_getD A hA i i.2, hσ i]

/-! ### Forms in eigen-coordinates -/

/-- Coordinate `j` of a vector in the orthonormal basis formed by the columns of `U`. -/
noncomputable def spCoord {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    (Fin n → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.proj j ∘ₗ Uᴴ.mulVecLin

theorem spCoord_apply {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) (v : Fin n → ℂ) :
    spCoord U j v = (Uᴴ *ᵥ v) j := rfl

theorem sp_norm_dot {n : ℕ} (v : Fin n → ℂ) : (star v ⬝ᵥ v).re = ∑ j, ‖v j‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sp_star_mul, Complex.ofReal_re]

theorem sp_dot_pos {n : ℕ} (v : Fin n → ℂ) (hv : v ≠ 0) : 0 < (star v ⬝ᵥ v).re := by
  rw [sp_norm_dot]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  have h1 : 0 < ‖v j‖ ^ 2 := pow_pos (norm_pos_iff.2 hj) 2
  exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, Finset.mem_univ j, h1⟩

theorem sp_isometry {d n : ℕ} (Q : Matrix (Fin d) (Fin n) ℂ) (hQ : Qᴴ * Q = 1) (v : Fin n → ℂ) :
    star (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) = star v ⬝ᵥ v := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hQ, one_mulVec]

theorem sp_compress {d n : ℕ} (Q : Matrix (Fin d) (Fin n) ℂ) (B : Matrix (Fin d) (Fin d) ℂ)
    (v : Fin n → ℂ) :
    star v ⬝ᵥ ((Qᴴ * B * Q) *ᵥ v) = star (Q *ᵥ v) ⬝ᵥ (B *ᵥ (Q *ᵥ v)) := by
  rw [star_mulVec, ← dotProduct_mulVec]
  simp only [mulVec_mulVec, Matrix.mul_assoc]

theorem sp_diag_form {n : ℕ} (lam : Fin n → ℝ) (y : Fin n → ℂ) :
    (star y ⬝ᵥ (diagonal (fun i => (lam i : ℂ)) *ᵥ y)).re = ∑ j, lam j * ‖y j‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, mulVec_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : star (y j) * ((lam j : ℂ) * y j) = ((lam j * ‖y j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← sp_star_mul]
    ring
  rw [h, Complex.ofReal_re]

theorem sp_coord_norm {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : U * Uᴴ = 1)
    (v : Fin n → ℂ) : ∑ j, ‖spCoord U j v‖ ^ 2 = (star v ⬝ᵥ v).re := by
  have hQ : (Uᴴ)ᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hU
  rw [← sp_isometry Uᴴ hQ v, sp_norm_dot]
  rfl

theorem sp_coord_form {n : ℕ} (A U : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℝ)
    (hA : A = U * diagonal (fun i => (lam i : ℂ)) * Uᴴ) (v : Fin n → ℂ) :
    ∑ j, lam j * ‖spCoord U j v‖ ^ 2 = (star v ⬝ᵥ (A *ᵥ v)).re := by
  have h : A = (Uᴴ)ᴴ * diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    rw [conjTranspose_conjTranspose]
    exact hA
  rw [h, sp_compress, sp_diag_form]
  rfl

/-! ## 4. Courant-Fischer and counting above a level -/

/-- Courant-Fischer, lower bound: a subspace of dimension more than `i` on which the form is at
least `t` forces the eigenvalue number `i` (from 0) to be at least `t`. -/
theorem sp_courant_fischer_ge {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (S : Submodule ℂ (Fin n → ℂ)) (t : ℝ) (i : ℕ) (hi : i < n) (hS : i < Module.finrank ℂ S)
    (h : ∀ v ∈ S, t * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (A *ᵥ v)).re) :
    t ≤ (eigs A hA).getD i 0 := by
  obtain ⟨U, lam, hlam, hget, -, hU, hdec⟩ := sp_diag A hA
  have hg : (eigs A hA).getD i 0 = lam ⟨i, hi⟩ := hget ⟨i, hi⟩
  rw [hg]
  have hcard : (∅ : Finset (Fin 0)).card + (Finset.Iio (⟨i, hi⟩ : Fin n)).card <
      Module.finrank ℂ S := by
    rw [Finset.card_empty, Fin.card_Iio, zero_add]
    exact hS
  obtain ⟨x, hx0, -, hx⟩ := sp_exists_two (fun _ : Fin 0 => (0 : S →ₗ[ℂ] ℂ))
    (fun j => spCoord U j ∘ₗ S.subtype) _ _ hcard
  have hv0 : (x : Fin n → ℂ) ≠ 0 := fun h0 => hx0 (Subtype.ext h0)
  have h1 := sp_window_upper (spCoord U) lam hlam (x : Fin n → ℂ) ⟨i, hi⟩ hx
  rw [sp_coord_norm U hU, sp_coord_form A U lam hdec] at h1
  exact le_of_mul_le_mul_right ((h x x.2).trans h1) (sp_dot_pos _ hv0)

/-- Courant-Fischer, upper bound: codimension at most `i`. -/
theorem sp_courant_fischer_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (S : Submodule ℂ (Fin n → ℂ)) (t : ℝ) (i : ℕ) (hi : i < n) (hS : n ≤ i + Module.finrank ℂ S)
    (h : ∀ v ∈ S, (star v ⬝ᵥ (A *ᵥ v)).re ≤ t * (star v ⬝ᵥ v).re) :
    (eigs A hA).getD i 0 ≤ t := by
  obtain ⟨U, lam, hlam, hget, -, hU, hdec⟩ := sp_diag A hA
  have hg : (eigs A hA).getD i 0 = lam ⟨i, hi⟩ := hget ⟨i, hi⟩
  rw [hg]
  have hcard : (∅ : Finset (Fin 0)).card + (Finset.Ioi (⟨i, hi⟩ : Fin n)).card <
      Module.finrank ℂ S := by
    rw [Finset.card_empty, Fin.card_Ioi, zero_add]
    show n - 1 - i < Module.finrank ℂ S
    omega
  obtain ⟨x, hx0, -, hx⟩ := sp_exists_two (fun _ : Fin 0 => (0 : S →ₗ[ℂ] ℂ))
    (fun j => spCoord U j ∘ₗ S.subtype) _ _ hcard
  have hv0 : (x : Fin n → ℂ) ≠ 0 := fun h0 => hx0 (Subtype.ext h0)
  have h1 := sp_window_lower (spCoord U) lam hlam (x : Fin n → ℂ) ⟨i, hi⟩ hx
  rw [sp_coord_norm U hU, sp_coord_form A U lam hdec] at h1
  exact le_of_mul_le_mul_right (h1.trans (h x x.2)) (sp_dot_pos _ hv0)

/-- Counting above a level, in the form used after `counting_rule`: if every subspace on which the
form exceeds `sig` has dimension at most `e`, then the eigenvalue number `e` (from 0) is at most
`sig`; so at most `e` eigenvalues exceed `sig`. -/
theorem sp_getD_le_of_count {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (hD : D.IsHermitian)
    (sig : ℝ) (e : ℕ) (he : e < n)
    (h : ∀ Z : Submodule ℂ (Fin n → ℂ),
      (∀ v ∈ Z, v ≠ 0 → sig * (star v ⬝ᵥ v).re < (star v ⬝ᵥ (D *ᵥ v)).re) →
      Module.finrank ℂ Z ≤ e) :
    (eigs D hD).getD e 0 ≤ sig := by
  obtain ⟨U, lam, hlam, hget, -, hU, hdec⟩ := sp_diag D hD
  have hg : (eigs D hD).getD e 0 = lam ⟨e, he⟩ := hget ⟨e, he⟩
  rw [hg]
  by_contra hlt
  have hlt' : sig < lam ⟨e, he⟩ := not_le.1 hlt
  let φ : (Fin n → ℂ) →ₗ[ℂ] (Finset.Ioi (⟨e, he⟩ : Fin n) → ℂ) :=
    LinearMap.pi fun a => spCoord U a.1
  have hZ : Module.finrank ℂ (LinearMap.ker φ) ≤ e := by
    refine h _ fun v hv hv0 => ?_
    have h0 : φ v = 0 := LinearMap.mem_ker.1 hv
    have h1 := sp_window_lower (spCoord U) lam hlam v ⟨e, he⟩
      (fun j hj => congrFun h0 ⟨j, hj⟩)
    rw [sp_coord_norm U hU, sp_coord_form D U lam hdec] at h1
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt' (sp_dot_pos v hv0)) h1
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  have h3 : Module.finrank ℂ (LinearMap.range φ) ≤ n - 1 - e := by
    have h4 : Module.finrank ℂ (Finset.Ioi (⟨e, he⟩ : Fin n) → ℂ) = n - 1 - e := by
      rw [Module.finrank_pi, Fintype.card_coe, Fin.card_Ioi]
    exact (Submodule.finrank_le _).trans (le_of_eq h4)
  rw [Module.finrank_fin_fun] at h2
  omega

/-- The number of entries of a decreasing list above a level. -/
theorem sp_card_above_le {n : ℕ} (lam : Fin n → ℝ) (hlam : Antitone lam) (sig : ℝ) (e : Fin n)
    (he : lam e ≤ sig) : (Finset.univ.filter fun i => sig < lam i).card ≤ (e : ℕ) := by
  have hsub : (Finset.univ.filter fun i => sig < lam i) ⊆ Finset.Iio e := by
    intro i hi
    rw [Finset.mem_Iio]
    by_contra hei
    have h1 : lam i ≤ lam e := hlam (not_lt.1 hei)
    have h2 := (Finset.mem_filter.1 hi).2
    linarith
  exact (Finset.card_le_card hsub).trans (Fin.card_Iio e).le

/-! ## 5. Weyl and interlacing -/

/-- **Weyl's inequality** (statement of `weyl`). -/
theorem weyl_proved {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (r : ℝ) (hr : ∀ v : Fin n → ℂ,
      |(star v ⬝ᵥ ((A - B) *ᵥ v)).re| ≤ r * (star v ⬝ᵥ v).re) (i : ℕ) (hi : i < n) :
    |(eigs A hA).getD i 0 - (eigs B hB).getD i 0| ≤ r := by
  obtain ⟨U, lam, hlam, hgA, -, hU, hdA⟩ := sp_diag A hA
  obtain ⟨W, mu, hmu, hgB, -, hW, hdB⟩ := sp_diag B hB
  have h1 : (eigs A hA).getD i 0 = lam ⟨i, hi⟩ := hgA ⟨i, hi⟩
  have h2 : (eigs B hB).getD i 0 = mu ⟨i, hi⟩ := hgB ⟨i, hi⟩
  have hdiff : ∀ v : Fin n → ℂ, |(star v ⬝ᵥ (A *ᵥ v)).re - (star v ⬝ᵥ (B *ᵥ v)).re| ≤
      r * (star v ⬝ᵥ v).re := by
    intro v
    have h := hr v
    rw [sub_mulVec, dotProduct_sub, Complex.sub_re] at h
    exact h
  have hAB : lam ⟨i, hi⟩ ≤ mu ⟨i, hi⟩ + r := by
    refine sp_compare_upper (Module.finrank_fin_fun ℂ) (spCoord U) (spCoord W) lam mu hlam hmu
      (fun v => (star v ⬝ᵥ v).re) sp_dot_pos (sp_coord_norm U hU) (sp_coord_norm W hW) r ?_
      ⟨i, hi⟩ ⟨i, hi⟩ le_rfl
    intro v
    rw [sp_coord_form A U lam hdA, sp_coord_form B W mu hdB]
    have h := (abs_le.1 (hdiff v)).2
    show _ ≤ _ + r * (star v ⬝ᵥ v).re
    linarith
  have hBA : mu ⟨i, hi⟩ ≤ lam ⟨i, hi⟩ + r := by
    refine sp_compare_upper (Module.finrank_fin_fun ℂ) (spCoord W) (spCoord U) mu lam hmu hlam
      (fun v => (star v ⬝ᵥ v).re) sp_dot_pos (sp_coord_norm W hW) (sp_coord_norm U hU) r ?_
      ⟨i, hi⟩ ⟨i, hi⟩ le_rfl
    intro v
    rw [sp_coord_form A U lam hdA, sp_coord_form B W mu hdB]
    have h := (abs_le.1 (hdiff v)).1
    show _ ≤ _ + r * (star v ⬝ᵥ v).re
    linarith
  rw [h1, h2, abs_le]
  constructor <;> linarith

theorem sp_isometry_le {d n : ℕ} (Q : Matrix (Fin d) (Fin n) ℂ) (hQ : Qᴴ * Q = 1) : n ≤ d := by
  have h := Matrix.rank_conjTranspose_mul_self Q
  rw [hQ, Matrix.rank_one, Fintype.card_fin] at h
  exact h.le.trans (Matrix.rank_le_height Q)

/-- **Cauchy interlacing** for a compression, both halves: position `i` from the top, and
position `k` of `A` against position `i` of the compression counted from the bottom. -/
theorem sp_interlacing {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian)
    (Q : Matrix (Fin d) (Fin n) ℂ) (hQ : Qᴴ * Q = 1) (hQA : (Qᴴ * A * Q).IsHermitian) :
    (∀ i, i < n → (eigs (Qᴴ * A * Q) hQA).getD i 0 ≤ (eigs A hA).getD i 0) ∧
    (∀ j, 1 ≤ j → j ≤ n →
      (eigs A hA).getD (d - j) 0 ≤ (eigs (Qᴴ * A * Q) hQA).getD (n - j) 0) := by
  have hnd := sp_isometry_le Q hQ
  obtain ⟨U, lam, hlam, hgA, -, hU, hdA⟩ := sp_diag A hA
  obtain ⟨W, mu, hmu, hgB, -, hW, hdB⟩ := sp_diag (Qᴴ * A * Q) hQA
  have hnorm : ∀ v : Fin n → ℂ,
      ∑ j, ‖(spCoord U j ∘ₗ Q.mulVecLin) v‖ ^ 2 = (star v ⬝ᵥ v).re := by
    intro v
    rw [← sp_isometry Q hQ v]
    exact sp_coord_norm U hU (Q *ᵥ v)
  have hform : ∀ v : Fin n → ℂ, ∑ j, mu j * ‖spCoord W j v‖ ^ 2 =
      ∑ j, lam j * ‖(spCoord U j ∘ₗ Q.mulVecLin) v‖ ^ 2 := by
    intro v
    rw [sp_coord_form _ W mu hdB v, sp_compress]
    exact (sp_coord_form A U lam hdA (Q *ᵥ v)).symm
  constructor
  · intro i hi
    have h1 : (eigs (Qᴴ * A * Q) hQA).getD i 0 = mu ⟨i, hi⟩ := hgB ⟨i, hi⟩
    have h2 : (eigs A hA).getD i 0 = lam ⟨i, hi.trans_le hnd⟩ := hgA ⟨i, hi.trans_le hnd⟩
    have h := sp_compare_upper (Module.finrank_fin_fun ℂ) (spCoord W)
      (fun j => spCoord U j ∘ₗ Q.mulVecLin) mu lam hmu hlam (fun v => (star v ⬝ᵥ v).re)
      sp_dot_pos (sp_coord_norm W hW) hnorm 0
      (fun v => by rw [zero_mul, add_zero]; exact (hform v).le)
      ⟨i, hi⟩ ⟨i, hi.trans_le hnd⟩ le_rfl
    rw [h1, h2]
    linarith
  · intro j hj hjn
    have hi : n - j < n := by omega
    have hk : d - j < d := by omega
    have h1 : (eigs (Qᴴ * A * Q) hQA).getD (n - j) 0 = mu ⟨n - j, hi⟩ := hgB ⟨n - j, hi⟩
    have h2 : (eigs A hA).getD (d - j) 0 = lam ⟨d - j, hk⟩ := hgA ⟨d - j, hk⟩
    have h := sp_compare_lower (Module.finrank_fin_fun ℂ) (spCoord W)
      (fun j => spCoord U j ∘ₗ Q.mulVecLin) mu lam hmu hlam (fun v => (star v ⬝ᵥ v).re)
      sp_dot_pos (sp_coord_norm W hW) hnorm 0
      (fun v => by rw [zero_mul, add_zero]; exact (hform v).ge)
      ⟨n - j, hi⟩ ⟨d - j, hk⟩ (by show n - j + (d - 1 - (d - j)) < n; omega)
    rw [h1, h2]
    linarith

theorem sp_getD_antitone {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian)
    (i j : ℕ) (hij : i ≤ j) (hj : j < d) :
    (eigs A hA).getD j 0 ≤ (eigs A hA).getD i 0 := by
  obtain ⟨U, lam, hlam, hget, -, -, -⟩ := sp_diag A hA
  have h1 : (eigs A hA).getD i 0 = lam ⟨i, hij.trans_lt hj⟩ := hget ⟨i, hij.trans_lt hj⟩
  have h2 : (eigs A hA).getD j 0 = lam ⟨j, hj⟩ := hget ⟨j, hj⟩
  rw [h1, h2]
  exact hlam (Fin.mk_le_mk.2 hij)

theorem sp_spread_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) (j : ℕ) :
    0 ≤ spread A hA j := by
  unfold spread
  split_ifs with h
  · exact sub_nonneg.2 (sp_getD_antitone A hA (j - 1) (d - j) (by omega) (by omega))
  · exact le_rfl

theorem sp_spread_of_not {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) (j : ℕ)
    (h : ¬ (1 ≤ j ∧ 2 * j ≤ d)) : spread A hA j = 0 := by
  unfold spread
  exact if_neg h

/-- Compression does not increase spreads (statement of `spread_compression`). -/
theorem spread_compression_proved {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian)
    (Q : Matrix (Fin d) (Fin n) ℂ) (hQ : Qᴴ * Q = 1) (hQA : (Qᴴ * A * Q).IsHermitian) (j : ℕ) :
    spread (Qᴴ * A * Q) hQA j ≤ spread A hA j := by
  by_cases hj : 1 ≤ j ∧ 2 * j ≤ n
  · have hnd := sp_isometry_le Q hQ
    have hjd : 1 ≤ j ∧ 2 * j ≤ d := ⟨hj.1, hj.2.trans hnd⟩
    obtain ⟨htop, hbot⟩ := sp_interlacing A hA Q hQ hQA
    have h1 := htop (j - 1) (by omega)
    have h2 := hbot j hj.1 (by omega)
    unfold spread
    rw [if_pos hj, if_pos hjd]
    linarith
  · rw [sp_spread_of_not (Qᴴ * A * Q) hQA j hj]
    exact sp_spread_nonneg A hA j

/-! ## 6. The trace inequality `tr (A D) ≤ ∑ lamᵢ(A) lamᵢ(D)` -/

/-- Rearrangement for doubly stochastic weights, from Birkhoff's theorem. -/
theorem sp_rearrange {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P ∈ doublyStochastic ℝ (Fin n)) (a δ : Fin n → ℝ) (ha : Antitone a) (hδ : Antitone δ) :
    ∑ i, ∑ j, a i * P i j * δ j ≤ ∑ i, a i * δ i := by
  obtain ⟨w, hw0, hw1, hw⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hP
  have hent : ∀ i j, P i j = ∑ σ : Equiv.Perm (Fin n), w σ * (if j = σ i then (1 : ℝ) else 0) := by
    intro i j
    rw [← hw, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul]
    congr 1
    have h := congrFun (PEquiv.toMatrix_toPEquiv_apply (α := ℝ) σ i) j
    rw [Pi.single_apply] at h
    exact h
  have hrow : ∀ i, ∑ j, a i * P i j * δ j = ∑ σ : Equiv.Perm (Fin n), w σ * (a i * δ (σ i)) := by
    intro i
    simp only [hent, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_eq_single (σ i)]
    · rw [if_pos rfl]
      ring
    · intro j _ hj
      rw [if_neg hj]
      ring
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hswap : ∑ i, ∑ j, a i * P i j * δ j =
      ∑ σ : Equiv.Perm (Fin n), w σ * ∑ i, a i * δ (σ i) := by
    rw [Finset.sum_congr rfl fun i _ => hrow i, Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ _ => (Finset.mul_sum _ _ _).symm
  have hle : ∑ σ : Equiv.Perm (Fin n), w σ * ∑ i, a i * δ (σ i) ≤
      ∑ σ : Equiv.Perm (Fin n), w σ * ∑ i, a i * δ i :=
    Finset.sum_le_sum fun σ _ =>
      mul_le_mul_of_nonneg_left (ha.monovary hδ).sum_mul_comp_perm_le_sum_mul (hw0 σ)
  rw [← Finset.sum_mul, hw1, one_mul] at hle
  rw [hswap]
  exact hle

theorem sp_row_sum {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (h : V * Vᴴ = 1) (i : Fin n) :
    ∑ j, ‖V i j‖ ^ 2 = 1 := by
  have h1 : (V * Vᴴ) i i = 1 := by rw [h, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at h1
  have h2 : ∀ j, V i j * Vᴴ j i = ((‖V i j‖ ^ 2 : ℝ) : ℂ) := by
    intro j
    rw [conjTranspose_apply, mul_comm, sp_star_mul]
  rw [Finset.sum_congr rfl fun j _ => h2 j, ← Complex.ofReal_sum] at h1
  exact_mod_cast h1

theorem sp_unistochastic {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (h1 : V * Vᴴ = 1)
    (h2 : Vᴴ * V = 1) :
    (Matrix.of fun i j => ‖V i j‖ ^ 2) ∈ doublyStochastic ℝ (Fin n) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j => (sq_nonneg ‖V i j‖ : (0 : ℝ) ≤ ‖V i j‖ ^ 2), fun i => sp_row_sum V h1 i,
    fun j => ?_⟩
  have h3 : Vᴴ * (Vᴴ)ᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact h2
  have h4 := sp_row_sum Vᴴ h3 j
  simp only [conjTranspose_apply, norm_star] at h4
  exact h4

theorem sp_trace_entries {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (a δ : Fin n → ℝ) :
    (diagonal (fun i => (a i : ℂ)) * V * diagonal (fun i => (δ i : ℂ)) * Vᴴ).trace.re =
      ∑ i, ∑ j, a i * ‖V i j‖ ^ 2 * δ j := by
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_diagonal, diagonal_mul, conjTranspose_apply]
  have h : (a i : ℂ) * V i j * (δ j : ℂ) * star (V i j) =
      ((a i * ‖V i j‖ ^ 2 * δ j : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul, ← sp_star_mul]
    ring
  rw [h, Complex.ofReal_re]

/-- **Trace inequality** in diagonalised form. -/
theorem sp_trace_le {n : ℕ} (A D U W : Matrix (Fin n) (Fin n) ℂ) (a δ : Fin n → ℝ)
    (ha : Antitone a) (hδ : Antitone δ)
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) (hW1 : Wᴴ * W = 1) (hW2 : W * Wᴴ = 1)
    (hA : A = U * diagonal (fun i => (a i : ℂ)) * Uᴴ)
    (hD : D = W * diagonal (fun i => (δ i : ℂ)) * Wᴴ) :
    (A * D).trace.re ≤ ∑ i, a i * δ i := by
  have hVs : (Uᴴ * W)ᴴ = Wᴴ * U := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have hV1 : (Uᴴ * W) * (Uᴴ * W)ᴴ = 1 := by
    rw [hVs, Matrix.mul_assoc, ← Matrix.mul_assoc W, hW2, Matrix.one_mul, hU1]
  have hV2 : (Uᴴ * W)ᴴ * (Uᴴ * W) = 1 := by
    rw [hVs, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU2, Matrix.one_mul, hW1]
  have htr : (A * D).trace = (diagonal (fun i => (a i : ℂ)) * (Uᴴ * W) *
      diagonal (fun i => (δ i : ℂ)) * (Uᴴ * W)ᴴ).trace := by
    have h1 : A * D = U * (diagonal (fun i => (a i : ℂ)) * Uᴴ * D) := by
      rw [hA]
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm, hD, hVs]
    simp only [Matrix.mul_assoc]
  rw [htr, sp_trace_entries]
  exact sp_rearrange _ (sp_unistochastic _ hV1 hV2) a δ ha hδ

/-- **Trace inequality** for the registry lists. -/
theorem sp_trace_le_eigs {d : ℕ} (A D : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian)
    (hD : D.IsHermitian) : (A * D).trace.re ≤
      ∑ i ∈ Finset.range d, (eigs A hA).getD i 0 * (eigs D hD).getD i 0 := by
  obtain ⟨U, a, ha, hgA, hU1, hU2, hdA⟩ := sp_diag A hA
  obtain ⟨W, δ, hδ, hgD, hW1, hW2, hdD⟩ := sp_diag D hD
  rw [← Fin.sum_univ_eq_sum_range (fun i => (eigs A hA).getD i 0 * (eigs D hD).getD i 0) d]
  refine (sp_trace_le A D U W a δ ha hδ hU1 hU2 hW1 hW2 hdA hdD).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun i _ => by rw [hgA i, hgD i]

theorem sp_trace_eq_eigs {d : ℕ} (D : Matrix (Fin d) (Fin d) ℂ) (hD : D.IsHermitian) :
    D.trace.re = ∑ i ∈ Finset.range d, (eigs D hD).getD i 0 := by
  obtain ⟨W, δ, -, hgD, hW1, -, hdD⟩ := sp_diag D hD
  have h1 : D.trace = ∑ i, (δ i : ℂ) := by
    rw [hdD, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW1, Matrix.one_mul, trace_diagonal]
  rw [h1, ← Complex.ofReal_sum, Complex.ofReal_re,
    ← Fin.sum_univ_eq_sum_range (fun i => (eigs D hD).getD i 0) d]
  exact Finset.sum_congr rfl fun i _ => (hgD i).symm

/-! ## 7. Lemma T

ROUTE CHANGE. Instead of majorisation: subtract the level `t = a (h - 1)` from `a`, which costs
nothing because the total of `δ` is 0, and bound each term. -/

theorem sp_sum_ite (d h : ℕ) (hd : h ≤ d) (X : ℕ → ℝ) :
    ∑ i ∈ Finset.range d, (if i < h then X i else 0) = ∑ i ∈ Finset.range h, X i := by
  rw [← Finset.sum_filter]
  have hs : (Finset.range d).filter (fun i => i < h) = Finset.range h := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs]

theorem sp_level (d h : ℕ) (h2 : 2 * h ≤ d) (a δ tau : ℕ → ℝ)
    (ha : ∀ i j, i ≤ j → j < d → a j ≤ a i) (h0 : ∑ i ∈ Finset.range d, δ i = 0)
    (hpos : ∀ j, j < h → δ j ≤ tau j) (hneg : ∀ j, j < h → -tau j ≤ δ (d - 1 - j))
    (hpos0 : ∀ j, h ≤ j → j < d → δ j ≤ 0) (hneg0 : ∀ j, h ≤ j → j < d → 0 ≤ δ (d - 1 - j)) :
    ∑ i ∈ Finset.range d, a i * δ i ≤
      ∑ j ∈ Finset.range h, (a j - a (d - 1 - j)) * tau j := by
  obtain ⟨t, ht⟩ : ∃ t, t = a (h - 1) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, F = fun i => if i < h then (a i - t) * tau i else 0 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℝ,
      G = fun j => if j < h then (t - a (d - 1 - j)) * tau j else 0 := ⟨_, rfl⟩
  have hterm : ∀ i ∈ Finset.range d, (a i - t) * δ i ≤ F i + G (d - 1 - i) := by
    intro i hi
    have hid : i < d := Finset.mem_range.1 hi
    have hrev : d - 1 - (d - 1 - i) = i := by omega
    by_cases h1 : i < h
    · have hF1 : F i = (a i - t) * tau i := by rw [hF]; exact if_pos h1
      have hG1 : G (d - 1 - i) = 0 := by
        rw [hG]
        exact if_neg (show ¬ d - 1 - i < h by omega)
      have hat : t ≤ a i := by
        rw [ht]
        exact ha i (h - 1) (by omega) (by omega)
      rw [hF1, hG1, add_zero]
      exact mul_le_mul_of_nonneg_left (hpos i h1) (sub_nonneg.2 hat)
    · have hF1 : F i = 0 := by rw [hF]; exact if_neg h1
      by_cases h3 : d - 1 - i < h
      · have hG1 : G (d - 1 - i) = (t - a i) * tau (d - 1 - i) := by
          rw [hG]
          show (if d - 1 - i < h then (t - a (d - 1 - (d - 1 - i))) * tau (d - 1 - i) else 0) = _
          rw [if_pos h3, hrev]
        have hat : a i ≤ t := by
          rw [ht]
          exact ha (h - 1) i (by omega) hid
        have hb := hneg (d - 1 - i) h3
        rw [hrev] at hb
        have hp := mul_nonneg (sub_nonneg.2 hat) (show 0 ≤ δ i + tau (d - 1 - i) by linarith)
        have he : (t - a i) * (δ i + tau (d - 1 - i)) =
            (t - a i) * tau (d - 1 - i) - (a i - t) * δ i := by ring
        rw [he] at hp
        rw [hF1, hG1]
        linarith
      · have hG1 : G (d - 1 - i) = 0 := by rw [hG]; exact if_neg h3
        have hb := hneg0 (d - 1 - i) (by omega) (by omega)
        rw [hrev] at hb
        have hz : δ i = 0 := le_antisymm (hpos0 i (by omega) hid) hb
        exact le_of_eq (by rw [hF1, hG1, hz]; ring)
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_range_reflect G d] at hsum
  have hFs : ∑ i ∈ Finset.range d, F i = ∑ i ∈ Finset.range h, (a i - t) * tau i := by
    rw [hF]
    exact sp_sum_ite d h (by omega) _
  have hGs : ∑ i ∈ Finset.range d, G i = ∑ i ∈ Finset.range h, (t - a (d - 1 - i)) * tau i := by
    rw [hG]
    exact sp_sum_ite d h (by omega) _
  rw [hFs, hGs, ← Finset.sum_add_distrib] at hsum
  have hL : ∑ i ∈ Finset.range d, (a i - t) * δ i = ∑ i ∈ Finset.range d, a i * δ i := by
    have h3 : ∑ i ∈ Finset.range d, (a i - t) * δ i =
        ∑ i ∈ Finset.range d, a i * δ i - t * ∑ i ∈ Finset.range d, δ i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h3, h0, mul_zero, sub_zero]
  have hR : ∑ i ∈ Finset.range h, ((a i - t) * tau i + (t - a (d - 1 - i)) * tau i) =
      ∑ j ∈ Finset.range h, (a j - a (d - 1 - j)) * tau j :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hL, hR] at hsum
  exact hsum

/-- **Lemma T** (statement of `lemmaT`). -/
theorem lemmaT_proved {d : ℕ} (A D : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian)
    (hD : D.IsHermitian) (h : ℕ) (h2 : 2 * h ≤ d) (tau : ℕ → ℝ) (htau : Antitone tau)
    (htau0 : ∀ j, 0 ≤ tau j) (htr : D.trace = 0)
    (hpos : ∀ j, j < h → (eigs D hD).getD j 0 ≤ tau j)
    (hneg : ∀ j, j < h → -tau j ≤ (eigs D hD).getD (d - 1 - j) 0)
    (hpos0 : ∀ j, h ≤ j → j < d → (eigs D hD).getD j 0 ≤ 0)
    (hneg0 : ∀ j, h ≤ j → j < d → 0 ≤ (eigs D hD).getD (d - 1 - j) 0) :
    (A * D).trace.re ≤ ∑ j ∈ Finset.range h, spread A hA (j + 1) * tau j := by
  have h0 : ∑ i ∈ Finset.range d, (eigs D hD).getD i 0 = 0 := by
    rw [← sp_trace_eq_eigs D hD, htr, Complex.zero_re]
  have hlev := sp_level d h h2 (fun i => (eigs A hA).getD i 0) (fun i => (eigs D hD).getD i 0) tau
    (fun i j hij hj => sp_getD_antitone A hA i j hij hj) h0 hpos hneg hpos0 hneg0
  refine (sp_trace_le_eigs A D hA hD).trans (hlev.trans (le_of_eq ?_))
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjh : j < h := Finset.mem_range.1 hj
  have hsp : spread A hA (j + 1) =
      (eigs A hA).getD j 0 - (eigs A hA).getD (d - 1 - j) 0 := by
    unfold spread
    rw [if_pos (show 1 ≤ j + 1 ∧ 2 * (j + 1) ≤ d by omega), Nat.add_sub_cancel,
      show d - (j + 1) = d - 1 - j by omega]
  rw [hsp]

/-! ## 8. Lemma A for k = 3 -/

section LemmaA

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The quadratic form of `A`. -/
noncomputable def spQ (A : E →ₗ[ℂ] E) (x : E) : ℝ := (inner ℂ x (A x)).re

theorem spQ_neg (A : E →ₗ[ℂ] E) (x : E) : spQ (-A) x = -spQ A x := by
  unfold spQ
  rw [LinearMap.neg_apply, inner_neg_right, Complex.neg_re]

theorem spQ_smul (A : E →ₗ[ℂ] E) (r : ℝ) (x : E) : spQ A ((r : ℂ) • x) = r ^ 2 * spQ A x := by
  unfold spQ
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]
  ring

/-- Normalising a vector keeps Rayleigh bounds. -/
theorem sp_normalise (x : E) (hx : x ≠ 0) :
    ∃ r : ℝ, ‖(r : ℂ) • x‖ = 1 ∧ ∀ (A : E →ₗ[ℂ] E) (α : ℝ), α * ‖x‖ ^ 2 ≤ spQ A x →
      α ≤ spQ A ((r : ℂ) • x) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hne : ‖x‖ ≠ 0 := hn.ne'
  refine ⟨‖x‖⁻¹, ?_, fun A α h => ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hn.le),
      inv_mul_cancel₀ hne]
  · rw [spQ_smul]
    have h1 := mul_le_mul_of_nonneg_left h (sq_nonneg ‖x‖⁻¹)
    have h3 : ‖x‖⁻¹ * ‖x‖ = 1 := inv_mul_cancel₀ hne
    have h2 : ‖x‖⁻¹ ^ 2 * (α * ‖x‖ ^ 2) = α := by
      have h4 : ‖x‖⁻¹ ^ 2 * (α * ‖x‖ ^ 2) = α * (‖x‖⁻¹ * ‖x‖) ^ 2 := by
        rw [mul_pow]
        ring
      rw [h4, h3, one_pow, mul_one]
    rw [h2] at h1
    exact h1

variable [FiniteDimensional ℂ E]

theorem sp_span_eq {m : ℕ} (L : Submodule ℂ E) (hL : Module.finrank ℂ L = m) (u : Fin m → E)
    (hu : Orthonormal ℂ u) (hmem : ∀ j, u j ∈ L) : Submodule.span ℂ (Set.range u) = L := by
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨j, rfl⟩
    exact hmem j
  · rw [hL, finrank_span_eq_card hu.linearIndependent, Fintype.card_fin]

/-- A line with a Rayleigh lower bound. -/
theorem sp_basis_one (A : E →ₗ[ℂ] E) (L : Submodule ℂ E) (hL : Module.finrank ℂ L = 1) (α : ℝ)
    (h : ∀ x ∈ L, α * ‖x‖ ^ 2 ≤ spQ A x) :
    ∃ u : Fin 1 → E, Orthonormal ℂ u ∧ Submodule.span ℂ (Set.range u) = L ∧
      α ≤ ∑ j, spQ A (u j) := by
  have hne : L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hL
    omega
  obtain ⟨x, hxL, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨r, hr1, hr⟩ := sp_normalise x hx0
  have hu : Orthonormal ℂ (fun _ : Fin 1 => (r : ℂ) • x) :=
    ⟨fun _ => hr1, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  refine ⟨fun _ => (r : ℂ) • x, hu,
    sp_span_eq L hL _ hu fun _ => L.smul_mem _ hxL, ?_⟩
  rw [Fin.sum_univ_one]
  exact hr A α (h x hxL)

/-- A plane with one good vector and a bound for all its vectors. -/
theorem sp_basis_two (A : E →ₗ[ℂ] E) (L : Submodule ℂ E) (hL : Module.finrank ℂ L = 2) (α β : ℝ)
    (x₁ : E) (hx₁ : x₁ ∈ L) (h0 : x₁ ≠ 0) (h1 : α * ‖x₁‖ ^ 2 ≤ spQ A x₁)
    (h : ∀ x ∈ L, β * ‖x‖ ^ 2 ≤ spQ A x) :
    ∃ u : Fin 2 → E, Orthonormal ℂ u ∧ Submodule.span ℂ (Set.range u) = L ∧
      α + β ≤ ∑ j, spQ A (u j) := by
  have hcard : Fintype.card (Fin 1) < Module.finrank ℂ L := by
    rw [hL, Fintype.card_fin]
    norm_num
  obtain ⟨y, hy0, hy⟩ := sp_exists_ne_zero
    (fun _ : Fin 1 => (innerₛₗ ℂ x₁) ∘ₗ L.subtype) hcard
  have hy1 : inner ℂ x₁ (y : E) = 0 := hy 0
  have hy2 : (y : E) ≠ 0 := fun h' => hy0 (Subtype.ext h')
  obtain ⟨r, hr1, hr⟩ := sp_normalise x₁ h0
  obtain ⟨s, hs1, hs⟩ := sp_normalise (y : E) hy2
  have h12 : inner ℂ ((r : ℂ) • x₁) ((s : ℂ) • (y : E)) = 0 := by
    rw [inner_smul_left, inner_smul_right, hy1, mul_zero, mul_zero]
  have h21 : inner ℂ ((s : ℂ) • (y : E)) ((r : ℂ) • x₁) = 0 := inner_eq_zero_symm.1 h12
  obtain ⟨u, hu0, hu1⟩ : ∃ u : Fin 2 → E, u 0 = (r : ℂ) • x₁ ∧ u 1 = (s : ℂ) • (y : E) :=
    ⟨![(r : ℂ) • x₁, (s : ℂ) • (y : E)], rfl, rfl⟩
  have hnorm : ∀ i, ‖u i‖ = 1 :=
    Fin.forall_fin_two.2 ⟨by rw [hu0]; exact hr1, by rw [hu1]; exact hs1⟩
  have horth : ∀ i j : Fin 2, i ≠ j → inner ℂ (u i) (u j) = 0 := by
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h' => absurd rfl h', fun _ => ?_⟩,
      Fin.forall_fin_two.2 ⟨fun _ => ?_, fun h' => absurd rfl h'⟩⟩
    · rw [hu0, hu1]; exact h12
    · rw [hu0, hu1]; exact h21
  have hu : Orthonormal ℂ u := ⟨hnorm, fun i j hij => horth i j hij⟩
  have hmem : ∀ j, u j ∈ L :=
    Fin.forall_fin_two.2 ⟨by rw [hu0]; exact L.smul_mem _ hx₁, by rw [hu1]; exact L.smul_mem _ y.2⟩
  refine ⟨u, hu, sp_span_eq L hL u hu hmem, ?_⟩
  rw [Fin.sum_univ_two, hu0, hu1]
  exact add_le_add (hr A α h1) (hs A β (h y y.2))

/-- Conclusion of Lemma A for `m` vectors and a bound `s`. `U` is the source space. -/
def SpTransport (A J : E →ₗ[ℂ] E) (U : Submodule ℂ E) (m : ℕ) (s : ℝ) : Prop :=
  ∃ u w : Fin m → E, Orthonormal ℂ u ∧ Orthonormal ℂ w ∧ (∀ j, u j ∈ U) ∧
    (Submodule.span ℂ (Set.range u)).map J = Submodule.span ℂ (Set.range w) ∧
    s ≤ ∑ j, (spQ A (u j) - spQ A (w j))

/-- Assembly from bounds on `L` and on `J L`; the bound on `J L` is stated for `-A`. -/
theorem sp_assemble {m : ℕ} (A J : E →ₗ[ℂ] E) (U L : Submodule ℂ E) (hLU : L ≤ U) (p q : ℝ)
    (h1 : ∃ u : Fin m → E, Orthonormal ℂ u ∧ Submodule.span ℂ (Set.range u) = L ∧
      p ≤ ∑ j, spQ A (u j))
    (h2 : ∃ w : Fin m → E, Orthonormal ℂ w ∧ Submodule.span ℂ (Set.range w) = L.map J ∧
      -q ≤ ∑ j, spQ (-A) (w j)) :
    SpTransport A J U m (p - q) := by
  obtain ⟨u, hu, huL, hp⟩ := h1
  obtain ⟨w, hw, hwL, hq⟩ := h2
  refine ⟨u, w, hu, hw, fun j => hLU ?_, by rw [huL, hwL], ?_⟩
  · rw [← huL]
    exact Submodule.subset_span ⟨j, rfl⟩
  · have h3 : ∑ j, spQ (-A) (w j) = -∑ j, spQ A (w j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => spQ_neg A (w j)
    rw [h3] at hq
    rw [Finset.sum_sub_distrib]
    linarith

/-- A map that is injective on `L` preserves its dimension. -/
theorem sp_finrank_map (J : E →ₗ[ℂ] E) (L : Submodule ℂ E) (hinj : ∀ x ∈ L, J x = 0 → x = 0) :
    Module.finrank ℂ (L.map J) = Module.finrank ℂ L := by
  have h : Function.Injective (J.domRestrict L) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact Subtype.ext (hinj x x.2 hx)
  rw [← LinearMap.range_domRestrict L J, LinearMap.finrank_range_of_inj h]

/-- A map that does not lower the dimension of `U` is injective on `U`. -/
theorem sp_inj_of_finrank (J : E →ₗ[ℂ] E) (U : Submodule ℂ E)
    (h : Module.finrank ℂ (U.map J) = Module.finrank ℂ U) : ∀ x ∈ U, J x = 0 → x = 0 := by
  intro x hx hJx
  have h1 := LinearMap.finrank_range_add_finrank_ker (J.domRestrict U)
  rw [LinearMap.range_domRestrict, h] at h1
  have h2 : Module.finrank ℂ (LinearMap.ker (J.domRestrict U)) = 0 := by omega
  have h3 : LinearMap.ker (J.domRestrict U) = ⊥ := Submodule.finrank_eq_zero.1 h2
  have h4 : (⟨x, hx⟩ : U) ∈ LinearMap.ker (J.domRestrict U) := LinearMap.mem_ker.2 hJx
  rw [h3, Submodule.mem_bot] at h4
  exact congrArg Subtype.val h4

/-- Pairs: a plane `L ≤ U`, a good vector and a bound on each side. -/
theorem sp_pair (A J : E →ₗ[ℂ] E) (U L : Submodule ℂ E) (hLU : L ≤ U)
    (hinj : ∀ x ∈ U, J x = 0 → x = 0) (hL : Module.finrank ℂ L = 2) (a b a' b' : ℝ)
    (x₁ : E) (hx₁ : x₁ ∈ L) (hx0 : x₁ ≠ 0) (h1 : a * ‖x₁‖ ^ 2 ≤ spQ A x₁)
    (h2 : ∀ x ∈ L, b * ‖x‖ ^ 2 ≤ spQ A x)
    (y₁ : E) (hy₁ : y₁ ∈ L.map J) (hy0 : y₁ ≠ 0) (h3 : spQ A y₁ ≤ b' * ‖y₁‖ ^ 2)
    (h4 : ∀ y ∈ L.map J, spQ A y ≤ a' * ‖y‖ ^ 2) :
    SpTransport A J U 2 ((a - a') + (b - b')) := by
  have hW : Module.finrank ℂ (L.map J) = 2 :=
    (sp_finrank_map J L fun x hx => hinj x (hLU hx)).trans hL
  have h5 := sp_basis_two (-A) (L.map J) hW (-b') (-a') y₁ hy₁ hy0
    (by rw [spQ_neg, neg_mul]; exact neg_le_neg h3)
    (fun y hy => by rw [spQ_neg, neg_mul]; exact neg_le_neg (h4 y hy))
  have h6 := sp_assemble A J U L hLU (a + b) (b' + a')
    (sp_basis_two A L hL a b x₁ hx₁ hx0 h1 h2) (by rw [neg_add]; exact h5)
  have h7 : a + b - (b' + a') = (a - a') + (b - b') := by ring
  rw [h7] at h6
  exact h6

/-! ### Ritz coordinates -/

theorem sp_form_sum (A : E →ₗ[ℂ] E) (f : Fin 3 → E) (lam : Fin 3 → ℝ)
    (hfA : ∀ i j, inner ℂ (f i) (A (f j)) = if i = j then (lam i : ℂ) else 0) (c : Fin 3 → ℂ) :
    inner ℂ (∑ i, c i • f i) (A (∑ i, c i • f i)) = ((∑ i, lam i * ‖c i‖ ^ 2 : ℝ) : ℂ) := by
  rw [map_sum, sum_inner, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [map_smul, inner_smul_left, inner_smul_right, hfA, if_pos rfl, Complex.ofReal_mul,
      ← sp_star_mul, starRingEnd_apply]
    ring
  · intro j _ hj
    rw [map_smul, inner_smul_left, inner_smul_right, hfA, if_neg (Ne.symm hj), mul_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem sp_ritz (A : E →ₗ[ℂ] E) (f : Fin 3 → E) (hf : Orthonormal ℂ f) (lam : Fin 3 → ℝ)
    (hfA : ∀ i j, inner ℂ (f i) (A (f j)) = if i = j then (lam i : ℂ) else 0)
    (x : E) (hx : x ∈ Submodule.span ℂ (Set.range f)) :
    ‖x‖ ^ 2 = ∑ i, ‖inner ℂ (f i) x‖ ^ 2 ∧
      spQ A x = ∑ i, lam i * ‖inner ℂ (f i) x‖ ^ 2 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hx
  have hi : ∀ i, inner ℂ (f i) x = c i := by
    intro i
    rw [← hc]
    exact hf.inner_right_fintype c i
  simp only [hi]
  constructor
  · have hid : ∀ i j, inner ℂ (f i) ((LinearMap.id : E →ₗ[ℂ] E) (f j)) =
        if i = j then (((fun _ : Fin 3 => (1 : ℝ)) i : ℝ) : ℂ) else 0 := by
      intro i j
      show inner ℂ (f i) (f j) = if i = j then ((1 : ℝ) : ℂ) else 0
      rw [Complex.ofReal_one]
      exact orthonormal_iff_ite.1 hf i j
    have h := congrArg Complex.re (sp_form_sum LinearMap.id f (fun _ => 1) hid c)
    rw [hc, Complex.ofReal_re, LinearMap.id_apply] at h
    have h2 : ‖x‖ ^ 2 = (inner ℂ x x).re := norm_sq_eq_re_inner (𝕜 := ℂ) x
    rw [h2, h]
    exact Finset.sum_congr rfl fun i _ => one_mul _
  · have h := congrArg Complex.re (sp_form_sum A f lam hfA c)
    rw [hc, Complex.ofReal_re] at h
    exact h

theorem sp_ritz_lower (A : E →ₗ[ℂ] E) (f : Fin 3 → E) (hf : Orthonormal ℂ f) (lam : Fin 3 → ℝ)
    (hlam : Antitone lam)
    (hfA : ∀ i j, inner ℂ (f i) (A (f j)) = if i = j then (lam i : ℂ) else 0)
    (i : Fin 3) (x : E) (hx : x ∈ Submodule.span ℂ (Set.range f))
    (hz : ∀ j, i < j → inner ℂ (f j) x = 0) : lam i * ‖x‖ ^ 2 ≤ spQ A x := by
  obtain ⟨h1, h2⟩ := sp_ritz A f hf lam hfA x hx
  rw [h1, h2]
  refine rayleigh_lower lam (fun j => ‖inner ℂ (f j) x‖ ^ 2) hlam (fun j => sq_nonneg _) i ?_
  intro j hj
  show ‖inner ℂ (f j) x‖ ^ 2 = 0
  rw [hz j hj, norm_zero]
  norm_num

theorem sp_ritz_upper (A : E →ₗ[ℂ] E) (f : Fin 3 → E) (hf : Orthonormal ℂ f) (lam : Fin 3 → ℝ)
    (hlam : Antitone lam)
    (hfA : ∀ i j, inner ℂ (f i) (A (f j)) = if i = j then (lam i : ℂ) else 0)
    (i : Fin 3) (x : E) (hx : x ∈ Submodule.span ℂ (Set.range f))
    (hz : ∀ j, j < i → inner ℂ (f j) x = 0) : spQ A x ≤ lam i * ‖x‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := sp_ritz A f hf lam hfA x hx
  rw [h1, h2]
  refine rayleigh_upper lam (fun j => ‖inner ℂ (f j) x‖ ^ 2) hlam (fun j => sq_nonneg _) i ?_
  intro j hj
  show ‖inner ℂ (f j) x‖ ^ 2 = 0
  rw [hz j hj, norm_zero]
  norm_num

/-! ### Planes -/

/-- The plane spanned by two members of an orthonormal triple. -/
theorem sp_plane (f : Fin 3 → E) (hf : Orthonormal ℂ f) (a b k : Fin 3) (hab : a ≠ b)
    (hka : k ≠ a) (hkb : k ≠ b) :
    ∃ L : Submodule ℂ E, Module.finrank ℂ L = 2 ∧ L ≤ Submodule.span ℂ (Set.range f) ∧
      f a ∈ L ∧ f b ∈ L ∧ ∀ x ∈ L, inner ℂ (f k) x = 0 := by
  have horth : ∀ i j, i ≠ j → inner ℂ (f i) (f j) = 0 := fun i j hij => hf.2 hij
  obtain ⟨g, hg0, hg1⟩ : ∃ g : Fin 2 → Fin 3, g 0 = a ∧ g 1 = b := ⟨![a, b], rfl, rfl⟩
  have hinj : ∀ i j : Fin 2, g i = g j → i = j := by
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ => rfl, fun h => ?_⟩,
      Fin.forall_fin_two.2 ⟨fun h => ?_, fun _ => rfl⟩⟩
    · rw [hg0, hg1] at h; exact absurd h hab
    · rw [hg0, hg1] at h; exact absurd h.symm hab
  have ho : Orthonormal ℂ (f ∘ g) := hf.comp g fun i j h => hinj i j h
  have hmem : ∀ i, f (g i) ∈ Submodule.span ℂ (Set.range (f ∘ g)) :=
    fun i => Submodule.subset_span ⟨i, rfl⟩
  have hk : ∀ i, inner ℂ (f k) (f (g i)) = 0 :=
    Fin.forall_fin_two.2 ⟨by rw [hg0]; exact horth k a hka, by rw [hg1]; exact horth k b hkb⟩
  refine ⟨Submodule.span ℂ (Set.range (f ∘ g)), ?_, ?_, ?_, ?_, ?_⟩
  · rw [finrank_span_eq_card ho.linearIndependent, Fintype.card_fin]
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨g i, rfl⟩
  · have h := hmem 0
    rw [hg0] at h
    exact h
  · have h := hmem 1
    rw [hg1] at h
    exact h
  · have hle : Submodule.span ℂ (Set.range (f ∘ g)) ≤ LinearMap.ker (innerₛₗ ℂ (f k)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact LinearMap.mem_ker.2 (hk i)
    intro x hx
    exact LinearMap.mem_ker.1 (hle hx)

/-- `transport_one_three` with the extra information that the plane stays inside `F₂ ⊔ G₃`. -/
theorem sp_transport_one_three (F₁ F₂ G₃ : Submodule ℂ E) (h12 : F₁ ≤ F₂)
    (hF₁ : Module.finrank ℂ F₁ = 1) (hF₂ : Module.finrank ℂ F₂ = 2)
    (hG₃ : Module.finrank ℂ G₃ = 1) :
    ∃ W : Submodule ℂ E, Module.finrank ℂ W = 2 ∧ F₁ ≤ W ∧ G₃ ≤ W ∧ W ≤ F₂ ⊔ G₃ := by
  by_cases hle : G₃ ≤ F₂
  · exact ⟨F₂, hF₂, h12, hle, le_sup_left⟩
  · refine ⟨F₁ ⊔ G₃, ?_, le_sup_left, le_sup_right, sup_le_sup_right h12 G₃⟩
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq F₁ G₃
    have h2 : Module.finrank ℂ (F₁ ⊓ G₃ : Submodule ℂ E) = 0 := by
      by_contra hne
      have h3 : F₁ ⊓ G₃ = G₃ :=
        Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
      exact hle (le_trans (le_of_eq h3.symm) (inf_le_left.trans h12))
    omega

/-! ### The index sets -/

theorem sp_fin3_lt_one : ∀ j : Fin 3, j < 1 → j = 0 := by decide

theorem sp_fin3_one_lt : ∀ j : Fin 3, 1 < j → j = 2 := by decide

theorem sp_fin3_not_two_lt : ∀ j : Fin 3, 2 < j → False := by decide

theorem sp_fin3_not_lt_zero : ∀ j : Fin 3, j < 0 → False := by decide

/-- One index. -/
theorem sp_case_one (A : E →ₗ[ℂ] E) (f f' : Fin 3 → E) (hf : Orthonormal ℂ f)
    (hf' : Orthonormal ℂ f') (lam mu : Fin 3 → ℝ) (hlam : Antitone lam) (hmu : Antitone mu)
    (hfA : ∀ i j, inner ℂ (f i) (A (f j)) = if i = j then (lam i : ℂ) else 0)
    (hfA' : ∀ i j, inner ℂ (f' i) (A (f' j)) = if i = j then (mu i : ℂ) else 0)
    (J : E →ₗ[ℂ] E)
    (hJ : (Submodule.span ℂ (Set.range f)).map J = Submodule.span ℂ (Set.range f'))
    (hU : Module.finrank ℂ (Submodule.span ℂ (Set.range f)) = 3)
    (hinj : ∀ x ∈ Submodule.span ℂ (Set.range f), J x = 0 → x = 0) (i : Fin 3) :
    SpTransport A J (Submodule.span ℂ (Set.range f)) 1 (lam i - mu i) := by
  have hcard : (Finset.Ioi i).card + (Finset.Iio i).card <
      Module.finrank ℂ (Submodule.span ℂ (Set.range f)) := by
    rw [Fin.card_Ioi, Fin.card_Iio, hU]
    have hi := i.2
    omega
  obtain ⟨x, hx0, hx1, hx2⟩ := sp_exists_two
    (fun j => (innerₛₗ ℂ (f j)) ∘ₗ (Submodule.span ℂ (Set.range f)).subtype)
    (fun j => (innerₛₗ ℂ (f' j)) ∘ₗ J ∘ₗ (Submodule.span ℂ (Set.range f)).subtype) _ _ hcard
  have hv0 : (x : E) ≠ 0 := fun h => hx0 (Subtype.ext h)
  have hc1 : ∀ j, i < j → inner ℂ (f j) (x : E) = 0 :=
    fun j hj => hx1 j (Finset.mem_Ioi.2 hj)
  have hc2 : ∀ j, j < i → inner ℂ (f' j) (J (x : E)) = 0 :=
    fun j hj => hx2 j (Finset.mem_Iio.2 hj)
  have hLU : Submodule.span ℂ {(x : E)} ≤ Submodule.span ℂ (Set.range f) := by
    refine Submodule.span_le.2 ?_
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
    exact x.2
  have hL : Module.finrank ℂ (Submodule.span ℂ {(x : E)}) = 1 := finrank_span_singleton hv0
  have hW : Module.finrank ℂ ((Submodule.span ℂ {(x : E)}).map J) = 1 :=
    (sp_finrank_map J _ fun y hy => hinj y (hLU hy)).trans hL
  refine sp_assemble A J _ _ hLU (lam i) (mu i) (sp_basis_one A _ hL (lam i) ?_)
    (sp_basis_one (-A) _ hW (-mu i) ?_)
  · intro y hy
    refine sp_ritz_lower A f hf lam hlam hfA i y (hLU hy) fun j hj => ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [inner_smul_right, hc1 j hj, mul_zero]
  · rintro _ ⟨z, hz, rfl⟩
    have hzU : J z ∈ Submodule.span ℂ (Set.range f') := by
      rw [← hJ]
      exact Submodule.mem_map_of_mem (hLU hz)
    rw [spQ_neg, neg_mul]
    refine neg_le_neg (sp_ritz_upper A f' hf' mu hmu hfA' i (J z) hzU fun j hj => ?_)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [map_smul, inner_smul_right, hc2 j hj, mul_zero]

/-- A plane contains a nonzero vector orthogonal to a given one. -/
theorem sp_orth_in_plane (L : Submodule ℂ E) (hL : Module.finrank ℂ L = 2) (z : E) :
    ∃ x ∈ L, x ≠ 0 ∧ inner ℂ z x = 0 := by
  have hcard : Fintype.card (Fin 1) < Module.finrank ℂ L := by
    rw [hL, Fintype.card_fin]
    norm_num
  obtain ⟨y, hy0, hy⟩ := sp_exists_ne_zero
    (fun _ : Fin 1 => (innerₛₗ ℂ z) ∘ₗ L.subtype) hcard
  exact ⟨y, y.2, fun h => hy0 (Subtype.ext h), hy 0⟩

/-- Indices `{1, 2}` of the paper. -/
theorem sp_case_01 (A : E →ₗ[ℂ] E) (f f' : Fin 3 → E) (hf : Orthonormal ℂ f)
    (hf' : Orthonormal ℂ f') (lam mu : Fin 3 → ℝ) (hlam : Antitone lam) (hmu : Antitone mu)
    (hfA : ∀ i j, inner ℂ (f i) (A (f j)) = if i = j then (lam i : ℂ) else 0)
    (hfA' : ∀ i j, inner ℂ (f' i) (A (f' j)) = if i = j then (mu i : ℂ) else 0)
    (J : E →ₗ[ℂ] E)
    (hJ : (Submodule.span ℂ (Set.range f)).map J = Submodule.span ℂ (Set.range f'))
    (hinj : ∀ x ∈ Submodule.span ℂ (Set.range f), J x = 0 → x = 0) :
    SpTransport A J (Submodule.span ℂ (Set.range f)) 2 ((lam 0 - mu 0) + (lam 1 - mu 1)) := by
  obtain ⟨L, hL, hLU, h0L, -, hperp⟩ :=
    sp_plane f hf 0 1 2 (by decide) (by decide) (by decide)
  have hW : Module.finrank ℂ (L.map J) = 2 :=
    (sp_finrank_map J L fun x hx => hinj x (hLU hx)).trans hL
  have hWU : L.map J ≤ Submodule.span ℂ (Set.range f') := by
    rw [← hJ]
    exact Submodule.map_mono hLU
  obtain ⟨y, hyW, hy0, hy⟩ := sp_orth_in_plane (L.map J) hW (f' 0)
  refine sp_pair A J _ L hLU hinj hL (lam 0) (lam 1) (mu 0) (mu 1) (f 0) h0L (hf.ne_zero 0)
    ?_ ?_ y hyW hy0 ?_ ?_
  · exact sp_ritz_lower A f hf lam hlam hfA 0 (f 0) (hLU h0L) fun j hj => hf.2 hj.ne'
  · intro x hx
    refine sp_ritz_lower A f hf lam hlam hfA 1 x (hLU hx) fun j hj => ?_
    rw [sp_fin3_one_lt j hj]
    exact hperp x hx
  · refine sp_ritz_upper A f' hf' mu hmu hfA' 1 y (hWU hyW) fun j hj => ?_
    rw [sp_fin3_lt_one j hj]
    exact hy
  · intro w hw
    exact sp_ritz_upper A f' hf' mu hmu hfA' 0 w (hWU hw)
      fun j hj => (sp_fin3_not_lt_zero j hj).elim

/-- Indices `{2, 3}` of the paper. -/
theorem sp_case_12 (A : E →ₗ[ℂ] E) (f f' : Fin 3 → E) (hf : Orthonormal ℂ f)
    (hf' : Orthonormal ℂ f') (lam mu : Fin 3 → ℝ) (hlam : Antitone lam) (hmu : Antitone mu)
    (hfA : ∀ i j, inner ℂ (f i) (A (f j)) = if i = j then (lam i : ℂ) else 0)
    (hfA' : ∀ i j, inner ℂ (f' i) (A (f' j)) = if i = j then (mu i : ℂ) else 0)
    (J : E →ₗ[ℂ] E)
    (hJ : (Submodule.span ℂ (Set.range f)).map J = Submodule.span ℂ (Set.range f'))
    (hinj : ∀ x ∈ Submodule.span ℂ (Set.range f), J x = 0 → x = 0) :
    SpTransport A J (Submodule.span ℂ (Set.range f)) 2 ((lam 1 - mu 1) + (lam 2 - mu 2)) := by
  obtain ⟨W, hW, hWU, -, h2W, hperp⟩ :=
    sp_plane f' hf' 1 2 0 (by decide) (by decide) (by decide)
  obtain ⟨L, hLdef⟩ : ∃ L : Submodule ℂ E,
      L = Submodule.span ℂ (Set.range f) ⊓ W.comap J := ⟨_, rfl⟩
  have hLU : L ≤ Submodule.span ℂ (Set.range f) := by
    rw [hLdef]
    exact inf_le_left
  have hmap : L.map J = W := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      have hx' : x ∈ Submodule.span ℂ (Set.range f) ⊓ W.comap J := by
        rw [← hLdef]
        exact hx
      exact (Submodule.mem_inf.1 hx').2
    · intro y hy
      have hyU : y ∈ (Submodule.span ℂ (Set.range f)).map J := by
        rw [hJ]
        exact hWU hy
      obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.1 hyU
      refine Submodule.mem_map.2 ⟨x, ?_, hxy⟩
      rw [hLdef]
      refine Submodule.mem_inf.2 ⟨hx, Submodule.mem_comap.2 ?_⟩
      rw [hxy]
      exact hy
  have hL : Module.finrank ℂ L = 2 := by
    rw [← sp_finrank_map J L fun x hx => hinj x (hLU hx), hmap]
    exact hW
  obtain ⟨x, hxL, hx0, hx⟩ := sp_orth_in_plane L hL (f 2)
  refine sp_pair A J _ L hLU hinj hL (lam 1) (lam 2) (mu 1) (mu 2) x hxL hx0 ?_ ?_
    (f' 2) (by rw [hmap]; exact h2W) (hf'.ne_zero 2) ?_ ?_
  · refine sp_ritz_lower A f hf lam hlam hfA 1 x (hLU hxL) fun j hj => ?_
    rw [sp_fin3_one_lt j hj]
    exact hx
  · intro z hz
    exact sp_ritz_lower A f hf lam hlam hfA 2 z (hLU hz)
      fun j hj => (sp_fin3_not_two_lt j hj).elim
  · exact sp_ritz_upper A f' hf' mu hmu hfA' 2 (f' 2) (hWU h2W) fun j hj => hf'.2 hj.ne
  · intro w hw
    rw [hmap] at hw
    refine sp_ritz_upper A f' hf' mu hmu hfA' 1 w (hWU hw) fun j hj => ?_
    rw [sp_fin3_lt_one j hj]
    exact hperp w hw

/-- Indices `{1, 3}` of the paper. -/
theorem sp_case_02 (A : E →ₗ[ℂ] E) (f f' : Fin 3 → E) (hf : Orthonormal ℂ f)
    (hf' : Orthonormal ℂ f') (lam mu : Fin 3 → ℝ) (hlam : Antitone lam) (hmu : Antitone mu)
    (hfA : ∀ i j, inner ℂ (f i) (A (f j)) = if i = j then (lam i : ℂ) else 0)
    (hfA' : ∀ i j, inner ℂ (f' i) (A (f' j)) = if i = j then (mu i : ℂ) else 0)
    (J : E →ₗ[ℂ] E)
    (hJ : (Submodule.span ℂ (Set.range f)).map J = Submodule.span ℂ (Set.range f'))
    (hinj : ∀ x ∈ Submodule.span ℂ (Set.range f), J x = 0 → x = 0) :
    SpTransport A J (Submodule.span ℂ (Set.range f)) 2 ((lam 0 - mu 0) + (lam 2 - mu 2)) := by
  have h2mem : f' 2 ∈ (Submodule.span ℂ (Set.range f)).map J := by
    rw [hJ]
    exact Submodule.subset_span ⟨2, rfl⟩
  obtain ⟨z, hzU, hz⟩ := Submodule.mem_map.1 h2mem
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, map_zero] at hz
    exact hf'.ne_zero 2 hz.symm
  obtain ⟨P, hP, hPU, h0P, -, -⟩ :=
    sp_plane f hf 0 1 2 (by decide) (by decide) (by decide)
  have hF₁P : Submodule.span ℂ {f 0} ≤ P := by
    refine Submodule.span_le.2 ?_
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
    exact h0P
  have hG₃U : Submodule.span ℂ {z} ≤ Submodule.span ℂ (Set.range f) := by
    refine Submodule.span_le.2 ?_
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
    exact hzU
  obtain ⟨L, hL, h0L, hzL, hLle⟩ := sp_transport_one_three (Submodule.span ℂ {f 0}) P
    (Submodule.span ℂ {z}) hF₁P (finrank_span_singleton (hf.ne_zero 0)) hP
    (finrank_span_singleton hz0)
  have hLU : L ≤ Submodule.span ℂ (Set.range f) := hLle.trans (sup_le hPU hG₃U)
  have hf0 : f 0 ∈ L := h0L (Submodule.mem_span_singleton_self _)
  have hf2 : f' 2 ∈ L.map J := by
    rw [← hz]
    exact Submodule.mem_map_of_mem (hzL (Submodule.mem_span_singleton_self _))
  have hWU : L.map J ≤ Submodule.span ℂ (Set.range f') := by
    rw [← hJ]
    exact Submodule.map_mono hLU
  refine sp_pair A J _ L hLU hinj hL (lam 0) (lam 2) (mu 0) (mu 2) (f 0) hf0 (hf.ne_zero 0)
    ?_ ?_ (f' 2) hf2 (hf'.ne_zero 2) ?_ ?_
  · exact sp_ritz_lower A f hf lam hlam hfA 0 (f 0) (hLU hf0) fun j hj => hf.2 hj.ne'
  · intro x hx
    exact sp_ritz_lower A f hf lam hlam hfA 2 x (hLU hx)
      fun j hj => (sp_fin3_not_two_lt j hj).elim
  · exact sp_ritz_upper A f' hf' mu hmu hfA' 2 (f' 2) (hWU hf2) fun j hj => hf'.2 hj.ne
  · intro w hw
    exact sp_ritz_upper A f' hf' mu hmu hfA' 0 w (hWU hw)
      fun j hj => (sp_fin3_not_lt_zero j hj).elim

/-- All three indices: the Ritz bases themselves. -/
theorem sp_case_all (A : E →ₗ[ℂ] E) (f f' : Fin 3 → E) (hf : Orthonormal ℂ f)
    (hf' : Orthonormal ℂ f') (lam mu : Fin 3 → ℝ)
    (hfA : ∀ i j, inner ℂ (f i) (A (f j)) = if i = j then (lam i : ℂ) else 0)
    (hfA' : ∀ i j, inner ℂ (f' i) (A (f' j)) = if i = j then (mu i : ℂ) else 0)
    (J : E →ₗ[ℂ] E)
    (hJ : (Submodule.span ℂ (Set.range f)).map J = Submodule.span ℂ (Set.range f')) :
    SpTransport A J (Submodule.span ℂ (Set.range f)) 3 (∑ i, (lam i - mu i)) := by
  refine ⟨f, f', hf, hf', fun j => Submodule.subset_span ⟨j, rfl⟩, hJ, le_of_eq ?_⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : spQ A (f i) = lam i := by
    unfold spQ
    rw [hfA, if_pos rfl, Complex.ofReal_re]
  have h2 : spQ A (f' i) = mu i := by
    unfold spQ
    rw [hfA', if_pos rfl, Complex.ofReal_re]
  rw [h1, h2]

/-- No index. -/
theorem sp_case_empty (A J : E →ₗ[ℂ] E) (U : Submodule ℂ E) : SpTransport A J U 0 0 := by
  refine ⟨fun i => i.elim0, fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩,
    ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0, ?_, ?_⟩
  · simp only [Set.range_eq_empty, Submodule.span_empty, Submodule.map_bot]
  · exact (Fin.sum_univ_zero _).ge

theorem sp_finset_cases : ∀ I : Finset (Fin 3), I = ∅ ∨ (∃ i, I = {i}) ∨ I = {0, 1} ∨
    I = {1, 2} ∨ I = {0, 2} ∨ I = Finset.univ := by
  decide

theorem sp_transport_cast (A J : E →ₗ[ℂ] E) (U : Submodule ℂ E) (m m' : ℕ) (s s' : ℝ)
    (hm : m = m') (hs : s = s') (h : SpTransport A J U m s) : SpTransport A J U m' s' := by
  subst hm
  subst hs
  exact h

end LemmaA

/-- **Lemma A, k = 3** (statement of `lemmaA_k3`). -/
theorem lemmaA_k3_proved {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (A : E →ₗ[ℂ] E) (hA : A.IsSymmetric)
    (f f' : Fin 3 → E) (hf : Orthonormal ℂ f) (hf' : Orthonormal ℂ f')
    (lam mu : Fin 3 → ℝ) (hlam : Antitone lam) (hmu : Antitone mu)
    (hfA : ∀ i j, inner ℂ (f i) (A (f j)) = if i = j then (lam i : ℂ) else 0)
    (hfA' : ∀ i j, inner ℂ (f' i) (A (f' j)) = if i = j then (mu i : ℂ) else 0)
    (J : E →ₗ[ℂ] E)
    (hJ : (Submodule.span ℂ (Set.range f)).map J = Submodule.span ℂ (Set.range f'))
    (I : Finset (Fin 3)) :
    ∃ u w : Fin I.card → E, Orthonormal ℂ u ∧ Orthonormal ℂ w ∧
      (∀ j, u j ∈ Submodule.span ℂ (Set.range f)) ∧
      (Submodule.span ℂ (Set.range u)).map J = Submodule.span ℂ (Set.range w) ∧
      ∑ i ∈ I, (lam i - mu i) ≤
        ∑ j, ((inner ℂ (u j) (A (u j))).re - (inner ℂ (w j) (A (w j))).re) := by
  have hU : Module.finrank ℂ (Submodule.span ℂ (Set.range f)) = 3 := by
    rw [finrank_span_eq_card hf.linearIndependent, Fintype.card_fin]
  have hU' : Module.finrank ℂ (Submodule.span ℂ (Set.range f')) = 3 := by
    rw [finrank_span_eq_card hf'.linearIndependent, Fintype.card_fin]
  have hinj : ∀ x ∈ Submodule.span ℂ (Set.range f), J x = 0 → x = 0 :=
    sp_inj_of_finrank J _ (by rw [hJ, hU, hU'])
  have key : SpTransport A J (Submodule.span ℂ (Set.range f)) I.card
      (∑ i ∈ I, (lam i - mu i)) := by
    rcases sp_finset_cases I with h | ⟨i, h⟩ | h | h | h | h
    · refine sp_transport_cast A J _ 0 _ 0 _ ?_ ?_ (sp_case_empty A J _)
      · rw [h, Finset.card_empty]
      · rw [h, Finset.sum_empty]
    · refine sp_transport_cast A J _ 1 _ (lam i - mu i) _ ?_ ?_
        (sp_case_one A f f' hf hf' lam mu hlam hmu hfA hfA' J hJ hU hinj i)
      · rw [h, Finset.card_singleton]
      · rw [h, Finset.sum_singleton]
    · refine sp_transport_cast A J _ 2 _ _ _ ?_ ?_
        (sp_case_01 A f f' hf hf' lam mu hlam hmu hfA hfA' J hJ hinj)
      · rw [h, Finset.card_pair (show (0 : Fin 3) ≠ 1 by decide)]
      · rw [h, Finset.sum_pair (show (0 : Fin 3) ≠ 1 by decide)]
    · refine sp_transport_cast A J _ 2 _ _ _ ?_ ?_
        (sp_case_12 A f f' hf hf' lam mu hlam hmu hfA hfA' J hJ hinj)
      · rw [h, Finset.card_pair (show (1 : Fin 3) ≠ 2 by decide)]
      · rw [h, Finset.sum_pair (show (1 : Fin 3) ≠ 2 by decide)]
    · refine sp_transport_cast A J _ 2 _ _ _ ?_ ?_
        (sp_case_02 A f f' hf hf' lam mu hlam hmu hfA hfA' J hJ hinj)
      · rw [h, Finset.card_pair (show (0 : Fin 3) ≠ 2 by decide)]
      · rw [h, Finset.sum_pair (show (0 : Fin 3) ≠ 2 by decide)]
    · refine sp_transport_cast A J _ 3 _ _ _ ?_ ?_
        (sp_case_all A f f' hf hf' lam mu hfA hfA' J hJ)
      · rw [h, Finset.card_univ, Fintype.card_fin]
      · rw [h]
  exact key

end OMA.S_g_knyazev_argentati_sine.K3
