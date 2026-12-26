import Mathlib
import OMAStatements.S_g_knyazev_argentati_sine
open OMA.S_g_knyazev_argentati_sine
section
namespace OMA.R_g_knyazev_argentati_sine_R1
open Matrix
namespace K3
open scoped ComplexOrder
private theorem topSum_map_finRange_le {k : ℕ} (f : Fin k → ℝ) (m : ℕ) (hm : m ≤ k) (B : ℝ)
    (h : ∀ I : Finset (Fin k), I.card = m → ∑ i ∈ I, f i ≤ B) :
    topSum ((List.finRange k).map f) m ≤ B := by
  obtain ⟨S, hS⟩ : ∃ S : List ℝ,
      S = ((((List.finRange k).map f : List ℝ) : Multiset ℝ).sort (· ≤ ·)).reverse := ⟨_, rfl⟩
  have hperm : S.Perm ((List.finRange k).map f) := by
    rw [hS]
    exact (List.reverse_perm _).trans (Multiset.coe_eq_coe.1 (Multiset.sort_eq _ _))
  have hlen : (S.take m).length = m := by
    rw [List.length_take, hperm.length_eq, List.length_map, List.length_finRange]
    exact min_eq_left hm
  obtain ⟨l', hp, hs⟩ := List.exists_perm_sublist (List.take_sublist m S) hperm
  obtain ⟨l'', hs'', hl'⟩ := List.sublist_map_iff.1 hs
  have hnd : l''.Nodup := List.Nodup.sublist hs'' (List.nodup_finRange k)
  have hsum : (S.take m).sum = ∑ i ∈ l''.toFinset, f i := by
    rw [List.sum_toFinset f hnd, ← hl']
    exact hp.sum_eq.symm
  have hcard : l''.toFinset.card = m := by
    have h1 : l'.length = l''.length := by rw [hl', List.length_map]
    rw [List.toFinset_card_of_nodup hnd, ← h1, hp.length_eq, hlen]
  have hgoal : topSum ((List.finRange k).map f) m = (S.take m).sum := by
    rw [hS]; rfl
  rw [hgoal, hsum]
  exact h _ hcard
end K3
end OMA.R_g_knyazev_argentati_sine_R1
end
section
namespace OMA.R_g_knyazev_argentati_sine_R1.K3
open Matrix
open scoped ComplexOrder
private theorem eigs_eq_ofFn {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (hB : B.IsHermitian) :
    eigs B hB = List.ofFn hB.eigenvalues₀ := by
  unfold eigs
  apply List.Perm.eq_of_sortedGE
  · rw [List.sortedGE_reverse]
    exact List.sortedLE_iff_pairwise.2 (Multiset.pairwise_sort _ _)
  · exact hB.eigenvalues₀_antitone.sortedGE_ofFn
  · refine (List.reverse_perm _).trans (Multiset.coe_eq_coe.1 ?_)
    rw [Multiset.sort_eq, ← Fin.univ_val_map]
    have h : hB.eigenvalues =
        hB.eigenvalues₀ ∘ (Fintype.equivOfCardEq (Fintype.card_fin _)).symm := rfl
    rw [h, ← Multiset.map_map, Multiset.map_univ_val_equiv]
private theorem eigs_length {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (hB : B.IsHermitian) :
    (eigs B hB).length = n := by
  rw [eigs_eq_ofFn, List.length_ofFn, Fintype.card_fin]
private theorem eigs_getD {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (hB : B.IsHermitian) (i : ℕ)
    (hi : i < n) :
    (eigs B hB).getD i 0 = hB.eigenvalues₀ ⟨i, by rw [Fintype.card_fin]; exact hi⟩ := by
  have hl : i < (eigs B hB).length := by rw [eigs_length]; exact hi
  rw [List.getD_eq_getElem _ _ hl]
  simp only [eigs_eq_ofFn, List.getElem_ofFn]
section Transport
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
end Transport
private theorem rayleigh_lower {n : ℕ} (lam w : Fin n → ℝ) (hlam : Antitone lam) (hw : ∀ j, 0 ≤ w j)
    (i : Fin n) (hs : ∀ j, i < j → w j = 0) :
    lam i * ∑ j, w j ≤ ∑ j, lam j * w j := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases le_or_gt j i with hj | hj
  · exact mul_le_mul_of_nonneg_right (hlam hj) (hw j)
  · rw [hs j hj]; simp
private theorem rayleigh_upper {n : ℕ} (lam w : Fin n → ℝ) (hlam : Antitone lam) (hw : ∀ j, 0 ≤ w j)
    (i : Fin n) (hs : ∀ j, j < i → w j = 0) :
    ∑ j, lam j * w j ≤ lam i * ∑ j, w j := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases le_or_gt i j with hj | hj
  · exact mul_le_mul_of_nonneg_right (hlam hj) (hw j)
  · rw [hs j hj]; simp
private theorem abel_lower (a x : ℕ → ℝ) (n : ℕ) :
    (∀ i, i < n → a (i + 1) ≤ a i) →
    (∀ p, p ≤ n + 1 → 0 ≤ ∑ i ∈ Finset.range p, x i) →
    a n * ∑ i ∈ Finset.range (n + 1), x i ≤ ∑ i ∈ Finset.range (n + 1), a i * x i := by
  induction n with
  | zero => intro _ _; simp
  | succ n ih =>
    intro ha hS
    have h1 := ih (fun i hi => ha i (by omega)) (fun p hp => hS p (by omega))
    have h2 := ha n (by omega)
    have h3 := hS (n + 1) (by omega)
    rw [Finset.sum_range_succ (fun i => a i * x i) (n + 1), Finset.sum_range_succ x (n + 1)]
    nlinarith [mul_nonneg (sub_nonneg.2 h2) h3]
private theorem abel_majorisation (a x v : ℕ → ℝ) (n : ℕ) (ha : ∀ i, i < n → a (i + 1) ≤ a i)
    (hp : ∀ p, p ≤ n + 1 → ∑ i ∈ Finset.range p, x i ≤ ∑ i ∈ Finset.range p, v i)
    (ht : ∑ i ∈ Finset.range (n + 1), x i = ∑ i ∈ Finset.range (n + 1), v i) :
    ∑ i ∈ Finset.range (n + 1), a i * x i ≤ ∑ i ∈ Finset.range (n + 1), a i * v i := by
  have h := abel_lower a (fun i => v i - x i) n ha (fun p hp' => by
    rw [Finset.sum_sub_distrib]; exact sub_nonneg.2 (hp p hp'))
  simp only [mul_sub, Finset.sum_sub_distrib] at h
  rw [ht] at h
  linarith
section Counting
variable {𝕜 E V : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
end Counting
end OMA.R_g_knyazev_argentati_sine_R1.K3
end
section
namespace OMA.R_g_knyazev_argentati_sine_R1.K3
open Matrix
open scoped ComplexOrder
private theorem sp_exists_ne_zero {E ι : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [Fintype ι] (φ : ι → E →ₗ[ℂ] ℂ) (h : Fintype.card ι < Module.finrank ℂ E) :
    ∃ x : E, x ≠ 0 ∧ ∀ i, φ i x = 0 := by
  have h1 : Module.finrank ℂ (ι → ℂ) < Module.finrank ℂ E := by
    rw [Module.finrank_pi]
    exact h
  have hker : LinearMap.ker (LinearMap.pi φ) ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt h1
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have h2 : LinearMap.pi φ x = 0 := LinearMap.mem_ker.1 hx
  exact ⟨x, hx0, fun i => congrFun h2 i⟩
private theorem sp_exists_two {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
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
private theorem sp_window_lower {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (c : Fin n → E →ₗ[ℂ] ℂ) (lam : Fin n → ℝ) (hlam : Antitone lam) (x : E) (i : Fin n)
    (hx : ∀ j ∈ Finset.Ioi i, c j x = 0) :
    lam i * ∑ j, ‖c j x‖ ^ 2 ≤ ∑ j, lam j * ‖c j x‖ ^ 2 := by
  refine rayleigh_lower lam (fun j => ‖c j x‖ ^ 2) hlam (fun j => sq_nonneg _) i ?_
  intro j hj
  show ‖c j x‖ ^ 2 = 0
  rw [hx j (Finset.mem_Ioi.2 hj), norm_zero]
  norm_num
private theorem sp_window_upper {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (c : Fin n → E →ₗ[ℂ] ℂ) (lam : Fin n → ℝ) (hlam : Antitone lam) (x : E) (i : Fin n)
    (hx : ∀ j ∈ Finset.Iio i, c j x = 0) :
    ∑ j, lam j * ‖c j x‖ ^ 2 ≤ lam i * ∑ j, ‖c j x‖ ^ 2 := by
  refine rayleigh_upper lam (fun j => ‖c j x‖ ^ 2) hlam (fun j => sq_nonneg _) i ?_
  intro j hj
  show ‖c j x‖ ^ 2 = 0
  rw [hx j (Finset.mem_Iio.2 hj), norm_zero]
  norm_num
private theorem sp_compare_upper {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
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
private theorem sp_compare_lower {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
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
private theorem sp_star_mul (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) :=
  (Complex.conj_mul' z).trans (Complex.ofReal_pow _ _).symm
private theorem sp_diag_reindex {n : ℕ} (A V : Matrix (Fin n) (Fin n) ℂ) (mu : Fin n → ℝ)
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
private theorem sp_diag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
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
private noncomputable def spCoord {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    (Fin n → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.proj j ∘ₗ Uᴴ.mulVecLin
private theorem spCoord_apply {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) (v : Fin n → ℂ) :
    spCoord U j v = (Uᴴ *ᵥ v) j := rfl
private theorem sp_norm_dot {n : ℕ} (v : Fin n → ℂ) : (star v ⬝ᵥ v).re = ∑ j, ‖v j‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sp_star_mul, Complex.ofReal_re]
private theorem sp_dot_pos {n : ℕ} (v : Fin n → ℂ) (hv : v ≠ 0) : 0 < (star v ⬝ᵥ v).re := by
  rw [sp_norm_dot]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  have h1 : 0 < ‖v j‖ ^ 2 := pow_pos (norm_pos_iff.2 hj) 2
  exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, Finset.mem_univ j, h1⟩
private theorem sp_isometry {d n : ℕ} (Q : Matrix (Fin d) (Fin n) ℂ) (hQ : Qᴴ * Q = 1) (v : Fin n → ℂ) :
    star (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) = star v ⬝ᵥ v := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hQ, one_mulVec]
private theorem sp_compress {d n : ℕ} (Q : Matrix (Fin d) (Fin n) ℂ) (B : Matrix (Fin d) (Fin d) ℂ)
    (v : Fin n → ℂ) :
    star v ⬝ᵥ ((Qᴴ * B * Q) *ᵥ v) = star (Q *ᵥ v) ⬝ᵥ (B *ᵥ (Q *ᵥ v)) := by
  rw [star_mulVec, ← dotProduct_mulVec]
  simp only [mulVec_mulVec, Matrix.mul_assoc]
private theorem sp_diag_form {n : ℕ} (lam : Fin n → ℝ) (y : Fin n → ℂ) :
    (star y ⬝ᵥ (diagonal (fun i => (lam i : ℂ)) *ᵥ y)).re = ∑ j, lam j * ‖y j‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, mulVec_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : star (y j) * ((lam j : ℂ) * y j) = ((lam j * ‖y j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← sp_star_mul]
    ring
  rw [h, Complex.ofReal_re]
private theorem sp_coord_norm {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : U * Uᴴ = 1)
    (v : Fin n → ℂ) : ∑ j, ‖spCoord U j v‖ ^ 2 = (star v ⬝ᵥ v).re := by
  have hQ : (Uᴴ)ᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hU
  rw [← sp_isometry Uᴴ hQ v, sp_norm_dot]
  rfl
private theorem sp_coord_form {n : ℕ} (A U : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℝ)
    (hA : A = U * diagonal (fun i => (lam i : ℂ)) * Uᴴ) (v : Fin n → ℂ) :
    ∑ j, lam j * ‖spCoord U j v‖ ^ 2 = (star v ⬝ᵥ (A *ᵥ v)).re := by
  have h : A = (Uᴴ)ᴴ * diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    rw [conjTranspose_conjTranspose]
    exact hA
  rw [h, sp_compress, sp_diag_form]
  rfl
private theorem weyl_proved {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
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
private theorem sp_isometry_le {d n : ℕ} (Q : Matrix (Fin d) (Fin n) ℂ) (hQ : Qᴴ * Q = 1) : n ≤ d := by
  have h := Matrix.rank_conjTranspose_mul_self Q
  rw [hQ, Matrix.rank_one, Fintype.card_fin] at h
  exact h.le.trans (Matrix.rank_le_height Q)
private theorem sp_interlacing {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian)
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
private theorem sp_getD_antitone {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian)
    (i j : ℕ) (hij : i ≤ j) (hj : j < d) :
    (eigs A hA).getD j 0 ≤ (eigs A hA).getD i 0 := by
  obtain ⟨U, lam, hlam, hget, -, -, -⟩ := sp_diag A hA
  have h1 : (eigs A hA).getD i 0 = lam ⟨i, hij.trans_lt hj⟩ := hget ⟨i, hij.trans_lt hj⟩
  have h2 : (eigs A hA).getD j 0 = lam ⟨j, hj⟩ := hget ⟨j, hj⟩
  rw [h1, h2]
  exact hlam (Fin.mk_le_mk.2 hij)
private theorem sp_rearrange {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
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
private theorem sp_row_sum {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (h : V * Vᴴ = 1) (i : Fin n) :
    ∑ j, ‖V i j‖ ^ 2 = 1 := by
  have h1 : (V * Vᴴ) i i = 1 := by rw [h, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at h1
  have h2 : ∀ j, V i j * Vᴴ j i = ((‖V i j‖ ^ 2 : ℝ) : ℂ) := by
    intro j
    rw [conjTranspose_apply, mul_comm, sp_star_mul]
  rw [Finset.sum_congr rfl fun j _ => h2 j, ← Complex.ofReal_sum] at h1
  exact_mod_cast h1
private theorem sp_unistochastic {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (h1 : V * Vᴴ = 1)
    (h2 : Vᴴ * V = 1) :
    (Matrix.of fun i j => ‖V i j‖ ^ 2) ∈ doublyStochastic ℝ (Fin n) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j => (sq_nonneg ‖V i j‖ : (0 : ℝ) ≤ ‖V i j‖ ^ 2), fun i => sp_row_sum V h1 i,
    fun j => ?_⟩
  have h3 : Vᴴ * (Vᴴ)ᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact h2
  have h4 := sp_row_sum Vᴴ h3 j
  simp only [conjTranspose_apply, norm_star] at h4
  exact h4
private theorem sp_trace_entries {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (a δ : Fin n → ℝ) :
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
private theorem sp_trace_le {n : ℕ} (A D U W : Matrix (Fin n) (Fin n) ℂ) (a δ : Fin n → ℝ)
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
private theorem sp_trace_le_eigs {d : ℕ} (A D : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian)
    (hD : D.IsHermitian) : (A * D).trace.re ≤
      ∑ i ∈ Finset.range d, (eigs A hA).getD i 0 * (eigs D hD).getD i 0 := by
  obtain ⟨U, a, ha, hgA, hU1, hU2, hdA⟩ := sp_diag A hA
  obtain ⟨W, δ, hδ, hgD, hW1, hW2, hdD⟩ := sp_diag D hD
  rw [← Fin.sum_univ_eq_sum_range (fun i => (eigs A hA).getD i 0 * (eigs D hD).getD i 0) d]
  refine (sp_trace_le A D U W a δ ha hδ hU1 hU2 hW1 hW2 hdA hdD).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun i _ => by rw [hgA i, hgD i]
private theorem sp_trace_eq_eigs {d : ℕ} (D : Matrix (Fin d) (Fin d) ℂ) (hD : D.IsHermitian) :
    D.trace.re = ∑ i ∈ Finset.range d, (eigs D hD).getD i 0 := by
  obtain ⟨W, δ, -, hgD, hW1, -, hdD⟩ := sp_diag D hD
  have h1 : D.trace = ∑ i, (δ i : ℂ) := by
    rw [hdD, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW1, Matrix.one_mul, trace_diagonal]
  rw [h1, ← Complex.ofReal_sum, Complex.ofReal_re,
    ← Fin.sum_univ_eq_sum_range (fun i => (eigs D hD).getD i 0) d]
  exact Finset.sum_congr rfl fun i _ => (hgD i).symm
section LemmaA
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [FiniteDimensional ℂ E]
end LemmaA
end OMA.R_g_knyazev_argentati_sine_R1.K3
end
section
namespace OMA.R_g_knyazev_argentati_sine_R1.K3
open Matrix
open scoped ComplexOrder
private abbrev LkM (d k : ℕ) := Matrix (Fin d) (Fin k) ℂ
private abbrev lkD {ι : Type*} [DecidableEq ι] (c : ι → ℝ) : Matrix ι ι ℂ := diagonal fun i => (c i : ℂ)
private theorem lkD_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℝ) :
    lkD a * lkD b = lkD fun i => a i * b i := by
  rw [diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun i => (Complex.ofReal_mul _ _).symm)
private theorem lkD_star {ι : Type*} [DecidableEq ι] (a : ι → ℝ) : (lkD a)ᴴ = lkD a := by
  rw [diagonal_conjTranspose]
  exact congrArg diagonal (funext fun i => Complex.conj_ofReal _)
private theorem lkD_herm {ι : Type*} [DecidableEq ι] (a : ι → ℝ) : (lkD a).IsHermitian := lkD_star a
private theorem lkD_one {ι : Type*} [DecidableEq ι] (a : ι → ℝ) (h : ∀ i, a i = 1) : lkD a = 1 := by
  have h1 : (fun i => (a i : ℂ)) = fun _ => 1 := funext fun i => by rw [h i, Complex.ofReal_one]
  show diagonal (fun i => (a i : ℂ)) = 1
  rw [h1]
  exact diagonal_one
private theorem lkD_app {ι : Type*} [DecidableEq ι] (a : ι → ℝ) (i : ι) : lkD a i i = (a i : ℂ) :=
  diagonal_apply_eq _ _
private theorem lkD_ne {ι : Type*} [DecidableEq ι] (a : ι → ℝ) {i j : ι} (h : i ≠ j) : lkD a i j = 0 :=
  diagonal_apply_ne _ h
private theorem lkD_neg {ι : Type*} [DecidableEq ι] (a : ι → ℝ) : lkD (fun i => -a i) = -lkD a := by
  ext i j
  by_cases h : i = j
  · subst h
    rw [Matrix.neg_apply, lkD_app, lkD_app, Complex.ofReal_neg]
  · rw [Matrix.neg_apply, lkD_ne _ h, lkD_ne _ h, neg_zero]
private noncomputable def lkR {ι : Type*} [Fintype ι] (v w : ι → ℂ) : ℝ := (star v ⬝ᵥ w).re
private noncomputable def lkN {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ := lkR v v
section Vec
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
private theorem lkR_sum (v w : ι → ℂ) :
    lkR v w = ∑ i, ((v i).re * (w i).re + (v i).im * (w i).im) := by
  unfold lkR
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring
private theorem lkN_sum (v : ι → ℂ) : lkN v = ∑ i, ((v i).re ^ 2 + (v i).im ^ 2) := by
  unfold lkN
  rw [lkR_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
private theorem lkR_comm (v w : ι → ℂ) : lkR v w = lkR w v := by
  rw [lkR_sum, lkR_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
private theorem lkN_nonneg (v : ι → ℂ) : 0 ≤ lkN v := by
  rw [lkN_sum]
  exact Finset.sum_nonneg fun i _ => by positivity
private theorem lkN_eq_zero (v : ι → ℂ) (h : lkN v ≤ 0) : v = 0 := by
  have h0 : ∑ i, ((v i).re ^ 2 + (v i).im ^ 2) = 0 := by
    rw [← lkN_sum]
    exact le_antisymm h (lkN_nonneg v)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => (by positivity : 0 ≤ (v i).re ^ 2 + (v i).im ^ 2))).1 h0
  funext i
  have h2 := h1 i (Finset.mem_univ i)
  have h3 : (v i).re = 0 := by nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]
  have h4 : (v i).im = 0 := by nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]
  exact Complex.ext h3 h4
private theorem lkR_add (u v w : ι → ℂ) : lkR u (v + w) = lkR u v + lkR u w := by
  unfold lkR
  rw [dotProduct_add, Complex.add_re]
private theorem lkR_sub (u v w : ι → ℂ) : lkR u (v - w) = lkR u v - lkR u w := by
  unfold lkR
  rw [dotProduct_sub, Complex.sub_re]
private theorem lkN_add (v w : ι → ℂ) : lkN (v + w) = lkN v + 2 * lkR v w + lkN w := by
  unfold lkN
  rw [lkR_add, lkR_comm (v + w) v, lkR_comm (v + w) w, lkR_add, lkR_add, lkR_comm w v]
  ring
private theorem lkN_sub (v w : ι → ℂ) : lkN (v - w) = lkN v - 2 * lkR v w + lkN w := by
  unfold lkN
  rw [lkR_sub, lkR_comm (v - w) v, lkR_comm (v - w) w, lkR_sub, lkR_sub, lkR_comm w v]
  ring
private theorem lkR_mulVec (M : Matrix ι κ ℂ) (v : ι → ℂ) (w : κ → ℂ) :
    lkR v (M *ᵥ w) = lkR (Mᴴ *ᵥ v) w := by
  unfold lkR
  rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]
end Vec
private theorem lk_eigs_congr {n : ℕ} {A B : LkM n n} (h : A = B) (hA : A.IsHermitian)
    (hB : B.IsHermitian) : eigs A hA = eigs B hB := by
  subst h
  rfl
private theorem lk_cmp {n : ℕ} (A B U W : LkM n n) (lam mu : Fin n → ℝ) (hlam : Antitone lam)
    (hmu : Antitone mu) (hU : U * Uᴴ = 1) (hW : W * Wᴴ = 1) (hA : A = U * lkD lam * Uᴴ)
    (hB : B = W * lkD mu * Wᴴ) (h : ∀ v, lkR v (A *ᵥ v) ≤ lkR v (B *ᵥ v)) (i : Fin n) :
    lam i ≤ mu i := by
  have h1 := sp_compare_upper (Module.finrank_fin_fun ℂ) (spCoord U) (spCoord W) lam mu hlam hmu
    (fun v => (star v ⬝ᵥ v).re) sp_dot_pos (sp_coord_norm U hU) (sp_coord_norm W hW) 0
    (fun v => by
      rw [sp_coord_form A U lam hA, sp_coord_form B W mu hB, zero_mul, add_zero]
      exact h v) i i le_rfl
  linarith
private theorem lk_eigs_of_diag {n : ℕ} (A U : LkM n n) (hA : A.IsHermitian) (mu : Fin n → ℝ)
    (hmu : Antitone mu) (hU : U * Uᴴ = 1) (h : A = U * lkD mu * Uᴴ) (i : Fin n) :
    (eigs A hA).getD (i : ℕ) 0 = mu i := by
  obtain ⟨W, lam, hlam, hg, -, hW, hd⟩ := sp_diag A hA
  rw [hg i]
  exact le_antisymm (lk_cmp A A W U lam mu hlam hmu hW hU hd h (fun v => le_rfl) i)
    (lk_cmp A A U W mu lam hmu hlam hU hW h hd (fun v => le_rfl) i)
private theorem lk_eigs_of_mono {n : ℕ} (A U : LkM n n) (hA : A.IsHermitian) (mu : Fin n → ℝ)
    (hmu : Monotone mu) (hU1 : Uᴴ * U = 1) (hU : U * Uᴴ = 1) (h : A = U * lkD mu * Uᴴ)
    (i : Fin n) : (eigs A hA).getD (i : ℕ) 0 = mu (Fin.rev i) := by
  obtain ⟨-, g2, g3⟩ := sp_diag_reindex A U mu Fin.revPerm hU1 hU h
  exact lk_eigs_of_diag A _ hA (fun j => mu (Fin.revPerm j))
    (fun a b hab => hmu (Fin.rev_le_rev.2 hab)) g2 g3 i
private theorem lk_eigs_neg {n : ℕ} (A : LkM n n) (hA : A.IsHermitian) (hA' : (-A).IsHermitian) (i : ℕ)
    (hi : i < n) : (eigs (-A) hA').getD i 0 = -(eigs A hA).getD (n - 1 - i) 0 := by
  obtain ⟨U, lam, hlam, hg, hU1, hU2, hd⟩ := sp_diag A hA
  have hd' : -A = U * lkD (fun i => -lam i) * Uᴴ := by
    rw [lkD_neg, Matrix.mul_neg, Matrix.neg_mul]
    exact congrArg Neg.neg hd
  have h1 := lk_eigs_of_mono (-A) U hA' (fun i => -lam i) (fun a b hab => neg_le_neg (hlam hab))
    hU1 hU2 hd' ⟨i, hi⟩
  have h2 := hg (Fin.rev ⟨i, hi⟩)
  have h3 : ((Fin.rev (⟨i, hi⟩ : Fin n) : Fin n) : ℕ) = n - 1 - i := by
    rw [Fin.val_rev]
    show n - (i + 1) = n - 1 - i
    omega
  rw [h3] at h2
  rw [h2]
  exact h1
private theorem lk_eigs_unitary {n : ℕ} (B U : LkM n n) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (hB : B.IsHermitian) (hB' : (Uᴴ * B * U).IsHermitian) (i : ℕ) (hi : i < n) :
    (eigs (Uᴴ * B * U) hB').getD i 0 = (eigs B hB).getD i 0 := by
  obtain ⟨W, lam, hlam, hg, hW1, hW2, hd⟩ := sp_diag B hB
  have h1 : (Uᴴ * W) * (Uᴴ * W)ᴴ = 1 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc W, hW2, Matrix.one_mul, hU1]
  have h2 : Uᴴ * B * U = (Uᴴ * W) * lkD lam * (Uᴴ * W)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hd]
    simp only [Matrix.mul_assoc]
  have h3 := lk_eigs_of_diag _ (Uᴴ * W) hB' lam hlam h1 h2 ⟨i, hi⟩
  exact h3.trans (hg ⟨i, hi⟩).symm
private theorem lk_eigs_diag_mono {n : ℕ} (mu : Fin n → ℝ) (hmu : Monotone mu) (h : (lkD mu).IsHermitian)
    (i : Fin n) : (eigs (lkD mu) h).getD (i : ℕ) 0 = mu (Fin.rev i) :=
  lk_eigs_of_mono (lkD mu) 1 h mu hmu (by rw [conjTranspose_one, Matrix.one_mul])
    (by rw [conjTranspose_one, Matrix.one_mul])
    (by rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]) i
private theorem lk_sines_eq {d k : ℕ} (X Y : LkM d k) (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) :
    sines X Y hM = ((eigs _ hM).reverse).map fun μ => Real.sqrt (1 - μ) := by
  unfold sines eigs
  rw [List.reverse_reverse]
private theorem lk_list_rev (L : List ℝ) (f : ℝ → ℝ) (n j : ℕ) (hL : L.length = n) (hj : j < n) :
    ((L.reverse).map f).getD j 0 = f (L.getD (n - 1 - j) 0) := by
  subst hL
  have h1 : j < ((L.reverse).map f).length := by
    rw [List.length_map, List.length_reverse]
    exact hj
  have h2 : L.length - 1 - j < L.length := by omega
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2, List.getElem_map,
    List.getElem_reverse]
private theorem lk_sines_getD {d k : ℕ} (X Y : LkM d k) (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian)
    (j : ℕ) (hj : j < k) :
    (sines X Y hM).getD j 0 = Real.sqrt (1 - (eigs _ hM).getD (k - 1 - j) 0) := by
  rw [lk_sines_eq]
  exact lk_list_rev _ _ k j (eigs_length _ hM) hj
private theorem lk_sines_principal {d k : ℕ} (X Y : LkM d k) (c : Fin k → ℝ) (hc : Monotone c)
    (hc0 : ∀ i, 0 ≤ c i) (hXY : Xᴴ * Y = lkD c)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (j : Fin k) :
    (sines X Y hM).getD (j : ℕ) 0 = Real.sqrt (1 - c j ^ 2) := by
  have h1 : (Xᴴ * Y)ᴴ * (Xᴴ * Y) = lkD fun i => c i ^ 2 := by
    rw [hXY, lkD_star, lkD_mul]
    exact congrArg lkD (funext fun i => (sq (c i)).symm)
  have h2 : Monotone fun i => c i ^ 2 := fun a b hab => pow_le_pow_left₀ (hc0 a) (hc hab) 2
  have h3 := lk_eigs_diag_mono (fun i => c i ^ 2) h2 (lkD_herm _) (Fin.rev j)
  rw [Fin.rev_rev, Fin.val_rev] at h3
  rw [lk_sines_getD X Y hM j j.2, lk_eigs_congr h1 hM (lkD_herm _),
    show k - 1 - (j : ℕ) = k - ((j : ℕ) + 1) by omega, h3]
private theorem lk_isom_sub {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (f : κ → ι) (hf : Function.Injective f) :
    (U.submatrix id f)ᴴ * U.submatrix id f = 1 := by
  ext i j
  have h1 : ((U.submatrix id f)ᴴ * U.submatrix id f) i j = (Uᴴ * U) (f i) (f j) := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rfl
  rw [h1, hU, Matrix.one_apply, Matrix.one_apply]
  by_cases h : i = j
  · rw [if_pos h, if_pos (congrArg f h)]
  · rw [if_neg h, if_neg fun h' => h (hf h')]
private noncomputable def lkVec {ι κ : Type*} [Fintype ι] (F : Matrix ι κ ℂ) (j : κ) :
    EuclideanSpace ℂ ι := WithLp.toLp 2 fun s => F s j
private noncomputable def lkMat {ι κ : Type*} [Fintype ι] (u : κ → EuclideanSpace ℂ ι) :
    Matrix ι κ ℂ := Matrix.of fun s j => (u j).ofLp s
private theorem lkVec_mat {ι κ : Type*} [Fintype ι] (u : κ → EuclideanSpace ℂ ι) :
    lkVec (lkMat u) = u := rfl
private theorem lk_inner_vec {ι κ μ : Type*} [Fintype ι] (F : Matrix ι κ ℂ) (G : Matrix ι μ ℂ) (i : κ)
    (j : μ) : inner ℂ (lkVec F i) (lkVec G j) = (Fᴴ * G) i j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, Matrix.mul_apply]
  rfl
private theorem lk_orth {ι κ : Type*} [Fintype ι] [DecidableEq κ] (F : Matrix ι κ ℂ) :
    Orthonormal ℂ (lkVec F) ↔ Fᴴ * F = 1 := by
  constructor
  · intro h
    ext i j
    have h1 := orthonormal_iff_ite.1 h i j
    rw [lk_inner_vec] at h1
    rw [h1, Matrix.one_apply]
  · intro h
    refine orthonormal_iff_ite.2 fun i j => ?_
    rw [lk_inner_vec, h, Matrix.one_apply]
private theorem lk_col {ι κ : Type*} [Fintype ι] (F : Matrix ι κ ℂ) (j : κ) :
    lkN (fun s => F s j) = ((Fᴴ * F) j j).re := by
  rw [Matrix.mul_apply]
  rfl
private theorem lk_svd {n : ℕ} (M : LkM n n) : ∃ (U V : LkM n n) (c : Fin n → ℝ),
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ Monotone c ∧ (∀ i, 0 ≤ c i) ∧
      Uᴴ * M * V = lkD c := by
  have hH : (Mᴴ * M).IsHermitian := isHermitian_conjTranspose_mul_self M
  obtain ⟨V, lam, hlam, -, hV1, hV2, hd⟩ := sp_diag (-(Mᴴ * M)) hH.neg
  have hG : (M * V)ᴴ * (M * V) = lkD fun i => -lam i := by
    have h1 : (M * V)ᴴ * (M * V) = -(Vᴴ * (-(Mᴴ * M)) * V) := by
      rw [conjTranspose_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
      simp only [Matrix.mul_assoc]
    have h2 : Vᴴ * (V * lkD lam * Vᴴ) * V = (Vᴴ * V) * lkD lam * (Vᴴ * V) := by
      simp only [Matrix.mul_assoc]
    rw [h1, hd, h2, hV1, Matrix.one_mul, Matrix.mul_one, lkD_neg]
  have hcol : ∀ j, lkN (fun s => (M * V) s j) = -lam j := by
    intro j
    have h1 : ((M * V)ᴴ * (M * V)) j j = ((-lam j : ℝ) : ℂ) := by
      rw [hG]
      exact diagonal_apply_eq _ j
    rw [lk_col, h1, Complex.ofReal_re]
  have hneg : ∀ j, 0 ≤ -lam j := fun j => by
    rw [← hcol j]
    exact lkN_nonneg _
  obtain ⟨c, hc⟩ : ∃ c : Fin n → ℝ, ∀ j, c j = Real.sqrt (-lam j) := ⟨_, fun j => rfl⟩
  have hc2 : ∀ j, c j ^ 2 = -lam j := fun j => by rw [hc j, Real.sq_sqrt (hneg j)]
  have hF : (M * V * lkD fun j => (c j)⁻¹)ᴴ * (M * V * lkD fun j => (c j)⁻¹) =
      lkD fun j => (c j)⁻¹ * -lam j * (c j)⁻¹ := by
    have h1 : (M * V * lkD fun j => (c j)⁻¹)ᴴ * (M * V * lkD fun j => (c j)⁻¹) =
        (lkD fun j => (c j)⁻¹) * ((M * V)ᴴ * (M * V)) * lkD fun j => (c j)⁻¹ := by
      rw [conjTranspose_mul (M * V), lkD_star]
      simp only [Matrix.mul_assoc]
    rw [h1, hG, lkD_mul, lkD_mul]
  have horth : Orthonormal ℂ ((({j | c j ≠ 0} : Set (Fin n))).domRestrict
      (lkVec (M * V * lkD fun j => (c j)⁻¹))) := by
    classical
    refine orthonormal_iff_ite.2 fun i j => ?_
    have h1 := lk_inner_vec (M * V * lkD fun j => (c j)⁻¹) (M * V * lkD fun j => (c j)⁻¹)
      (i : Fin n) (j : Fin n)
    rw [hF] at h1
    refine h1.trans ?_
    by_cases hij : i = j
    · subst hij
      have h2 : c i ≠ 0 := i.2
      have h3 : (c i)⁻¹ * -lam i * (c i)⁻¹ = 1 := by
        rw [← hc2]
        field_simp
      rw [if_pos rfl, lkD_app, h3, Complex.ofReal_one]
    · rw [if_neg hij, lkD_ne _ fun h => hij (Subtype.ext h)]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin n))
  have hU1 : (lkMat b)ᴴ * lkMat b = 1 := (lk_orth (lkMat b)).1 b.orthonormal
  have hU2 : lkMat b * (lkMat b)ᴴ = 1 := mul_eq_one_comm.1 hU1
  have hkey : M * V = lkMat b * lkD c := by
    ext s j
    rw [mul_diagonal]
    by_cases h0 : c j = 0
    · have h1 : lkN (fun s => (M * V) s j) ≤ 0 := by
        rw [hcol j, ← hc2 j, h0]
        norm_num
      have h2 := congrFun (lkN_eq_zero _ h1) s
      rw [h0, Complex.ofReal_zero, mul_zero]
      exact h2
    · have h1 : b j = lkVec (M * V * lkD fun j => (c j)⁻¹) j := hb j h0
      have h2 : lkMat b s j = (M * V * lkD fun j => (c j)⁻¹) s j := by
        show (b j).ofLp s = _
        rw [h1]
        rfl
      rw [h2, mul_diagonal, mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ h0,
        Complex.ofReal_one, mul_one]
  refine ⟨lkMat b, V, c, hU1, hU2, hV1, hV2, ?_, fun i => ?_, ?_⟩
  · intro i j hij
    rw [hc i, hc j]
    exact Real.sqrt_le_sqrt (neg_le_neg (hlam hij))
  · rw [hc i]
    exact Real.sqrt_nonneg _
  · rw [Matrix.mul_assoc, hkey, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
private theorem lk_cos_symm {d k : ℕ} (X Y : LkM d k) (c : Fin k → ℝ) (h : Xᴴ * Y = lkD c) :
    Yᴴ * X = lkD c := by
  have h1 := congrArg conjTranspose h
  rw [conjTranspose_mul, conjTranspose_conjTranspose, lkD_star] at h1
  exact h1
private theorem lk_diff_gram {d k : ℕ} (X Y : LkM d k) (c : Fin k → ℝ) (hX : Xᴴ * X = 1)
    (hY : Yᴴ * Y = 1) (h : Xᴴ * Y = lkD c) :
    (X - Y)ᴴ * (X - Y) = lkD fun i => 2 - 2 * c i := by
  rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hX, hY, h,
    lk_cos_symm X Y c h]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, diagonal_apply_eq]
    push_cast
    ring
  · simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, diagonal_apply_ne _ hij]
    ring
private theorem lk_cos_le {d k : ℕ} (X Y : LkM d k) (c : Fin k → ℝ) (hX : Xᴴ * X = 1)
    (hY : Yᴴ * Y = 1) (h : Xᴴ * Y = lkD c) (i : Fin k) : c i ≤ 1 := by
  have h1 := lkN_nonneg fun s => (X - Y) s i
  have h2 : ((X - Y)ᴴ * (X - Y)) i i = ((2 - 2 * c i : ℝ) : ℂ) := by
    rw [lk_diff_gram X Y c hX hY h]
    exact diagonal_apply_eq _ i
  rw [lk_col, h2, Complex.ofReal_re] at h1
  linarith
section Blocks
variable {p q : ℕ}
end Blocks
private theorem lk_entry_bound {n : ℕ} (M : LkM n n) (v : Fin n → ℂ) :
    |(star v ⬝ᵥ (M *ᵥ v)).re| ≤ (∑ i, ∑ j, ‖M i j‖) * (star v ⬝ᵥ v).re := by
  have hv : ∀ i j, ‖v i‖ * ‖v j‖ ≤ (star v ⬝ᵥ v).re := by
    intro i j
    rw [sp_norm_dot]
    have h1 := Finset.single_le_sum (f := fun l => ‖v l‖ ^ 2) (fun l _ => sq_nonneg _)
      (Finset.mem_univ i)
    have h2 := Finset.single_le_sum (f := fun l => ‖v l‖ ^ 2) (fun l _ => sq_nonneg _)
      (Finset.mem_univ j)
    have h1' : ‖v i‖ ^ 2 ≤ ∑ l, ‖v l‖ ^ 2 := h1
    have h2' : ‖v j‖ ^ 2 ≤ ∑ l, ‖v l‖ ^ 2 := h2
    nlinarith [sq_nonneg (‖v i‖ - ‖v j‖)]
  have h1 : star v ⬝ᵥ (M *ᵥ v) = ∑ i, ∑ j, star (v i) * (M i j * v j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    show star (v i) * ∑ j, M i j * v j = _
    rw [Finset.mul_sum]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [h1, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_mul, norm_star]
  have h2 := mul_le_mul_of_nonneg_left (hv i j) (norm_nonneg (M i j))
  linarith
private theorem lk_eigs_cont {τ : Type*} [TopologicalSpace τ] {n : ℕ} (f : τ → LkM n n)
    (hf : Continuous f) (hH : ∀ x, (f x).IsHermitian) (i : ℕ) (hi : i < n) :
    Continuous fun x => (eigs (f x) (hH x)).getD i 0 := by
  rw [continuous_iff_continuousAt]
  intro x
  have hg : Continuous fun y => ∑ i, ∑ j, ‖(f y - f x) i j‖ :=
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      ((hf.sub continuous_const).matrix_elem a b).norm
  have hg0 : ∑ i, ∑ j, ‖(f x - f x) i j‖ = 0 := by
    simp only [sub_self, Matrix.zero_apply, norm_zero, Finset.sum_const_zero]
  have hlim : Filter.Tendsto (fun y => ∑ i, ∑ j, ‖(f y - f x) i j‖) (nhds x) (nhds 0) := by
    have h := hg.tendsto x
    rw [hg0] at h
    exact h
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun y => dist_nonneg) (fun y => ?_) hlim)
  rw [Real.dist_eq]
  exact weyl_proved (f y) (f x) (hH y) (hH x) _ (fun v => lk_entry_bound _ v) i hi
end OMA.R_g_knyazev_argentati_sine_R1.K3
end
section
namespace OMA.R_g_knyazev_argentati_sine_R1.K3
open Matrix
open scoped ComplexOrder
private def LkC {n : ℕ} (M : LkM n n) : Prop := M.IsHermitian ∧ ∀ z, |lkR z (M *ᵥ z)| ≤ lkN z
private theorem lk_form_swap {n : ℕ} (M : LkM n n) (hM : M.IsHermitian) (e s : Fin n → ℂ) :
    lkR s (M *ᵥ e) = lkR e (M *ᵥ s) := by
  rw [lkR_mulVec, hM.eq, lkR_comm]
private theorem lk_form_add {n : ℕ} (M : LkM n n) (hM : M.IsHermitian) (e s : Fin n → ℂ) :
    lkR (e + s) (M *ᵥ (e + s)) =
      lkR e (M *ᵥ e) + 2 * lkR e (M *ᵥ s) + lkR s (M *ᵥ s) := by
  have l : ∀ u v w : Fin n → ℂ, lkR (u + v) w = lkR u w + lkR v w := by
    intro u v w
    rw [lkR_comm (u + v) w, lkR_add, lkR_comm w u, lkR_comm w v]
  rw [mulVec_add, lkR_add, l, l, lk_form_swap M hM e s]
  ring
private theorem lk_form_sub {n : ℕ} (M : LkM n n) (hM : M.IsHermitian) (e s : Fin n → ℂ) :
    lkR (e - s) (M *ᵥ (e - s)) =
      lkR e (M *ᵥ e) - 2 * lkR e (M *ᵥ s) + lkR s (M *ᵥ s) := by
  have l : ∀ u v w : Fin n → ℂ, lkR (u - v) w = lkR u w - lkR v w := by
    intro u v w
    rw [lkR_comm (u - v) w, lkR_sub, lkR_comm w u, lkR_comm w v]
  rw [mulVec_sub, lkR_sub, l, l, lk_form_swap M hM e s]
  ring
private theorem lk_polar {n : ℕ} (M : LkM n n) (hM : LkC M) (e s : Fin n → ℂ) :
    lkR e (M *ᵥ s) ≤ (lkN e + lkN s) / 2 := by
  have h1 := (abs_le.1 (hM.2 (e + s))).2
  have h2 := (abs_le.1 (hM.2 (e - s))).1
  rw [lk_form_add M hM.1, lkN_add] at h1
  rw [lk_form_sub M hM.1, lkN_sub] at h2
  linarith
private theorem lk_pick {n : ℕ} (i : Fin n) (a : ℂ) (w : Fin n → ℂ) :
    lkR (fun k => if k = i then a else 0) w = (star a * w i).re := by
  have h : ∑ k, star (if k = i then a else 0) * w k = star a * w i := by
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl]
    · intro k _ hk
      rw [if_neg hk, star_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  exact congrArg Complex.re h
private theorem lk_pickN {n : ℕ} (i : Fin n) (a : ℂ) :
    lkN (fun k => if k = i then a else 0) = (star a * a).re := by
  have h := lk_pick i a fun k => if k = i then a else 0
  have h2 : (if i = i then a else 0) = a := if_pos rfl
  have h3 : lkN (fun k => if k = i then a else 0) = (star a * (if i = i then a else 0)).re := h
  rw [h3, h2]
private theorem lk_pickM {n : ℕ} (M : LkM n n) (i j : Fin n) :
    (M *ᵥ fun k => if k = j then (1 : ℂ) else 0) i = M i j := by
  show ∑ k, M i k * (if k = j then (1 : ℂ) else 0) = M i j
  rw [Finset.sum_eq_single j]
  · rw [if_pos rfl, mul_one]
  · intro k _ hk
    rw [if_neg hk, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h
private theorem lkC_entry {n : ℕ} (M : LkM n n) (hM : LkC M) (i j : Fin n) : ‖M i j‖ ≤ 2 := by
  have key : ∀ a : ℂ, (star a * a).re = 1 → (star a * M i j).re ≤ 1 := by
    intro a ha
    have h := lk_polar M hM (fun k => if k = i then a else 0) fun k => if k = j then (1 : ℂ) else 0
    rw [lk_pick, lk_pickN, lk_pickN, lk_pickM, ha, star_one, one_mul, Complex.one_re] at h
    linarith
  have k1 : (M i j).re ≤ 1 := by
    have h := key 1 (by simp)
    rw [star_one, one_mul] at h
    exact h
  have k2 : -(M i j).re ≤ 1 := by
    have h := key (-1) (by simp)
    rw [star_neg, star_one, neg_mul, one_mul, Complex.neg_re] at h
    exact h
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  have k3 : (M i j).im ≤ 1 := by
    have h := key Complex.I (by rw [hI, neg_mul, Complex.I_mul_I, neg_neg, Complex.one_re])
    rw [hI, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg] at h
    exact h
  have k4 : -(M i j).im ≤ 1 := by
    have h := key (-Complex.I) (by
      rw [star_neg, hI, neg_neg, mul_neg, Complex.I_mul_I, neg_neg, Complex.one_re])
    rw [star_neg, hI, neg_neg, Complex.I_mul_re] at h
    exact h
  have h1 : |(M i j).re| ≤ 1 := abs_le.2 ⟨by linarith, k1⟩
  have h2 : |(M i j).im| ≤ 1 := abs_le.2 ⟨by linarith, k3⟩
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
private theorem lk_tr_move {d k : ℕ} (A : LkM d d) (X : LkM d k) (M : LkM k k) :
    (A * (X * M * Xᴴ)).trace = (M * (Xᴴ * A * X)).trace := by
  have h1 : A * (X * M * Xᴴ) = (A * X) * (M * Xᴴ) := by simp only [Matrix.mul_assoc]
  have h2 : (M * Xᴴ) * (A * X) = M * (Xᴴ * A * X) := by simp only [Matrix.mul_assoc]
  rw [h1, trace_mul_comm, h2]
private theorem lk_closed_all {τ : Type*} [TopologicalSpace τ] {ι : Sort*} (P : ι → τ → Prop)
    (h : ∀ i, IsClosed {x | P i x}) : IsClosed {x | ∀ i, P i x} := by
  have e : {x | ∀ i, P i x} = ⋂ i, {x | P i x} := by
    ext x
    exact Set.mem_iInter.symm
  rw [e]
  exact isClosed_iInter h
private theorem lk_box_mat {ι κ : Type*} (ρ : ℝ) :
    IsCompact {M : Matrix ι κ ℂ | ∀ i j, ‖M i j‖ ≤ ρ} := by
  have h : IsCompact {M : ι → κ → ℂ | ∀ i j, ‖M i j‖ ≤ ρ} := by
    have e : {M : ι → κ → ℂ | ∀ i j, ‖M i j‖ ≤ ρ} =
        Set.univ.pi fun _ : ι => Set.univ.pi fun _ : κ => Metric.closedBall (0 : ℂ) ρ := by
      ext M
      constructor
      · intro h i _ j _
        exact mem_closedBall_zero_iff.2 (h i j)
      · intro h i j
        exact mem_closedBall_zero_iff.1 (h i (Set.mem_univ i) j (Set.mem_univ j))
    rw [e]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  exact h
private theorem lk_tr_D {n : ℕ} (a : Fin n → ℝ) : (lkD a).trace.re = ∑ i, a i := by
  rw [trace_diagonal, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
private theorem lkR_cont {τ : Type*} [TopologicalSpace τ] {n : ℕ} (f : τ → LkM n n)
    (hf : Continuous f) (z : Fin n → ℂ) : Continuous fun x => lkR z (f x *ᵥ z) := by
  have h1 : Continuous fun x => f x *ᵥ z := hf.matrix_mulVec continuous_const
  have h2 : Continuous fun x => star z ⬝ᵥ (f x *ᵥ z) := Continuous.dotProduct continuous_const h1
  exact Complex.continuous_re.comp h2
private theorem lkC_closed {τ : Type*} [TopologicalSpace τ] {n : ℕ} (f : τ → LkM n n)
    (hf : Continuous f) : IsClosed {x | LkC (f x)} := by
  have h1 : IsClosed {x | (f x)ᴴ = f x} := isClosed_eq hf.matrix_conjTranspose hf
  have h2 : IsClosed {x | ∀ z, |lkR z (f x *ᵥ z)| ≤ lkN z} := by
    exact lk_closed_all (fun z x => |lkR z (f x *ᵥ z)| ≤ lkN z) fun z =>
      isClosed_le (lkR_cont f hf z).abs continuous_const
  exact h1.inter h2
end OMA.R_g_knyazev_argentati_sine_R1.K3
end
section
namespace OMA.R_g_knyazev_argentati_sine_R1
open Matrix
open scoped ComplexOrder
namespace Endpoint
private abbrev Mat (d k : ℕ) := Matrix (Fin d) (Fin k) ℂ
noncomputable section
private def sig (c : ℝ) : ℝ := Real.sqrt (1 - c ^ 2)
private def signedSpectrum (d : ℕ) (σ : List ℝ) : List ℝ :=
  let s := σ.filter fun x => decide (0 < x)
  s ++ List.replicate (d - 2 * s.length) 0 ++ s.reverse.map Neg.neg
private def spectralVector (d : ℕ) {k : ℕ} (c : Fin k → ℝ) : List ℝ :=
  signedSpectrum d (List.ofFn fun i => sig (c i))
private def Majorized (l v : List ℝ) : Prop :=
  l.length = v.length ∧ l.sum = v.sum ∧
    ∀ j ≤ v.length, (l.take j).sum ≤ (v.take j).sum
private def diag {k : ℕ} (c : Fin k → ℝ) : Mat k k := Matrix.diagonal fun i => (c i : ℂ)
private def diff {d k : ℕ} (X Y : Mat d k) (M N : Mat k k) : Mat d d :=
  X * M * Xᴴ - Y * N * Yᴴ
private def Isometry {d k : ℕ} (X : Mat d k) : Prop := Xᴴ * X = 1
private def Principal {d k : ℕ} (X Y : Mat d k) (c : Fin k → ℝ) : Prop :=
  Isometry X ∧ Isometry Y ∧ Xᴴ * Y = diag c ∧
    Monotone c ∧ (∀ i, 0 ≤ c i) ∧ ∀ i, c i ≤ 1
private def change {d k : ℕ} {A : Mat d d} {X Y : Mat d k}
    (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian) (i : Fin k) : ℝ :=
  (eigs _ hX).getD i.val 0 - (eigs _ hY).getD i.val 0
private def rhs {d k : ℕ} {A : Mat d d} {X Y : Mat d k}
    (hA : A.IsHermitian) (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, spread A hA (j + 1) * (sines X Y hM).getD j 0
private def phi {k : ℕ} (δ : Fin k → ℝ) (p : ℕ) : ℝ :=
  ∑ i : Fin k, if i.val < k - p then δ i else -δ i
private def projector {k p : ℕ} (A : Mat k p) : Mat k k := A * Aᴴ
private def reflect {k p : ℕ} (A : Mat k p) : Mat k k := 1 - 2 * projector A
private def z (u : ℝ) : ℝ := 1 / u ^ 2
private def lam (u : ℝ) : ℝ := 2 * sig u / (1 - sig u)
private def below {k : ℕ} (c : Fin k → ℝ) (u : ℝ) : ℕ :=
  (Finset.univ.filter fun i => c i < u).card
private def above (l : List ℝ) (t : ℝ) : ℕ := (l.filter fun x => decide (t < x)).length
private def formIndex {ι : Type*} (F : (ι → ℂ) → ℝ) : ℕ :=
  sSup {n | ∃ S : Submodule ℂ (ι → ℂ), Module.finrank ℂ S = n ∧
    ∀ x ∈ S, x ≠ 0 → 0 < F x}
private def form {ι : Type*} [Fintype ι] (B : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ :=
  (star x ⬝ᵥ (B *ᵥ x)).re
private def realScale {k : ℕ} (r : ℝ) (B : Mat k k) : Mat k k := (r : ℂ) • B
private def zHead {k : ℕ} (c : Fin k → ℝ) : ℝ := ((List.ofFn fun i => z (c i))).headD 0
private def gap {k : ℕ} (c : Fin k → ℝ) (i : Fin k) : ℝ :=
  if h : i.val + 1 < k then z (c i) - z (c ⟨i.val + 1, h⟩) else 0
private def Class {k p : ℕ} (c : Fin k → ℝ) (Δ : Fin k → Mat p p) : Prop :=
  ∀ i, (Δ i).PosSemidef ∧ (realScale (gap c i) 1 - Δ i).PosSemidef
private def truncLevel {k p : ℕ} (c : Fin k → ℝ) (Δ : Fin k → Mat p p) (j : Fin k) : Mat p p :=
  realScale (zHead c) 1 - ∑ i ∈ Finset.univ.filter (fun i => i < j), Δ i
private def classKernel {k p : ℕ} (A : Mat k p) (c : Fin k → ℝ) (Δ : Fin k → Mat p p) : Mat k k :=
  Matrix.of fun i j => (A * truncLevel c Δ (min i j) * Aᴴ) i j
private def classPivot {k p : ℕ} (A : Mat k p) (c : Fin k → ℝ) (Δ : Fin k → Mat p p) : Mat k k :=
  1 - 2 * (diag c * classKernel A c Δ * diag c)
private def InverseOf {k : ℕ} (B N : Mat k k) : Prop := B * N = 1 ∧ N * B = 1
private def GenericPrefix {d k p : ℕ} (X Y : Mat d k) (A : Mat k p) (c : Fin k → ℝ) : Prop :=
  1 ≤ p ∧ p < k ∧ 2 * k ≤ d ∧ Isometry A ∧ Principal X Y c ∧ StrictMono c ∧
    ∀ i, 0 < c i ∧ c i < 1
private def Contraction {k : ℕ} (N : Mat k k) (hN : N.IsHermitian) : Prop :=
  ∀ i : Fin k, |(eigs N hN).getD i.val 0| ≤ 1
private def IndexSplit {k : ℕ} (N : Mat k k) (hN : N.IsHermitian) (p : ℕ) : Prop :=
  above (eigs N hN) 0 = k - p ∧ above ((eigs N hN).map Neg.neg) 0 = p
private def Lemma1ClassInertia : Prop :=
  ∀ {d k p : ℕ} (X Y : Mat d k) (A : Mat k p) (c : Fin k → ℝ) (Δ : Fin k → Mat p p),
    GenericPrefix X Y A c → Class c Δ →
    ∃ (N : Mat k k) (hN : N.IsHermitian),
      InverseOf (classPivot A c Δ) N ∧ Contraction N hN ∧ IndexSplit N hN p
private def shiftedZ {k : ℕ} (c : Fin k → ℝ) (u : ℝ) : Mat k k :=
  diag fun i => z (c i) - z u
private def shiftedG {k p : ℕ} (A : Mat k p) (c : Fin k → ℝ) (Δ : Fin k → Mat p p) (u : ℝ) :
    Mat k k := classKernel A c Δ - realScale (z u) (projector A)
private def plusForm {k p : ℕ} (A : Mat k p) (c : Fin k → ℝ) (Δ : Fin k → Mat p p) (u : ℝ) :
    Mat k k := realScale (1 + sig u) (shiftedZ c u) - realScale (2 * sig u) (shiftedG A c Δ u)
private def minusForm {k p : ℕ} (A : Mat k p) (c : Fin k → ℝ) (Δ : Fin k → Mat p p) (u : ℝ) :
    Mat k k := realScale (1 / lam u) (shiftedZ c u) + shiftedG A c Δ u
private def Formula2Counts : Prop :=
  ∀ {d k p : ℕ} (X Y : Mat d k) (A : Mat k p) (c : Fin k → ℝ) (Δ : Fin k → Mat p p)
    (N : Mat k k) (hN : N.IsHermitian) (hD : (diff X Y (reflect A) N).IsHermitian),
    GenericPrefix X Y A c → Class c Δ → InverseOf (classPivot A c Δ) N →
    IndexSplit N hN p →
    above (eigs _ hD) 0 = k ∧ above ((eigs _ hD).map Neg.neg) 0 = k ∧
    ∀ u : ℝ, 0 < u → u < 1 →
      above (eigs _ hD) (sig u) = formIndex (form (plusForm A c Δ u)) ∧
      above ((eigs _ hD).map Neg.neg) (sig u) = formIndex (form (minusForm A c Δ u))
private def Lemma2Coordinate : Prop :=
  ∀ {d k p : ℕ} (X Y : Mat d k) (A : Mat k p) (c : Fin k → ℝ) (Δ : Fin k → Mat p p),
    GenericPrefix X Y A c → Class c Δ →
    ∀ u : ℝ, 0 < u → u < 1 → formIndex (form (plusForm A c Δ u)) ≤ below c u
private def oneRow {k p : ℕ} (A : Mat k p) (i : Fin k) : Mat 1 p := Matrix.of fun _ j => A i j
private def minimizeStep {k p : ℕ} (A : Mat k p) (i : Fin k) (V : Mat p p) (b : ℝ) : Mat p p :=
  let a := oneRow A i
  V - realScale (1 / (b + ((a * V * aᴴ) 0 0).re)) (V * aᴴ * a * V)
private def spectralMin {p : ℕ} {B : Mat p p} (hB : B.IsHermitian) (g : ℝ) : Mat p p :=
  let U := (hB.eigenvectorUnitary : Mat p p)
  U * diag (fun i => min (hB.eigenvalues i) g) * Uᴴ
private def Recursion {k p : ℕ} (A : Mat k p) (c : Fin k → ℝ) (uStar : ℝ)
    (Δ V : Fin k → Mat p p) : Prop :=
  (∀ i : Fin k, i.val = 0 → V i = realScale (z (c i) - z uStar) 1) ∧
  (∀ i : Fin k, z (c i) ≤ z uStar → V i = 0 ∧ Δ i = 0) ∧
  (∀ i : Fin k, i.val + 1 = k → Δ i = 0) ∧
  ∀ (i : Fin k) (hi : i.val + 1 < k), z uStar < z (c i) →
    let next : Fin k := ⟨i.val + 1, hi⟩
    let Y := minimizeStep A i (V i) ((z (c i) - z uStar) / lam uStar)
    (∃ hY : Y.IsHermitian,
      Δ i = if z uStar < z (c next) then spectralMin hY (gap c i) else Y) ∧
    V next = Y - Δ i
private def Lemma3OneCrossing : Prop :=
  ∀ {d k p : ℕ} (X Y : Mat d k) (A : Mat k p) (c : Fin k → ℝ)
    (uStar : ℝ) (Δ V : Fin k → Mat p p),
    GenericPrefix X Y A c → z uStar ≤ zHead c → 0 < uStar → uStar < 1 →
    Class c Δ → Recursion A c uStar Δ V →
    ∀ u : ℝ, 0 < u → u < 1 →
      (u < uStar → formIndex (form (minusForm A c Δ u)) ≤ below c u) ∧
      (uStar < u → below c u ≤ formIndex (form (minusForm A c Δ u)))
private def fullDrops {k p : ℕ} (c : Fin k → ℝ) (i : Fin k) : Mat p p := realScale (gap c i) 1
private def Lemma4TraceFamily : Prop :=
  ∀ {d k p : ℕ} (X Y : Mat d k) (A : Mat k p) (c : Fin k → ℝ) (i : Fin k),
    GenericPrefix X Y A c → i.val = 0 →
    ∃ (N : ℝ → Mat k k),
      ContinuousOn N (Set.Ico (c i) 1) ∧
      (∀ u ∈ Set.Ico (c i) 1, ∃ Δ V : Fin k → Mat p p,
        Class c Δ ∧ Recursion A c u Δ V ∧ InverseOf (classPivot A c Δ) (N u)) ∧
      (k : ℝ) - 2 * (p : ℝ) ≤ (N (c i)).trace.re ∧
      ∃ v ∈ Set.Ico (c i) 1, ∀ u ∈ Set.Ioo v 1, InverseOf (classPivot A c (fullDrops c)) (N u)
private def countGap (b s : List ℝ) (t : ℝ) : ℤ := (above b t : ℤ) - (above s t : ℤ)
private def FiniteHinge : Prop :=
  ∀ (b s : List ℝ), b.length = s.length → b.SortedGE → s.SortedGE →
    (∀ x ∈ b, 0 ≤ x ∧ x ≤ 1) → (∀ x ∈ s, 0 ≤ x ∧ x ≤ 1) →
    b.sum ≤ s.sum →
    (∀ x y : ℝ, 0 < x → x < y → y < 1 → 0 < countGap b s y → 0 ≤ countGap b s x) →
    ∀ j ≤ s.length, (b.take j).sum ≤ (s.take j).sum
private def PrincipalChange : Prop :=
  ∀ {d k : ℕ} (X Y : Mat d k), Isometry X → Isometry Y →
    ∃ (U V : Mat k k) (c : Fin k → ℝ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      Principal (X * U) (Y * V) c
private def ProjectionSpectrum : Prop :=
  ∀ {d k : ℕ} (X Y : Mat d k) (c : Fin k → ℝ)
    (hD : (X * Xᴴ - Y * Yᴴ).IsHermitian),
    Principal X Y c → eigs _ hD = spectralVector d c
private def PrefixCertificateData {d k p : ℕ} (X Y : Mat d k) (A : Mat k p) (σ : List ℝ) : Prop :=
  ∃ (N : Mat k k) (hN : N.IsHermitian),
    Contraction N hN ∧
    N.trace = (((k : ℝ) - 2 * (p : ℝ) : ℝ) : ℂ) ∧
    ∃ hD : (diff X Y (reflect A) N).IsHermitian,
      Majorized (eigs _ hD) (signedSpectrum d σ)
private def GenericPrefixCertificate : Prop :=
  ∀ {d k p : ℕ} (X Y : Mat d k) (A : Mat k p) (c : Fin k → ℝ),
    GenericPrefix X Y A c → PrefixCertificateData X Y A (List.ofFn fun i => sig (c i))
end
end Endpoint
end OMA.R_g_knyazev_argentati_sine_R1
end
section
namespace OMA.R_g_knyazev_argentati_sine_R1.Endpoint
open Matrix
open scoped ComplexOrder
noncomputable section
private def positiveDimensions {ι : Type*} (F : (ι → ℂ) → ℝ) : Set ℕ :=
  {n | ∃ S : Submodule ℂ (ι → ℂ), Module.finrank ℂ S = n ∧
    ∀ x ∈ S, x ≠ 0 → 0 < F x}
private theorem positiveDimensions_nonempty {ι : Type*} (F : (ι → ℂ) → ℝ) :
    (positiveDimensions F).Nonempty := by
  refine ⟨0, ⊥, by simp, ?_⟩
  intro x hx hn
  exact False.elim (hn ((Submodule.mem_bot ℂ).mp hx))
private theorem positiveDimensions_bddAbove {ι : Type*} [Fintype ι] (F : (ι → ℂ) → ℝ) :
    BddAbove (positiveDimensions F) := by
  refine ⟨Fintype.card ι, ?_⟩
  rintro n ⟨S, rfl, _⟩
  simpa [Module.finrank_pi] using Submodule.finrank_le S
private theorem formIndex_le_of_dim {ι : Type*} {F : (ι → ℂ) → ℝ} {n : ℕ}
    (h : ∀ S : Submodule ℂ (ι → ℂ),
      (∀ x ∈ S, x ≠ 0 → 0 < F x) → Module.finrank ℂ S ≤ n) :
    formIndex F ≤ n := by
  change sSup (positiveDimensions F) ≤ n
  apply csSup_le (positiveDimensions_nonempty F)
  rintro j ⟨S, rfl, hS⟩
  exact h S hS
private theorem dim_le_formIndex {ι : Type*} [Fintype ι] {F : (ι → ℂ) → ℝ}
    (S : Submodule ℂ (ι → ℂ)) (h : ∀ x ∈ S, x ≠ 0 → 0 < F x) :
    Module.finrank ℂ S ≤ formIndex F :=
  le_csSup (positiveDimensions_bddAbove F) ⟨S, rfl, h⟩
private theorem formIndex_witness {ι : Type*} [Fintype ι] (F : (ι → ℂ) → ℝ) :
    ∃ S : Submodule ℂ (ι → ℂ), Module.finrank ℂ S = formIndex F ∧
      ∀ x ∈ S, x ≠ 0 → 0 < F x := by
  have h := Nat.sSup_mem (positiveDimensions_nonempty F) (positiveDimensions_bddAbove F)
  exact h
private theorem formIndex_le_card {ι : Type*} [Fintype ι] (F : (ι → ℂ) → ℝ) :
    formIndex F ≤ Fintype.card ι := by
  exact formIndex_le_of_dim fun S _ => by
    simpa [Module.finrank_pi] using Submodule.finrank_le S
private theorem formIndex_eq_card_iff {ι : Type*} [Fintype ι] (F : (ι → ℂ) → ℝ) :
    formIndex F = Fintype.card ι ↔ ∀ x, x ≠ 0 → 0 < F x := by
  constructor
  · intro h x hx
    obtain ⟨S, hdim, hpos⟩ := formIndex_witness F
    have hS : S = ⊤ := Submodule.eq_top_of_finrank_eq
      (by simpa [h, Module.finrank_pi] using hdim)
    exact hpos x (by simp [hS]) hx
  · intro h
    apply le_antisymm (formIndex_le_card F)
    simpa [Module.finrank_pi] using
      dim_le_formIndex (F := F) ⊤ (fun x _ hx => h x hx)
private theorem formIndex_mono {ι : Type*} {F G : (ι → ℂ) → ℝ}
    (h : ∀ x, F x ≤ G x) [Fintype ι] : formIndex F ≤ formIndex G := by
  apply formIndex_le_of_dim
  intro S hS
  exact dim_le_formIndex S fun x hx hx0 => (hS x hx hx0).trans_le (h x)
private theorem formIndex_le_of_test {ι η : Type*} [Fintype ι] [Fintype η]
    {F : (ι → ℂ) → ℝ} (φ : η → (ι → ℂ) →ₗ[ℂ] ℂ)
    (h : ∀ x, (∀ i, φ i x = 0) → F x ≤ 0) :
    formIndex F ≤ Fintype.card η := by
  apply formIndex_le_of_dim
  intro S hS
  by_contra! hd
  obtain ⟨x, hx0, hφ⟩ := K3.sp_exists_ne_zero
    (fun i => (φ i).comp S.subtype) hd
  have hv : (x : ι → ℂ) ≠ 0 := fun hz => hx0 (Subtype.ext hz)
  exact (not_lt_of_ge (h x hφ)) (hS x x.property hv)
private theorem formIndex_comp_le {ι η : Type*} [Fintype ι] [Fintype η]
    (F : (ι → ℂ) → ℝ) (e : (η → ℂ) ≃ₗ[ℂ] (ι → ℂ)) :
    formIndex (fun x => F (e x)) ≤ formIndex F := by
  apply formIndex_le_of_dim
  intro S hS
  have h := dim_le_formIndex (F := F) (S.map e.toLinearMap)
    (by
      rintro _ ⟨x, hx, rfl⟩ hx0
      exact hS x hx (fun he => hx0 (by simp [he])))
  rw [LinearEquiv.finrank_map_eq] at h
  exact h
private theorem formIndex_comp_equiv {ι η : Type*} [Fintype ι] [Fintype η]
    (F : (ι → ℂ) → ℝ) (e : (η → ℂ) ≃ₗ[ℂ] (ι → ℂ)) :
    formIndex (fun x => F (e x)) = formIndex F := by
  apply le_antisymm (formIndex_comp_le F e)
  simpa using formIndex_comp_le (fun x => F (e x)) e.symm
private theorem formIndex_scale {ι : Type*} [Fintype ι] (F : (ι → ℂ) → ℝ) {r : ℝ} (hr : 0 < r) :
    formIndex (fun x => r * F x) = formIndex F := by
  apply le_antisymm
  · apply formIndex_le_of_dim
    intro S hS
    exact dim_le_formIndex S fun x hx hx0 => pos_of_mul_pos_right (hS x hx hx0) hr.le
  · apply formIndex_le_of_dim
    intro S hS
    exact dim_le_formIndex S fun x hx hx0 => mul_pos hr (hS x hx hx0)
private theorem card_le_formIndex_of_injective {ι η : Type*} [Fintype ι] [Fintype η]
    {F : (ι → ℂ) → ℝ} (e : (η → ℂ) →ₗ[ℂ] (ι → ℂ)) (he : Function.Injective e)
    (hF : ∀ x, x ≠ 0 → 0 < F (e x)) : Fintype.card η ≤ formIndex F := by
  have h := dim_le_formIndex (F := F) (LinearMap.range e) (by
    rintro _ ⟨x, rfl⟩ hx
    exact hF x (fun hz => hx (by simp [hz])))
  rwa [LinearMap.finrank_range_of_inj he, Module.finrank_pi] at h
private theorem formIndex_diag_sum {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    formIndex (fun x : ι → ℂ => ∑ i, w i * ‖x i‖ ^ 2) =
      Fintype.card {i : ι // 0 < w i} := by
  classical
  let P := {i : ι // 0 < w i}
  apply le_antisymm
  · apply formIndex_le_of_test (η := P) (fun i => LinearMap.proj i.val)
    intro x hx
    apply Finset.sum_nonpos
    intro i _
    by_cases hi : 0 < w i
    · have h := hx (⟨i, hi⟩ : P)
      change x i = 0 at h
      simp [h]
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (sq_nonneg _)
  · let e : (P → ℂ) →ₗ[ℂ] (ι → ℂ) :=
      LinearMap.pi fun i => if hi : 0 < w i then LinearMap.proj ⟨i, hi⟩ else 0
    have hr (x : P → ℂ) (i : P) : e x i.val = x i := by
      simp [e, i.property]
    apply card_le_formIndex_of_injective e
    · intro x y hxy
      funext i
      rw [← hr x i, ← hr y i, hxy]
    · intro x hx
      have hx' : ∃ i, x i ≠ 0 := by
        by_contra! hall
        exact hx (funext hall)
      obtain ⟨i, hi⟩ := hx'
      apply Finset.sum_pos'
      · intro j _
        by_cases hj : 0 < w j
        · exact mul_nonneg hj.le (sq_nonneg _)
        · have hz : e x j = 0 := by simp [e, hj]
          simp [hz]
      · refine ⟨i.val, Finset.mem_univ _, ?_⟩
        rw [hr x i]
        exact mul_pos i.property (pow_pos (norm_pos_iff.mpr hi) _)
private def matrixEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (B C : Matrix ι ι ℂ)
    (hBC : B * C = 1) (hCB : C * B = 1) : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) where
  toLinearMap := B.mulVecLin
  invFun x := C *ᵥ x
  left_inv x := by
    change C *ᵥ (B *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, hCB, Matrix.one_mulVec]
  right_inv x := by
    change B *ᵥ (C *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, hBC, Matrix.one_mulVec]
private theorem formIndex_congruence {ι : Type*} [Fintype ι] [DecidableEq ι] (A B C : Matrix ι ι ℂ)
    (hBC : B * C = 1) (hCB : C * B = 1) :
    formIndex (form (Bᴴ * A * B)) = formIndex (form A) := by
  let e := matrixEquiv B C hBC hCB
  have h : form (Bᴴ * A * B) = fun x => form A (e x) := by
    funext x
    unfold form
    change (star x ⬝ᵥ ((Bᴴ * A * B) *ᵥ x)).re =
      (star (B *ᵥ x) ⬝ᵥ (A *ᵥ (B *ᵥ x))).re
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h, formIndex_comp_equiv]
private theorem schur_upper_inverse {ι η : Type*} [Fintype ι] [Fintype η]
    [DecidableEq ι] [DecidableEq η] (B : Matrix ι η ℂ) :
    Matrix.fromBlocks (1 : Matrix ι ι ℂ) B 0 (1 : Matrix η η ℂ) *
        Matrix.fromBlocks (1 : Matrix ι ι ℂ) (-B) 0 (1 : Matrix η η ℂ) = 1 ∧
    Matrix.fromBlocks (1 : Matrix ι ι ℂ) (-B) 0 (1 : Matrix η η ℂ) *
        Matrix.fromBlocks (1 : Matrix ι ι ℂ) B 0 (1 : Matrix η η ℂ) = 1 := by
  constructor <;>
    simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
private theorem schur_upper_congruence {ι η : Type*} [Fintype ι] [Fintype η]
    [DecidableEq ι] [DecidableEq η]
    (A AI : Matrix ι ι ℂ) (B : Matrix ι η ℂ) (D : Matrix η η ℂ)
    (hAI : AI.IsHermitian) (hL : AI * A = 1) (hR : A * AI = 1) :
    let L := Matrix.fromBlocks 1 (AI * B) 0 1
    Matrix.fromBlocks A B Bᴴ D =
      Lᴴ * Matrix.fromBlocks A 0 0 (D - Bᴴ * AI * B) * L := by
  have hg : (AI * B)ᴴ = Bᴴ * AI := by rw [Matrix.conjTranspose_mul, hAI.eq]
  have h1 : A * (AI * B) = B := by rw [← Matrix.mul_assoc, hR, Matrix.one_mul]
  have h2 : Bᴴ * AI * A = Bᴴ := by rw [Matrix.mul_assoc, hL, Matrix.mul_one]
  dsimp only
  rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, hg]
  simp only [Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, h1, h2]
  rw [Matrix.mul_assoc Bᴴ AI B, add_sub_cancel]
private theorem schur_upper_index {ι η : Type*} [Fintype ι] [Fintype η]
    [DecidableEq ι] [DecidableEq η]
    (A AI : Matrix ι ι ℂ) (B : Matrix ι η ℂ) (D : Matrix η η ℂ)
    (hAI : AI.IsHermitian) (hL : AI * A = 1) (hR : A * AI = 1) :
    formIndex (form (Matrix.fromBlocks A B Bᴴ D)) =
      formIndex (form (Matrix.fromBlocks A 0 0 (D - Bᴴ * AI * B))) := by
  rw [schur_upper_congruence A AI B D hAI hL hR]
  obtain ⟨h₁,h₂⟩ := schur_upper_inverse (AI * B)
  exact formIndex_congruence _ _ _ h₁ h₂
private theorem normalized_minus_algebra {k : ℕ} (Z G P : Mat k k) (s σ : ℝ) :
    Z - realScale σ (Z - 2 * G) - realScale s (1 - realScale σ (1 - 2 * P)) =
      realScale (1 - σ) (Z - realScale s 1) +
        realScale (2 * σ) (G - realScale s P) := by
  have h₂ (A : Mat k k) : (2 : Mat k k) * A = realScale 2 A := by
    rw [show (2 : Mat k k) = 1 + 1 by norm_num, add_mul, one_mul]
    simp [realScale, two_smul]
  rw [h₂, h₂]
  ext i j
  simp [realScale, smul_eq_mul]
  ring
private theorem normalized_plus_algebra {k : ℕ} (Z G P : Mat k k) (s σ : ℝ) :
    Z + realScale σ (Z - 2 * G) - realScale s (1 + realScale σ (1 - 2 * P)) =
      realScale (1 + σ) (Z - realScale s 1) -
        realScale (2 * σ) (G - realScale s P) := by
  have h₂ (A : Mat k k) : (2 : Mat k k) * A = realScale 2 A := by
    rw [show (2 : Mat k k) = 1 + 1 by norm_num, add_mul, one_mul]
    simp [realScale, two_smul]
  rw [h₂, h₂]
  ext i j
  simp [realScale, smul_eq_mul]
  ring
end
end OMA.R_g_knyazev_argentati_sine_R1.Endpoint
end
section
namespace OMA.R_g_knyazev_argentati_sine_R1.Endpoint
open Matrix
open scoped ComplexOrder
noncomputable section
private def nsq {ι : Type*} [Fintype ι] (x : ι → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2
private theorem nsq_nonneg {ι : Type*} [Fintype ι] (x : ι → ℂ) : 0 ≤ nsq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
private theorem nsq_pos {ι : Type*} [Fintype ι] {x : ι → ℂ} (hx : x ≠ 0) : 0 < nsq x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩
section Forms
variable {ι η : Type*} [Fintype ι] [Fintype η]
private theorem form_add (A B : Matrix ι ι ℂ) (x : ι → ℂ) : form (A + B) x = form A x + form B x := by
  simp [form, Matrix.add_mulVec, dotProduct_add]
private theorem form_sub (A B : Matrix ι ι ℂ) (x : ι → ℂ) : form (A - B) x = form A x - form B x := by
  simp [form, Matrix.sub_mulVec, dotProduct_sub]
private theorem form_neg (A : Matrix ι ι ℂ) (x : ι → ℂ) : form (-A) x = -form A x := by
  simp [form, Matrix.neg_mulVec, dotProduct_neg]
private theorem form_zero (x : ι → ℂ) : form (0 : Matrix ι ι ℂ) x = 0 := by
  simp [form]
private theorem form_smul (r : ℝ) (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    form ((r : ℂ) • A) x = r * form A x := by
  simp [form, Matrix.smul_mulVec, dotProduct_smul]
private theorem form_sum {κ : Type*} (s : Finset κ) (A : κ → Matrix ι ι ℂ) (x : ι → ℂ) :
    form (∑ j ∈ s, A j) x = ∑ j ∈ s, form (A j) x := by
  simp [form, Matrix.sum_mulVec, dotProduct_sum]
private theorem form_at_zero (A : Matrix ι ι ℂ) : form A 0 = 0 := by
  simp [form]
private theorem form_diagonal [DecidableEq ι] (w : ι → ℝ) (x : ι → ℂ) :
    form (Matrix.diagonal fun i => (w i : ℂ)) x = ∑ i, w i * ‖x i‖ ^ 2 := by
  simp only [form, dotProduct, Pi.star_apply, Matrix.mulVec_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im]
  ring
private theorem form_one [DecidableEq ι] (x : ι → ℂ) : form (1 : Matrix ι ι ℂ) x = nsq x := by
  have h : (1 : Matrix ι ι ℂ) = Matrix.diagonal fun _ => ((1 : ℝ) : ℂ) := by simp
  rw [h, form_diagonal]
  simp [nsq]
private theorem form_sandwich (A : Matrix ι ι ℂ) (B : Matrix ι η ℂ) (x : η → ℂ) :
    form (Bᴴ * A * B) x = form A (B *ᵥ x) := by
  unfold form
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
private theorem form_gram [DecidableEq ι] (B : Matrix ι η ℂ) (x : η → ℂ) :
    form (Bᴴ * B) x = nsq (B *ᵥ x) := by
  have h := form_sandwich (1 : Matrix ι ι ℂ) B x
  rwa [Matrix.mul_one, form_one] at h
private theorem form_psd {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (x : ι → ℂ) : 0 ≤ form A x :=
  hA.re_dotProduct_nonneg x
private theorem isometry_nsq [DecidableEq ι] [DecidableEq η] (A : Matrix ι η ℂ) (hA : Aᴴ * A = 1)
    (v : η → ℂ) : nsq (A *ᵥ v) = nsq v := by
  rw [← form_gram, hA, form_one]
private theorem isometry_adjoint_le [DecidableEq ι] [DecidableEq η] (A : Matrix ι η ℂ) (hA : Aᴴ * A = 1)
    (x : ι → ℂ) : nsq (Aᴴ *ᵥ x) ≤ nsq x := by
  have h := nsq_nonneg ((1 - A * Aᴴ) *ᵥ x)
  have hP : A * Aᴴ * (A * Aᴴ) = A * Aᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA, Matrix.one_mul]
  have hg : (1 - A * Aᴴ)ᴴ * (1 - A * Aᴴ) = 1 - (Aᴴ)ᴴ * Aᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_one, hP, sub_self, sub_zero]
  rw [← form_gram, hg, form_sub, form_one, form_gram] at h
  linarith
private theorem herm_diag [DecidableEq ι] (H : Matrix ι ι ℂ) (hH : H.IsHermitian) :
    ∃ (U : Matrix ι ι ℂ) (w : ι → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      H = U * Matrix.diagonal (fun i => (w i : ℂ)) * Uᴴ :=
  ⟨(hH.eigenvectorUnitary : Matrix ι ι ℂ), hH.eigenvalues,
    Unitary.coe_star_mul_self hH.eigenvectorUnitary,
    Unitary.coe_mul_star_self hH.eigenvectorUnitary,
    hH.spectral_theorem.trans (Unitary.conjStarAlgAut_apply _ _)⟩
private theorem form_of_diag [DecidableEq ι] {H U : Matrix ι ι ℂ} {w : ι → ℝ}
    (hd : H = U * Matrix.diagonal (fun i => (w i : ℂ)) * Uᴴ) (x : ι → ℂ) :
    form H x = ∑ i, w i * ‖(Uᴴ *ᵥ x) i‖ ^ 2 := by
  have h : H = (Uᴴ)ᴴ * Matrix.diagonal (fun i => (w i : ℂ)) * Uᴴ := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact hd
  rw [h, form_sandwich, form_diagonal]
private theorem formIndex_of_diag [DecidableEq ι] {H U : Matrix ι ι ℂ} {w : ι → ℝ}
    (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1)
    (hd : H = U * Matrix.diagonal (fun i => (w i : ℂ)) * Uᴴ) (s t : ℝ) :
    formIndex (fun x => s * form H x - t * nsq x) =
      Fintype.card {i : ι // 0 < s * w i - t} := by
  let e := matrixEquiv Uᴴ U hU₁ hU₂
  have hform : (fun x => s * form H x - t * nsq x) =
      fun x => ∑ i, (s * w i - t) * ‖e x i‖ ^ 2 := by
    funext x
    have he : ∀ i, e x i = (Uᴴ *ᵥ x) i := fun _ => rfl
    have hn : nsq x = ∑ i, ‖(Uᴴ *ᵥ x) i‖ ^ 2 :=
      (isometry_nsq Uᴴ (by rw [Matrix.conjTranspose_conjTranspose]; exact hU₂) x).symm
    simp only [he, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [form_of_diag hd, hn]
  rw [hform, formIndex_comp_equiv (fun y => ∑ i, (s * w i - t) * ‖y i‖ ^ 2) e,
    formIndex_diag_sum]
private theorem formIndex_form_of_diag [DecidableEq ι] {H U : Matrix ι ι ℂ} {w : ι → ℝ}
    (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1)
    (hd : H = U * Matrix.diagonal (fun i => (w i : ℂ)) * Uᴴ) :
    formIndex (form H) = Fintype.card {i : ι // 0 < w i} := by
  have h := formIndex_of_diag hU₁ hU₂ hd 1 0
  simpa using h
private theorem formIndex_pos_neg [DecidableEq ι] (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (t : ℝ)
    (ht : 0 ≤ t) :
    formIndex (fun x => 1 * form H x - t * nsq x) +
      formIndex (fun x => (-1) * form H x - t * nsq x) ≤ Fintype.card ι := by
  classical
  obtain ⟨U, w, hU₁, hU₂, hd⟩ := herm_diag H hH
  rw [formIndex_of_diag hU₁ hU₂ hd, formIndex_of_diag hU₁ hU₂ hd,
    Fintype.card_subtype, Fintype.card_subtype, ← Finset.card_union_of_disjoint]
  · exact Finset.card_le_univ _
  · rw [Finset.disjoint_filter]
    intro i _ h1 h2
    linarith
private theorem form_blocks_diag (A : Matrix ι ι ℂ) (D : Matrix η η ℂ) (x : ι ⊕ η → ℂ) :
    form (Matrix.fromBlocks A 0 0 D) x =
      form A (fun i => x (Sum.inl i)) + form D (fun i => x (Sum.inr i)) := by
  simp [form, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Function.comp_def]
private theorem formIndex_blocks_diag [DecidableEq ι] [DecidableEq η] (A : Matrix ι ι ℂ)
    (D : Matrix η η ℂ) (hA : A.IsHermitian) (hD : D.IsHermitian) :
    formIndex (form (Matrix.fromBlocks A 0 0 D)) = formIndex (form A) + formIndex (form D) := by
  classical
  obtain ⟨U, a, hU₁, hU₂, hda⟩ := herm_diag A hA
  obtain ⟨V, b, hV₁, hV₂, hdb⟩ := herm_diag D hD
  have h1 : Matrix.fromBlocks Uᴴ 0 0 Vᴴ * Matrix.fromBlocks U 0 0 V = 1 := by
    simp [Matrix.fromBlocks_multiply, hU₁, hV₁]
  have h2 : Matrix.fromBlocks U 0 0 V * Matrix.fromBlocks Uᴴ 0 0 Vᴴ = 1 := by
    simp [Matrix.fromBlocks_multiply, hU₂, hV₂]
  let e := matrixEquiv _ _ h1 h2
  have hform : form (Matrix.fromBlocks A 0 0 D) =
      fun x => ∑ i, Sum.elim a b i * ‖e x i‖ ^ 2 := by
    funext x
    have hl : ∀ i, e x (Sum.inl i) = (Uᴴ *ᵥ fun j => x (Sum.inl j)) i := by
      intro i
      change (Matrix.fromBlocks Uᴴ 0 0 Vᴴ *ᵥ x) (Sum.inl i) = _
      simp [Matrix.fromBlocks_mulVec, Function.comp_def]
    have hr : ∀ i, e x (Sum.inr i) = (Vᴴ *ᵥ fun j => x (Sum.inr j)) i := by
      intro i
      change (Matrix.fromBlocks Uᴴ 0 0 Vᴴ *ᵥ x) (Sum.inr i) = _
      simp [Matrix.fromBlocks_mulVec, Function.comp_def]
    rw [form_blocks_diag, Fintype.sum_sum_type, form_of_diag hda, form_of_diag hdb]
    simp only [Sum.elim_inl, Sum.elim_inr, hl, hr]
  rw [hform, formIndex_comp_equiv (fun y => ∑ i, Sum.elim a b i * ‖y i‖ ^ 2) e,
    formIndex_diag_sum, formIndex_form_of_diag hU₁ hU₂ hda, formIndex_form_of_diag hV₁ hV₂ hdb,
    Fintype.card_congr (Equiv.subtypeSum (p := fun i : ι ⊕ η => 0 < Sum.elim a b i)),
    Fintype.card_sum]
  rfl
private theorem formIndex_blocks_elim [DecidableEq ι] [DecidableEq η] (A AI : Matrix ι ι ℂ)
    (B : Matrix ι η ℂ) (D : Matrix η η ℂ) (hA : A.IsHermitian) (hD : D.IsHermitian)
    (hL : AI * A = 1) (hR : A * AI = 1) :
    formIndex (form (Matrix.fromBlocks A B Bᴴ D)) =
      formIndex (form A) + formIndex (form (D - Bᴴ * AI * B)) := by
  have hAI : AI.IsHermitian := by
    have h : AIᴴ * A = 1 := by
      have := congrArg Matrix.conjTranspose hR
      rwa [Matrix.conjTranspose_mul, hA.eq, Matrix.conjTranspose_one] at this
    calc AIᴴ = AIᴴ * (A * AI) := by rw [hR, Matrix.mul_one]
      _ = AI := by rw [← Matrix.mul_assoc, h, Matrix.one_mul]
  have hC : (D - Bᴴ * AI * B).IsHermitian :=
    hD.sub (Matrix.isHermitian_conjTranspose_mul_mul B hAI)
  rw [schur_upper_index A AI B D hAI hL hR, formIndex_blocks_diag A _ hA hC]
private theorem formIndex_blocks_swap (A : Matrix ι ι ℂ) (B : Matrix ι η ℂ) (C : Matrix η ι ℂ)
    (D : Matrix η η ℂ) :
    formIndex (form (Matrix.fromBlocks D C B A)) =
      formIndex (form (Matrix.fromBlocks A B C D)) := by
  let e : (ι ⊕ η → ℂ) ≃ₗ[ℂ] (η ⊕ ι → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ (Equiv.sumComm η ι)
  have h : form (Matrix.fromBlocks A B C D) = fun x => form (Matrix.fromBlocks D C B A) (e x) := by
    funext x
    have h1 : (fun i => e x (Sum.inl i)) = fun i => x (Sum.inr i) := rfl
    have h2 : (fun i => e x (Sum.inr i)) = fun i => x (Sum.inl i) := rfl
    simp only [form, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type,
      Function.comp_def, Sum.elim_inl, Sum.elim_inr, Pi.star_apply, h1, h2]
    rw [add_comm, add_comm (C *ᵥ fun i => x (Sum.inl i)), add_comm (A *ᵥ fun i => x (Sum.inl i))]
    all_goals rfl
  rw [h, formIndex_comp_equiv]
private theorem formIndex_comp_surj (F : (ι → ℂ) → ℝ) (hF : F 0 = 0) (f : (η → ℂ) →ₗ[ℂ] (ι → ℂ))
    (g : (ι → ℂ) →ₗ[ℂ] (η → ℂ)) (hfg : ∀ y, f (g y) = y) :
    formIndex (fun x => F (f x)) = formIndex F := by
  apply le_antisymm
  · apply formIndex_le_of_dim
    intro S hS
    have hinj : Function.Injective (f.comp S.subtype) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      by_contra hx0
      have hv : (x : η → ℂ) ≠ 0 := fun h => hx0 (Subtype.ext h)
      have h := hS x x.property hv
      have hfx : f x = 0 := hx
      rw [hfx, hF] at h
      exact lt_irrefl _ h
    have h := dim_le_formIndex (F := F) (LinearMap.range (f.comp S.subtype)) (by
      rintro _ ⟨x, rfl⟩ hx0
      exact hS x x.property (fun h => hx0 (by
        have : x = 0 := Subtype.ext h
        rw [this, map_zero])))
    rwa [LinearMap.finrank_range_of_inj hinj] at h
  · apply formIndex_le_of_dim
    intro S hS
    have hinj : Function.Injective (g.comp S.subtype) := by
      intro x y h
      apply Subtype.ext
      have := congrArg f h
      simpa [hfg] using this
    have h := dim_le_formIndex (F := fun x => F (f x)) (LinearMap.range (g.comp S.subtype)) (by
      rintro _ ⟨x, rfl⟩ hx0
      have hx : (x : ι → ℂ) ≠ 0 := fun h => hx0 (by
        have : x = 0 := Subtype.ext h
        rw [this, map_zero])
      simpa [hfg] using hS x x.property hx)
    rwa [LinearMap.finrank_range_of_inj hinj] at h
private theorem bordered_count [DecidableEq ι] [DecidableEq η] (W : Matrix ι η ℂ) (J JI : Matrix η η ℂ)
    (hJ : J.IsHermitian) (hL : JI * J = 1) (hR : J * JI = 1) (σ : ℝ) (hσ : 0 < σ) :
    formIndex (form (-J)) + formIndex (fun x => form (W * JI * Wᴴ) x - σ * nsq x) =
      formIndex (form (Wᴴ * W - (σ : ℂ) • J)) := by
  let S : Matrix ι ι ℂ := ((-σ : ℝ) : ℂ) • 1
  let SI : Matrix ι ι ℂ := ((-σ⁻¹ : ℝ) : ℂ) • 1
  have hS : S.IsHermitian := by
    simp [S, Matrix.IsHermitian, Matrix.conjTranspose_smul]
  have hc : ((-σ⁻¹ : ℝ) : ℂ) * ((-σ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, neg_mul_neg, inv_mul_cancel₀ hσ.ne', Complex.ofReal_one]
  have hS₁ : SI * S = 1 := by
    simp only [S, SI, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    rw [mul_comm, hc, one_smul]
  have hS₂ : S * SI = 1 := by
    simp only [S, SI, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    rw [hc, one_smul]
  have h1 := formIndex_blocks_elim S SI (-W) (-J) hS hJ.neg hS₁ hS₂
  have h2 := formIndex_blocks_elim (-J) (-JI) (-W)ᴴ S hJ.neg hS
    (by rw [neg_mul_neg, hL]) (by rw [neg_mul_neg, hR])
  rw [Matrix.conjTranspose_conjTranspose, formIndex_blocks_swap, h1] at h2
  have hS0 : formIndex (form S) = 0 := by
    apply Nat.le_zero.1
    apply formIndex_le_of_dim
    intro T hT
    have : T = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      by_contra hx0
      have h := hT x hx hx0
      rw [show S = ((-σ : ℝ) : ℂ) • 1 from rfl, form_smul, form_one] at h
      have := mul_nonneg hσ.le (nsq_nonneg x)
      linarith
    simp [this]
  have hc1 : -J - (-W)ᴴ * SI * -W = ((σ⁻¹ : ℝ) : ℂ) • (Wᴴ * W - (σ : ℂ) • J) := by
    have hcc : ((σ⁻¹ : ℝ) : ℂ) * (σ : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hσ.ne', Complex.ofReal_one]
    rw [smul_sub, smul_smul, hcc, one_smul]
    simp only [SI, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Complex.ofReal_neg, neg_smul, smul_neg]
    module
  have hc2 : form (S - -W * -JI * (-W)ᴴ) = fun x => form (W * JI * Wᴴ) x - σ * nsq x := by
    funext x
    have h : S - -W * -JI * (-W)ᴴ = W * JI * Wᴴ + ((-σ : ℝ) : ℂ) • 1 := by
      simp only [S, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      abel
    rw [h, form_add, form_smul, form_one]
    ring
  have hs : formIndex (form (((σ⁻¹ : ℝ) : ℂ) • (Wᴴ * W - (σ : ℂ) • J))) =
      formIndex (form (Wᴴ * W - (σ : ℂ) • J)) := by
    have h : form (((σ⁻¹ : ℝ) : ℂ) • (Wᴴ * W - (σ : ℂ) • J)) =
        fun x => σ⁻¹ * form (Wᴴ * W - (σ : ℂ) • J) x := funext fun x => form_smul _ _ _
    rw [h, formIndex_scale _ (inv_pos.2 hσ)]
  rw [hS0, hc1, hc2, hs, zero_add] at h2
  exact h2.symm
end Forms
private theorem above_ofFn {n : ℕ} (f : Fin n → ℝ) (t : ℝ) :
    above (List.ofFn f) t = Fintype.card {i : Fin n // t < f i} := by
  rw [above, List.ofFn_eq_map, List.filter_map, List.length_map, Fintype.card_subtype]
  rfl
private theorem eigs_diag {n : ℕ} (H : Mat n n) (hH : H.IsHermitian) :
    ∃ (U : Mat n n) (w : Fin n → ℝ), eigs H hH = List.ofFn w ∧ Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      H = U * Matrix.diagonal (fun i => (w i : ℂ)) * Uᴴ := by
  obtain ⟨U, w, _, hw, hU₁, hU₂, hd⟩ := K3.sp_diag H hH
  refine ⟨U, w, ?_, hU₁, hU₂, hd⟩
  apply List.ext_getElem
  · rw [K3.eigs_length, List.length_ofFn]
  · intro i h1 h2
    have hi : i < n := by simpa using h2
    have h := hw ⟨i, hi⟩
    rw [List.getD_eq_getElem _ _ h1] at h
    rw [h, List.getElem_ofFn]
private theorem above_eigs {n : ℕ} (H : Mat n n) (hH : H.IsHermitian) (t : ℝ) :
    above (eigs H hH) t = formIndex (fun x => 1 * form H x - t * nsq x) := by
  obtain ⟨U, w, he, hU₁, hU₂, hd⟩ := eigs_diag H hH
  rw [he, above_ofFn, formIndex_of_diag hU₁ hU₂ hd]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by
    rw [one_mul, sub_pos])
private theorem above_neg_eigs {n : ℕ} (H : Mat n n) (hH : H.IsHermitian) (t : ℝ) :
    above ((eigs H hH).map Neg.neg) t = formIndex (fun x => (-1) * form H x - t * nsq x) := by
  obtain ⟨U, w, he, hU₁, hU₂, hd⟩ := eigs_diag H hH
  rw [he, List.map_ofFn, above_ofFn, formIndex_of_diag hU₁ hU₂ hd]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by
    rw [neg_one_mul, sub_pos]; rfl)
private theorem above_eigs_zero {n : ℕ} (H : Mat n n) (hH : H.IsHermitian) :
    above (eigs H hH) 0 = formIndex (form H) := by
  rw [above_eigs]
  congr 1
  funext x
  ring
private theorem above_neg_eigs_zero {n : ℕ} (H : Mat n n) (hH : H.IsHermitian) :
    above ((eigs H hH).map Neg.neg) 0 = formIndex (form (-H)) := by
  rw [above_neg_eigs]
  congr 1
  funext x
  rw [form_neg]
  ring
end
end OMA.R_g_knyazev_argentati_sine_R1.Endpoint
end
section
namespace OMA.R_g_knyazev_argentati_sine_R1.Endpoint
open Matrix
open scoped ComplexOrder
noncomputable section
private def tailv {k : ℕ} (r : Fin k) (x : Fin k → ℂ) : Fin k → ℂ := fun i => if r < i then x i else 0
private theorem zHead_eq {k : ℕ} (c : Fin k → ℝ) (hk : 0 < k) : zHead c = z (c ⟨0, hk⟩) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp [zHead, List.ofFn_succ]
private theorem z_eq_head_sub {k : ℕ} (c : Fin k → ℝ) (i : Fin k) :
    z (c i) = zHead c - ∑ r, if r < i then gap c r else 0 := by
  have key : ∀ n (hn : n < k), z (c ⟨n, hn⟩) =
      zHead c - ∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < n), gap c r := by
    intro n
    induction n with
    | zero =>
      intro hn
      rw [zHead_eq c hn]
      simp
    | succ n ih =>
      intro hn
      have hn' : n < k := by omega
      have hs : Finset.univ.filter (fun r : Fin k => r.val < n + 1) =
          insert ⟨n, hn'⟩ (Finset.univ.filter fun r : Fin k => r.val < n) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hs, Finset.sum_insert (by simp), gap, dif_pos hn]
      have := ih hn'
      linarith
  rw [← Finset.sum_filter]
  exact key i.val i.isLt
private theorem form_classKernel {k p : ℕ} (A : Mat k p) (c : Fin k → ℝ) (Δ : Fin k → Mat p p)
    (x : Fin k → ℂ) :
    form (classKernel A c Δ) x =
      zHead c * nsq (Aᴴ *ᵥ x) - ∑ r, form (Δ r) (Aᴴ *ᵥ tailv r x) := by
  let Q : Fin k → Mat k k := fun r => Matrix.diagonal fun i => if r < i then 1 else 0
  have hQ : ∀ r, Q r *ᵥ x = tailv r x := by
    intro r
    funext i
    simp [Q, tailv, Matrix.mulVec_diagonal]
  have hQh : ∀ r, (Q r)ᴴ = Q r := by
    intro r
    simp only [Q, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp only [Pi.star_apply]
    split <;> simp
  have hK : classKernel A c Δ = ((zHead c : ℝ) : ℂ) • (Aᴴᴴ * Aᴴ) -
      ∑ r, (Q r)ᴴ * (Aᴴᴴ * Δ r * Aᴴ) * Q r := by
    ext i j
    have h1 : classKernel A c Δ i j =
        (zHead c : ℂ) * (A * Aᴴ) i j -
          ∑ r ∈ Finset.univ.filter (fun r => r < min i j), (A * Δ r * Aᴴ) i j := by
      change (A * truncLevel c Δ (min i j) * Aᴴ) i j = _
      rw [truncLevel, realScale, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.mul_one, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
      simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply]
    rw [h1]
    simp only [Matrix.conjTranspose_conjTranspose, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.sum_apply, hQh]
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Q, Matrix.mul_diagonal, Matrix.diagonal_mul, lt_min_iff]
    by_cases hi : r < i <;> by_cases hj : r < j <;> simp [hi, hj]
  rw [hK, form_sub, form_smul, form_gram, form_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [form_sandwich, form_sandwich, hQ]
private theorem form_zDiag {k : ℕ} (c : Fin k → ℝ) (x : Fin k → ℂ) :
    ∑ i, z (c i) * ‖x i‖ ^ 2 = zHead c * nsq x - ∑ r, gap c r * nsq (tailv r x) := by
  have h : ∀ r, gap c r * nsq (tailv r x) =
      ∑ i, (if r < i then gap c r else 0) * ‖x i‖ ^ 2 := by
    intro r
    rw [nsq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : r < i <;> simp [tailv, hi]
  simp only [h]
  rw [Finset.sum_comm, nsq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [z_eq_head_sub c i, sub_mul, Finset.sum_mul]
private theorem class_le_gap {k p : ℕ} {c : Fin k → ℝ} {Δ : Fin k → Mat p p} (h : Class c Δ) (r : Fin k)
    (v : Fin p → ℂ) : form (Δ r) v ≤ gap c r * nsq v := by
  have h2 := form_psd (h r).2 v
  rw [form_sub, realScale, form_smul, form_one] at h2
  linarith
private theorem form_reflect {k p : ℕ} (A : Mat k p) (x : Fin k → ℂ) :
    form (reflect A) x = nsq x - 2 * nsq (Aᴴ *ᵥ x) := by
  have h : reflect A = 1 - ((2 : ℝ) : ℂ) • (Aᴴᴴ * Aᴴ) := by
    rw [reflect, projector, Matrix.conjTranspose_conjTranspose, Complex.ofReal_ofNat, two_smul,
      two_mul]
  rw [h, form_sub, form_one, form_smul, form_gram]
private theorem reflect_herm {k p : ℕ} (A : Mat k p) : (reflect A).IsHermitian := by
  have h : reflect A = 1 - (A * Aᴴ + A * Aᴴ) := by
    rw [reflect, projector, two_mul]
  have hP : (A * Aᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self A
  rw [h]
  exact Matrix.isHermitian_one.sub (hP.add hP)
private theorem reflect_sq {k p : ℕ} (A : Mat k p) (hA : Aᴴ * A = 1) : reflect A * reflect A = 1 := by
  have hP : A * Aᴴ * (A * Aᴴ) = A * Aᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA, Matrix.one_mul]
  have h : reflect A = 1 - (A * Aᴴ + A * Aᴴ) := by
    rw [reflect, projector, two_mul]
  rw [h]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.add_mul,
    Matrix.mul_add, hP]
  abel
private theorem le_formIndex_of_conditions {ι η : Type*} [Fintype ι] [Fintype η]
    {F : (ι → ℂ) → ℝ} (φ : (ι → ℂ) →ₗ[ℂ] (η → ℂ))
    (h : ∀ x, φ x = 0 → x ≠ 0 → 0 < F x) :
    Fintype.card ι - Fintype.card η ≤ formIndex F := by
  have h1 := dim_le_formIndex (F := F) (LinearMap.ker φ)
    (fun x hx hx0 => h x (LinearMap.mem_ker.1 hx) hx0)
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  have h3 := Submodule.finrank_le (LinearMap.range φ)
  rw [Module.finrank_pi] at h2 h3
  omega
private theorem reflect_index {k p : ℕ} (A : Mat k p) (hA : Aᴴ * A = 1) (hp : p ≤ k) :
    formIndex (form (reflect A)) = k - p ∧ formIndex (form (-reflect A)) = p := by
  have h1 : k - p ≤ formIndex (form (reflect A)) := by
    have h := le_formIndex_of_conditions (F := form (reflect A)) (Aᴴ).mulVecLin (fun x hx hx0 => by
      have hx' : Aᴴ *ᵥ x = 0 := hx
      rw [form_reflect, hx']
      have := nsq_pos hx0
      simpa [nsq] using this)
    simpa using h
  have h2 : p ≤ formIndex (form (-reflect A)) := by
    have hinj : Function.Injective A.mulVecLin := by
      intro x y h
      have h' := congrArg (fun v => Aᴴ *ᵥ v) h
      simpa [Matrix.mulVec_mulVec, hA] using h'
    have h := card_le_formIndex_of_injective (F := form (-reflect A)) A.mulVecLin hinj
      (fun v hv => by
        change 0 < form (-reflect A) (A *ᵥ v)
        rw [form_neg, form_reflect, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec,
          isometry_nsq A hA]
        have := nsq_pos hv
        linarith)
    simpa using h
  have h3 := formIndex_pos_neg (reflect A) (reflect_herm A) 0 le_rfl
  have e1 : (fun x => 1 * form (reflect A) x - 0 * nsq x) = form (reflect A) := by
    funext x; ring
  have e2 : (fun x => (-1) * form (reflect A) x - 0 * nsq x) = form (-reflect A) := by
    funext x; rw [form_neg]; ring
  rw [e1, e2, Fintype.card_fin] at h3
  omega
private theorem diag_herm {k : ℕ} (c : Fin k → ℝ) : (diag c).IsHermitian := by
  unfold diag Matrix.IsHermitian
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  simp
private theorem diag_mul_diag {k : ℕ} (a b : Fin k → ℝ) : diag a * diag b = diag fun i => a i * b i := by
  simp [diag, Matrix.diagonal_mul_diagonal]
private theorem diag_one {k : ℕ} : diag (fun _ : Fin k => (1 : ℝ)) = 1 := by
  simp [diag]
private theorem diag_inv {k : ℕ} (c : Fin k → ℝ) (hc : ∀ i, c i ≠ 0) :
    diag c * diag (fun i => (c i)⁻¹) = 1 ∧ diag (fun i => (c i)⁻¹) * diag c = 1 := by
  constructor <;> rw [diag_mul_diag, ← diag_one] <;> congr 1 <;> funext i
  · exact mul_inv_cancel₀ (hc i)
  · exact inv_mul_cancel₀ (hc i)
private theorem classKernel_herm {k p : ℕ} (A : Mat k p) (c : Fin k → ℝ) (Δ : Fin k → Mat p p)
    (hΔ : Class c Δ) : (classKernel A c Δ).IsHermitian := by
  have hT : ∀ j, (truncLevel c Δ j).IsHermitian := by
    intro j
    unfold truncLevel
    refine Matrix.IsHermitian.sub ?_ ?_
    · simp [realScale, Matrix.IsHermitian, Matrix.conjTranspose_smul]
    · unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun i _ => (hΔ i).1.isHermitian.eq
  refine Matrix.IsHermitian.ext fun i j => ?_
  have h := (Matrix.isHermitian_mul_mul_conjTranspose A (hT (min i j))).apply i j
  change star ((A * truncLevel c Δ (min j i) * Aᴴ) j i) =
    (A * truncLevel c Δ (min i j) * Aᴴ) i j
  rw [min_comm j i]
  exact h
private theorem classPivot_herm {k p : ℕ} (A : Mat k p) (c : Fin k → ℝ) (Δ : Fin k → Mat p p)
    (hΔ : Class c Δ) : (classPivot A c Δ).IsHermitian := by
  have h : classPivot A c Δ = 1 - ((diag c)ᴴ * classKernel A c Δ * diag c +
      (diag c)ᴴ * classKernel A c Δ * diag c) := by
    rw [classPivot, two_mul, (diag_herm c).eq]
  have hE := Matrix.isHermitian_conjTranspose_mul_mul (diag c) (classKernel_herm A c Δ hΔ)
  rw [h]
  exact Matrix.isHermitian_one.sub (hE.add hE)
private theorem form_classPivot {k p : ℕ} (A : Mat k p) (c : Fin k → ℝ) (Δ : Fin k → Mat p p)
    (x : Fin k → ℂ) :
    form (classPivot A c Δ) x = nsq x - 2 * form (classKernel A c Δ) (diag c *ᵥ x) := by
  have h : classPivot A c Δ = 1 - ((2 : ℝ) : ℂ) •
      ((diag c)ᴴ * classKernel A c Δ * diag c) := by
    rw [classPivot, Complex.ofReal_ofNat, two_smul, two_mul, (diag_herm c).eq]
  rw [h, form_sub, form_one, form_smul, form_sandwich]
private theorem lemma1ClassInertia : Lemma1ClassInertia := by
  intro d k p X Y A c Δ hG hΔ
  obtain ⟨_, hpk, _, hA, _, _, hc⟩ := hG
  have hA' : Aᴴ * A = 1 := hA
  have hc0 : ∀ i, c i ≠ 0 := fun i => (hc i).1.ne'
  let C := diag c
  let CI := diag fun i => (c i)⁻¹
  have hCC := diag_inv c hc0
  have hCinj : Function.Injective C.mulVecLin := by
    intro x y h
    have h' := congrArg (fun v => CI *ᵥ v) h
    simpa [C, CI, Matrix.mulVec_mulVec, hCC.2] using h'
  let B := classPivot A c Δ
  have hB : B.IsHermitian := classPivot_herm A c Δ hΔ
  obtain ⟨U, w, hU₁, hU₂, hd⟩ := herm_diag B hB
  have htest : ∀ θ : ℝ, θ < 1 →
      k - p ≤ formIndex (fun x => 1 * form B x - θ * nsq x) ∧
      p ≤ formIndex (fun x => (-1) * form B x - θ * nsq x) := by
    intro θ hi
    have hpos : k - p ≤ formIndex (fun x => 1 * form B x - θ * nsq x) := by
      have h := le_formIndex_of_conditions
        (F := fun x => 1 * form B x - θ * nsq x) ((Aᴴ * C).mulVecLin) (fun x hx hx0 => by
          have hu : Aᴴ *ᵥ (C *ᵥ x) = 0 := by
            rw [Matrix.mulVec_mulVec]; exact hx
          have hG0 : form (classKernel A c Δ) (C *ᵥ x) ≤ 0 := by
            rw [form_classKernel, hu]
            have : 0 ≤ ∑ r, form (Δ r) (Aᴴ *ᵥ tailv r (C *ᵥ x)) :=
              Finset.sum_nonneg fun r _ => form_psd (hΔ r).1 _
            simp only [nsq, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
              not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero, zero_sub,
              Left.neg_nonpos_iff]
            exact this
          have h1 := form_classPivot A c Δ x
          change 0 < 1 * form B x - θ * nsq x
          have h2 := mul_pos (sub_pos.2 hi) (nsq_pos hx0)
          change form B x = _ at h1
          change form (classKernel A c Δ) (diag c *ᵥ x) ≤ 0 at hG0
          nlinarith)
      simpa using h
    have hneg : p ≤ formIndex (fun x => (-1) * form B x - θ * nsq x) := by
      let e : (Fin p → ℂ) →ₗ[ℂ] (Fin k → ℂ) := (CI * A).mulVecLin
      have he : ∀ v, C *ᵥ e v = A *ᵥ v := by
        intro v
        change C *ᵥ ((CI * A) *ᵥ v) = _
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hCC.1, Matrix.one_mul]
      have hinj : Function.Injective e := by
        intro x y h
        have h' := congrArg (fun v => Aᴴ *ᵥ (C *ᵥ v)) h
        simpa [he, Matrix.mulVec_mulVec, hA'] using h'
      have h := card_le_formIndex_of_injective
        (F := fun x => (-1) * form B x - θ * nsq x) e hinj (fun v hv => by
          have hx0 : e v ≠ 0 := fun h => hv (hinj (by rw [h, map_zero]))
          have hZ : ∑ j, z (c j) * ‖(A *ᵥ v) j‖ ^ 2 = nsq (e v) := by
            rw [← he v]
            refine Finset.sum_congr rfl fun j _ => ?_
            change z (c j) * ‖(diag c *ᵥ e v) j‖ ^ 2 = _
            rw [diag, Matrix.mulVec_diagonal, norm_mul, Complex.norm_real, mul_pow,
              Real.norm_eq_abs, sq_abs, z]
            field_simp [hc0 j]
          have hGZ : nsq (e v) ≤ form (classKernel A c Δ) (A *ᵥ v) := by
            have hu : Aᴴ *ᵥ (A *ᵥ v) = v := by
              rw [Matrix.mulVec_mulVec, hA', Matrix.one_mulVec]
            have hnv := isometry_nsq A hA' v
            have hsum : ∑ r, form (Δ r) (Aᴴ *ᵥ tailv r (A *ᵥ v)) ≤
                ∑ r, gap c r * nsq (tailv r (A *ᵥ v)) := by
              refine Finset.sum_le_sum fun r _ => (class_le_gap hΔ r _).trans ?_
              have hg : 0 ≤ gap c r := by
                have h := form_psd (hΔ r).1
                have h2 := (hΔ r).2
                have hp0 : 0 < p := by omega
                have h3 := class_le_gap hΔ r (Pi.single ⟨0, hp0⟩ 1)
                have h4 := h (Pi.single ⟨0, hp0⟩ 1)
                have h5 : 0 < nsq (Pi.single (⟨0, hp0⟩ : Fin p) (1 : ℂ)) :=
                  nsq_pos (by simp)
                exact nonneg_of_mul_nonneg_left (h4.trans h3) h5
              exact mul_le_mul_of_nonneg_left (isometry_adjoint_le A hA' _) hg
            rw [← hZ, form_classKernel, hu, form_zDiag, hnv]
            linarith
          have h1 := form_classPivot A c Δ (e v)
          change form B (e v) = _ - 2 * form (classKernel A c Δ) (C *ᵥ e v) at h1
          rw [he] at h1
          have h2 := mul_pos (sub_pos.2 hi) (nsq_pos hx0)
          nlinarith)
      simpa using h
    exact ⟨hpos, hneg⟩
  have hw : ∀ i, 1 ≤ |w i| := by
    intro i
    by_contra! hi
    have hθ0 : 0 ≤ |w i| := abs_nonneg _
    obtain ⟨hpos, hneg⟩ := htest _ hi
    have htot := formIndex_pos_neg B hB _ hθ0
    rw [formIndex_of_diag hU₁ hU₂ hd, formIndex_of_diag hU₁ hU₂ hd] at htot
    rw [formIndex_of_diag hU₁ hU₂ hd] at hpos hneg
    rw [Fintype.card_subtype] at hpos hneg htot
    rw [Fintype.card_subtype, Fintype.card_fin] at htot
    have hdis : Disjoint (Finset.univ.filter fun j => 0 < 1 * w j - |w i|)
        (Finset.univ.filter fun j => 0 < -1 * w j - |w i|) := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2
      linarith
    have hunion : (Finset.univ.filter fun j => 0 < 1 * w j - |w i|) ∪
        (Finset.univ.filter fun j => 0 < -1 * w j - |w i|) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_union_of_disjoint hdis, Fintype.card_fin]
      omega
    have hmem := Finset.mem_univ i
    rw [← hunion, Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hmem
    rcases hmem with h | h
    · have := le_abs_self (w i); linarith [h.2]
    · have := neg_le_abs (w i); linarith [h.2]
  have hw0 : ∀ i, w i ≠ 0 := by
    intro i h
    have := hw i
    rw [h, abs_zero] at this
    linarith
  let N : Mat k k := U * Matrix.diagonal (fun i => (((w i)⁻¹ : ℝ) : ℂ)) * Uᴴ
  have hN : N.IsHermitian := by
    have hD : (Matrix.diagonal fun i => (((w i)⁻¹ : ℝ) : ℂ)).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.diagonal_conjTranspose]
      congr 1
      funext i
      simp
    exact Matrix.isHermitian_mul_mul_conjTranspose U hD
  have hmul : ∀ a b : Fin k → ℝ, (∀ i, a i * b i = 1) →
      (U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ) *
        (U * Matrix.diagonal (fun i => (b i : ℂ)) * Uᴴ) = 1 := by
    intro a b hab
    have h1 : Matrix.diagonal (fun i => (a i : ℂ)) * Matrix.diagonal (fun i => (b i : ℂ)) = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      rw [← Complex.ofReal_mul, hab, Complex.ofReal_one]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU₁, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _), h1, Matrix.one_mul, hU₂]
  have hBN : B * N = 1 := by
    rw [hd]
    exact hmul w _ fun i => mul_inv_cancel₀ (hw0 i)
  have hNB : N * B = 1 := by
    rw [hd]
    exact hmul _ w fun i => inv_mul_cancel₀ (hw0 i)
  refine ⟨N, hN, ⟨hBN, hNB⟩, ?_, ?_⟩
  · intro i
    have hle : ∀ j, |(w j)⁻¹| ≤ 1 := fun j => by
      rw [abs_inv]
      exact inv_le_one_of_one_le₀ (hw j)
    obtain ⟨V, ev, hev, hV₁, hV₂, hdN⟩ := eigs_diag N hN
    have hcount : ∀ s : ℝ, (s = 1 ∨ s = -1) →
        formIndex (fun x => s * form N x - 1 * nsq x) = 0 := by
      intro s hs
      rw [formIndex_of_diag (H := N) hU₁ hU₂ rfl, Fintype.card_eq_zero_iff]
      refine ⟨fun j => ?_⟩
      have h1 := j.2
      have h2 := abs_le.1 (hle j.1)
      rcases hs with rfl | rfl <;> linarith [h2.1, h2.2]
    have hb : ∀ j, |ev j| ≤ 1 := by
      intro j
      have h1 := hcount 1 (Or.inl rfl)
      have h2 := hcount (-1) (Or.inr rfl)
      rw [formIndex_of_diag hV₁ hV₂ hdN, Fintype.card_eq_zero_iff] at h1 h2
      rw [abs_le]
      constructor
      · by_contra! h
        exact h2.elim ⟨j, by linarith⟩
      · by_contra! h
        exact h1.elim ⟨j, by linarith⟩
    rw [hev, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    exact hb _
  · have hpos : formIndex (form N) = formIndex (form B) := by
      have h : form B = fun x => form N (B *ᵥ x) := by
        funext x
        rw [← form_sandwich, hB.eq, hBN, Matrix.one_mul]
      rw [h]
      exact (formIndex_comp_equiv (form N) (matrixEquiv B N hBN hNB)).symm
    have hneg : formIndex (form (-N)) = formIndex (form (-B)) := by
      have h : form (-B) = fun x => form (-N) (B *ᵥ x) := by
        funext x
        rw [← form_sandwich, hB.eq, Matrix.mul_neg, hBN, Matrix.neg_mul, Matrix.one_mul]
      rw [h]
      exact (formIndex_comp_equiv (form (-N)) (matrixEquiv B N hBN hNB)).symm
    obtain ⟨h1, h2⟩ := htest 0 one_pos
    have h3 := formIndex_pos_neg B hB 0 le_rfl
    have e1 : (fun x => 1 * form B x - 0 * nsq x) = form B := by
      funext x; ring
    have e2 : (fun x => (-1) * form B x - 0 * nsq x) = form (-B) := by
      funext x; rw [form_neg]; ring
    rw [e1] at h1 h3
    rw [e2] at h2 h3
    rw [Fintype.card_fin] at h3
    unfold IndexSplit
    rw [above_eigs_zero, above_neg_eigs_zero, hpos, hneg]
    omega
end
end OMA.R_g_knyazev_argentati_sine_R1.Endpoint
end
section
namespace OMA.R_g_knyazev_argentati_sine_R1.Endpoint
open Matrix
open scoped ComplexOrder
noncomputable section
private theorem pivot_count {k p : ℕ} (A : Mat k p) (hA : Aᴴ * A = 1) (c : Fin k → ℝ)
    (hc : ∀ i, c i ≠ 0) (G B : Mat k k) (hB : B.IsHermitian)
    (hBG : B = 1 - 2 * (diag c * G * diag c)) (u t : ℝ) (hu : u ≠ 0) (ht : t ^ 2 = 1 - u ^ 2)
    (ht1 : -1 < t) (ht2 : t < 1) :
    formIndex (form (Matrix.fromBlocks (1 + (t : ℂ) • reflect A) (diag c) (diag c)ᴴ
        (1 - (t : ℂ) • B))) =
      k + formIndex (form
        (diag (fun i => z (c i)) - realScale t (diag (fun i => z (c i)) - 2 * G) -
          realScale (z u) (1 - realScale t (reflect A)))) := by
  let M := reflect A
  let C := diag c
  let CI := diag fun i => (c i)⁻¹
  let Z := diag fun i => z (c i)
  have hM : M.IsHermitian := reflect_herm A
  have hC : Cᴴ = C := diag_herm c
  have hsmul : ∀ (r : ℝ) (H : Mat k k), H.IsHermitian → ((r : ℂ) • H).IsHermitian := by
    intro r H hH
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, hH.eq]
    simp
  have hP : (1 + (t : ℂ) • M).IsHermitian := Matrix.isHermitian_one.add (hsmul t M hM)
  let PI : Mat k k := ((z u : ℝ) : ℂ) • (1 - (t : ℂ) • M)
  have hMM : M * M = 1 := reflect_sq A hA
  have hz : ((z u : ℝ) : ℂ) * (1 - (t : ℂ) ^ 2) = 1 := by
    have h : z u * (1 - t ^ 2) = 1 := by
      rw [ht, z]
      field_simp
      ring
    exact_mod_cast h
  have hq : (1 + (t : ℂ) • M) * (1 - (t : ℂ) • M) = (1 - (t : ℂ) ^ 2) • (1 : Mat k k) := by
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hMM, smul_smul]
    module
  have hq' : (1 - (t : ℂ) • M) * (1 + (t : ℂ) • M) = (1 - (t : ℂ) ^ 2) • (1 : Mat k k) := by
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hMM, smul_smul]
    module
  have hL : PI * (1 + (t : ℂ) • M) = 1 := by
    simp only [PI, Matrix.smul_mul, hq', smul_smul, hz, one_smul]
  have hR : (1 + (t : ℂ) • M) * PI = 1 := by
    simp only [PI, Matrix.mul_smul, hq, smul_smul, hz, one_smul]
  have hD : (1 - (t : ℂ) • B).IsHermitian := Matrix.isHermitian_one.sub (hsmul t B hB)
  rw [formIndex_blocks_elim _ PI C _ hP hD hL hR]
  have hposP : formIndex (form (1 + (t : ℂ) • M)) = k := by
    have h := (formIndex_eq_card_iff (form (1 + (t : ℂ) • M))).2 (fun x hx => by
      rw [form_add, form_one, form_smul, form_reflect]
      have h1 := nsq_pos hx
      have h2 := nsq_nonneg (Aᴴ *ᵥ x)
      have h3 := isometry_adjoint_le A hA x
      rcases le_total 0 t with h | h
      · nlinarith [mul_le_mul_of_nonneg_left h3 h]
      · nlinarith [mul_nonneg (neg_nonneg.2 h) h2])
    simpa using h
  rw [hposP]
  congr 1
  obtain ⟨hC1, hC2⟩ := diag_inv c hc
  have h := formIndex_congruence (1 - (t : ℂ) • B - Cᴴ * PI * C) CI C hC2 hC1
  rw [← h]
  congr 2
  have hCI : CIᴴ = CI := diag_herm _
  have hCC : CI * CI = Z := by
    simp only [CI, Z, diag_mul_diag]
    congr 1
    funext i
    rw [z, one_div, sq, mul_inv]
  have hCIC : CI * C = 1 := hC2
  have hCCI : C * CI = 1 := hC1
  have hBc : CI * B * CI = Z - 2 * G := by
    have h2 : C * G * C = (C * G) * C := rfl
    rw [hBG, two_mul, two_mul]
    change CI * (1 - (C * G * C + C * G * C)) * CI = Z - (G + G)
    have h3 : CI * (C * G * C) * CI = G := by
      simp only [Matrix.mul_assoc]
      rw [hCCI, Matrix.mul_one, ← Matrix.mul_assoc, hCIC, Matrix.one_mul]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, h3, Matrix.mul_one, hCC]
  have hPc : CI * (Cᴴ * PI * C) * CI = PI := by
    rw [hC]
    simp only [Matrix.mul_assoc]
    rw [hCCI, Matrix.mul_one, ← Matrix.mul_assoc, hCIC, Matrix.one_mul]
  rw [hCI, Matrix.mul_sub, Matrix.sub_mul, hPc, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    hCC, Matrix.mul_smul, Matrix.smul_mul, hBc]
  rfl
private theorem cos_gram_inverse {k : ℕ} (c : Fin k → ℝ) (hc : ∀ i, 1 - c i ^ 2 ≠ 0) :
    ∃ R : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ,
      Matrix.fromBlocks 1 (diag c) (diag c) 1 * R = 1 := by
  let E := diag fun i => (1 - c i ^ 2)⁻¹
  let F := diag fun i => -(c i * (1 - c i ^ 2)⁻¹)
  refine ⟨Matrix.fromBlocks E F F E, ?_⟩
  have h1 : E + diag c * F = 1 := by
    simp only [E, F, diag_mul_diag]
    rw [← diag_one]
    unfold diag
    rw [Matrix.diagonal_add]
    congr 1
    funext i
    rw [← Complex.ofReal_add]
    congr 1
    field_simp [hc i]
    ring
  have h2 : F + diag c * E = 0 := by
    simp only [E, F, diag_mul_diag]
    unfold diag
    rw [Matrix.diagonal_add, ← Matrix.diagonal_zero]
    congr 1
    funext i
    rw [← Complex.ofReal_add, neg_add_cancel, Complex.ofReal_zero]
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · rw [Matrix.one_mul, h1]
  · rw [Matrix.one_mul, h2]
  · rw [Matrix.one_mul, add_comm, h2]
  · rw [Matrix.one_mul, add_comm, h1]
private theorem formula2Counts : Formula2Counts := by
  intro d k p X Y A c Δ N hN hD hG hΔ hInv hSplit
  obtain ⟨_, hpk, _, hA, hPr, _, hc⟩ := hG
  obtain ⟨hX, hY, hXY, _, _, _⟩ := hPr
  have hA' : Aᴴ * A = 1 := hA
  have hX' : Xᴴ * X = 1 := hX
  have hY' : Yᴴ * Y = 1 := hY
  have hc0 : ∀ i, c i ≠ 0 := fun i => (hc i).1.ne'
  have hpk' : p ≤ k := hpk.le
  have hC : (diag c)ᴴ = diag c := diag_herm c
  have hYX : Yᴴ * X = diag c := by
    have h := congrArg Matrix.conjTranspose hXY
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hC] at h
  let M := reflect A
  let B := classPivot A c Δ
  have hM : M.IsHermitian := reflect_herm A
  have hMM : M * M = 1 := reflect_sq A hA'
  have hB : B.IsHermitian := classPivot_herm A c Δ hΔ
  obtain ⟨hBN, hNB⟩ := hInv
  change B * N = 1 at hBN
  change N * B = 1 at hNB
  obtain ⟨hMpos, hMneg⟩ := reflect_index A hA' hpk'
  change formIndex (form M) = k - p at hMpos
  change formIndex (form (-M)) = p at hMneg
  have hNpos : formIndex (form N) = k - p := by
    rw [← above_eigs_zero N hN]
    exact hSplit.1
  have hNneg : formIndex (form (-N)) = p := by
    rw [← above_neg_eigs_zero N hN]
    exact hSplit.2
  have hBpos : formIndex (form B) = k - p := by
    have h : form B = fun x => form N (B *ᵥ x) := by
      funext x
      rw [← form_sandwich, hB.eq, hBN, Matrix.one_mul]
    rw [h, ← hNpos]
    exact formIndex_comp_equiv (form N) (matrixEquiv B N hBN hNB)
  have hBneg : formIndex (form (-B)) = p := by
    have h : form (-B) = fun x => form (-N) (B *ᵥ x) := by
      funext x
      rw [← form_sandwich, hB.eq, Matrix.mul_neg, hBN, Matrix.neg_mul, Matrix.one_mul]
    rw [h, ← hNneg]
    exact formIndex_comp_equiv (form (-N)) (matrixEquiv B N hBN hNB)
  let W : Matrix (Fin d) (Fin k ⊕ Fin k) ℂ := Matrix.fromCols X Y
  let J : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ := Matrix.fromBlocks (-M) 0 0 B
  let JI : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ := Matrix.fromBlocks (-M) 0 0 N
  have hJ : J.IsHermitian := Matrix.IsHermitian.fromBlocks hM.neg (by simp) hB
  have hJ₁ : JI * J = 1 := by
    simp [J, JI, Matrix.fromBlocks_multiply, hMM, hNB]
  have hJ₂ : J * JI = 1 := by
    simp [J, JI, Matrix.fromBlocks_multiply, hMM, hBN]
  have hW : Wᴴ * W = Matrix.fromBlocks 1 (diag c) (diag c) 1 := by
    simp only [W, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
      Matrix.fromRows_mul_fromCols, hX', hY', hXY, hYX]
  have hWJW : W * JI * Wᴴ = -diff X Y M N := by
    simp only [W, JI, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
      Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows, Matrix.mul_zero, add_zero,
      zero_add, diff, Matrix.mul_neg, Matrix.neg_mul]
    abel
  have hposJ : formIndex (form (-J)) = k := by
    have h : -J = Matrix.fromBlocks M 0 0 (-B) := by
      simp [J, Matrix.fromBlocks_neg]
    rw [h, formIndex_blocks_diag M (-B) hM hB.neg, hMpos, hBneg]
    omega
  have hnegJ : formIndex (form J) = k := by
    rw [show J = Matrix.fromBlocks (-M) 0 0 B from rfl,
      formIndex_blocks_diag (-M) B hM.neg hB, hMneg, hBpos]
    omega
  refine ⟨?_, ?_, ?_⟩
  all_goals change (diff X Y M N).IsHermitian at hD
  · change above (eigs (diff X Y M N) hD) 0 = k
    rw [above_eigs_zero]
    have hinv := cos_gram_inverse c (fun i => by
      have h := hc i
      have : c i ^ 2 < 1 := by nlinarith [h.1, h.2]
      exact ne_of_gt (by linarith))
    obtain ⟨R, hR⟩ := hinv
    rw [← hW] at hR
    let K : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ := Matrix.fromBlocks M 0 0 (-N)
    have hK : diff X Y M N = (Wᴴ)ᴴ * K * Wᴴ := by
      rw [Matrix.conjTranspose_conjTranspose]
      simp only [W, K, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
        Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows, Matrix.mul_zero, add_zero,
        zero_add, diff, Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg]
    have h : form (diff X Y M N) = fun x => form K (Wᴴ.mulVecLin x) := by
      funext x
      rw [hK, form_sandwich]
      rfl
    rw [h, formIndex_comp_surj (form K) (form_at_zero K) Wᴴ.mulVecLin (W * R).mulVecLin
      (fun y => by
        change Wᴴ *ᵥ ((W * R) *ᵥ y) = y
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hR, Matrix.one_mulVec]),
      formIndex_blocks_diag M (-N) hM hN.neg, hMpos, hNneg]
    omega
  · change above ((eigs (diff X Y M N) hD).map Neg.neg) 0 = k
    rw [above_neg_eigs_zero]
    have hinv := cos_gram_inverse c (fun i => by
      have h := hc i
      have : c i ^ 2 < 1 := by nlinarith [h.1, h.2]
      exact ne_of_gt (by linarith))
    obtain ⟨R, hR⟩ := hinv
    rw [← hW] at hR
    let K : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ := Matrix.fromBlocks (-M) 0 0 N
    have hK : -diff X Y M N = (Wᴴ)ᴴ * K * Wᴴ := by
      rw [Matrix.conjTranspose_conjTranspose, ← hWJW]
    have h : form (-diff X Y M N) = fun x => form K (Wᴴ.mulVecLin x) := by
      funext x
      rw [hK, form_sandwich]
      rfl
    rw [h, formIndex_comp_surj (form K) (form_at_zero K) Wᴴ.mulVecLin (W * R).mulVecLin
      (fun y => by
        change Wᴴ *ᵥ ((W * R) *ᵥ y) = y
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hR, Matrix.one_mulVec]),
      formIndex_blocks_diag (-M) N hM.neg hN, hMneg, hNpos]
    omega
  · intro u hu0 hu1
    change above (eigs (diff X Y M N) hD) (sig u) = _ ∧
      above ((eigs (diff X Y M N) hD).map Neg.neg) (sig u) = _
    have hu2 : u ^ 2 < 1 := by nlinarith
    have hσ0 : 0 < sig u := Real.sqrt_pos.2 (by linarith)
    have hσ2 : sig u ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by linarith)
    have hσ1 : sig u < 1 := by nlinarith [pow_pos hu0 2]
    have hZ : ∀ u : ℝ, diag (fun i => z (c i)) - realScale (z u) 1 = shiftedZ c u := by
      intro u
      unfold shiftedZ diag realScale
      rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
      congr 1
      funext i
      rw [Complex.ofReal_sub]
    have hbl : ∀ t : ℝ, Wᴴ * W - (t : ℂ) • J =
        Matrix.fromBlocks (1 + (t : ℂ) • M) (diag c) (diag c)ᴴ (1 - (t : ℂ) • B) := by
      intro t
      rw [hW, hC, show J = Matrix.fromBlocks (-M) 0 0 B from rfl, Matrix.fromBlocks_smul,
        sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
      simp [sub_eq_add_neg]
    have hpv := fun t ht ht1 ht2 => pivot_count A hA' c hc0 (classKernel A c Δ) B hB rfl u t
      hu0.ne' ht ht1 ht2
    constructor
    · have h1 := bordered_count W (-J) (-JI) hJ.neg (by rw [neg_mul_neg, hJ₁])
        (by rw [neg_mul_neg, hJ₂]) (sig u) hσ0
      rw [neg_neg, hnegJ] at h1
      have h2 : (fun x => form (W * -JI * Wᴴ) x - sig u * nsq x) =
          fun x => 1 * form (diff X Y M N) x - sig u * nsq x := by
        funext x
        rw [Matrix.mul_neg, Matrix.neg_mul, hWJW, neg_neg, one_mul]
      rw [h2, ← above_eigs (diff X Y M N) hD] at h1
      have h3 : Wᴴ * W - ((sig u : ℝ) : ℂ) • (-J) = Wᴴ * W - ((-sig u : ℝ) : ℂ) • J := by
        rw [Complex.ofReal_neg, neg_smul, smul_neg]
      rw [h3, hbl, hpv (-sig u) (by rw [neg_sq, hσ2]) (by linarith) (by linarith)] at h1
      have h4 : diag (fun i => z (c i)) -
          realScale (-sig u) (diag (fun i => z (c i)) - 2 * classKernel A c Δ) -
          realScale (z u) (1 - realScale (-sig u) (reflect A)) = plusForm A c Δ u := by
        have h := normalized_plus_algebra (diag (fun i => z (c i))) (classKernel A c Δ)
          (projector A) (z u) (sig u)
        rw [hZ] at h
        change _ = plusForm A c Δ u at h
        rw [← h, show reflect A = 1 - 2 * projector A from rfl]
        simp only [realScale, Complex.ofReal_neg, neg_smul, sub_neg_eq_add]
      rw [h4] at h1
      omega
    · have h1 := bordered_count W J JI hJ hJ₁ hJ₂ (sig u) hσ0
      rw [hposJ] at h1
      have h2 : (fun x => form (W * JI * Wᴴ) x - sig u * nsq x) =
          fun x => (-1) * form (diff X Y M N) x - sig u * nsq x := by
        funext x
        rw [hWJW, form_neg, neg_one_mul]
      rw [h2, ← above_neg_eigs (diff X Y M N) hD] at h1
      rw [hbl, hpv (sig u) hσ2 (by linarith) hσ1] at h1
      have h4 : diag (fun i => z (c i)) -
          realScale (sig u) (diag (fun i => z (c i)) - 2 * classKernel A c Δ) -
          realScale (z u) (1 - realScale (sig u) (reflect A)) =
          (((2 * sig u : ℝ)) : ℂ) • minusForm A c Δ u := by
        have h := normalized_minus_algebra (diag (fun i => z (c i))) (classKernel A c Δ)
          (projector A) (z u) (sig u)
        rw [hZ] at h
        rw [show reflect A = 1 - 2 * projector A from rfl, h]
        have hco : ((2 * sig u : ℝ) : ℂ) * ((1 / lam u : ℝ) : ℂ) = ((1 - sig u : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]
          congr 1
          have h1 : (1 - sig u) ≠ 0 := by linarith
          rw [lam]
          field_simp
        unfold minusForm shiftedG realScale
        rw [smul_add, smul_smul, hco]
      rw [h4] at h1
      have h5 : form (((2 * sig u : ℝ) : ℂ) • minusForm A c Δ u) =
          fun x => (2 * sig u) * form (minusForm A c Δ u) x := funext fun x => form_smul _ _ _
      rw [h5, formIndex_scale _ (mul_pos two_pos hσ0)] at h1
      omega
end
end OMA.R_g_knyazev_argentati_sine_R1.Endpoint
end
section
namespace OMA.R_g_knyazev_argentati_sine_R1.Endpoint
open Matrix
open scoped ComplexOrder
private theorem z_le_z {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : z b ≤ z a := by
  unfold z
  exact one_div_le_one_div_of_le (pow_pos ha 2) (pow_le_pow_left₀ ha.le hab 2)
private theorem z_lt_z {a b : ℝ} (ha : 0 < a) (hab : a < b) : z b < z a := by
  unfold z
  exact one_div_lt_one_div_of_lt (pow_pos ha 2) (pow_lt_pow_left₀ hab ha.le two_ne_zero)
private theorem form_shiftedZ {k : ℕ} (c : Fin k → ℝ) (u : ℝ) (x : Fin k → ℂ) :
    form (shiftedZ c u) x = ∑ i, (z (c i) - z u) * ‖x i‖ ^ 2 :=
  form_diagonal (fun i => z (c i) - z u) x
private theorem form_shiftedG {k p : ℕ} (A : Mat k p) (c : Fin k → ℝ) (Δ : Fin k → Mat p p) (u : ℝ)
    (x : Fin k → ℂ) :
    form (shiftedG A c Δ u) x =
      (zHead c - z u) * nsq (Aᴴ *ᵥ x) - ∑ r, form (Δ r) (Aᴴ *ᵥ tailv r x) := by
  have hP : projector A = Aᴴᴴ * Aᴴ := by
    rw [projector, Matrix.conjTranspose_conjTranspose]
  rw [shiftedG, realScale, form_sub, form_smul, hP, form_gram, form_classKernel]
  ring
private theorem lemma2Coordinate : Lemma2Coordinate := by
  intro d k p X Y A c Δ hG hΔ u hu0 hu1
  obtain ⟨_, hpk, _, hA, _, hmono, hc⟩ := hG
  have hA' : Aᴴ * A = 1 := hA
  have hu2 : u ^ 2 < 1 := by nlinarith
  have hσ0 : 0 ≤ sig u := Real.sqrt_nonneg _
  have hσ1 : sig u < 1 := by
    have hσ2 : sig u ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by linarith)
    nlinarith [pow_pos hu0 2]
  have hcard : below c u = Fintype.card {i : Fin k // c i < u} := by
    rw [Fintype.card_subtype]
    rfl
  rw [hcard]
  apply formIndex_le_of_test (fun i : {i : Fin k // c i < u} => LinearMap.proj i.val)
  intro x hx
  have hx0 : ∀ i, c i < u → x i = 0 := fun i hi => hx ⟨i, hi⟩
  have hform : form (plusForm A c Δ u) x =
      (1 + sig u) * form (shiftedZ c u) x - (2 * sig u) * form (shiftedG A c Δ u) x := by
    rw [plusForm, form_sub, realScale, realScale, form_smul, form_smul]
  have hw : form (shiftedZ c u) x ≤ 0 := by
    rw [form_shiftedZ]
    refine Finset.sum_nonpos fun i _ => ?_
    by_cases hi : c i < u
    · simp [hx0 i hi]
    · exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 (z_le_z hu0 (not_lt.1 hi))) (sq_nonneg _)
  have hmain : form (shiftedZ c u) x ≤ form (shiftedG A c Δ u) x := by
    by_cases hS : (Finset.univ.filter fun i => u ≤ c i).Nonempty
    swap
    · have hx' : x = 0 := by
        funext i
        refine hx0 i (not_le.1 fun h => hS ⟨i, ?_⟩)
        simpa using h
      rw [hx', form_at_zero, form_at_zero]
    let m := (Finset.univ.filter fun i => u ≤ c i).min' hS
    have hm : u ≤ c m := (Finset.mem_filter.1 (Finset.min'_mem _ hS)).2
    have hlow : ∀ i, i < m → x i = 0 := by
      intro i hi
      refine hx0 i (not_le.1 fun h => ?_)
      exact (not_le.2 hi) (Finset.min'_le _ i (by simpa using h))
    have htail : ∀ r, r < m → tailv r x = x := by
      intro r hr
      funext i
      unfold tailv
      split
      · rfl
      · next h => exact (hlow i (lt_of_le_of_lt (not_lt.1 h) hr)).symm
    have hzm : z (c m) - z u ≤ 0 := sub_nonpos.2 (z_le_z hu0 hm)
    have hsum : ∑ r, (if r < m then gap c r else 0) = zHead c - z (c m) := by
      rw [z_eq_head_sub c m]
      ring
    have hw' : form (shiftedZ c u) x = (z (c m) - z u) * nsq x -
        ∑ r, (if r < m then 0 else gap c r * nsq (tailv r x)) := by
      have h1 : form (shiftedZ c u) x = ∑ i, z (c i) * ‖x i‖ ^ 2 - z u * nsq x := by
        rw [form_shiftedZ, nsq, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have h2 : ∑ r, gap c r * nsq (tailv r x) =
          (∑ r, (if r < m then gap c r else 0)) * nsq x +
            ∑ r, (if r < m then 0 else gap c r * nsq (tailv r x)) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hr : r < m
        · simp [hr, htail r hr]
        · simp [hr]
      rw [h1, form_zDiag, h2, hsum]
      ring
    have hΔsum : ∑ r, form (Δ r) (Aᴴ *ᵥ tailv r x) ≤
        (zHead c - z (c m)) * nsq (Aᴴ *ᵥ x) +
          ∑ r, (if r < m then 0 else gap c r * nsq (tailv r x)) := by
      rw [← hsum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun r _ => ?_
      by_cases hr : r < m
      · simp only [if_pos hr, htail r hr, add_zero]
        exact class_le_gap hΔ r _
      · simp only [if_neg hr, zero_mul, zero_add]
        have hg : 0 ≤ gap c r := by
          unfold gap
          split
          · next h =>
            exact sub_nonneg.2 (z_le_z (hc r).1
              (hmono.monotone (Fin.le_def.2 (Nat.le_succ _))))
          · exact le_rfl
        exact (class_le_gap hΔ r _).trans
          (mul_le_mul_of_nonneg_left (isometry_adjoint_le A hA' _) hg)
    have h3 := mul_le_mul_of_nonpos_left (isometry_adjoint_le A hA' x) hzm
    rw [form_shiftedG, hw']
    linarith
  rw [hform]
  nlinarith [mul_le_mul_of_nonneg_left hmain (show (0 : ℝ) ≤ 2 * sig u by linarith),
    mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ 1 - sig u by linarith) hw]
end OMA.R_g_knyazev_argentati_sine_R1.Endpoint
end
section
namespace OMA.R_g_knyazev_argentati_sine_R1.Endpoint
open Matrix
open scoped ComplexOrder
noncomputable section
private def rowStar {k p : ℕ} (A : Mat k p) (i : Fin k) : Fin p → ℂ := Aᴴ *ᵥ Pi.single i 1
private theorem rowStar_apply {k p : ℕ} (A : Mat k p) (i : Fin k) (j : Fin p) :
    rowStar A i j = star (A i j) := by
  simp [rowStar, Matrix.conjTranspose_apply]
private theorem herm_dot {p : ℕ} {W : Mat p p} (hW : W.IsHermitian) (a b : Fin p → ℂ) :
    star a ⬝ᵥ (W *ᵥ b) = star (star b ⬝ᵥ (W *ᵥ a)) := by
  rw [Matrix.star_dotProduct, Matrix.star_mulVec, hW.eq, Matrix.dotProduct_mulVec]
private theorem minimizeStep_identity {k p : ℕ} (A : Mat k p) (i : Fin k) {W : Mat p p}
    (hW : W.IsHermitian) (b : ℝ) (hd : b + form W (rowStar A i) ≠ 0) (v : Fin p → ℂ) (ξ : ℂ) :
    b * ‖ξ‖ ^ 2 + form W (v + ξ • rowStar A i) =
      (b + form W (rowStar A i)) *
        ‖ξ + (star (rowStar A i) ⬝ᵥ (W *ᵥ v)) / ((b + form W (rowStar A i) : ℝ) : ℂ)‖ ^ 2 +
      form (minimizeStep A i W b) v := by
  set α := rowStar A i with hα
  set β := star α ⬝ᵥ (W *ᵥ v) with hβ
  set d := b + form W α with hdd
  have hrow : ∀ w : Fin p → ℂ, oneRow A i *ᵥ w = fun _ => star α ⬝ᵥ w := by
    intro w
    funext t
    simp [oneRow, Matrix.mulVec, dotProduct, hα, rowStar_apply]
  have hcol : ∀ t : ℂ, (oneRow A i)ᴴ *ᵥ (fun _ => t) = t • α := by
    intro t
    funext j
    simp [oneRow, Matrix.mulVec, dotProduct, hα, rowStar_apply, Matrix.conjTranspose_apply,
      mul_comm]
  have hent : ((oneRow A i * W * (oneRow A i)ᴴ) 0 0).re = form W α := by
    have h : (oneRow A i * W * (oneRow A i)ᴴ) *ᵥ (fun _ => (1 : ℂ)) =
        fun _ => star α ⬝ᵥ (W *ᵥ α) := by
      rw [← Matrix.mulVec_mulVec, hcol, one_smul, ← Matrix.mulVec_mulVec, hrow]
    have h0 := congrFun h 0
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, mul_one] at h0
    rw [h0]
    rfl
  have hJ : form (minimizeStep A i W b) v = form W v - ‖β‖ ^ 2 / d := by
    have hv : (W * (oneRow A i)ᴴ * oneRow A i * W) *ᵥ v = β • (W *ᵥ α) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hrow, ← hβ,
        hcol, Matrix.mulVec_smul]
    have h2 : form (W * (oneRow A i)ᴴ * oneRow A i * W) v = ‖β‖ ^ 2 := by
      unfold form
      rw [hv, dotProduct_smul, smul_eq_mul, herm_dot hW v α, ← hβ, Complex.sq_norm,
        Complex.normSq_apply]
      simp [Complex.mul_re]
    unfold minimizeStep
    simp only
    rw [form_sub, realScale, form_smul, h2, hent, ← hdd]
    ring
  have hexp : form W (v + ξ • α) =
      form W v + 2 * (star ξ * β).re + ‖ξ‖ ^ 2 * form W α := by
    have h1 : star (v + ξ • α) ⬝ᵥ (W *ᵥ (v + ξ • α)) =
        star v ⬝ᵥ (W *ᵥ v) + ξ * (star v ⬝ᵥ (W *ᵥ α)) + star ξ * β +
          star ξ * ξ * (star α ⬝ᵥ (W *ᵥ α)) := by
      rw [star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
        dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, ← hβ]
      simp only [smul_eq_mul]
      ring
    unfold form
    rw [h1, herm_dot hW v α, ← hβ, K3.sp_star_mul]
    simp only [Complex.add_re, Complex.re_ofReal_mul]
    have h2 : (ξ * star β).re = (star ξ * β).re := by
      simp [Complex.mul_re]
    rw [h2]
    ring
  have hsq : d * ‖ξ + β / (d : ℂ)‖ ^ 2 =
      d * ‖ξ‖ ^ 2 + 2 * (star ξ * β).re + ‖β‖ ^ 2 / d := by
    simp only [Complex.sq_norm, Complex.normSq_add, Complex.normSq_div, Complex.normSq_ofReal]
    have h : (ξ * (starRingEnd ℂ) (β / (d : ℂ))).re = (star ξ * β).re / d := by
      rw [map_div₀, Complex.conj_ofReal, ← mul_div_assoc, Complex.div_ofReal_re]
      congr 1
      simp [Complex.mul_re]
    rw [h]
    field_simp
    ring
  rw [hJ, hexp, hsq, hdd]
  ring
private theorem minimizeStep_le {k p : ℕ} (A : Mat k p) (i : Fin k) {W : Mat p p} (hW : W.IsHermitian)
    {b : ℝ} (hd : 0 < b + form W (rowStar A i)) (v : Fin p → ℂ) (ξ : ℂ) :
    form (minimizeStep A i W b) v ≤ b * ‖ξ‖ ^ 2 + form W (v + ξ • rowStar A i) := by
  rw [minimizeStep_identity A i hW b hd.ne' v ξ]
  exact le_add_of_nonneg_left (mul_nonneg hd.le (sq_nonneg _))
private theorem minimizeStep_attain {k p : ℕ} (A : Mat k p) (i : Fin k) {W : Mat p p}
    (hW : W.IsHermitian) {b : ℝ} (hd : 0 < b + form W (rowStar A i)) (v : Fin p → ℂ) :
    ∃ ξ : ℂ, form (minimizeStep A i W b) v = b * ‖ξ‖ ^ 2 + form W (v + ξ • rowStar A i) := by
  refine ⟨-((star (rowStar A i) ⬝ᵥ (W *ᵥ v)) / ((b + form W (rowStar A i) : ℝ) : ℂ)), ?_⟩
  rw [minimizeStep_identity A i hW b hd.ne' v, neg_add_cancel, norm_zero]
  simp
private theorem spectralMin_data {p : ℕ} {Y : Mat p p} (hY : Y.IsHermitian) (g : ℝ) :
    ∃ U : Mat p p, ∃ e : Fin p → ℝ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ v, form Y v = ∑ j, e j * ‖(Uᴴ *ᵥ v) j‖ ^ 2) ∧
      (∀ v, form (spectralMin hY g) v = ∑ j, min (e j) g * ‖(Uᴴ *ᵥ v) j‖ ^ 2) ∧
      (∀ j, ∃ v, nsq v = 1 ∧ form Y v = e j) ∧ (spectralMin hY g).IsHermitian := by
  let U : Mat p p := hY.eigenvectorUnitary
  have h1 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hY.eigenvectorUnitary
  have h2 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hY.eigenvectorUnitary
  have h3 : Y = U * Matrix.diagonal (fun j => (hY.eigenvalues j : ℂ)) * Uᴴ :=
    hY.spectral_theorem.trans (Unitary.conjStarAlgAut_apply _ _)
  have h4 : spectralMin hY g =
      U * Matrix.diagonal (fun j => ((min (hY.eigenvalues j) g : ℝ) : ℂ)) * Uᴴ := rfl
  refine ⟨U, hY.eigenvalues, h1, h2, form_of_diag h3, form_of_diag h4, ?_, ?_⟩
  · intro j
    have hv : Uᴴ *ᵥ (U *ᵥ Pi.single j 1) = Pi.single j 1 := by
      rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
    have hn : ∀ w : Fin p → ℝ, ∑ t, w t * ‖(Pi.single j (1 : ℂ) : Fin p → ℂ) t‖ ^ 2 = w j := by
      intro w
      rw [Finset.sum_eq_single j]
      · simp
      · intro t _ ht
        simp [ht]
      · simp
    refine ⟨U *ᵥ Pi.single j 1, ?_, ?_⟩
    · rw [isometry_nsq U h1]
      have h := hn (fun _ => 1)
      simpa [nsq] using h
    · rw [form_of_diag h3, hv, hn]
  · rw [h4]
    refine Matrix.isHermitian_mul_mul_conjTranspose U ?_
    unfold Matrix.IsHermitian
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext j
    simp
private def tailGe {k : ℕ} (r : ℕ) (x : Fin k → ℂ) : Fin k → ℂ := fun j => if r ≤ j.val then x j else 0
private def Qf {k p : ℕ} (A : Mat k p) (Δ : Fin k → Mat p p) (b : Fin k → ℝ) (r : ℕ) (W : Mat p p)
    (x : Fin k → ℂ) : ℝ :=
  ∑ j, (if r ≤ j.val then b j * ‖x j‖ ^ 2 else 0) + form W (Aᴴ *ᵥ tailGe r x) -
    ∑ t : Fin k, (if r ≤ t.val then form (Δ t) (Aᴴ *ᵥ tailv t x) else 0)
private theorem Qf_mono {k p : ℕ} (A : Mat k p) (Δ : Fin k → Mat p p) (b : Fin k → ℝ) (r : ℕ)
    {W W' : Mat p p} (h : ∀ v, form W v ≤ form W' v) :
    formIndex (Qf A Δ b r W) ≤ formIndex (Qf A Δ b r W') := by
  apply formIndex_mono
  intro x
  unfold Qf
  linarith [h (Aᴴ *ᵥ tailGe r x)]
private theorem Qf_split {k p : ℕ} (A : Mat k p) (Δ : Fin k → Mat p p) (b : Fin k → ℝ) (i : Fin k)
    {W : Mat p p} (hW : W.IsHermitian) (hd : b i + form W (rowStar A i) ≠ 0) (x : Fin k → ℂ) :
    Qf A Δ b i.val W x =
      (b i + form W (rowStar A i)) *
        ‖x i + (star (rowStar A i) ⬝ᵥ (W *ᵥ (Aᴴ *ᵥ tailGe (i.val + 1) x))) /
          ((b i + form W (rowStar A i) : ℝ) : ℂ)‖ ^ 2 +
      Qf A Δ b (i.val + 1) (minimizeStep A i W (b i) - Δ i) x := by
  have hsplit : ∀ f : Fin k → ℝ, ∑ j, (if i.val ≤ j.val then f j else 0) =
      f i + ∑ j, (if i.val + 1 ≤ j.val then f j else 0) := by
    intro f
    have h : ∀ j : Fin k, (if i.val ≤ j.val then f j else 0) =
        (if j = i then f j else 0) + (if i.val + 1 ≤ j.val then f j else 0) := by
      intro j
      by_cases hj : j = i
      · subst hj
        simp
      · have hj' : j.val ≠ i.val := fun h => hj (Fin.ext h)
        have : (i.val ≤ j.val) = (i.val + 1 ≤ j.val) := propext (by omega)
        simp [hj, this]
    simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have htail : tailGe i.val x = tailGe (i.val + 1) x + x i • Pi.single i 1 := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp [tailGe]
    · have hj' : j.val ≠ i.val := fun h => hj (Fin.ext h)
      have : (i.val ≤ j.val) = (i.val + 1 ≤ j.val) := propext (by omega)
      simp [tailGe, hj, this]
  have hv : tailv i x = tailGe (i.val + 1) x := by
    funext j
    have : (i < j) = (i.val + 1 ≤ j.val) := propext (by rw [Fin.lt_def]; omega)
    simp only [tailv, tailGe, this]
  have h1 := minimizeStep_identity A i hW (b i) hd (Aᴴ *ᵥ tailGe (i.val + 1) x) (x i)
  unfold Qf
  rw [hsplit (fun j => b j * ‖x j‖ ^ 2), hsplit (fun t => form (Δ t) (Aᴴ *ᵥ tailv t x)),
    htail, Matrix.mulVec_add, Matrix.mulVec_smul, ← rowStar, hv, form_sub]
  linarith
private theorem formIndex_le_add_one {ι : Type*} [Fintype ι] {F G : (ι → ℂ) → ℝ}
    (φ : (ι → ℂ) →ₗ[ℂ] ℂ) (h : ∀ x, φ x = 0 → F x ≤ G x) : formIndex F ≤ formIndex G + 1 := by
  apply formIndex_le_of_dim
  intro S hS
  let ψ : S →ₗ[ℂ] ℂ := φ.comp S.subtype
  let K := LinearMap.ker ψ
  have hK := dim_le_formIndex (F := G) (K.map S.subtype) (by
    rintro _ ⟨y, hy, rfl⟩ hy0
    exact (hS y y.property hy0).trans_le (h y (LinearMap.mem_ker.1 hy)))
  rw [Submodule.finrank_map_subtype_eq] at hK
  have h1 := LinearMap.finrank_range_add_finrank_ker ψ
  have h2 : Module.finrank ℂ (LinearMap.range ψ) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range ψ)
  change Module.finrank ℂ (LinearMap.range ψ) + Module.finrank ℂ K = Module.finrank ℂ S at h1
  omega
private theorem Qf_elim_le {k p : ℕ} (A : Mat k p) (Δ : Fin k → Mat p p) (b : Fin k → ℝ) (i : Fin k)
    {W : Mat p p} (hW : W.IsHermitian) (hd : 0 < b i + form W (rowStar A i)) :
    formIndex (Qf A Δ b i.val W) ≤
      formIndex (Qf A Δ b (i.val + 1) (minimizeStep A i W (b i) - Δ i)) + 1 := by
  let T : (Fin k → ℂ) →ₗ[ℂ] (Fin k → ℂ) :=
    LinearMap.pi fun j => if i.val + 1 ≤ j.val then LinearMap.proj j else 0
  have hT : ∀ x, T x = tailGe (i.val + 1) x := by
    intro x
    funext j
    change (if i.val + 1 ≤ j.val then (LinearMap.proj j : (Fin k → ℂ) →ₗ[ℂ] ℂ) else 0) x =
      (if i.val + 1 ≤ j.val then x j else 0)
    split_ifs <;> rfl
  let β : (Fin k → ℂ) →ₗ[ℂ] ℂ :=
    (dotProductBilin ℂ ℂ (star (rowStar A i))).comp (W.mulVecLin.comp ((Aᴴ).mulVecLin.comp T))
  let φ : (Fin k → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj i +
    ((b i + form W (rowStar A i) : ℝ) : ℂ)⁻¹ • β
  apply formIndex_le_add_one φ
  intro x hx
  have h : x i + (star (rowStar A i) ⬝ᵥ (W *ᵥ (Aᴴ *ᵥ tailGe (i.val + 1) x))) /
      ((b i + form W (rowStar A i) : ℝ) : ℂ) = 0 := by
    rw [← hT, div_eq_inv_mul]
    exact hx
  rw [Qf_split A Δ b i hW hd.ne', h, norm_zero]
  simp
private theorem Qf_elim_ge {k p : ℕ} (A : Mat k p) (Δ : Fin k → Mat p p) (b : Fin k → ℝ) (i : Fin k)
    {W : Mat p p} (hW : W.IsHermitian) (hd : 0 < b i + form W (rowStar A i)) :
    formIndex (Qf A Δ b (i.val + 1) (minimizeStep A i W (b i) - Δ i)) + 1 ≤
      formIndex (Qf A Δ b i.val W) := by
  set W' := minimizeStep A i W (b i) - Δ i with hW'
  set d := b i + form W (rowStar A i) with hdd
  obtain ⟨S, hdim, hpos⟩ := formIndex_witness (Qf A Δ b (i.val + 1) W')
  let T : (Fin k → ℂ) →ₗ[ℂ] (Fin k → ℂ) :=
    LinearMap.pi fun j => if i.val + 1 ≤ j.val then LinearMap.proj j else 0
  have hT : ∀ x, T x = tailGe (i.val + 1) x := by
    intro x
    funext j
    change (if i.val + 1 ≤ j.val then (LinearMap.proj j : (Fin k → ℂ) →ₗ[ℂ] ℂ) else 0) x =
      (if i.val + 1 ≤ j.val then x j else 0)
    split_ifs <;> rfl
  have hTT : ∀ x : Fin k → ℂ, ∀ t : ℂ,
      tailGe (i.val + 1) (tailGe (i.val + 1) x + t • Pi.single i 1) = tailGe (i.val + 1) x := by
    intro x t
    funext j
    by_cases hj : i.val + 1 ≤ j.val
    · have hji : j ≠ i := fun h => by subst h; omega
      simp [tailGe, hj, hji]
    · simp [tailGe, hj]
  have hQT : ∀ x y : Fin k → ℂ, tailGe (i.val + 1) x = tailGe (i.val + 1) y →
      Qf A Δ b (i.val + 1) W' x = Qf A Δ b (i.val + 1) W' y := by
    intro x y h
    have hx : ∀ j : Fin k, i.val + 1 ≤ j.val → x j = y j := by
      intro j hj
      have := congrFun h j
      simpa [tailGe, hj] using this
    unfold Qf
    rw [h]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      split
      · next hj => rw [hx j hj]
      · rfl
    · refine Finset.sum_congr rfl fun t _ => ?_
      split
      · next ht =>
        have : tailv t x = tailv t y := by
          funext j
          unfold tailv
          split
          · next hj => exact hx j (by rw [Fin.lt_def] at hj; omega)
          · rfl
        rw [this]
      · rfl
  let β : (Fin k → ℂ) →ₗ[ℂ] ℂ :=
    (dotProductBilin ℂ ℂ (star (rowStar A i))).comp (W.mulVecLin.comp ((Aᴴ).mulVecLin.comp T))
  let lift : (Fin k → ℂ) →ₗ[ℂ] (Fin k → ℂ) :=
    T - LinearMap.smulRight ((d : ℂ)⁻¹ • β) (Pi.single i 1)
  let L : S × ℂ →ₗ[ℂ] (Fin k → ℂ) :=
    (lift.comp S.subtype).comp (LinearMap.fst ℂ S ℂ) +
      (LinearMap.smulRight LinearMap.id (Pi.single i 1 : Fin k → ℂ)).comp (LinearMap.snd ℂ S ℂ)
  have hL : ∀ v : S × ℂ, L v = tailGe (i.val + 1) (v.1 : Fin k → ℂ) +
      (v.2 - (d : ℂ)⁻¹ * β v.1) • Pi.single i 1 := by
    intro v
    change (T v.1 - ((d : ℂ)⁻¹ * β v.1) • Pi.single i 1) + v.2 • Pi.single i 1 = _
    rw [hT, sub_smul]
    abel
  have hLt : ∀ v, tailGe (i.val + 1) (L v) = tailGe (i.val + 1) (v.1 : Fin k → ℂ) := by
    intro v
    rw [hL, hTT]
  have hval : ∀ v, Qf A Δ b i.val W (L v) =
      d * ‖v.2‖ ^ 2 + Qf A Δ b (i.val + 1) W' v.1 := by
    intro v
    have hLi : L v i = v.2 - (d : ℂ)⁻¹ * β v.1 := by
      rw [hL]
      have : ¬ i.val + 1 ≤ i.val := by omega
      simp [tailGe, this]
    have hβ : star (rowStar A i) ⬝ᵥ (W *ᵥ (Aᴴ *ᵥ tailGe (i.val + 1) (L v))) = β v.1 := by
      rw [hLt, ← hT]
      rfl
    rw [Qf_split A Δ b i hW hd.ne', ← hdd, ← hW', hLi, hβ, hQT _ _ (hLt v)]
    congr 3
    rw [div_eq_inv_mul, sub_add_cancel]
  have hzero : ∀ s : S, tailGe (i.val + 1) (s : Fin k → ℂ) = 0 → s = 0 := by
    intro s hs
    by_contra hs0
    have h := hpos s s.property (fun h => hs0 (Subtype.ext h))
    have h0 : tailGe (i.val + 1) (0 : Fin k → ℂ) = 0 := by
      funext j
      simp [tailGe]
    rw [hQT _ 0 (hs.trans h0.symm)] at h
    simp [Qf, tailGe, tailv, form, Matrix.mulVec, dotProduct] at h
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 : v.1 = 0 := by
      apply hzero
      rw [← hLt, hv]
      funext j
      simp [tailGe]
    have h2 : v.2 = 0 := by
      have h := congrFun (hL v) i
      rw [hv, h1] at h
      have : ¬ i.val + 1 ≤ i.val := by omega
      simpa [tailGe, this] using h.symm
    exact Prod.ext h1 h2
  have h := dim_le_formIndex (F := Qf A Δ b i.val W) (LinearMap.range L) (by
    rintro _ ⟨v, rfl⟩ hv
    rw [hval]
    by_cases hs : v.1 = 0
    · have ht : v.2 ≠ 0 := by
        intro ht
        apply hv
        have : v = 0 := Prod.ext hs ht
        rw [this, map_zero]
      have h0 : Qf A Δ b (i.val + 1) W' (v.1 : Fin k → ℂ) = 0 := by
        rw [hs]
        simp [Qf, tailGe, tailv, form, Matrix.mulVec, dotProduct]
      rw [h0, add_zero]
      exact mul_pos hd (pow_pos (norm_pos_iff.2 ht) 2)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hd.le (sq_nonneg _))
        (hpos v.1 v.1.property (fun h => hs (Subtype.ext h))))
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, hdim, Module.finrank_self] at h
  exact h
private theorem Qf_nonpos {k p : ℕ} (A : Mat k p) (Δ : Fin k → Mat p p) (hΔ : ∀ t, (Δ t).PosSemidef)
    (b : Fin k → ℝ) (r : ℕ) {W : Mat p p} (hb : ∀ j : Fin k, r ≤ j.val → b j ≤ 0)
    (hW : ∀ v, form W v ≤ 0) : formIndex (Qf A Δ b r W) = 0 := by
  apply Nat.le_zero.1
  have h := formIndex_le_of_test (F := Qf A Δ b r W) (η := Empty) (fun e => e.elim) (fun x _ => by
    unfold Qf
    have h1 : ∑ j : Fin k, (if r ≤ j.val then b j * ‖x j‖ ^ 2 else 0) ≤ 0 := by
      refine Finset.sum_nonpos fun j _ => ?_
      split
      · next hj => exact mul_nonpos_of_nonpos_of_nonneg (hb j hj) (sq_nonneg _)
      · exact le_rfl
    have h2 : 0 ≤ ∑ t : Fin k, (if r ≤ t.val then form (Δ t) (Aᴴ *ᵥ tailv t x) else 0) := by
      refine Finset.sum_nonneg fun t _ => ?_
      split
      · exact form_psd (hΔ t) _
      · exact le_rfl
    linarith [hW (Aᴴ *ᵥ tailGe r x)])
  simpa using h
private theorem Qf_inactive {k p : ℕ} (A : Mat k p) (Δ : Fin k → Mat p p) (b : Fin k → ℝ) (r : ℕ)
    (hΔ : ∀ t : Fin k, r ≤ t.val → Δ t = 0) :
    formIndex (Qf A Δ b r 0) =
      (Finset.univ.filter fun j : Fin k => r ≤ j.val ∧ 0 < b j).card := by
  have h : Qf A Δ b r 0 = fun x => ∑ j, (if r ≤ j.val then b j else 0) * ‖x j‖ ^ 2 := by
    funext x
    unfold Qf
    have h0 : ∑ t : Fin k, (if r ≤ t.val then form (Δ t) (Aᴴ *ᵥ tailv t x) else 0) = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      split
      · next ht => rw [hΔ t ht, form_zero]
      · rfl
    rw [h0, form_zero, add_zero, sub_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    split <;> simp
  rw [h, formIndex_diag_sum, Fintype.card_subtype]
  congr 1
  refine Finset.filter_congr fun j _ => ?_
  by_cases hj : r ≤ j.val <;> simp [hj]
private theorem lam_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : 0 < lam u ∧ sig u < 1 ∧ 0 < sig u := by
  have hu2 : u ^ 2 < 1 := by nlinarith
  have hσ0 : 0 < sig u := Real.sqrt_pos.2 (by linarith)
  have hσ2 : sig u ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by linarith)
  have hσ1 : sig u < 1 := by nlinarith [pow_pos hu0 2]
  exact ⟨div_pos (mul_pos two_pos hσ0) (by linarith), hσ1, hσ0⟩
private theorem lam_anti {u v : ℝ} (hu0 : 0 < u) (huv : u ≤ v) (hv1 : v < 1) : lam v ≤ lam u := by
  have hu1 : u < 1 := lt_of_le_of_lt huv hv1
  have h1 := lam_pos hu0 hu1
  have h2 := lam_pos (hu0.trans_le huv) hv1
  have hs : sig v ≤ sig u := Real.sqrt_le_sqrt (by nlinarith)
  unfold lam
  rw [div_le_div_iff₀ (by linarith [h2.2.1]) (by linarith [h1.2.1])]
  nlinarith
private theorem lemma3OneCrossing : Lemma3OneCrossing := by
  intro d k p X Y A c uStar Δ V hG hhead hs0 hs1 hΔ hRec u hu0 hu1
  obtain ⟨hp1, hpk, _, _, _, hmono, hc⟩ := hG
  obtain ⟨hR0, hRoff, _, hRstep⟩ := hRec
  have hk : 0 < k := by omega
  set s := z u with hs
  set s' := z uStar with hs'
  have hΔp : ∀ t, (Δ t).PosSemidef := fun t => (hΔ t).1
  have hzanti : ∀ i j : Fin k, i ≤ j → z (c j) ≤ z (c i) := fun i j h =>
    z_le_z (hc i).1 (hmono.monotone h)
  rw [zHead_eq c hk] at hhead
  have hstate : ∀ n (hn : n < k), (V ⟨n, hn⟩).IsHermitian ∧
      (∀ v, 0 ≤ form (V ⟨n, hn⟩) v) ∧
      (s' < z (c ⟨n, hn⟩) → ∀ v, form (V ⟨n, hn⟩) v ≤ (z (c ⟨n, hn⟩) - s') * nsq v) := by
    intro n
    induction n with
    | zero =>
      intro hn
      have h0 := hR0 ⟨0, hn⟩ rfl
      have hf : ∀ v, form (V ⟨0, hn⟩) v = (z (c ⟨0, hn⟩) - s') * nsq v := by
        intro v
        rw [h0, realScale, form_smul, form_one]
      refine ⟨?_, ?_, fun _ v => (hf v).le⟩
      · rw [h0]
        unfold realScale Matrix.IsHermitian
        rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
        simp
      · intro v
        rw [hf]
        exact mul_nonneg (sub_nonneg.2 hhead) (nsq_nonneg v)
    | succ n ih =>
      intro hn
      have hn' : n < k := by omega
      obtain ⟨hVh, hV0, hVle⟩ := ih hn'
      set i : Fin k := ⟨n, hn'⟩ with hi
      set next : Fin k := ⟨n + 1, hn⟩ with hnx
      have hle : z (c next) ≤ z (c i) := hzanti i next (Fin.le_def.2 (Nat.le_succ _))
      by_cases ha : s' < z (c i)
      swap
      · have hz : z (c next) ≤ s' := hle.trans (not_lt.1 ha)
        rw [(hRoff next hz).1]
        refine ⟨by simp [Matrix.IsHermitian], fun v => by rw [form_zero],
          fun h => absurd h (not_lt.2 hz)⟩
      obtain ⟨⟨hY, hD⟩, hVn⟩ := hRstep i hn ha
      change V next = _ at hVn
      change Δ i = if s' < z (c next) then spectralMin hY (gap c i) else _ at hD
      set Yi := minimizeStep A i (V i) ((z (c i) - s') / lam uStar) with hYi
      have hb : 0 < (z (c i) - s') / lam uStar :=
        div_pos (sub_pos.2 ha) (lam_pos hs0 hs1).1
      have hd : 0 < (z (c i) - s') / lam uStar + form (V i) (rowStar A i) :=
        add_pos_of_pos_of_nonneg hb (hV0 _)
      have hY0 : ∀ v, 0 ≤ form Yi v := by
        intro v
        obtain ⟨ξ, hξ⟩ := minimizeStep_attain A i hVh hd v
        rw [hYi, hξ]
        exact add_nonneg (mul_nonneg hb.le (sq_nonneg _)) (hV0 _)
      have hYV : ∀ v, form Yi v ≤ form (V i) v := by
        intro v
        simpa using minimizeStep_le A i hVh hd v 0
      by_cases hnext : s' < z (c next)
      swap
      · have : V next = 0 := by rw [hVn, hD, if_neg hnext, sub_self]
        rw [this]
        refine ⟨by simp [Matrix.IsHermitian], fun v => by rw [form_zero], fun h => absurd h hnext⟩
      rw [if_pos hnext] at hD
      obtain ⟨U, e, hU1, hU2, hfY, hfm, hev, hmH⟩ := spectralMin_data hY (gap c i)
      have hg : gap c i = z (c i) - z (c next) := by
        rw [gap, dif_pos (show i.val + 1 < k from hn)]
      have hf : ∀ v, form (V next) v =
          ∑ j, (e j - min (e j) (gap c i)) * ‖(Uᴴ *ᵥ v) j‖ ^ 2 := by
        intro v
        rw [hVn, hD, form_sub, hfY, hfm, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      refine ⟨by rw [hVn, hD]; exact hY.sub hmH, ?_, ?_⟩
      · intro v
        rw [hf]
        exact Finset.sum_nonneg fun j _ =>
          mul_nonneg (sub_nonneg.2 (min_le_left _ _)) (sq_nonneg _)
      · intro _ v
        have hn2 : nsq v = ∑ j, ‖(Uᴴ *ᵥ v) j‖ ^ 2 :=
          (isometry_nsq Uᴴ (by rw [Matrix.conjTranspose_conjTranspose]; exact hU2) v).symm
        rw [hf, hn2, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have he : e j ≤ z (c i) - s' := by
          obtain ⟨w, hw1, hw2⟩ := hev j
          have h := (hYV w).trans (hVle ha w)
          rwa [hw2, hw1, mul_one] at h
        rcases le_total (e j) (gap c i) with h | h
        · rw [min_eq_left h]
          linarith
        · rw [min_eq_right h, hg]
          linarith
  set b : Fin k → ℝ := fun j => (z (c j) - s) / lam u with hbdef
  have hlam := (lam_pos hu0 hu1).1
  have hF : form (minusForm A c Δ u) = Qf A Δ b 0 (realScale (z (c ⟨0, hk⟩) - s) 1) := by
    funext x
    have ht : tailGe 0 x = x := by
      funext j
      simp [tailGe]
    have h1 : ∑ j, b j * ‖x j‖ ^ 2 = 1 / lam u * form (shiftedZ c u) x := by
      rw [form_shiftedZ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hbdef, ← hs]
      ring
    unfold Qf
    simp only [zero_le, if_true, ht]
    rw [h1, minusForm, form_add, realScale, realScale, form_smul, form_smul, form_one,
      form_shiftedG, zHead_eq c hk, ← hs]
    ring
  have hbelow : below c u = (Finset.univ.filter fun j : Fin k => s < z (c j)).card := by
    unfold below
    congr 1
    refine Finset.filter_congr fun j _ => ?_
    constructor
    · intro h
      exact z_lt_z (hc j).1 h
    · intro h
      by_contra! h'
      exact (not_le.2 h) (z_le_z hu0 h')
  have hbpos : ∀ j, 0 < b j ↔ s < z (c j) := by
    intro j
    rw [hbdef]
    exact (div_pos_iff_of_pos_right hlam).trans sub_pos
  have hsm : ∀ (t : ℝ) (v : Fin p → ℂ), form (realScale t (1 : Mat p p)) v = t * nsq v := by
    intro t v
    rw [realScale, form_smul, form_one]
  have hsmH : ∀ (t : ℝ) (W : Mat p p), W.IsHermitian → (realScale t W).IsHermitian := by
    intro t W hW
    unfold realScale Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, hW.eq]
    simp
  constructor
  ·
    intro hlt
    have hss : s' < s := z_lt_z hu0 hlt
    have hll : lam uStar ≤ lam u := lam_anti hu0 hlt.le hs1
    have hlam' := (lam_pos hs0 hs1).1
    by_cases hall : ∀ j : Fin k, s < z (c j)
    · rw [hbelow, Finset.filter_true_of_mem (fun j _ => hall j), Finset.card_univ]
      exact formIndex_le_card _
    have hS : (Finset.univ.filter fun j : Fin k => z (c j) ≤ s).Nonempty := by
      obtain ⟨j, hj⟩ := not_forall.1 hall
      exact ⟨j, by simpa using not_lt.1 hj⟩
    set m := (Finset.univ.filter fun j : Fin k => z (c j) ≤ s).min' hS with hm
    have hzm : z (c m) ≤ s := (Finset.mem_filter.1 (Finset.min'_mem _ hS)).2
    have hbefore : ∀ j, j < m → s < z (c j) := by
      intro j hj
      by_contra! h
      exact (not_le.2 hj) (Finset.min'_le _ j (by simpa using h))
    have hafter : ∀ j : Fin k, m.val ≤ j.val → b j ≤ 0 := by
      intro j hj
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 ((hzanti m j (Fin.le_def.2 hj)).trans hzm)) hlam.le
    have hbm : below c u = m.val := by
      rw [hbelow]
      have : (Finset.univ.filter fun j : Fin k => s < z (c j)) = Finset.Iio m := by
        ext j
        rw [Finset.mem_filter, Finset.mem_Iio]
        constructor
        · rintro ⟨_, h⟩
          by_contra hj
          exact (not_le.2 h) ((hzanti m j (not_lt.1 hj)).trans hzm)
        · intro h
          exact ⟨Finset.mem_univ _, hbefore j h⟩
      rw [this, Fin.card_Iio]
    rw [hbm, hF]
    by_cases hm0 : m.val = 0
    · have hm' : m = ⟨0, hk⟩ := Fin.ext hm0
      rw [hm0]
      refine (Qf_nonpos A Δ hΔp b 0 (fun j _ => hafter j (by omega)) (fun v => ?_)).le
      rw [hsm]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hm' ▸ hzm)) (nsq_nonneg v)
    set ρ : Fin k → ℝ := fun j => (z (c j) - s) / (z (c j) - s') with hρ
    set F0 := formIndex (Qf A Δ b 0 (realScale (z (c ⟨0, hk⟩) - s) 1)) with hF0
    have hstep : ∀ n (hn : n < k), n < m.val →
        F0 ≤ n + formIndex (Qf A Δ b n (realScale (ρ ⟨n, hn⟩) (V ⟨n, hn⟩))) →
        ∃ (hn1 : n + 1 < k) (W : Mat p p),
          F0 ≤ n + 1 + formIndex (Qf A Δ b (n + 1) W) ∧
          (n + 1 < m.val → W = realScale (ρ ⟨n + 1, hn1⟩) (V ⟨n + 1, hn1⟩) ∨
            ∀ v, form W v ≤ form (realScale (ρ ⟨n + 1, hn1⟩) (V ⟨n + 1, hn1⟩)) v) ∧
          (m.val ≤ n + 1 → ∀ v, form W v ≤ 0) := by
      intro n hn hnm hprev
      have hn1 : n + 1 < k := lt_of_le_of_lt hnm m.isLt
      set i : Fin k := ⟨n, hn⟩ with hi
      set next : Fin k := ⟨n + 1, hn1⟩ with hnx
      have hzi : s < z (c i) := hbefore i (Fin.lt_def.2 hnm)
      have ha : s' < z (c i) := hss.trans hzi
      have hh : 0 < z (c i) - s' := sub_pos.2 ha
      have hρ0 : 0 < ρ i := div_pos (sub_pos.2 hzi) hh
      have hρ1 : ρ i ≤ 1 := (div_le_one hh).2 (by linarith)
      have hρh : ρ i * (z (c i) - s') = z (c i) - s := div_mul_cancel₀ _ hh.ne'
      obtain ⟨hVh, hV0, hVle⟩ := hstate n hn
      rw [← hi] at hVh hV0 hVle
      set bs := (z (c i) - s') / lam uStar with hbs
      have hbs0 : 0 < bs := div_pos hh hlam'
      have hbi : 0 < b i := (hbpos i).2 hzi
      have hbρ : b i ≤ ρ i * bs := by
        rw [hbs, ← mul_div_assoc, hρh]
        exact div_le_div_of_nonneg_left (sub_pos.2 hzi).le hlam' hll
      set W := realScale (ρ i) (V i) with hW
      have hWh : W.IsHermitian := hsmH _ _ hVh
      have hWf : ∀ v, form W v = ρ i * form (V i) v := fun v => by
        rw [hW, realScale, form_smul]
      have hW0 : ∀ v, 0 ≤ form W v := fun v => by
        rw [hWf]
        exact mul_nonneg hρ0.le (hV0 v)
      have hd : 0 < b i + form W (rowStar A i) := add_pos_of_pos_of_nonneg hbi (hW0 _)
      have hds : 0 < bs + form (V i) (rowStar A i) := add_pos_of_pos_of_nonneg hbs0 (hV0 _)
      set Yi := minimizeStep A i (V i) bs with hYi
      have hJ : ∀ v, form (minimizeStep A i W (b i)) v ≤ ρ i * form Yi v := by
        intro v
        obtain ⟨ξ, hξ⟩ := minimizeStep_attain A i hVh hds v
        refine (minimizeStep_le A i hWh hd v ξ).trans ?_
        rw [hYi, hξ, hWf, mul_add, ← mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_right hbρ (sq_nonneg _)) le_rfl
      have hY0 : ∀ v, 0 ≤ form Yi v := by
        intro v
        obtain ⟨ξ, hξ⟩ := minimizeStep_attain A i hVh hds v
        rw [hYi, hξ]
        exact add_nonneg (mul_nonneg hbs0.le (sq_nonneg _)) (hV0 _)
      have hYV : ∀ v, form Yi v ≤ form (V i) v := by
        intro v
        simpa using minimizeStep_le A i hVh hds v 0
      obtain ⟨⟨hY, hD⟩, hVn⟩ := hRstep i hn1 ha
      change V next = _ at hVn
      change Δ i = if s' < z (c next) then spectralMin hY (gap c i) else _ at hD
      change Δ i = if s' < z (c next) then spectralMin hY (gap c i) else Yi at hD
      change V next = Yi - Δ i at hVn
      refine ⟨hn1, minimizeStep A i W (b i) - Δ i, ?_, ?_, ?_⟩
      · have h := Qf_elim_le A Δ b i hWh hd
        change formIndex (Qf A Δ b n W) ≤
          formIndex (Qf A Δ b (n + 1) (minimizeStep A i W (b i) - Δ i)) + 1 at h
        omega
      all_goals
        obtain ⟨U, e, hU1, hU2, hfY, hfm, hev, hmH⟩ := spectralMin_data hY (gap c i)
        have hg : gap c i = z (c i) - z (c next) := by
          rw [gap, dif_pos (show i.val + 1 < k from hn1)]
        have he : ∀ j, 0 ≤ e j ∧ e j ≤ z (c i) - s' := by
          intro j
          obtain ⟨w, hw1, hw2⟩ := hev j
          have h1 := hY0 w
          have h2 := (hYV w).trans (hVle ha w)
          change form Yi w = e j at hw2
          rw [hw2] at h1 h2
          rw [hw1, mul_one] at h2
          exact ⟨h1, h2⟩
      · intro hlt'
        right
        intro v
        have hzn : s < z (c next) := hbefore next (Fin.lt_def.2 hlt')
        have hna : s' < z (c next) := hss.trans hzn
        rw [if_pos hna] at hD
        have hhn : 0 < z (c next) - s' := sub_pos.2 hna
        have key : ρ i * form Yi v - form (Δ i) v ≤ ρ next * form (V next) v := by
          rw [hVn, form_sub, hD]
          change ρ i * form Yi v - _ ≤ ρ next * (form Yi v - _)
          have hfY' : form Yi v = ∑ j, e j * ‖(Uᴴ *ᵥ v) j‖ ^ 2 := hfY v
          rw [hfY', hfm, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
            Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          have hsq := sq_nonneg ‖(Uᴴ *ᵥ v) j‖
          have hscalar : ρ i * e j - min (e j) (gap c i) ≤
              ρ next * (e j - min (e j) (gap c i)) := by
            have hρn : 0 ≤ ρ next := (div_pos (sub_pos.2 hzn) hhn).le
            rcases le_total (e j) (gap c i) with h | h
            · rw [min_eq_left h, sub_self, mul_zero]
              have := mul_le_mul_of_nonneg_right hρ1 (he j).1
              linarith
            · rw [min_eq_right h]
              have hgap : 0 ≤ gap c i := by
                rw [hg]
                exact sub_nonneg.2 (hzanti i next (Fin.le_def.2 (Nat.le_succ _)))
              have hid : ρ next * (e j - gap c i) - (ρ i * e j - gap c i) =
                  (s - s') * gap c i * ((z (c i) - s') - e j) /
                    ((z (c i) - s') * (z (c next) - s')) := by
                have h1 := hh.ne'
                have h2 := hhn.ne'
                simp only [hρ, hg]
                field_simp
                ring
              have hnn : 0 ≤ (s - s') * gap c i * ((z (c i) - s') - e j) /
                    ((z (c i) - s') * (z (c next) - s')) :=
                div_nonneg (mul_nonneg (mul_nonneg (sub_pos.2 hss).le hgap)
                  (sub_nonneg.2 (he j).2)) (mul_pos hh hhn).le
              linarith
          nlinarith [mul_le_mul_of_nonneg_right hscalar hsq]
        change form (minimizeStep A i W (b i) - Δ i) v ≤ form (realScale (ρ next) (V next)) v
        rw [form_sub, realScale, form_smul]
        linarith [hJ v]
      · intro hge v
        have hnm' : next = m := Fin.ext (by
          change n + 1 = m.val
          omega)
        have hzn : z (c next) ≤ s := hnm' ▸ hzm
        have key : ρ i * form Yi v ≤ form (Δ i) v := by
          by_cases hna : s' < z (c next)
          · rw [if_pos hna] at hD
            have hfY' : form Yi v = ∑ j, e j * ‖(Uᴴ *ᵥ v) j‖ ^ 2 := hfY v
            rw [hD, hfY', hfm, Finset.mul_sum]
            refine Finset.sum_le_sum fun j _ => ?_
            have hscalar : ρ i * e j ≤ min (e j) (gap c i) := by
              refine le_min (by simpa using mul_le_mul_of_nonneg_right hρ1 (he j).1) ?_
              have h1 := mul_le_mul_of_nonneg_left (he j).2 hρ0.le
              rw [hρh] at h1
              rw [hg]
              linarith
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hscalar (sq_nonneg _)
          · rw [if_neg hna] at hD
            rw [hD]
            simpa using mul_le_mul_of_nonneg_right hρ1 (hY0 v)
        rw [form_sub]
        linarith [hJ v]
    have hchain : ∀ n (hn : n < k), n < m.val →
        F0 ≤ n + formIndex (Qf A Δ b n (realScale (ρ ⟨n, hn⟩) (V ⟨n, hn⟩))) := by
      intro n
      induction n with
      | zero =>
        intro hn _
        have ha : s' < z (c ⟨0, hk⟩) := hss.trans (hbefore _ (Fin.lt_def.2 (Nat.pos_of_ne_zero hm0)))
        have h : realScale (ρ ⟨0, hn⟩) (V ⟨0, hn⟩) = realScale (z (c ⟨0, hk⟩) - s) 1 := by
          rw [hR0 ⟨0, hn⟩ rfl]
          unfold realScale
          rw [smul_smul, ← Complex.ofReal_mul]
          congr 2
          exact div_mul_cancel₀ _ (sub_pos.2 ha).ne'
        rw [h, zero_add]
      | succ n ih =>
        intro hn hlt'
        have hn' : n < k := by omega
        obtain ⟨hn1, W, h1, h2, _⟩ := hstep n hn' (by omega) (ih hn' (by omega))
        refine h1.trans (Nat.add_le_add_left ?_ _)
        rcases h2 hlt' with h | h
        · rw [h]
        · exact Qf_mono A Δ b _ h
    have hlast : m.val - 1 < k := lt_of_le_of_lt (Nat.sub_le _ _) m.isLt
    obtain ⟨_, W, h1, _, h3⟩ := hstep (m.val - 1) hlast (by omega)
      (hchain (m.val - 1) hlast (by omega))
    have hm1 : m.val - 1 + 1 = m.val := by omega
    rw [hm1, Qf_nonpos A Δ hΔp b m.val hafter (h3 (by omega)), add_zero] at h1
    exact h1
  ·
    intro hlt
    have hss : s < s' := z_lt_z hs0 hlt
    have hll : lam u ≤ lam uStar := lam_anti hs0 hlt.le hu1
    have hlam' := (lam_pos hs0 hs1).1
    have hcount : ∀ r, r ≤ k → ∀ (hr : r < k),
        (Finset.univ.filter fun j : Fin k => r ≤ j.val ∧ s < z (c j)).card ≤
          formIndex (Qf A Δ b r (V ⟨r, hr⟩)) := by
      intro r hrk
      induction hrk using Nat.decreasingInduction with
      | self => intro hr; exact absurd hr (lt_irrefl _)
      | of_succ r hr' ih =>
        intro hr
        set i : Fin k := ⟨r, hr⟩ with hi
        by_cases ha : s' < z (c i)
        swap
        · have hz : ∀ t : Fin k, r ≤ t.val → z (c t) ≤ s' := fun t ht =>
            (hzanti i t (Fin.le_def.2 ht)).trans (not_lt.1 ha)
          rw [(hRoff i (not_lt.1 ha)).1,
            Qf_inactive A Δ b r (fun t ht => (hRoff t (hz t ht)).2)]
          refine le_of_eq (congrArg _ (Finset.filter_congr fun j _ => ?_))
          rw [hbpos]
        obtain ⟨hVh, hV0, _⟩ := hstate r hr
        rw [← hi] at hVh hV0
        have hbi : 0 < b i := (hbpos i).2 (hss.trans ha)
        have hd : 0 < b i + form (V i) (rowStar A i) := add_pos_of_pos_of_nonneg hbi (hV0 _)
        have helim := Qf_elim_ge A Δ b i hVh hd
        change formIndex (Qf A Δ b (r + 1) (minimizeStep A i (V i) (b i) - Δ i)) + 1 ≤
          formIndex (Qf A Δ b r (V i)) at helim
        have hsub : (Finset.univ.filter fun j : Fin k => r ≤ j.val ∧ s < z (c j)).card ≤
            (Finset.univ.filter fun j : Fin k => r + 1 ≤ j.val ∧ s < z (c j)).card + 1 := by
          refine (Finset.card_le_card (t := insert i
            (Finset.univ.filter fun j : Fin k => r + 1 ≤ j.val ∧ s < z (c j))) ?_).trans
            (Finset.card_insert_le _ _)
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hj ⊢
          by_cases hji : j = i
          · exact Or.inl hji
          · have : j.val ≠ r := fun h => hji (Fin.ext h)
            exact Or.inr ⟨by omega, hj.2⟩
        refine hsub.trans (le_trans (Nat.add_le_add_right ?_ 1) helim)
        by_cases hn1 : r + 1 < k
        swap
        · have : (Finset.univ.filter fun j : Fin k => r + 1 ≤ j.val ∧ s < z (c j)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro j _ h
            have := j.isLt
            omega
          rw [this, Finset.card_empty]
          exact Nat.zero_le _
        refine (ih hn1).trans (Qf_mono A Δ b _ fun v => ?_)
        obtain ⟨⟨hY, hD⟩, hVn⟩ := hRstep i hn1 ha
        change V ⟨r + 1, hn1⟩ = minimizeStep A i (V i) ((z (c i) - s') / lam uStar) - Δ i at hVn
        rw [hVn, form_sub, form_sub]
        refine sub_le_sub_right ?_ _
        set bs := (z (c i) - s') / lam uStar with hbs
        have hbs0 : 0 < bs := div_pos (sub_pos.2 ha) hlam'
        have hbb : bs ≤ b i :=
          div_le_div₀ (sub_pos.2 (hss.trans ha)).le (by linarith) hlam hll
        have hds : 0 < bs + form (V i) (rowStar A i) := add_pos_of_pos_of_nonneg hbs0 (hV0 _)
        obtain ⟨ξ, hξ⟩ := minimizeStep_attain A i hVh hd v
        rw [hξ]
        refine (minimizeStep_le A i hVh hds v ξ).trans ?_
        exact add_le_add (mul_le_mul_of_nonneg_right hbb (sq_nonneg _)) le_rfl
    have h0 := hcount 0 (Nat.zero_le _) hk
    simp only [zero_le, true_and] at h0
    rw [hbelow, hF]
    refine h0.trans (Qf_mono A Δ b 0 fun v => ?_)
    rw [hR0 ⟨0, hk⟩ rfl, hsm, hsm]
    exact mul_le_mul_of_nonneg_right (by linarith) (nsq_nonneg v)
end
end OMA.R_g_knyazev_argentati_sine_R1.Endpoint
end
section
namespace OMA.R_g_knyazev_argentati_sine_R1.Endpoint
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
private def tStep {p : ℕ} (a : Mat 1 p) (V : Mat p p) (h l : ℝ) : Mat p p :=
  V - ((l / (h + l * ((a * V * aᴴ) 0 0).re) : ℝ) : ℂ) • (V * aᴴ * a * V)
private theorem tStep_zero_V {p : ℕ} (a : Mat 1 p) (h l : ℝ) : tStep a 0 h l = 0 := by
  simp [tStep]
private theorem tStep_zero_l {p : ℕ} (a : Mat 1 p) (V : Mat p p) (h : ℝ) : tStep a V h 0 = V := by
  simp [tStep]
private theorem minimizeStep_eq_tStep {k p : ℕ} (A : Mat k p) (i : Fin k) (V : Mat p p) (h l : ℝ)
    (hl : l ≠ 0) : minimizeStep A i V (h / l) = tStep (oneRow A i) V h l := by
  have he : ∀ w : ℝ, 1 / (h / l + w) = l / (h + l * w) := by
    intro w
    rw [div_add' _ _ _ hl, one_div_div, mul_comm w l]
  simp only [minimizeStep, tStep, realScale, he]
private theorem tStep_bounds {p : ℕ} (a : Mat 1 p) {V : Mat p p} {h l : ℝ} (hV : V.PosSemidef)
    (hh : 0 < h) (hl : 0 ≤ l) : 0 ≤ tStep a V h l ∧ tStep a V h l ≤ V := by
  set w : ℝ := ((a * V * aᴴ) 0 0).re with hw
  have haVa : (a * V * aᴴ).PosSemidef := hV.mul_mul_conjTranspose_same a
  have hd : (0 : ℂ) ≤ (a * V * aᴴ) 0 0 := haVa.diag_nonneg
  have hw0 : 0 ≤ w := (Complex.nonneg_iff.mp hd).1
  have hwC : (a * V * aᴴ) 0 0 = (w : ℂ) :=
    Complex.ext rfl (by simpa using (Complex.nonneg_iff.mp hd).2.symm)
  have hscal : a * V * aᴴ = (w : ℂ) • (1 : Mat 1 1) := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [hwC]
  set t : ℝ := l / (h + l * w) with ht
  have hden : 0 < h + l * w := add_pos_of_pos_of_nonneg hh (mul_nonneg hl hw0)
  have ht0 : 0 ≤ t := div_nonneg hl hden.le
  have htw : 0 ≤ t - t ^ 2 * w := by
    have h1 : t * w ≤ 1 := by
      rw [ht, div_mul_eq_mul_div, div_le_one hden]
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 ht0
    nlinarith
  have hVH : Vᴴ = V := hV.isHermitian.eq
  set Q : Mat p p := V * aᴴ * a * V with hQ
  have hQpsd : Q.PosSemidef := by
    have e : Q = (a * V)ᴴ * (a * V) := by
      rw [hQ, conjTranspose_mul, hVH]
      simp only [Matrix.mul_assoc]
    rw [e]
    exact posSemidef_conjTranspose_mul_self _
  have hstep : tStep a V h l = V - (t : ℂ) • Q := rfl
  refine ⟨?_, ?_⟩
  · set L : Mat p p := 1 - (t : ℂ) • (V * aᴴ * a) with hL
    have hLH : Lᴴ = 1 - (t : ℂ) • (aᴴ * a * V) := by
      rw [hL, conjTranspose_sub, conjTranspose_one, conjTranspose_smul]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, hVH, Complex.star_def,
        Complex.conj_ofReal, Matrix.mul_assoc]
    have hQQ : V * aᴴ * a * V * (aᴴ * a * V) = (w : ℂ) • Q := by
      have e : V * aᴴ * a * V * (aᴴ * a * V) = V * aᴴ * (a * V * aᴴ) * (a * V) := by
        simp only [Matrix.mul_assoc]
      rw [e, hscal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hQ]
      simp only [Matrix.mul_assoc]
    have hexp : L * V * Lᴴ = V - (t : ℂ) • Q - (t : ℂ) • Q + ((t : ℂ) ^ 2 * (w : ℂ)) • Q := by
      have h1 : L * V = V - (t : ℂ) • Q := by
        rw [hL, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
      have h2 : V * (aᴴ * a * V) = Q := by
        rw [hQ]
        simp only [Matrix.mul_assoc]
      have h3 : Q * (aᴴ * a * V) = (w : ℂ) • Q := hQQ
      rw [h1, hLH, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul,
        Matrix.smul_mul, h2, h3]
      module
    have hsplit : tStep a V h l = L * V * Lᴴ + ((t - t ^ 2 * w : ℝ) : ℂ) • Q := by
      rw [hstep, hexp]
      push_cast
      module
    rw [hsplit]
    exact Matrix.nonneg_iff_posSemidef.mpr
      ((hV.mul_mul_conjTranspose_same L).add (hQpsd.smul (by exact_mod_cast htw)))
  · rw [hstep, Matrix.le_iff, sub_sub_cancel]
    exact hQpsd.smul (by exact_mod_cast ht0)
private def traceDrop {p : ℕ} (g : ℝ) (Y : Mat p p) : Mat p p :=
  cfc (fun y : ℝ => min y g) Y
private theorem spectralMin_eq_traceDrop {p : ℕ} {Y : Mat p p} (hY : Y.IsHermitian) (g : ℝ) :
    spectralMin hY g = traceDrop g Y := by
  rw [traceDrop, hY.cfc_eq]
  rfl
private theorem traceDrop_bounds {p : ℕ} {Y : Mat p p} {g : ℝ} (hY : 0 ≤ Y) (hg : 0 ≤ g) :
    0 ≤ traceDrop g Y ∧ traceDrop g Y ≤ algebraMap ℝ (Mat p p) g ∧ traceDrop g Y ≤ Y := by
  have hHerm : IsSelfAdjoint Y := IsSelfAdjoint.of_nonneg hY
  refine ⟨cfc_nonneg (fun y hy => le_min (spectrum_nonneg_of_nonneg hY hy) hg), ?_, ?_⟩
  · exact cfc_le_algebraMap _ _ _ (fun y _ => min_le_right y g) (by fun_prop) hHerm
  · conv_rhs => rw [← cfc_id' ℝ Y hHerm]
    exact cfc_mono (fun y _ => min_le_left y g) (by fun_prop) (by fun_prop)
private theorem traceDrop_eq_of_le {p : ℕ} {Y : Mat p p} {g : ℝ} (hY : 0 ≤ Y)
    (h : Y ≤ algebraMap ℝ (Mat p p) g) : traceDrop g Y = Y := by
  have hHerm : IsSelfAdjoint Y := IsSelfAdjoint.of_nonneg hY
  have hs := (le_algebraMap_iff_spectrum_le hHerm).mp h
  unfold traceDrop
  conv_rhs => rw [← cfc_id' ℝ Y hHerm]
  exact cfc_congr (fun y hy => min_eq_left (hs y hy))
private theorem traceDrop_eq_scalar {p : ℕ} {Y : Mat p p} {g : ℝ} (hY : IsSelfAdjoint Y)
    (h : algebraMap ℝ (Mat p p) g ≤ Y) : traceDrop g Y = algebraMap ℝ (Mat p p) g := by
  have hs := (algebraMap_le_iff_le_spectrum hY).mp h
  unfold traceDrop
  rw [← cfc_const g Y hY]
  exact cfc_congr (fun y hy => min_eq_right (hs y hy))
private theorem traceRemainder_bounds {p : ℕ} {Y : Mat p p} {h g : ℝ}
    (hY : 0 ≤ Y) (hle : Y ≤ algebraMap ℝ (Mat p p) h) :
    0 ≤ Y - traceDrop g Y ∧ Y - traceDrop g Y ≤ algebraMap ℝ (Mat p p) (max (h - g) 0) := by
  have hHerm : IsSelfAdjoint Y := IsSelfAdjoint.of_nonneg hY
  have hs := (le_algebraMap_iff_spectrum_le hHerm).mp hle
  have he : Y - traceDrop g Y = cfc (fun y : ℝ => y - min y g) Y := by
    rw [traceDrop, cfc_sub (fun y : ℝ => y) (fun y : ℝ => min y g) Y, cfc_id' ℝ Y hHerm]
  rw [he]
  refine ⟨cfc_nonneg (fun y _ => sub_nonneg.mpr (min_le_left _ _)),
    cfc_le_algebraMap _ _ _ (fun y hy => ?_) (by fun_prop) hHerm⟩
  rcases le_total y g with h' | h'
  · rw [min_eq_left h', sub_self]
    exact le_max_right _ _
  · rw [min_eq_right h']
    exact le_trans (sub_le_sub_right (hs y hy) g) (le_max_left _ _)
private theorem z_continuousAt {u : ℝ} (hu : u ≠ 0) : ContinuousAt z u := by
  unfold z
  exact continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hu)
private theorem sig_continuous : Continuous sig := by
  unfold sig
  fun_prop
private theorem sig_lt_one {u : ℝ} (hu : u ≠ 0) : sig u < 1 := by
  unfold sig
  rw [Real.sqrt_lt' one_pos]
  have : 0 < u ^ 2 := by positivity
  linarith
private theorem lam_continuousAt {u : ℝ} (hu : u ≠ 0) : ContinuousAt lam u := by
  unfold lam
  exact (continuousAt_const.mul sig_continuous.continuousAt).div
    (continuousAt_const.sub sig_continuous.continuousAt) (sub_pos.mpr (sig_lt_one hu)).ne'
private theorem lam_nonneg {u : ℝ} (hu : u ≠ 0) : 0 ≤ lam u :=
  div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (sub_pos.mpr (sig_lt_one hu)).le
private theorem trace_lam_pos {u : ℝ} (hu : 0 < u) (hu1 : u < 1) : 0 < lam u := by
  have h : 0 < sig u := by
    unfold sig
    apply Real.sqrt_pos.mpr
    nlinarith
  exact div_pos (mul_pos two_pos h) (sub_pos.mpr (sig_lt_one hu.ne'))
private def recV {p : ℕ} (a : ℕ → Mat 1 p) (zs : ℕ → ℝ) (u : ℝ) : ℕ → Mat p p
  | 0 => algebraMap ℝ (Mat p p) (max (zs 0 - z u) 0)
  | r + 1 =>
    let Y := tStep (a r) (recV a zs u r) (max (zs r - z u) 0) (lam u)
    Y - traceDrop (zs r - zs (r + 1)) Y
private def recY {p : ℕ} (a : ℕ → Mat 1 p) (zs : ℕ → ℝ) (u : ℝ) (r : ℕ) : Mat p p :=
  tStep (a r) (recV a zs u r) (max (zs r - z u) 0) (lam u)
private theorem recV_succ {p : ℕ} (a : ℕ → Mat 1 p) (zs : ℕ → ℝ) (u : ℝ) (r : ℕ) :
    recV a zs u (r + 1) = recY a zs u r - traceDrop (zs r - zs (r + 1)) (recY a zs u r) := rfl
private theorem recY_bounds_aux {p : ℕ} (a : ℕ → Mat 1 p) (zs : ℕ → ℝ) {u : ℝ} (hu : u ≠ 0)
    (r : ℕ) (hV : 0 ≤ recV a zs u r ∧
      recV a zs u r ≤ algebraMap ℝ (Mat p p) (max (zs r - z u) 0)) :
    0 ≤ recY a zs u r ∧ recY a zs u r ≤ recV a zs u r := by
  unfold recY
  rcases (le_max_right (zs r - z u) 0).lt_or_eq with h | h
  · exact tStep_bounds _ (Matrix.nonneg_iff_posSemidef.mp hV.1) h (lam_nonneg hu)
  · have hz : recV a zs u r = 0 := by
      refine le_antisymm ?_ hV.1
      have h2 := hV.2
      rwa [← h, map_zero] at h2
    rw [hz, tStep_zero_V]
    exact ⟨le_rfl, le_rfl⟩
private theorem recV_bounds {p : ℕ} (a : ℕ → Mat 1 p) {zs : ℕ → ℝ} (hz : Antitone zs) {u : ℝ}
    (hu : u ≠ 0) (r : ℕ) :
    0 ≤ recV a zs u r ∧ recV a zs u r ≤ algebraMap ℝ (Mat p p) (max (zs r - z u) 0) := by
  induction r with
  | zero =>
    exact ⟨algebraMap_nonneg (Mat p p) (le_max_right _ _), le_rfl⟩
  | succ r ih =>
    have hY := recY_bounds_aux a zs hu r ih
    have h := traceRemainder_bounds (g := zs r - zs (r + 1)) hY.1 (hY.2.trans ih.2)
    have hz' : zs (r + 1) ≤ zs r := hz (Nat.le_succ r)
    have he : max (max (zs r - z u) 0 - (zs r - zs (r + 1))) 0 = max (zs (r + 1) - z u) 0 := by
      rcases le_total 0 (zs r - z u) with h0 | h0
      · rw [max_eq_left h0]
        congr 1
        ring
      · rw [max_eq_right h0, max_eq_right (by linarith : 0 - (zs r - zs (r + 1)) ≤ 0),
          max_eq_right (by linarith : zs (r + 1) - z u ≤ 0)]
    rw [he] at h
    exact h
private theorem recY_bounds {p : ℕ} (a : ℕ → Mat 1 p) {zs : ℕ → ℝ} (hz : Antitone zs) {u : ℝ}
    (hu : u ≠ 0) (r : ℕ) :
    0 ≤ recY a zs u r ∧ recY a zs u r ≤ recV a zs u r ∧
      recY a zs u r ≤ algebraMap ℝ (Mat p p) (max (zs r - z u) 0) := by
  have hV := recV_bounds a hz hu r
  have hY := recY_bounds_aux a zs hu r hV
  exact ⟨hY.1, hY.2, hY.2.trans hV.2⟩
private theorem recV_eq_zero {p : ℕ} (a : ℕ → Mat 1 p) {zs : ℕ → ℝ} (hz : Antitone zs) {u : ℝ}
    (hu : u ≠ 0) (r : ℕ) (h : zs r ≤ z u) : recV a zs u r = 0 := by
  have hV := recV_bounds a hz hu r
  refine le_antisymm ?_ hV.1
  have h2 := hV.2
  rwa [max_eq_right (sub_nonpos.mpr h), map_zero] at h2
private theorem continuousOn_tStep {p : ℕ} (a : Mat 1 p) {S : Set ℝ} {V : ℝ → Mat p p}
    {h l : ℝ → ℝ} (hV : ContinuousOn V S) (hh : ContinuousOn h S) (hl : ContinuousOn l S)
    (hh0 : ∀ u ∈ S, 0 ≤ h u) (hl0 : ∀ u ∈ S, 0 ≤ l u)
    (hVpos : ∀ u ∈ S, 0 ≤ V u) (hVzero : ∀ u ∈ S, h u = 0 → V u = 0) :
    ContinuousOn (fun u => tStep a (V u) (h u) (l u)) S := by
  intro u0 hu0
  rcases (hh0 u0 hu0).lt_or_eq with hpos | hzero
  · have hw : ContinuousWithinAt (fun u => ((a * V u * aᴴ) 0 0).re) S u0 := by
      have hc : Continuous fun M : Mat p p => ((a * M * aᴴ) 0 0).re :=
        Complex.continuous_re.comp
          (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_elem 0 0)
      exact hc.continuousAt.comp_continuousWithinAt (hV u0 hu0)
    have hQ : ContinuousWithinAt (fun u => V u * aᴴ * a * V u) S u0 := by
      have hc : Continuous fun M : Mat p p => M * aᴴ * a * M :=
        ((continuous_id.matrix_mul continuous_const).matrix_mul continuous_const).matrix_mul
          continuous_id
      exact hc.continuousAt.comp_continuousWithinAt (hV u0 hu0)
    have hw0 : 0 ≤ ((a * V u0 * aᴴ) 0 0).re := by
      have hps := (Matrix.nonneg_iff_posSemidef.mp (hVpos u0 hu0)).mul_mul_conjTranspose_same a
      exact (Complex.nonneg_iff.mp (hps.diag_nonneg (i := 0))).1
    have hden : h u0 + l u0 * ((a * V u0 * aᴴ) 0 0).re ≠ 0 :=
      (add_pos_of_pos_of_nonneg hpos (mul_nonneg (hl0 u0 hu0) hw0)).ne'
    have hcoef := (hl u0 hu0).div ((hh u0 hu0).add ((hl u0 hu0).mul hw)) hden
    exact (hV u0 hu0).sub ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
      hcoef).smul hQ)
  · have hV0 : V u0 = 0 := hVzero u0 hu0 hzero.symm
    have h0 : tStep a (V u0) (h u0) (l u0) = 0 := by rw [hV0, tStep_zero_V]
    change Tendsto _ _ (𝓝 (tStep a (V u0) (h u0) (l u0)))
    rw [h0]
    have hlim : Tendsto (fun u => ‖V u‖) (𝓝[S] u0) (𝓝 0) := by
      have := (hV u0 hu0).norm
      change Tendsto (fun x => ‖V x‖) (𝓝[S] u0) (𝓝 ‖V u0‖) at this
      rwa [hV0, norm_zero] at this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hb : 0 ≤ tStep a (V u) (h u) (l u) ∧ tStep a (V u) (h u) (l u) ≤ V u := by
      rcases (hh0 u hu).lt_or_eq with hp | hz
      · exact tStep_bounds a (Matrix.nonneg_iff_posSemidef.mp (hVpos u hu)) hp (hl0 u hu)
      · rw [hVzero u hu hz.symm, tStep_zero_V]
        exact ⟨le_rfl, le_rfl⟩
    exact CStarAlgebra.norm_le_norm_of_nonneg_of_le hb.1 hb.2
private theorem continuousOn_traceDrop {p : ℕ} (g : ℝ) {S : Set ℝ} {Y : ℝ → Mat p p}
    (hY : ContinuousOn Y S) (hsa : ∀ u ∈ S, IsSelfAdjoint (Y u)) :
    ContinuousOn (fun u => traceDrop g (Y u)) S := by
  unfold traceDrop
  exact ContinuousOn.cfc_of_mem_nhdsSet (s := Set.univ) (fun y : ℝ => min y g) univ_mem hY hsa
    (by fun_prop)
private theorem continuousOn_recV_recY {p : ℕ} (a : ℕ → Mat 1 p) {zs : ℕ → ℝ} (hz : Antitone zs)
    {S : Set ℝ} (hS : ∀ u ∈ S, u ≠ 0) (r : ℕ) :
    ContinuousOn (fun u => recV a zs u r) S ∧ ContinuousOn (fun u => recY a zs u r) S := by
  have hzc : ContinuousOn z S := fun u hu => (z_continuousAt (hS u hu)).continuousWithinAt
  have hlc : ContinuousOn lam S := fun u hu => (lam_continuousAt (hS u hu)).continuousWithinAt
  have hhc : ∀ r, ContinuousOn (fun u => max (zs r - z u) 0) S := fun r =>
    (continuousOn_const.sub hzc).sup continuousOn_const
  have hY : ∀ r, ContinuousOn (fun u => recV a zs u r) S →
      ContinuousOn (fun u => recY a zs u r) S := by
    intro r hV
    refine continuousOn_tStep (a r) hV (hhc r) hlc (fun u _ => le_max_right _ _)
      (fun u hu => lam_nonneg (hS u hu)) (fun u hu => (recV_bounds a hz (hS u hu) r).1) ?_
    intro u hu h0
    exact recV_eq_zero a hz (hS u hu) r (by
      have := le_max_left (zs r - z u) 0
      linarith)
  have hV : ∀ r, ContinuousOn (fun u => recV a zs u r) S := by
    intro r
    induction r with
    | zero => exact (algebraMapCLM ℝ (Mat p p)).continuous.comp_continuousOn (hhc 0)
    | succ r ih =>
      simp only [recV_succ]
      exact (hY r ih).sub (continuousOn_traceDrop _ (hY r ih)
        (fun u hu => IsSelfAdjoint.of_nonneg (recY_bounds a hz (hS u hu) r).1))
  exact ⟨hV r, hY r (hV r)⟩
private theorem lam_one : lam 1 = 0 := by simp [lam, sig]
private theorem z_one : z 1 = 1 := by simp [z]
private theorem recY_at_one {p : ℕ} (a : ℕ → Mat 1 p) {zs : ℕ → ℝ} (u : ℝ) (hu : u = 1) (r : ℕ)
    (h : recV a zs u r = algebraMap ℝ (Mat p p) (zs r - 1)) :
    recY a zs u r = algebraMap ℝ (Mat p p) (zs r - 1) := by
  rw [← h, recY, hu, lam_one, tStep_zero_l]
private theorem recV_at_one {p : ℕ} (a : ℕ → Mat 1 p) {zs : ℕ → ℝ} (hz : Antitone zs)
    (h1 : ∀ r, 1 < zs r) (r : ℕ) : recV a zs 1 r = algebraMap ℝ (Mat p p) (zs r - 1) := by
  induction r with
  | zero => rw [recV, z_one, max_eq_left (sub_nonneg.mpr (h1 0).le)]
  | succ r ih =>
    have hY := recY_at_one a 1 rfl r ih
    have hle : algebraMap ℝ (Mat p p) (zs r - zs (r + 1)) ≤ recY a zs 1 r := by
      rw [hY]
      exact algebraMap_mono (Mat p p) (by linarith [h1 (r + 1)])
    rw [recV_succ, traceDrop_eq_scalar
      (IsSelfAdjoint.of_nonneg (recY_bounds a hz one_ne_zero r).1) hle, hY, ← map_sub]
    congr 1
    ring
private theorem eventually_full_drop {p : ℕ} (a : ℕ → Mat 1 p) {zs : ℕ → ℝ} (hz : Antitone zs)
    (h1 : ∀ r, 1 < zs r) {c0 : ℝ} (hc0 : 0 < c0) (hc1 : c0 < 1) (r : ℕ) :
    ∀ᶠ u in 𝓝[Set.Icc c0 1] (1 : ℝ),
      traceDrop (zs r - zs (r + 1)) (recY a zs u r) =
        algebraMap ℝ (Mat p p) (zs r - zs (r + 1)) := by
  have hS : ∀ u ∈ Set.Icc c0 1, u ≠ 0 := fun u hu => (hc0.trans_le hu.1).ne'
  have h1S : (1 : ℝ) ∈ Set.Icc c0 1 := ⟨hc1.le, le_rfl⟩
  have hY1 := recY_at_one a 1 rfl r (recV_at_one a hz h1 r)
  have hlim := (continuousOn_recV_recY a hz hS r).2 1 h1S
  have hε : (0 : ℝ) < zs (r + 1) - 1 := sub_pos.mpr (h1 _)
  have hnear : ∀ᶠ u in 𝓝[Set.Icc c0 1] (1 : ℝ),
      ‖recY a zs u r - algebraMap ℝ (Mat p p) (zs r - 1)‖ < zs (r + 1) - 1 := by
    have := Metric.tendsto_nhds.mp hlim _ hε
    simpa only [dist_eq_norm, hY1] using this
  filter_upwards [hnear, self_mem_nhdsWithin] with u hu huS
  have hYsa : IsSelfAdjoint (recY a zs u r) :=
    IsSelfAdjoint.of_nonneg (recY_bounds a hz (hS u huS) r).1
  refine traceDrop_eq_scalar hYsa ?_
  have hd : IsSelfAdjoint (recY a zs u r - algebraMap ℝ (Mat p p) (zs r - 1)) :=
    hYsa.sub (IsSelfAdjoint.algebraMap _ (IsSelfAdjoint.all _))
  have hlow := hd.neg_algebraMap_norm_le_self
  have hmono : -algebraMap ℝ (Mat p p) (zs (r + 1) - 1) ≤
      -algebraMap ℝ (Mat p p) ‖recY a zs u r - algebraMap ℝ (Mat p p) (zs r - 1)‖ :=
    neg_le_neg (algebraMap_mono (Mat p p) hu.le)
  have h := add_le_add_left (hmono.trans hlow) (algebraMap ℝ (Mat p p) (zs r - 1))
  have e : -algebraMap ℝ (Mat p p) (zs (r + 1) - 1) + algebraMap ℝ (Mat p p) (zs r - 1) =
      algebraMap ℝ (Mat p p) (zs r - zs (r + 1)) := by
    rw [neg_add_eq_sub, ← map_sub]
    congr 1
    ring
  rwa [e, sub_add_cancel] at h
private theorem trace_ge_of_gram {k p : ℕ} (F : Mat k p)
    (hG : (Fᴴ * F - 1).PosSemidef) (N : Mat k k) (hN : (1 - 2 * (F * Fᴴ)) * N = 1) :
    (k : ℝ) - 2 * (p : ℝ) ≤ N.trace.re := by
  set G : Mat p p := Fᴴ * F with hGdef
  set M : Mat p p := (2 : ℂ) • G - 1 with hM
  have hM1 : (M - 1).PosSemidef := by
    have e : M - 1 = (2 : ℂ) • (G - 1) := by rw [hM]; module
    rw [e]
    exact hG.smul (by norm_num)
  have hMpd : M.PosDef := by
    have e : M = 1 + (M - 1) := by abel
    rw [e]
    exact Matrix.PosDef.one.add_posSemidef hM1
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hMpd.isUnit
  set W : Mat p p := M⁻¹ with hW
  have hMW : M * W = 1 := Matrix.mul_nonsing_inv M hdet
  have hWM : W * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hWH : Wᴴ = W := hMpd.inv.isHermitian.eq
  have hGW : (2 : ℂ) • (G * W) = 1 + W := by
    have e : M * W = (2 : ℂ) • (G * W) - W := by
      rw [hM, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
    rw [hMW] at e
    exact (eq_sub_iff_add_eq.mp e).symm
  have hinv : (1 - 2 * (F * Fᴴ)) * (1 - 2 * (F * W * Fᴴ)) = 1 := by
    have h2 : ∀ X : Mat k k, 2 * X = (2 : ℂ) • X := fun X => by
      rw [two_mul, two_smul]
    have hFF : F * Fᴴ * (F * W * Fᴴ) = F * (G * W) * Fᴴ := by
      rw [hGdef]
      simp only [Matrix.mul_assoc]
    have h4 : (2 : ℂ) • (F * (G * W) * Fᴴ) = F * Fᴴ + F * W * Fᴴ := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, hGW, Matrix.mul_add, Matrix.mul_one,
        Matrix.add_mul]
    rw [h2, h2, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hFF, h4]
    module
  have hNe : N = 1 - 2 * (F * W * Fᴴ) := by
    have hl : N * (1 - 2 * (F * Fᴴ)) = 1 := mul_eq_one_comm.mp hN
    calc N = N * ((1 - 2 * (F * Fᴴ)) * (1 - 2 * (F * W * Fᴴ))) := by rw [hinv, mul_one]
      _ = (N * (1 - 2 * (F * Fᴴ))) * (1 - 2 * (F * W * Fᴴ)) := by rw [mul_assoc]
      _ = _ := by rw [hl, one_mul]
  have hW1 : (1 - W).PosSemidef := by
    have hsq : (1 - W)ᴴ * (1 - W) + Wᴴ * (M - 1) * W = 1 - W := by
      rw [conjTranspose_sub, conjTranspose_one, hWH, Matrix.mul_sub W M 1, hWM, Matrix.mul_one,
        Matrix.sub_mul (1 : Mat p p) W W, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
        Matrix.sub_mul, Matrix.one_mul]
      abel
    rw [← hsq]
    exact (posSemidef_conjTranspose_mul_self _).add (hM1.conjTranspose_mul_mul_same W)
  have htrW : W.trace.re ≤ (p : ℝ) := by
    have h := (Complex.nonneg_iff.mp hW1.trace_nonneg).1
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Complex.sub_re,
      Complex.natCast_re] at h
    linarith
  have htr : (F * W * Fᴴ).trace = (G * W).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hGdef]
  have htrGW : 2 * (G * W).trace.re = (p : ℝ) + W.trace.re := by
    have h := congrArg (fun X : Mat p p => X.trace.re) hGW
    simpa [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one] using h
  have hfin : N.trace.re = (k : ℝ) - 2 * (G * W).trace.re := by
    rw [hNe, two_mul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin,
      htr, Complex.sub_re, Complex.add_re, Complex.natCast_re]
    ring
  rw [hfin, htrGW]
  linarith
private theorem trace_zHead_eq {k : ℕ} (c : Fin k → ℝ) (i : Fin k) (hi : i.val = 0) : zHead c = z (c i) := by
  cases k with
  | zero => exact i.elim0
  | succ k =>
    have : i = 0 := Fin.ext hi
    simp [zHead, List.ofFn_succ, this]
private theorem trace_z_le_z {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : z y ≤ z x := by
  unfold z
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hx.le hxy 2)
private theorem one_lt_z {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : 1 < z x := by
  unfold z
  rw [lt_div_iff₀ (by positivity), one_mul]
  nlinarith
private theorem class_fullDrops {k p : ℕ} (c : Fin k → ℝ) (hc : Monotone c) (h0 : ∀ i, 0 < c i) :
    Class c (fullDrops (p := p) c) := by
  intro i
  have hg : 0 ≤ gap c i := by
    unfold gap
    split
    · exact sub_nonneg.mpr (trace_z_le_z (h0 _) (hc (by
        rw [Fin.le_def]
        exact Nat.le_succ _)))
    · exact le_rfl
  refine ⟨?_, ?_⟩
  · exact Matrix.PosSemidef.one.smul (by exact_mod_cast hg)
  · rw [fullDrops, sub_self]
    exact Matrix.PosSemidef.zero
private theorem lemma4TraceFamily (hLemma1 : Lemma1ClassInertia) : Lemma4TraceFamily := by
  intro d k p X Y A c i0 hg hi0
  have hg' := hg
  obtain ⟨hp, hpk, hd, hA, hP, hmono, hc⟩ := hg'
  have hk : 0 < k := by omega
  let idx : ℕ → Fin k := fun r => ⟨min r (k - 1), by omega⟩
  let zs : ℕ → ℝ := fun r => z (c (idx r))
  let a : ℕ → Mat 1 p := fun r => oneRow A (idx r)
  have hidx : ∀ i : Fin k, idx i.val = i := fun i => Fin.ext (by
    have := i.isLt
    change min i.val (k - 1) = i.val
    omega)
  have hidx0 : idx 0 = i0 := by rw [← hi0, hidx]
  have hzs : ∀ i : Fin k, zs i.val = z (c i) := fun i => by simp only [zs, hidx]
  have hz : Antitone zs := by
    intro r s hrs
    refine trace_z_le_z (hc _).1 (hmono.monotone ?_)
    rw [Fin.le_def]
    change min r (k - 1) ≤ min s (k - 1)
    omega
  have h1 : ∀ r, 1 < zs r := fun r => one_lt_z (hc _).1 (hc _).2
  have hgap : ∀ i : Fin k, gap c i = zs i.val - zs (i.val + 1) := by
    intro i
    unfold gap
    split
    · next h =>
      have e : idx (i.val + 1) = ⟨i.val + 1, h⟩ := hidx ⟨i.val + 1, h⟩
      rw [hzs]
      simp only [zs, e]
    · next h =>
      have e : idx (i.val + 1) = idx i.val := Fin.ext (by
        have := i.isLt
        change min (i.val + 1) (k - 1) = min i.val (k - 1)
        omega)
      simp only [zs, e, sub_self]
  have hgap0 : ∀ i : Fin k, 0 ≤ gap c i := fun i => by
    rw [hgap]
    exact sub_nonneg.mpr (hz (Nat.le_succ _))
  set c0 := c i0 with hc0def
  have hc0 : 0 < c0 := (hc i0).1
  have hc01 : c0 < 1 := (hc i0).2
  have hS : ∀ u ∈ Set.Icc c0 1, u ≠ 0 := fun u hu => (hc0.trans_le hu.1).ne'
  have hIco : ∀ u ∈ Set.Ico c0 1, u ∈ Set.Icc c0 1 := fun u hu => ⟨hu.1, hu.2.le⟩
  let Δ : ℝ → Fin k → Mat p p := fun u i => traceDrop (gap c i) (recY a zs u i.val)
  let V : ℝ → Fin k → Mat p p := fun u i => recV a zs u i.val
  let N : ℝ → Mat k k := fun u => (classPivot A c (Δ u))⁻¹
  have hClass : ∀ u ∈ Set.Icc c0 1, Class c (Δ u) := by
    intro u hu i
    have hY := (recY_bounds a hz (hS u hu) i.val).1
    have h := traceDrop_bounds hY (hgap0 i)
    refine ⟨Matrix.nonneg_iff_posSemidef.mp h.1, ?_⟩
    have h2 := Matrix.le_iff.mp h.2.1
    rwa [Algebra.algebraMap_eq_smul_one] at h2
  have hInv : ∀ u ∈ Set.Icc c0 1, InverseOf (classPivot A c (Δ u)) (N u) := by
    intro u hu
    obtain ⟨N', hN', hinv, -⟩ := hLemma1 X Y A c (Δ u) hg (hClass u hu)
    have e : N u = N' := Matrix.inv_eq_right_inv hinv.1
    rw [e]
    exact hinv
  refine ⟨N, ?_, ?_, ?_, ?_⟩
  · have hΔ : ∀ i : Fin k, ContinuousOn (fun u => Δ u i) (Set.Icc c0 1) := fun i =>
      continuousOn_traceDrop _ (continuousOn_recV_recY a hz hS i.val).2
        (fun u hu => IsSelfAdjoint.of_nonneg (recY_bounds a hz (hS u hu) i.val).1)
    have htrunc : ∀ j : Fin k, ContinuousOn (fun u => truncLevel c (Δ u) j) (Set.Icc c0 1) :=
      fun j => continuousOn_const.sub (continuousOn_finsetSum _ fun i _ => hΔ i)
    have hker : ContinuousOn (fun u => classKernel A c (Δ u)) (Set.Icc c0 1) := by
      refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
      have hcont : Continuous fun M : Mat p p => (A * M * Aᴴ) i j :=
        ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_elem i j
      exact hcont.comp_continuousOn (htrunc (min i j))
    have hpiv : ContinuousOn (fun u => classPivot A c (Δ u)) (Set.Icc c0 1) :=
      continuousOn_const.sub
        (continuousOn_const.mul ((continuousOn_const.mul hker).mul continuousOn_const))
    intro u hu
    have hu' := hIco u hu
    have hdet : (classPivot A c (Δ u)).det ≠ 0 := by
      have h := congrArg Matrix.det (hInv u hu').1
      rw [Matrix.det_mul, Matrix.det_one] at h
      exact left_ne_zero_of_mul_eq_one h
    have hinvc : ContinuousAt Inv.inv (classPivot A c (Δ u)) :=
      continuousAt_matrix_inv _ (by
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ hdet)
    have hw : ContinuousWithinAt (fun u => classPivot A c (Δ u)) (Set.Ico c0 1) u :=
      (hpiv u hu').mono fun v hv => hIco v hv
    exact hinvc.tendsto.comp hw
  · intro u hu
    have hu' := hIco u hu
    have hune := hS u hu'
    have hu0 : 0 < u := hc0.trans_le hu.1
    refine ⟨Δ u, V u, hClass u hu', ⟨?_, ?_, ?_, ?_⟩, hInv u hu'⟩
    · intro i hi
      have hii : i = i0 := Fin.ext (by omega)
      have hzu : z u ≤ z (c i) := by rw [hii]; exact trace_z_le_z hc0 hu.1
      change recV a zs u i.val = _
      rw [hi, recV]
      have e : zs 0 = z (c i) := by rw [← hi, hzs]
      rw [e, max_eq_left (sub_nonneg.mpr hzu), Algebra.algebraMap_eq_smul_one]
      rfl
    · intro i hi
      have hV : recV a zs u i.val = 0 := recV_eq_zero a hz hune _ (by rw [hzs]; exact hi)
      refine ⟨hV, ?_⟩
      have hY : recY a zs u i.val = 0 := by rw [recY, hV, tStep_zero_V]
      change traceDrop (gap c i) (recY a zs u i.val) = 0
      rw [hY]
      exact traceDrop_eq_of_le le_rfl (algebraMap_nonneg (Mat p p) (hgap0 i))
    · intro i hi
      have hg0 : gap c i = 0 := by
        unfold gap
        rw [dif_neg (by omega)]
      have h := traceDrop_bounds (recY_bounds a hz hune i.val).1 (le_refl (0 : ℝ))
      change traceDrop (gap c i) (recY a zs u i.val) = 0
      rw [hg0]
      exact le_antisymm (by simpa only [map_zero] using h.2.1) h.1
    · intro i hi hzi next Yi
      have hh : max (zs i.val - z u) 0 = z (c i) - z u := by
        rw [hzs, max_eq_left (sub_nonneg.mpr hzi.le)]
      have hYi : Yi = recY a zs u i.val := by
        change minimizeStep A i (recV a zs u i.val) ((z (c i) - z u) / lam u) = _
        rw [minimizeStep_eq_tStep _ _ _ _ _ (trace_lam_pos hu0 hu.2).ne', recY, hh]
        simp only [a, hidx]
      have hb := recY_bounds a hz hune i.val
      have hsa : IsSelfAdjoint (recY a zs u i.val) := IsSelfAdjoint.of_nonneg hb.1
      have hYH : Yi.IsHermitian := by
        rw [hYi]
        exact hsa
      refine ⟨⟨hYH, ?_⟩, ?_⟩
      · change traceDrop (gap c i) (recY a zs u i.val) = _
        split
        · rw [spectralMin_eq_traceDrop, hYi]
        · next hnext =>
          rw [hYi]
          refine traceDrop_eq_of_le hb.1 (hb.2.2.trans (algebraMap_mono (Mat p p) ?_))
          rw [hh, hgap, hzs]
          have e : zs (i.val + 1) = z (c next) := hzs next
          rw [e]
          exact sub_le_sub_left (not_lt.mp hnext) _
      · change recV a zs u (i.val + 1) = _
        rw [recV_succ, hYi]
        simp only [Δ, hgap]
  · have hzc0 : ∀ r, zs r ≤ z c0 := fun r => by
      have e : zs 0 = z c0 := by simp only [zs, hidx0, hc0def]
      rw [← e]
      exact hz (Nat.zero_le r)
    have hΔ0 : ∀ i, Δ c0 i = 0 := by
      intro i
      have hV : recV a zs c0 i.val = 0 := recV_eq_zero a hz hc0.ne' _ (hzc0 _)
      have hY : recY a zs c0 i.val = 0 := by rw [recY, hV, tStep_zero_V]
      change traceDrop (gap c i) (recY a zs c0 i.val) = 0
      rw [hY]
      exact traceDrop_eq_of_le le_rfl (algebraMap_nonneg (Mat p p) (hgap0 i))
    set F : Mat k p := ((c0⁻¹ : ℝ) : ℂ) • (diag c * A) with hF
    have hDH : (diag c)ᴴ = diag c := by
      unfold diag
      rw [diagonal_conjTranspose]
      congr 1
      funext i
      simp
    have hFH : Fᴴ = ((c0⁻¹ : ℝ) : ℂ) • (Aᴴ * diag c) := by
      rw [hF, conjTranspose_smul, conjTranspose_mul, hDH, Complex.star_def, Complex.conj_ofReal]
    have hz0 : ((c0⁻¹ : ℝ) : ℂ) * ((c0⁻¹ : ℝ) : ℂ) = ((z c0 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      unfold z
      rw [one_div, ← inv_pow, sq]
    have hker : classKernel A c (Δ c0) = ((z c0 : ℝ) : ℂ) • (A * Aᴴ) := by
      have ht : ∀ j, truncLevel c (Δ c0) j = ((z c0 : ℝ) : ℂ) • (1 : Mat p p) := by
        intro j
        rw [truncLevel, Finset.sum_eq_zero (fun i _ => hΔ0 i), sub_zero, trace_zHead_eq c i0 hi0]
        rfl
      ext i j
      simp only [classKernel, of_apply, ht, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    have hpiv : classPivot A c (Δ c0) = 1 - 2 * (F * Fᴴ) := by
      rw [classPivot, hker, hFH, hF]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hz0, Matrix.mul_assoc]
    have hG : (Fᴴ * F - 1).PosSemidef := by
      set E : Mat k k := Matrix.diagonal fun i => (((c i / c0) ^ 2 - 1 : ℝ) : ℂ) with hE
      have hEpsd : E.PosSemidef := by
        refine PosSemidef.diagonal fun i => ?_
        have hle : c0 ≤ c i := by
          refine hmono.monotone ?_
          rw [Fin.le_def, hi0]
          exact Nat.zero_le _
        have h1le : (1 : ℝ) ≤ c i / c0 := (one_le_div hc0).mpr hle
        have : (0 : ℝ) ≤ (c i / c0) ^ 2 - 1 := by nlinarith
        change (0 : ℂ) ≤ (((c i / c0) ^ 2 - 1 : ℝ) : ℂ)
        exact_mod_cast this
      have hsq : ((z c0 : ℝ) : ℂ) • (diag c * diag c) = 1 + E := by
        unfold diag
        rw [hE, diagonal_mul_diagonal, ← diagonal_one, diagonal_add, ← diagonal_smul]
        congr 1
        funext i
        have : z c0 * (c i * c i) = 1 + ((c i / c0) ^ 2 - 1) := by
          unfold z
          field_simp
          ring
        simpa only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
          Complex.ofReal_one] using congrArg (fun x : ℝ => (x : ℂ)) this
      have e : Fᴴ * F - 1 = Aᴴ * E * A := by
        have h1' : Fᴴ * F = Aᴴ * (((z c0 : ℝ) : ℂ) • (diag c * diag c)) * A := by
          rw [hFH, hF]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hz0, Matrix.mul_assoc]
        rw [h1', hsq, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hA, add_sub_cancel_left]
      rw [e]
      exact hEpsd.conjTranspose_mul_mul_same A
    refine trace_ge_of_gram F hG (N c0) ?_
    rw [← hpiv]
    exact (hInv c0 ⟨le_rfl, hc01.le⟩).1
  · have hall : ∀ᶠ u in 𝓝[Set.Icc c0 1] (1 : ℝ), ∀ i : Fin k,
        Δ u i = fullDrops c i := by
      refine eventually_all.mpr fun i => ?_
      filter_upwards [eventually_full_drop a hz h1 hc0 hc01 i.val] with u hu
      change traceDrop (gap c i) (recY a zs u i.val) = _
      rw [hgap, hu, Algebra.algebraMap_eq_smul_one, fullDrops, hgap]
      rfl
    have hleft : ∀ᶠ u in 𝓝[<] (1 : ℝ), ∀ i : Fin k, Δ u i = fullDrops c i := by
      have : 𝓝[<] (1 : ℝ) ≤ 𝓝[Set.Icc c0 1] (1 : ℝ) := by
        rw [← nhdsWithin_Ico_eq_nhdsLT hc01]
        exact nhdsWithin_mono _ Set.Ico_subset_Icc_self
      exact this hall
    obtain ⟨v, hv, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hleft
    refine ⟨max v c0, ⟨le_max_right _ _, max_lt hv hc01⟩, fun u hu => ?_⟩
    have huv : u ∈ Set.Ioo v 1 := ⟨(le_max_left _ _).trans_lt hu.1, hu.2⟩
    have hfull : Δ u = fullDrops c := funext (hsub huv)
    have huS : u ∈ Set.Icc c0 1 := ⟨((le_max_right _ _).trans_lt hu.1).le, hu.2.le⟩
    rw [← hfull]
    exact hInv u huS
end
end OMA.R_g_knyazev_argentati_sine_R1.Endpoint
end
section
namespace OMA.R_g_knyazev_argentati_sine_R1.Endpoint
noncomputable section
private def hinge (l : List ℝ) (x : ℝ) : ℝ :=
  (l.map fun a => max (a - x) 0).sum
private theorem hinge_eq_zero (l : List ℝ) (x : ℝ) (h : ∀ a ∈ l, a ≤ x) :
    hinge l x = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change max (a - x) 0 + hinge l x = 0
    rw [max_eq_right (sub_nonpos.mpr (h a (by simp))),
      ih (fun b hb => h b (by simp [hb])), add_zero]
private theorem hinge_at_zero (l : List ℝ) (h : ∀ a ∈ l, 0 ≤ a) :
    hinge l 0 = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change max (a - 0) 0 + hinge l 0 = a + l.sum
    rw [sub_zero, max_eq_left (h a (by simp)), ih (fun b hb => h b (by simp [hb]))]
private theorem hinge_nonneg (l : List ℝ) (x : ℝ) : 0 ≤ hinge l x := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    exact add_nonneg (le_max_right (a - x) 0) ih
private theorem hinge_segment (l : List ℝ) {lo x hi : ℝ} (hl : lo < x) (hh : x < hi)
    (hbreak : ∀ a ∈ l, a ≤ lo ∨ hi ≤ a) :
    hinge l lo - hinge l hi = (hi - lo) * (above l x : ℝ) := by
  induction l with
  | nil => simp [hinge, above]
  | cons a l ih =>
    have ht := ih (fun b hb => hbreak b (by simp [hb]))
    rcases hbreak a (by simp) with ha | ha
    · have hx : ¬ x < a := not_lt_of_ge (ha.trans hl.le)
      have hc : above (a :: l) x = above l x := by simp [above, hx]
      change (max (a - lo) 0 + hinge l lo) - (max (a - hi) 0 + hinge l hi) = _
      rw [hc, max_eq_right (sub_nonpos.mpr ha),
        max_eq_right (sub_nonpos.mpr (ha.trans (hl.trans hh).le))]
      simpa using ht
    · have hx : x < a := hh.trans_le ha
      have hc : above (a :: l) x = above l x + 1 := by simp [above, hx, Nat.add_comm]
      change (max (a - lo) 0 + hinge l lo) - (max (a - hi) 0 + hinge l hi) = _
      rw [hc, Nat.cast_add, Nat.cast_one,
        max_eq_left (sub_nonneg.mpr ((hl.trans hh).le.trans ha)),
        max_eq_left (sub_nonneg.mpr ha)]
      linear_combination ht
private theorem positive_segment (F G : ℝ → ℝ) (nodes : Finset ℝ) (lo hi : ℝ)
    (h : lo < hi) (hF : 0 < F lo - F hi)
    (segment : ∀ a b, lo ≤ a → a < b → b ≤ hi →
      (∀ v ∈ nodes, v ≤ a ∨ b ≤ v) →
      F a - F b = (b - a) * G ((a + b) / 2)) :
    ∃ x, lo < x ∧ x < hi ∧ 0 < G x := by
  classical
  induction nodes using Finset.induction_on generalizing lo hi with
  | empty =>
    have he := segment lo hi le_rfl h le_rfl (by simp)
    exact ⟨(lo + hi) / 2, by linarith, by linarith,
      pos_of_mul_pos_right (he ▸ hF) (sub_nonneg.mpr h.le)⟩
  | @insert v nodes hv ih =>
    by_cases hvlo : v ≤ lo
    · apply ih lo hi h hF
      intro a b ha hab hb hn
      apply segment a b ha hab hb
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Or.inl (hvlo.trans ha)
      · exact hn w hw
    by_cases hvhi : hi ≤ v
    · apply ih lo hi h hF
      intro a b ha hab hb hn
      apply segment a b ha hab hb
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Or.inr (hb.trans hvhi)
      · exact hn w hw
    have hlv := lt_of_not_ge hvlo
    have hvh := lt_of_not_ge hvhi
    by_cases hp : 0 < F lo - F v
    · obtain ⟨x, hx, hxv, hg⟩ := ih lo v hlv hp (by
        intro a b ha hab hb hn
        apply segment a b ha hab (hb.trans hvh.le)
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Or.inr hb
        · exact hn w hw)
      exact ⟨x, hx, hxv.trans hvh, hg⟩
    · obtain ⟨x, hvx, hx, hg⟩ := ih v hi hvh (by linarith) (by
        intro a b ha hab hb hn
        apply segment a b (hlv.le.trans ha) hab hb
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Or.inl ha
        · exact hn w hw)
      exact ⟨x, hlv.trans hvx, hx, hg⟩
private theorem prefix_le_hinge (l : List ℝ) (x : ℝ) (j : ℕ) (hj : j ≤ l.length) :
    (l.take j).sum ≤ (j : ℝ) * x + hinge l x := by
  induction l generalizing j with
  | nil =>
    have hz : j = 0 := by simpa using hj
    subst j
    simp [hinge]
  | cons a l ih =>
    cases j with
    | zero => simpa using hinge_nonneg (a :: l) x
    | succ j =>
      have ht := ih j (Nat.le_of_succ_le_succ hj)
      change a + (l.take j).sum ≤
        ((j + 1 : ℕ) : ℝ) * x + (max (a - x) 0 + hinge l x)
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith [le_max_left (a - x) (0 : ℝ)]
private theorem prefix_eq_hinge (s : List ℝ) (hs : s.Pairwise (· ≥ ·))
    (j : ℕ) (hj : j ≤ s.length) (u : ℝ) (hu : 0 ≤ u)
    (hb : ∀ a ∈ s, 0 ≤ a ∧ a ≤ u) :
    ∃ x ∈ Set.Icc (0 : ℝ) u, (s.take j).sum = (j : ℝ) * x + hinge s x := by
  induction s generalizing j u with
  | nil =>
    have hz : j = 0 := by simpa using hj
    subst j
    exact ⟨0, ⟨le_rfl, hu⟩, by simp [hinge]⟩
  | cons a l ih =>
    cases j with
    | zero =>
      refine ⟨u, ⟨hu, le_rfl⟩, ?_⟩
      simp [hinge_eq_zero (a :: l) u (fun b hb' => (hb b hb').2)]
    | succ j =>
      have ha := hb a (by simp)
      obtain ⟨x, hx, he⟩ := ih (List.pairwise_cons.mp hs).2 j
        (Nat.le_of_succ_le_succ hj) a ha.1
        (fun b hbl => ⟨(hb b (by simp [hbl])).1, (List.pairwise_cons.mp hs).1 b hbl⟩)
      refine ⟨x, ⟨hx.1, hx.2.trans ha.2⟩, ?_⟩
      change a + (l.take j).sum =
        ((j + 1 : ℕ) : ℝ) * x + (max (a - x) 0 + hinge l x)
      rw [he, Nat.cast_add, Nat.cast_one, max_eq_left (sub_nonneg.mpr hx.2)]
      ring
private theorem finiteHinge : FiniteHinge := by
  classical
  intro b s hlen _ hs hb hs' hsum hcross j hj
  let nodes := (b ++ s).toFinset
  let F := fun x => hinge b x - hinge s x
  let G := fun x => (above b x : ℝ) - (above s x : ℝ)
  have hseg : ∀ lo hi : ℝ, lo < hi → (∀ v ∈ nodes, v ≤ lo ∨ hi ≤ v) →
      F lo - F hi = (hi - lo) * G ((lo + hi) / 2) := by
    intro lo hi h hnodes
    have hl : lo < (lo + hi) / 2 := by linarith
    have hh : (lo + hi) / 2 < hi := by linarith
    have hB := hinge_segment b hl hh (fun a ha => hnodes a (by simp [nodes, ha]))
    have hS := hinge_segment s hl hh (fun a ha => hnodes a (by simp [nodes, ha]))
    dsimp [F, G]
    linear_combination hB - hS
  have hzero : F 0 ≤ 0 := by
    dsimp [F]
    rw [hinge_at_zero b (fun a ha => (hb a ha).1), hinge_at_zero s (fun a ha => (hs' a ha).1)]
    exact sub_nonpos.mpr hsum
  have hone : F 1 = 0 := by
    dsimp [F]
    rw [hinge_eq_zero b 1 (fun a ha => (hb a ha).2),
      hinge_eq_zero s 1 (fun a ha => (hs' a ha).2), sub_zero]
  obtain ⟨x, hx, hprefix⟩ := prefix_eq_hinge s (List.sortedGE_iff_pairwise.mp hs) j hj 1
    zero_le_one hs'
  have hFx : F x ≤ 0 := by
    by_contra! hp
    have hx0 : 0 < x := lt_of_le_of_ne hx.1 (by rintro rfl; linarith)
    have hx1 : x < 1 := lt_of_le_of_ne hx.2 (by rintro rfl; linarith)
    obtain ⟨y, hxy, hy1, hGy⟩ := positive_segment F G nodes x 1 hx1 (by linarith)
      (fun a b _ hab _ hn => hseg a b hab hn)
    obtain ⟨t, ht0, htx, hGt⟩ := positive_segment (fun a => -F a) (fun a => -G a)
      nodes 0 x hx0 (by linarith)
      (fun a b _ hab _ hn => by linarith [hseg a b hab hn])
    have hfy : 0 < countGap b s y := by
      dsimp [G] at hGy
      unfold countGap
      exact_mod_cast hGy
    have hft := hcross t y ht0 (htx.trans hxy) hy1 hfy
    have hReal : 0 ≤ G t := by
      dsimp [G]
      unfold countGap at hft
      exact_mod_cast hft
    linarith
  rw [hprefix]
  have hle := prefix_le_hinge b x j (by rwa [hlen])
  dsimp [F] at hFx
  linarith
end
end OMA.R_g_knyazev_argentati_sine_R1.Endpoint
end
section
namespace OMA.R_g_knyazev_argentati_sine_R1.Endpoint
open Matrix
open scoped ComplexOrder
noncomputable section
private theorem sum_map_neg (l : List ℝ) : (l.map Neg.neg).sum = -l.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, neg_add_rev, add_comm]
private def signedBlocks (a b : List ℝ) (m : ℕ) : List ℝ :=
  a ++ List.replicate m 0 ++ b.reverse.map Neg.neg
private theorem signedBlocks_sum (a b : List ℝ) (m : ℕ) :
    (signedBlocks a b m).sum = a.sum - b.sum := by
  simp [signedBlocks, sum_map_neg, sub_eq_add_neg]
private theorem signedBlocks_prefix {a b s : List ℝ} {m : ℕ}
    (ha : a.length = s.length) (hb : b.length = s.length) (hmass : a.sum = b.sum)
    (hA : ∀ j ≤ s.length, (a.take j).sum ≤ (s.take j).sum)
    (hB : ∀ j ≤ s.length, (b.take j).sum ≤ (s.take j).sum) :
    Majorized (signedBlocks a b m) (signedBlocks s s m) := by
  refine ⟨by simp [signedBlocks, ha, hb], by simp [signedBlocks_sum, hmass], ?_⟩
  intro j hj
  by_cases hjk : j ≤ s.length
  · simpa only [signedBlocks, List.append_assoc, List.take_append_of_le_length (ha.symm ▸ hjk),
      List.take_append_of_le_length hjk] using hA j hjk
  have hja : a.length ≤ j := by omega
  have hjs : s.length ≤ j := by omega
  change ((a ++ List.replicate m 0 ++ b.reverse.map Neg.neg).take j).sum ≤
    ((s ++ List.replicate m 0 ++ s.reverse.map Neg.neg).take j).sum
  rw [List.append_assoc, List.append_assoc, List.take_append (l₁ := a),
    List.take_append (l₁ := s), List.take_of_length_le hja, List.take_of_length_le hjs, ha]
  simp only [List.take_append, List.length_replicate, List.sum_append, List.take_replicate, List.sum_replicate,
    nsmul_zero, zero_add, ← List.map_take, sum_map_neg, List.take_reverse, List.sum_reverse]
  let q := s.length - (j - s.length - m)
  have hq : q ≤ s.length := Nat.sub_le _ _
  have hab := congrArg List.sum (List.take_append_drop q b)
  have hss := congrArg List.sum (List.take_append_drop q s)
  rw [List.sum_append] at hab hss
  rw [hb]
  change a.sum + -(b.drop q).sum ≤ s.sum + -(s.drop q).sum
  linarith [hB q hq]
private theorem prefix_le_of_getD (a s : List ℝ) (hlen : a.length = s.length)
    (hle : ∀ i < s.length, a.getD i 0 ≤ s.getD i 0) :
    ∀ j ≤ s.length, (a.take j).sum ≤ (s.take j).sum := by
  induction s generalizing a with
  | nil =>
    intro j hj
    have hj' : j = 0 := by simpa using hj
    subst j
    simp
  | cons x s ih =>
    cases a with
    | nil => simp at hlen
    | cons y a =>
      have hlen' : a.length = s.length := by simpa using hlen
      have hy : y ≤ x := hle 0 (by simp)
      intro j hj
      cases j with
      | zero => simp
      | succ j =>
        have ht := ih a hlen' (fun i hi => hle (i+1) (Nat.succ_lt_succ hi)) j
          (Nat.le_of_succ_le_succ hj)
        exact add_le_add hy ht
private theorem majorized_of_spectral_blocks (hHinge : FiniteHinge) (a b s : List ℝ) (m : ℕ)
    (ha : a.length = s.length) (hb : b.length = s.length) (hmass : a.sum = b.sum)
    (hordB : b.SortedGE) (hordS : s.SortedGE)
    (hB : ∀ x ∈ b, 0 ≤ x ∧ x ≤ 1) (hS : ∀ x ∈ s, 0 ≤ x ∧ x ≤ 1)
    (hA : ∀ i < s.length, a.getD i 0 ≤ s.getD i 0)
    (hcross : ∀ x y : ℝ, 0 < x → x < y → y < 1 →
      0 < countGap b s y → 0 ≤ countGap b s x) :
    Majorized (signedBlocks a b m) (signedBlocks s s m) := by
  have hpos := prefix_le_of_getD a s ha hA
  have hsum := hpos s.length le_rfl
  rw [← ha, List.take_length, ha, List.take_length] at hsum
  have hneg := hHinge b s hb hordB hordS hB hS (hmass ▸ hsum) hcross
  exact signedBlocks_prefix ha hb hmass hpos hneg
private theorem hingeCrossing_of_cut (b s : List ℝ) (cut : ℝ)
    (hupper : ∀ x, cut < x → x < 1 → countGap b s x ≤ 0)
    (hlower : ∀ x, 0 < x → x < cut → 0 ≤ countGap b s x) :
    ∀ x y : ℝ, 0 < x → x < y → y < 1 →
      0 < countGap b s y → 0 ≤ countGap b s x := by
  intro x y hx hxy hy hg
  have hycut : y ≤ cut := le_of_not_gt (fun h => (not_lt_of_ge (hupper y h hy)) hg)
  exact hlower x hx (hxy.trans_le hycut)
private theorem gen_above_ofFn {n : ℕ} (f : Fin n → ℝ) (t : ℝ) :
    above (List.ofFn f) t = (Finset.univ.filter fun i => t < f i).card := by
  have h : ((List.ofFn f : List ℝ) : Multiset ℝ) = Finset.univ.val.map f :=
    (Fin.univ_val_map f).symm
  have h2 : ((above (List.ofFn f) t : ℕ)) =
      Multiset.card (Multiset.filter (fun x => t < x) ((List.ofFn f : List ℝ) : Multiset ℝ)) := by
    simp [above]
  rw [h2, h, Multiset.filter_map, Multiset.card_map]
  rfl
private theorem above_append (l m : List ℝ) (t : ℝ) : above (l ++ m) t = above l t + above m t := by
  simp [above]
private theorem above_reverse (l : List ℝ) (t : ℝ) : above l.reverse t = above l t := by
  simp [above, List.filter_reverse]
private theorem above_eq_zero (l : List ℝ) (t : ℝ) (h : ∀ x ∈ l, x ≤ t) : above l t = 0 := by
  simp only [above, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq, not_lt]
  exact h
private theorem lt_getElem_iff_lt_above (l : List ℝ) (hl : l.Pairwise (· ≥ ·)) (t : ℝ) :
    ∀ (i : ℕ) (hi : i < l.length), t < l[i] ↔ i < above l t := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    intro i hi
    by_cases ha : t < a
    · have e : above (a :: l) t = above l t + 1 := by simp [above, ha]
      rw [e]
      cases i with
      | zero => simp [ha]
      | succ i =>
        rw [List.getElem_cons_succ, ih hl.2 i (by simpa using hi), Nat.succ_lt_succ_iff]
    · have hall : ∀ x ∈ a :: l, x ≤ t := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact not_lt.mp ha
        · exact (hl.1 x hx).trans (not_lt.mp ha)
      rw [above_eq_zero _ _ hall]
      exact iff_of_false (not_lt.mpr (hall _ (List.getElem_mem hi))) (Nat.not_lt_zero _)
private theorem blocks_of_counts (l : List ℝ) (k : ℕ) (hl : l.Pairwise (· ≥ ·)) (hk : 2 * k ≤ l.length)
    (hpos : above l 0 = k) (hneg : above (l.map Neg.neg) 0 = k) :
    let a := l.take k
    let b := ((l.map Neg.neg).reverse).take k
    l = signedBlocks a b (l.length - 2 * k) ∧ a.length = k ∧ b.length = k ∧
      (∀ x ∈ a, 0 < x) ∧ (∀ x ∈ b, 0 < x) ∧ b.SortedGE ∧
      above ((l.map Neg.neg).reverse) 0 = k := by
  intro a b
  set m := (l.map Neg.neg).reverse with hm
  have hmP : m.Pairwise (· ≥ ·) := by
    rw [hm, List.pairwise_reverse, List.pairwise_map]
    exact hl.imp fun h => neg_le_neg h
  have hmlen : m.length = l.length := by simp [hm]
  have hmabove : above m 0 = k := by rw [hm, above_reverse, hneg]
  have hP := lt_getElem_iff_lt_above l hl 0
  have hN := lt_getElem_iff_lt_above m hmP 0
  have hget : ∀ (i : ℕ) (hi : i < m.length), m[i] = -l[l.length - 1 - i]'(by omega) := by
    intro i hi
    simp [hm, List.getElem_reverse]
  have halen : a.length = k := by
    change (l.take k).length = k
    rw [List.length_take]
    omega
  have hblen : b.length = k := by
    change (m.take k).length = k
    rw [List.length_take]
    omega
  have hapos : ∀ x ∈ a, 0 < x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [a, List.getElem_take]
    exact (hP i _).mpr (by omega)
  have hbpos : ∀ x ∈ b, 0 < x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [b, List.getElem_take]
    exact (hN i _).mpr (by omega)
  have hbsort : b.SortedGE := by
    rw [List.sortedGE_iff_pairwise]
    exact hmP.sublist (List.take_sublist _ _)
  have htail : b.reverse.map Neg.neg = l.drop (l.length - k) := by
    have e : b = ((l.drop (l.length - k)).map Neg.neg).reverse := by
      simp only [b, List.take_reverse, List.length_map, List.map_drop]
    rw [e, List.reverse_reverse, List.map_map]
    have : (Neg.neg ∘ Neg.neg : ℝ → ℝ) = id := by
      funext x
      simp
    rw [this, List.map_id]
  have hmid : (l.drop k).take (l.length - 2 * k) = List.replicate (l.length - 2 * k) 0 := by
    refine List.eq_replicate_iff.mpr ⟨by simp; omega, fun x hx => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_take, List.length_drop] at hi
    simp only [List.getElem_take, List.getElem_drop]
    have h1 : ¬ (0 : ℝ) < l[k + i]'(by omega) := by
      rw [hP]
      omega
    have h2 : ¬ (0 : ℝ) < m[l.length - 1 - (k + i)]'(by omega) := by
      rw [hN]
      omega
    have e : l.length - 1 - (l.length - 1 - (k + i)) = k + i := by omega
    rw [hget] at h2
    simp only [e] at h2
    linarith
  refine ⟨?_, halen, hblen, hapos, hbpos, hbsort, hmabove⟩
  have hsplit : l = a ++ ((l.drop k).take (l.length - 2 * k) ++
      (l.drop k).drop (l.length - 2 * k)) := by
    rw [List.take_append_drop]
    exact (List.take_append_drop k l).symm
  have hdd : (l.drop k).drop (l.length - 2 * k) = l.drop (l.length - k) := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [signedBlocks, htail, ← hmid, ← hdd, List.append_assoc]
  exact hsplit
private theorem reflect_isHermitian {k p : ℕ} (A : Mat k p) : (reflect A).IsHermitian := by
  have h : (projector A).IsHermitian := isHermitian_mul_conjTranspose_self A
  unfold reflect
  rw [two_mul]
  exact isHermitian_one.sub (h.add h)
private theorem diff_isHermitian {d k : ℕ} (X Y : Mat d k) {M N : Mat k k}
    (hM : M.IsHermitian) (hN : N.IsHermitian) : (diff X Y M N).IsHermitian :=
  (isHermitian_mul_mul_conjTranspose X hM).sub (isHermitian_mul_mul_conjTranspose Y hN)
private theorem trace_reflect {k p : ℕ} (A : Mat k p) (hA : Isometry A) :
    (reflect A).trace = (((k : ℝ) - 2 * (p : ℝ) : ℝ) : ℂ) := by
  have h : (projector A).trace = (p : ℂ) := by
    unfold projector
    rw [Matrix.trace_mul_comm, hA, Matrix.trace_one, Fintype.card_fin]
  rw [reflect, two_mul, Matrix.trace_sub, Matrix.trace_add, h, Matrix.trace_one,
    Fintype.card_fin]
  push_cast
  ring
private theorem trace_compress {d k : ℕ} (X : Mat d k) (hX : Isometry X) (M : Mat k k) :
    (X * M * Xᴴ).trace = M.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hX, Matrix.one_mul]
private theorem trace_eq_re {k : ℕ} {N : Mat k k} (hN : N.IsHermitian) :
    N.trace = ((N.trace.re : ℝ) : ℂ) := by
  have h : star N.trace = N.trace := by
    rw [← Matrix.trace_conjTranspose, hN.eq]
  exact (Complex.conj_eq_iff_re.mp h).symm
private theorem eigs_sum {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (hD : D.IsHermitian) :
    (eigs D hD).sum = D.trace.re := by
  have h : D.trace.re = ∑ i, hD.eigenvalues i := by
    rw [hD.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp
  have h2 : ((eigs D hD : List ℝ) : Multiset ℝ) = Finset.univ.val.map hD.eigenvalues := by
    unfold eigs
    rw [← Multiset.coe_reverse, List.reverse_reverse, Multiset.sort_eq]
  rw [h, ← Multiset.sum_coe, h2]
  rfl
private theorem eigs_pairwise {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (hD : D.IsHermitian) :
    (eigs D hD).Pairwise (· ≥ ·) := by
  unfold eigs
  rw [List.pairwise_reverse]
  exact Multiset.pairwise_sort _ _
private theorem sig_mem {c : ℝ} (hc : 0 < c) (hc1 : c < 1) : 0 < sig c ∧ sig c < 1 := by
  refine ⟨?_, sig_lt_one hc.ne'⟩
  unfold sig
  apply Real.sqrt_pos.mpr
  nlinarith
private theorem sig_lt_sig_iff {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hv1 : v < 1) :
    sig u < sig v ↔ v < u := by
  unfold sig
  have hpos : 0 < 1 - v ^ 2 := by nlinarith
  rw [Real.sqrt_lt_sqrt_iff_of_pos hpos]
  constructor
  · intro h
    by_contra hle
    have : u ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hu (not_lt.mp hle) 2
    linarith
  · intro h
    have : v ^ 2 < u ^ 2 := pow_lt_pow_left₀ h hv two_ne_zero
    linarith
private theorem sig_sig {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : sig (sig x) = x := by
  unfold sig
  rw [Real.sq_sqrt (by nlinarith), sub_sub_cancel, Real.sqrt_sq hx]
private theorem cert_of_exact (h1 : Lemma1ClassInertia) (h2 : Formula2Counts) (h3 : Lemma2Coordinate)
    (h4 : Lemma3OneCrossing) (hHinge : FiniteHinge)
    {d k p : ℕ} (X Y : Mat d k) (A : Mat k p) (c : Fin k → ℝ) (hg : GenericPrefix X Y A c)
    (uStar : ℝ) (Δ V : Fin k → Mat p p) (N : Mat k k) (hz : z uStar ≤ zHead c)
    (hu0 : 0 < uStar) (hu1 : uStar < 1) (hClass : Class c Δ) (hRec : Recursion A c uStar Δ V)
    (hInv : InverseOf (classPivot A c Δ) N)
    (htr : N.trace.re = (k : ℝ) - 2 * (p : ℝ)) :
    PrefixCertificateData X Y A (List.ofFn fun i => sig (c i)) := by
  have hg' := hg
  obtain ⟨hp, hpk, hd, hA, hP, hmono, hc⟩ := hg'
  obtain ⟨hX, hY, -, -, -, -⟩ := hP
  have hk : 0 < k := by omega
  obtain ⟨N', hN', hInv', hContr, hSplit⟩ := h1 X Y A c Δ hg hClass
  have e : N = N' :=
    (Matrix.inv_eq_right_inv hInv.1).symm.trans (Matrix.inv_eq_right_inv hInv'.1)
  subst e
  have hD : (diff X Y (reflect A) N).IsHermitian :=
    diff_isHermitian X Y (reflect_isHermitian A) hN'
  obtain ⟨hpos, hneg, hcount⟩ := h2 X Y A c Δ N hN' hD hg hClass hInv hSplit
  refine ⟨N, hN', hContr, ?_, hD, ?_⟩
  · rw [trace_eq_re hN', htr]
  set l := eigs _ hD with hl
  have hlen : l.length = d := K3.eigs_length _ _
  have hlP : l.Pairwise (· ≥ ·) := eigs_pairwise _ _
  have hsum : l.sum = 0 := by
    rw [hl, eigs_sum, diff, Matrix.trace_sub, trace_compress X hX, trace_compress Y hY,
      trace_reflect A hA, Complex.sub_re, Complex.ofReal_re, htr, sub_self]
  obtain ⟨hblocks, halen, hblen, hapos, hbpos, hbsort, hmabove⟩ :=
    blocks_of_counts l k hlP (by omega) hpos hneg
  set a := l.take k with ha
  set m := (l.map Neg.neg).reverse with hm
  set b := m.take k with hb
  set s := List.ofFn fun i => sig (c i) with hs
  have hslen : s.length = k := by simp [hs]
  have hsmem : ∀ x ∈ s, 0 < x ∧ x < 1 := by
    intro x hx
    rw [hs, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact sig_mem (hc i).1 (hc i).2
  have hssort : s.SortedGE := by
    refine Antitone.sortedGE_ofFn fun i j hij => ?_
    unfold sig
    apply Real.sqrt_le_sqrt
    have := hmono.monotone hij
    nlinarith [(hc i).1, (hc j).1]
  have hsig : signedSpectrum d s = signedBlocks s s (l.length - 2 * k) := by
    have hf : s.filter (fun x => decide (0 < x)) = s :=
      List.filter_eq_self.mpr fun x hx => decide_eq_true (hsmem x hx).1
    simp only [signedSpectrum, signedBlocks, hf, hslen, hlen]
  have habove_s : ∀ u : ℝ, 0 < u → u < 1 → above s (sig u) = below c u := by
    intro u hu hu'
    rw [hs, gen_above_ofFn]
    unfold below
    congr 1
    refine Finset.filter_congr fun i _ => ?_
    exact sig_lt_sig_iff hu.le (hc i).1.le (hc i).2
  have habove_b : ∀ t : ℝ, 0 ≤ t → above b t = above (l.map Neg.neg) t := by
    intro t ht
    have h0 : above (m.drop k) t = 0 := by
      have htot : above b 0 + above (m.drop k) 0 = k := by
        rw [← above_append, hb, List.take_append_drop]
        exact hmabove
      have hbk : above b 0 = k := by
        have : b.filter (fun x => decide (0 < x)) = b :=
          List.filter_eq_self.mpr fun x hx => decide_eq_true (hbpos x hx)
        rw [above, this, hblen]
      have hz0 : above (m.drop k) 0 = 0 := by omega
      simp only [above, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq,
        not_lt] at hz0 ⊢
      exact fun x hx => (hz0 x hx).trans ht
    have htot : above m t = above b t + above (m.drop k) t := by
      rw [← above_append, hb, List.take_append_drop]
    rw [← above_reverse (l.map Neg.neg), ← hm, htot, h0, add_zero]
  have hcut : ∀ u : ℝ, 0 < u → u < 1 →
      countGap b s (sig u) =
        (formIndex (form (minusForm A c Δ u)) : ℤ) - (below c u : ℤ) := by
    intro u hu hu'
    have hs0 : 0 ≤ sig u := Real.sqrt_nonneg _
    rw [countGap, habove_b _ hs0, habove_s u hu hu', (hcount u hu hu').2]
  have hc0 := (hc ⟨0, hk⟩)
  have hle : c ⟨0, hk⟩ ≤ uStar := by
    by_contra hlt
    rw [not_le] at hlt
    rw [trace_zHead_eq c ⟨0, hk⟩ rfl] at hz
    have : z (c ⟨0, hk⟩) < z uStar := by
      unfold z
      exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_left₀ hlt hu0.le two_ne_zero)
    linarith
  have h3x := h4 X Y A c uStar Δ V hg hz hu0 hu1 hClass hRec
  have hb01 : ∀ x ∈ b, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    refine ⟨(hbpos x hx).le, ?_⟩
    set u := c ⟨0, hk⟩ / 2 with hu
    have hu0' : 0 < u := by rw [hu]; linarith [hc0.1]
    have hu1' : u < 1 := by rw [hu]; linarith [hc0.2]
    have huc : u < c ⟨0, hk⟩ := by rw [hu]; linarith [hc0.1]
    have hbelow : below c u = 0 := by
      unfold below
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      rw [not_lt]
      refine huc.le.trans (hmono.monotone ?_)
      rw [Fin.le_def]
      exact Nat.zero_le _
    have hidx := (h3x u hu0' hu1').1 (huc.trans_le hle)
    rw [hbelow, Nat.le_zero] at hidx
    have h0 : above b (sig u) = 0 := by
      rw [habove_b (sig u) (Real.sqrt_nonneg _), (hcount u hu0' hu1').2, hidx]
    simp only [above, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq,
      not_lt] at h0
    exact (h0 x hx).trans (sig_lt_one hu0'.ne').le
  have hind : ∀ i < s.length, a.getD i 0 ≤ s.getD i 0 := by
    intro i hi
    rw [hslen] at hi
    have hia : i < a.length := by omega
    have his : i < s.length := by omega
    have hil : i < l.length := by omega
    rw [List.getD_eq_getElem _ _ hia, List.getD_eq_getElem _ _ his]
    have e1 : a[i] = l[i] := by simp only [ha, List.getElem_take]
    have e2 : s[i] = sig (c ⟨i, hi⟩) := by simp [hs]
    rw [e1, e2, ← not_lt, lt_getElem_iff_lt_above l hlP _ i hil, not_lt]
    have hci := hc ⟨i, hi⟩
    rw [(hcount _ hci.1 hci.2).1]
    refine (h3 X Y A c Δ hg hClass _ hci.1 hci.2).trans ?_
    unfold below
    have hsub : (Finset.univ.filter fun j => c j < c ⟨i, hi⟩) ⊆ Finset.Iio ⟨i, hi⟩ := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_Iio]
      exact hmono.lt_iff_lt.mp hj.2
    exact (Finset.card_le_card hsub).trans (by rw [Fin.card_Iio])
  have hmass : a.sum = b.sum := by
    have h := congrArg List.sum hblocks
    rw [hsum, signedBlocks_sum] at h
    linarith
  have hcross : ∀ x y : ℝ, 0 < x → x < y → y < 1 →
      0 < countGap b s y → 0 ≤ countGap b s x := by
    have hsS := sig_mem hu0 hu1
    refine hingeCrossing_of_cut b s (sig uStar) ?_ ?_
    · intro x hx hx1
      have hx0 : 0 < x := hsS.1.trans hx
      have hux := sig_mem hx0 hx1
      have hlt : sig x < uStar := by
        rw [← sig_lt_sig_iff hu0.le hux.1.le hux.2, sig_sig hx0.le hx1.le]
        exact hx
      have h := hcut (sig x) hux.1 hux.2
      rw [sig_sig hx0.le hx1.le] at h
      rw [h]
      exact sub_nonpos.mpr (Int.ofNat_le.mpr ((h3x _ hux.1 hux.2).1 hlt))
    · intro x hx0 hx
      have hx1 : x < 1 := hx.trans hsS.2
      have hux := sig_mem hx0 hx1
      have hlt : uStar < sig x := by
        rw [← sig_lt_sig_iff hux.1.le hu0.le hu1, sig_sig hx0.le hx1.le]
        exact hx
      have h := hcut (sig x) hux.1 hux.2
      rw [sig_sig hx0.le hx1.le] at h
      rw [h]
      exact sub_nonneg.mpr (Int.ofNat_le.mpr ((h3x _ hux.1 hux.2).2 hlt))
  have hmaj := majorized_of_spectral_blocks hHinge a b s (l.length - 2 * k)
    (halen.trans hslen.symm) (hblen.trans hslen.symm) hmass hbsort hssort hb01
    (fun x hx => ⟨(hsmem x hx).1.le, (hsmem x hx).2.le⟩) hind hcross
  rw [← hblocks, ← hsig] at hmaj
  exact hmaj
private theorem exists_compl {k p : ℕ} (A : Mat k p) (hA : Isometry A) (hp : p ≤ k) :
    ∃ B : Mat k (k - p), Isometry B ∧ projector B = 1 - projector A := by
  classical
  let v : Fin k → EuclideanSpace ℂ (Fin k) := fun i =>
    if h : i.val < p then WithLp.toLp 2 (fun x => A x ⟨i.val, h⟩) else 0
  let S : Set (Fin k) := {i | i.val < p}
  have hon : Orthonormal ℂ (S.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    change i.val < p at hi
    change j.val < p at hj
    have h := congrFun (congrFun hA ⟨i.val, hi⟩) ⟨j.val, hj⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    have ei : S.domRestrict v ⟨i, hi⟩ = WithLp.toLp 2 (fun x => A x ⟨i.val, hi⟩) := dif_pos hi
    have ej : S.domRestrict v ⟨j, hj⟩ = WithLp.toLp 2 (fun x => A x ⟨j.val, hj⟩) := dif_pos hj
    have hsum : (∑ x, A x ⟨j.val, hj⟩ * star (A x ⟨i.val, hi⟩)) =
        ∑ x, (Aᴴ) ⟨i.val, hi⟩ x * A x ⟨j.val, hj⟩ :=
      Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [ei, ej, PiLp.inner_apply]
    change (∑ x, A x ⟨j.val, hj⟩ * star (A x ⟨i.val, hi⟩)) = _
    rw [hsum, h]
    simp [Fin.ext_iff]
  obtain ⟨bs, hbs⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let U : Mat k k := Matrix.of fun x j => bs j x
  have hU : Uᴴ * U = 1 := by
    ext i j
    have h := orthonormal_iff_ite.mp bs.orthonormal i j
    rw [PiLp.inner_apply] at h
    simp only [RCLike.inner_apply] at h
    rw [Matrix.mul_apply, Matrix.one_apply, ← h]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hsplit : p + (k - p) = k := by omega
  let e : Fin (k - p) → Fin k := fun j => Fin.cast hsplit (Fin.natAdd p j)
  have he : Function.Injective e := fun i j h => by
    simpa [e, Fin.ext_iff] using h
  let B : Mat k (k - p) := U.submatrix id e
  refine ⟨B, ?_, ?_⟩
  · have h : Bᴴ * B = (Uᴴ * U).submatrix e e := by
      ext i j
      simp [B, Matrix.mul_apply]
    change Bᴴ * B = 1
    rw [h, hU, Matrix.submatrix_one e he]
  · have hfirst : ∀ (j : Fin p) (x : Fin k),
        U x (Fin.cast hsplit (Fin.castAdd (k - p) j)) = A x j := by
      intro j x
      have hmem : Fin.cast hsplit (Fin.castAdd (k - p) j) ∈ S := by
        change j.val < p
        exact j.isLt
      change bs _ x = _
      rw [hbs _ hmem]
      simp only [v]
      rw [dif_pos (show (Fin.cast hsplit (Fin.castAdd (k - p) j)).val < p from j.isLt)]
      rfl
    have hsum : projector A + projector B = 1 := by
      rw [← hU']
      ext x y
      rw [Matrix.add_apply, projector, projector, Matrix.mul_apply, Matrix.mul_apply,
        Matrix.mul_apply]
      rw [← Equiv.sum_comp (finCongr hsplit) (fun j => U x j * Uᴴ j y), Fin.sum_univ_add]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [finCongr_apply, conjTranspose_apply, hfirst]
    exact eq_sub_of_add_eq' hsum
private theorem classKernel_full {k p : ℕ} (A : Mat k p) (c : Fin k → ℝ) (_hk : 0 < k)
    (i j : Fin k) :
    classKernel A c (fullDrops c) i j = (z (c (min i j)) : ℂ) * projector A i j := by
  have htel : ∀ (n : ℕ) (hn : n < k),
      zHead c - ∑ i ∈ Finset.univ.filter (fun i : Fin k => i < ⟨n, hn⟩), gap c i =
        z (c ⟨n, hn⟩) := by
    intro n
    induction n with
    | zero =>
      intro hn
      have h0 : Finset.univ.filter (fun i : Fin k => i < ⟨0, hn⟩) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _
        exact Nat.not_lt_zero _
      rw [h0, Finset.sum_empty, sub_zero]
      exact trace_zHead_eq c ⟨0, hn⟩ rfl
    | succ n ih =>
      intro hn
      have hn' : n < k := Nat.lt_of_succ_lt hn
      have h0 : Finset.univ.filter (fun i : Fin k => i < ⟨n + 1, hn⟩) =
          insert ⟨n, hn'⟩ (Finset.univ.filter (fun i : Fin k => i < ⟨n, hn'⟩)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
          Fin.ext_iff]
        omega
      rw [h0, Finset.sum_insert (by simp)]
      have hg : gap c ⟨n, hn'⟩ = z (c ⟨n, hn'⟩) - z (c ⟨n + 1, hn⟩) := by
        unfold gap
        rw [dif_pos hn]
      rw [hg]
      linear_combination ih hn'
  have ht : truncLevel (p := p) c (fullDrops c) (min i j) =
      (z (c (min i j)) : ℂ) • (1 : Mat p p) := by
    unfold truncLevel fullDrops realScale
    rw [← Finset.sum_smul, ← sub_smul, ← Complex.ofReal_sum, ← Complex.ofReal_sub,
      htel (min i j).val (min i j).isLt]
  rw [classKernel, of_apply, ht, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul]
  rfl
private theorem classPivot_compl {k p q : ℕ} (A : Mat k p) (B : Mat k q) (c : Fin k → ℝ) (hk : 0 < k)
    (hc : ∀ i, 0 < c i) (hB : projector B = 1 - projector A) :
    classPivot B c (fullDrops c) = -classPivot A c (fullDrops c) := by
  ext i j
  have hentry : ∀ {r : ℕ} (C : Mat k r), classPivot C c (fullDrops c) i j =
      (1 : Mat k k) i j -
        2 * ((c i : ℂ) * ((z (c (min i j)) : ℂ) * projector C i j) * (c j : ℂ)) := by
    intro r C
    unfold classPivot diag
    rw [two_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      classKernel_full C c hk]
    ring
  rw [Matrix.neg_apply, hentry, hentry, hB, Matrix.sub_apply]
  by_cases h : i = j
  · subst h
    have hz : (c i : ℂ) * (z (c i) : ℂ) * (c i : ℂ) = 1 := by
      have : c i * z (c i) * c i = 1 := by
        unfold z
        field_simp [(hc i).ne']
      exact_mod_cast this
    rw [min_self, Matrix.one_apply_eq]
    linear_combination (-2 : ℂ) * hz
  · rw [Matrix.one_apply_ne h]
    ring
private theorem cert_neg {d k p q : ℕ} (X Y : Mat d k) (A : Mat k p) (B : Mat k q) (σ : List ℝ)
    (hpq : q + p = k) (hB : projector B = 1 - projector A)
    (h : PrefixCertificateData X Y B σ) : PrefixCertificateData X Y A σ := by
  obtain ⟨N, hN, hContr, htr, hD, hmaj⟩ := h
  have hrefl : reflect A = -reflect B := by
    unfold reflect
    rw [hB, two_mul, two_mul]
    abel
  have hdiff : diff X Y (reflect A) (-N) = -diff X Y (reflect B) N := by
    rw [hrefl]
    simp only [diff, Matrix.mul_neg, Matrix.neg_mul]
    abel
  have hD' : (diff X Y (reflect A) (-N)).IsHermitian := by
    rw [hdiff]
    exact hD.neg
  have heigs : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian)
      (hM' : (-M).IsHermitian), eigs (-M) hM' = ((eigs M hM).map Neg.neg).reverse := by
    intro n M hM hM'
    refine List.ext_getElem (by simp [K3.eigs_length]) fun i hi hi' => ?_
    have hin : i < n := by simpa [K3.eigs_length] using hi
    have h1 := K3.lk_eigs_neg M hM hM' i hin
    have h2 : n - 1 - i < (eigs M hM).length := by
      rw [K3.eigs_length]
      omega
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ h2] at h1
    rw [h1, List.getElem_reverse, List.getElem_map]
    simp only [List.length_map, K3.eigs_length]
  refine ⟨-N, hN.neg, ?_, ?_, hD', ?_⟩
  · intro i
    have hi := i.isLt
    rw [K3.lk_eigs_neg N hN hN.neg i.val hi, abs_neg]
    exact hContr ⟨k - 1 - i.val, by omega⟩
  · rw [Matrix.trace_neg, htr, ← Complex.ofReal_neg]
    congr 1
    have : (q : ℝ) + (p : ℝ) = (k : ℝ) := by exact_mod_cast hpq
    linear_combination (2 : ℝ) * this
  have hE : eigs _ hD' = ((eigs _ hD).map Neg.neg).reverse := by
    have hDn : (-diff X Y (reflect B) N).IsHermitian := hD.neg
    have e : eigs _ hD' = eigs _ hDn := by
      congr 1
    rw [e, heigs _ hD hDn]
  rw [hE]
  set l := eigs _ hD with hl
  set v := signedSpectrum d σ with hv
  have hvsym : (v.map Neg.neg).reverse = v := by
    have hnn : (Neg.neg ∘ Neg.neg : ℝ → ℝ) = id := by
      funext x
      simp
    simp only [hv, signedSpectrum, List.map_append, List.map_replicate, neg_zero,
      List.reverse_append, List.reverse_replicate, List.map_reverse, List.map_map, hnn,
      List.map_id, List.reverse_reverse, List.append_assoc]
  obtain ⟨hlen, hsum, hpre⟩ := hmaj
  have hmirror : ∀ (w : List ℝ) (j : ℕ),
      (((w.map Neg.neg).reverse).take j).sum = (w.take (w.length - j)).sum - w.sum := by
    intro w j
    rw [List.take_reverse, List.sum_reverse, List.length_map, ← List.map_drop, sum_map_neg]
    have := congrArg List.sum (List.take_append_drop (w.length - j) w)
    rw [List.sum_append] at this
    linarith
  refine ⟨by simp [hlen], ?_, ?_⟩
  · rw [List.sum_reverse, sum_map_neg, hsum]
    conv_rhs => rw [← hvsym, List.sum_reverse, sum_map_neg]
  · intro j hj
    conv_rhs => rw [← hvsym]
    rw [hmirror, hmirror, hsum, hlen]
    exact sub_le_sub_right (hpre _ (Nat.sub_le _ _)) _
private theorem genericPrefixCertificate_of (h1 : Lemma1ClassInertia) (h2 : Formula2Counts)
    (h3 : Lemma2Coordinate) (h4 : Lemma3OneCrossing) (hL4 : Lemma4TraceFamily)
    (hHinge : FiniteHinge) : GenericPrefixCertificate := by
  intro d k p X Y A c hg
  have hg' := hg
  obtain ⟨hp, hpk, hd, hA, hP, hmono, hc⟩ := hg'
  have hk : 0 < k := by omega
  set i0 : Fin k := ⟨0, hk⟩ with hi0
  have hc0 := hc i0
  have hClassF : ∀ q : ℕ, Class c (fullDrops (p := q) c) := fun q =>
    class_fullDrops c hmono.monotone fun i => (hc i).1
  have side : ∀ (q : ℕ) (B : Mat k q), GenericPrefix X Y B c →
      ∀ N1 : Mat k k, InverseOf (classPivot B c (fullDrops c)) N1 →
      N1.trace.re ≤ (k : ℝ) - 2 * (q : ℝ) →
      PrefixCertificateData X Y B (List.ofFn fun i => sig (c i)) := by
    intro q B hgB N1 hN1 hle
    obtain ⟨N, hcont, hfam, hlow, v, hv, hfull⟩ := hL4 X Y B c i0 hgB rfl
    obtain ⟨u1, hu1⟩ : ∃ u1, u1 ∈ Set.Ioo v 1 := Set.nonempty_Ioo.mpr hv.2
    have hcu : c i0 ≤ u1 := hv.1.trans hu1.1.le
    have eN : N u1 = N1 :=
      (Matrix.inv_eq_right_inv (hfull u1 hu1).1).symm.trans (Matrix.inv_eq_right_inv hN1.1)
    have htc : ContinuousOn (fun u => (N u).trace.re) (Set.Icc (c i0) u1) := by
      refine (Complex.continuous_re.comp continuous_id.matrix_trace).comp_continuousOn
        (hcont.mono fun u hu => ⟨hu.1, hu.2.trans_lt hu1.2⟩)
    have hmem : (k : ℝ) - 2 * (q : ℝ) ∈ Set.Icc ((N u1).trace.re) ((N (c i0)).trace.re) :=
      ⟨by rw [eN]; exact hle, hlow⟩
    obtain ⟨u, hu, htr⟩ := intermediate_value_Icc' hcu htc hmem
    have huIco : u ∈ Set.Ico (c i0) 1 := ⟨hu.1, hu.2.trans_lt hu1.2⟩
    obtain ⟨Δ, V, hClass, hRec, hInv⟩ := hfam u huIco
    have hu0 : 0 < u := hc0.1.trans_le hu.1
    have hz : z u ≤ zHead c := by
      rw [trace_zHead_eq c i0 rfl]
      exact trace_z_le_z hc0.1 hu.1
    exact cert_of_exact h1 h2 h3 h4 hHinge X Y B c hgB u Δ V (N u) hz hu0 huIco.2 hClass hRec
      hInv htr
  obtain ⟨N1, hN1h, hN1, -, -⟩ := h1 X Y A c (fullDrops c) hg (hClassF p)
  by_cases hle : N1.trace.re ≤ (k : ℝ) - 2 * (p : ℝ)
  · exact side p A hg N1 hN1 hle
  obtain ⟨B, hB, hBP⟩ := exists_compl A hA hpk.le
  have hgB : GenericPrefix X Y B c :=
    ⟨by omega, by omega, hd, hB, hP, hmono, hc⟩
  have hN1' : InverseOf (classPivot B c (fullDrops c)) (-N1) := by
    rw [InverseOf, classPivot_compl A B c hk (fun i => (hc i).1) hBP, neg_mul_neg, neg_mul_neg]
    exact hN1
  have hpq : k - p + p = k := by omega
  have hle' : (-N1).trace.re ≤ (k : ℝ) - 2 * ((k - p : ℕ) : ℝ) := by
    have : ((k - p : ℕ) : ℝ) + (p : ℝ) = (k : ℝ) := by exact_mod_cast hpq
    rw [Matrix.trace_neg, Complex.neg_re]
    linarith
  exact cert_neg X Y A B _ hpq hBP (side (k - p) B hgB (-N1) hN1' hle')
private theorem genericPrefixCertificate (h1 : Lemma1ClassInertia) (h2 : Formula2Counts)
    (h3 : Lemma2Coordinate) (h4 : Lemma3OneCrossing) : GenericPrefixCertificate :=
  genericPrefixCertificate_of h1 h2 h3 h4 (lemma4TraceFamily h1) finiteHinge
end
end OMA.R_g_knyazev_argentati_sine_R1.Endpoint
end
section
namespace OMA.R_g_knyazev_argentati_sine_R1.Endpoint
open Matrix OMA.R_g_knyazev_argentati_sine_R1.K3
noncomputable section
private def reflP {k p : ℕ} (A : Mat k p) : Mat k k := 1 - (2 : ℂ) • (A * Aᴴ)
private def CertP {d k p : ℕ} (X Y : Mat d k) (c : Fin k → ℝ) (A : Mat k p) : Prop :=
  ∃ (N : Mat k k) (hN : N.IsHermitian),
    (∀ i : Fin k, |(eigs N hN).getD i.val 0| ≤ 1) ∧
    N.trace = (((k : ℝ) - 2 * p : ℝ) : ℂ) ∧
    ∃ hD : (diff X Y (reflP A) N).IsHermitian, Majorized (eigs _ hD) (spectralVector d c)
private def PrincipalCertP : Prop :=
  ∀ {d k p : ℕ} (X Y : Mat d k) (c : Fin k → ℝ) (A : Mat k p),
    1 ≤ p → p + 1 ≤ k → Principal X Y c → Aᴴ * A = 1 → CertP X Y c A
private def GenericCertP : Prop :=
  ∀ {d k p : ℕ} (X Y : Mat d k) (c : Fin k → ℝ) (A : Mat k p),
    2 * k ≤ d → 1 ≤ p → p + 1 ≤ k → Principal X Y c → StrictMono c →
      (∀ i, 0 < c i ∧ c i < 1) → Aᴴ * A = 1 → CertP X Y c A
private theorem reflP_herm {k p : ℕ} (A : Mat k p) : (reflP A).IsHermitian := by
  show (reflP A)ᴴ = reflP A
  simp [reflP, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul]
private theorem diff_herm {d k : ℕ} (X Y : Mat d k) (M N : Mat k k) (hM : M.IsHermitian)
    (hN : N.IsHermitian) : (diff X Y M N).IsHermitian :=
  (isHermitian_mul_mul_conjTranspose X hM).sub (isHermitian_mul_mul_conjTranspose Y hN)
private def sn {k : ℕ} (c : Fin k → ℝ) (j : ℕ) : ℝ := if h : j < k then sig (c ⟨j, h⟩) else 0
private def vfun {k : ℕ} (d : ℕ) (c : Fin k → ℝ) (i : ℕ) : ℝ := sn c i - sn c (d - 1 - i)
private theorem sig_nonneg (c : ℝ) : 0 ≤ sig c := Real.sqrt_nonneg _
private theorem sig_sq (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) : sig c ^ 2 = 1 - c ^ 2 :=
  Real.sq_sqrt (by nlinarith)
private theorem sig_le_one (c : ℝ) : sig c ≤ 1 :=
  Real.sqrt_le_iff.2 ⟨zero_le_one, by nlinarith [sq_nonneg c]⟩
private theorem sig_pos (c : ℝ) (h0 : 0 ≤ c) (h1 : c < 1) : 0 < sig c :=
  Real.sqrt_pos.2 (by nlinarith)
private theorem sig_one : sig 1 = 0 := by simp [sig]
private theorem sn_fin {k : ℕ} (c : Fin k → ℝ) (i : Fin k) : sn c i = sig (c i) := by
  unfold sn
  rw [dif_pos i.2]
private theorem sn_nonneg {k : ℕ} (c : Fin k → ℝ) (j : ℕ) : 0 ≤ sn c j := by
  unfold sn
  split_ifs
  · exact sig_nonneg _
  · exact le_rfl
private theorem sn_anti {k : ℕ} (c : Fin k → ℝ) (hm : Monotone c) (h0 : ∀ i, 0 ≤ c i) :
    Antitone (sn c) := by
  intro a b hab
  unfold sn
  split_ifs with hb ha ha
  · have h := hm (show (⟨a, ha⟩ : Fin k) ≤ ⟨b, hb⟩ from hab)
    exact Real.sqrt_le_sqrt (by nlinarith [h0 ⟨a, ha⟩])
  · omega
  · exact sig_nonneg _
  · exact le_rfl
private theorem vfun_anti {k : ℕ} (d : ℕ) (c : Fin k → ℝ) (hm : Monotone c) (h0 : ∀ i, 0 ≤ c i) :
    Antitone fun i : Fin d => vfun d c i := by
  intro a b hab
  have h : (a : ℕ) ≤ b := hab
  exact sub_le_sub (sn_anti c hm h0 h) (sn_anti c hm h0 (by omega))
private theorem exists_rank {k : ℕ} (c : Fin k → ℝ) (hm : Monotone c) :
    ∃ r ≤ k, ∀ i : Fin k, c i < 1 ↔ (i : ℕ) < r := by
  classical
  have hP : ∃ n, ∀ i : Fin k, n ≤ (i : ℕ) → ¬ c i < 1 :=
    ⟨k, fun i hi => absurd i.2 (not_lt.2 hi)⟩
  refine ⟨Nat.find hP, Nat.find_min' hP fun i hi => absurd i.2 (not_lt.2 hi), fun i => ?_⟩
  constructor
  · intro h
    by_contra hn
    exact Nat.find_spec hP i (not_lt.1 hn) h
  · intro h
    by_contra hn
    have h2 : Nat.find hP ≤ (i : ℕ) := Nat.find_min' hP fun j hj hj1 =>
      hn (lt_of_le_of_lt (hm (show i ≤ j from hj)) hj1)
    omega
private theorem sn_zero {k r : ℕ} (c : Fin k → ℝ) (h1 : ∀ i, c i ≤ 1)
    (hr : ∀ i : Fin k, c i < 1 ↔ (i : ℕ) < r) (j : ℕ) (hj : r ≤ j) : sn c j = 0 := by
  unfold sn
  split_ifs with h
  · have h2 : ¬ c ⟨j, h⟩ < 1 := by
      rw [hr]
      exact not_lt.2 hj
    rw [le_antisymm (h1 _) (not_lt.1 h2), sig_one]
  · rfl
private theorem spectralVector_eq {d k r : ℕ} (c : Fin k → ℝ) (h0 : ∀ i, 0 ≤ c i) (h1 : ∀ i, c i ≤ 1)
    (hr : ∀ i : Fin k, c i < 1 ↔ (i : ℕ) < r) (hrk : r ≤ k) (h2r : 2 * r ≤ d) :
    spectralVector d c = List.ofFn fun i : Fin d => vfun d c i := by
  have hz := sn_zero c h1 hr
  have hsplit : (List.ofFn fun i => sig (c i)) =
      (List.ofFn fun i : Fin r => sn c i) ++ List.replicate (k - r) 0 := by
    refine List.ext_getElem (by simp; omega) fun i hi hi' => ?_
    have hik : i < k := by simpa using hi
    rw [List.getElem_ofFn, List.getElem_append]
    split_ifs with h
    · rw [List.getElem_ofFn]
      exact (sn_fin c ⟨i, hik⟩).symm
    · have h3 : r ≤ i := by simpa using h
      rw [List.getElem_replicate]
      exact (sn_fin c ⟨i, hik⟩).symm.trans (hz i h3)
  have hfil : (List.ofFn fun i => sig (c i)).filter (fun x => decide (0 < x)) =
      List.ofFn fun i : Fin r => sn c i := by
    have ha : (List.ofFn fun i : Fin r => sn c i).filter (fun x => decide (0 < x)) =
        List.ofFn fun i : Fin r => sn c i := by
      refine List.filter_eq_self.2 fun x hx => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      have hik : (i : ℕ) < k := lt_of_lt_of_le i.2 hrk
      have h3 : sn c i = sig (c ⟨i, hik⟩) := sn_fin c ⟨i, hik⟩
      rw [decide_eq_true_eq, h3]
      exact sig_pos _ (h0 _) ((hr _).2 i.2)
    have hb : (List.replicate (k - r) (0 : ℝ)).filter (fun x => decide (0 < x)) = [] := by
      refine List.filter_eq_nil_iff.2 fun x hx => ?_
      rw [List.eq_of_mem_replicate hx]
      simp
    rw [hsplit, List.filter_append, ha, hb, List.append_nil]
  unfold spectralVector signedSpectrum
  simp only [hfil, List.length_ofFn]
  refine List.ext_getElem (by simp; omega) fun i hi hi' => ?_
  have hid : i < d := by simpa using hi'
  rw [List.getElem_ofFn, List.getElem_append]
  split_ifs with hA
  · rw [List.getElem_append]
    split_ifs with hB
    · have hir : i < r := by simpa using hB
      rw [List.getElem_ofFn]
      show sn c i = sn c i - sn c (d - 1 - i)
      rw [hz (d - 1 - i) (by omega), sub_zero]
    · have h3 : r ≤ i := by simpa using hB
      have h4 : i < r + (d - 2 * r) := by simpa using hA
      rw [List.getElem_replicate]
      show (0 : ℝ) = sn c i - sn c (d - 1 - i)
      rw [hz i h3, hz (d - 1 - i) (by omega), sub_zero]
  · have h3 : r + (d - 2 * r) ≤ i := by simpa using hA
    rw [List.getElem_map, List.getElem_reverse, List.getElem_ofFn]
    show _ = sn c i - sn c (d - 1 - i)
    rw [hz i (by omega), zero_sub]
    refine congrArg (fun n => -sn c n) ?_
    simp only [List.length_ofFn, List.length_append, List.length_replicate]
    omega
private theorem sum_vfun {k : ℕ} (d : ℕ) (c : Fin k → ℝ) : ∑ i ∈ Finset.range d, vfun d c i = 0 := by
  unfold vfun
  rw [Finset.sum_sub_distrib, Finset.sum_range_reflect (sn c) d, sub_self]
private theorem vfun_reflect {k d i : ℕ} (c : Fin k → ℝ) (hi : i < d) :
    vfun d c (d - 1 - i) = -vfun d c i := by
  unfold vfun
  rw [show d - 1 - (d - 1 - i) = i by omega, neg_sub]
private theorem one_sub_lkD {k : ℕ} (a : Fin k → ℝ) : (1 : Mat k k) - lkD a = lkD fun i => 1 - a i := by
  ext i j
  by_cases h : i = j
  · subst h
    rw [Matrix.sub_apply, Matrix.one_apply_eq, lkD_app, lkD_app, Complex.ofReal_sub,
      Complex.ofReal_one]
  · rw [Matrix.sub_apply, Matrix.one_apply_ne h, lkD_ne _ h, lkD_ne _ h, sub_zero]
private theorem frame_split {d k : ℕ} (X Y : Mat d k) (c : Fin k → ℝ) (hP : Principal X Y c) :
    ∃ U0 : Mat d k, Xᴴ * U0 = 0 ∧ (U0ᴴ * U0 = lkD fun i => if c i < 1 then 1 else 0) ∧
      Y = X * lkD c + U0 * lkD fun i => sig (c i) := by
  obtain ⟨hX, hY, hXY, -, h0, h1⟩ := hP
  have hX' : Xᴴ * X = 1 := hX
  have hY' : Yᴴ * Y = 1 := hY
  have hXY' : Xᴴ * Y = lkD c := hXY
  have hYX := lk_cos_symm X Y c hXY'
  obtain ⟨E, hE⟩ : ∃ E : Mat d k, E = Y - X * lkD c := ⟨_, rfl⟩
  have hXE : Xᴴ * E = 0 := by
    rw [hE, Matrix.mul_sub, hXY', ← Matrix.mul_assoc, hX', Matrix.one_mul, sub_self]
  have hEE : Eᴴ * E = lkD fun i => 1 - c i * c i := by
    have h2 : Eᴴ = Yᴴ - lkD c * Xᴴ := by
      rw [hE, conjTranspose_sub, conjTranspose_mul, lkD_star]
    rw [h2, Matrix.sub_mul, Matrix.mul_assoc (lkD c), hXE, Matrix.mul_zero, sub_zero, hE,
      Matrix.mul_sub, hY', ← Matrix.mul_assoc, hYX, lkD_mul, one_sub_lkD]
  refine ⟨E * lkD fun i => (sig (c i))⁻¹, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, hXE, Matrix.zero_mul]
  · have h2 : (E * lkD fun i => (sig (c i))⁻¹)ᴴ * (E * lkD fun i => (sig (c i))⁻¹) =
        (lkD fun i => (sig (c i))⁻¹) * (Eᴴ * E) * lkD fun i => (sig (c i))⁻¹ := by
      rw [conjTranspose_mul, lkD_star]
      simp only [Matrix.mul_assoc]
    rw [h2, hEE, lkD_mul, lkD_mul]
    refine congrArg lkD (funext fun i => ?_)
    split_ifs with h
    · have hs := sig_pos _ (h0 i) h
      have h3 : 1 - c i * c i = sig (c i) * sig (c i) := by
        nlinarith [sig_sq _ (h0 i) (h1 i)]
      rw [h3]
      field_simp
    · rw [le_antisymm (h1 i) (not_lt.1 h), sig_one]
      simp
  · have hfix : (E * lkD fun i => (sig (c i))⁻¹ * sig (c i)) = E := by
      ext a i
      rw [mul_diagonal]
      dsimp only
      by_cases h : c i < 1
      · rw [inv_mul_cancel₀ (sig_pos _ (h0 i) h).ne', Complex.ofReal_one, mul_one]
      · have hc : c i = 1 := le_antisymm (h1 i) (not_lt.1 h)
        have hcol : lkN (fun s => E s i) ≤ 0 := by
          rw [lk_col, hEE, lkD_app, Complex.ofReal_re, hc]
          norm_num
        have h3 : E a i = 0 := congrFun (lkN_eq_zero _ hcol) a
        rw [h3, zero_mul]
    rw [Matrix.mul_assoc, lkD_mul, hfix, hE]
    exact (add_sub_cancel _ _).symm
private theorem comb_gram {d k : ℕ} (X U : Mat d k) (e : Fin k → ℝ) (hX : Xᴴ * X = 1) (hXU : Xᴴ * U = 0)
    (hU : Uᴴ * U = lkD e) (a b a' b' : Fin k → ℝ) :
    (X * lkD a + U * lkD b)ᴴ * (X * lkD a' + U * lkD b') =
      lkD fun i => a i * a' i + b i * e i * b' i := by
  have hUX : Uᴴ * X = 0 := by
    have h := congrArg conjTranspose hXU
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at h
  have key : ∀ (P Q : Mat d k) (u v : Fin k → ℝ),
      (P * lkD u)ᴴ * (Q * lkD v) = lkD u * (Pᴴ * Q) * lkD v := by
    intro P Q u v
    rw [conjTranspose_mul, lkD_star]
    simp only [Matrix.mul_assoc]
  rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, key, key, key, key,
    hX, hXU, hUX, hU]
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, lkD_mul]
  rw [diagonal_add]
  exact congrArg diagonal (funext fun i => by push_cast; ring)
private theorem planes {d k : ℕ} (X Y : Mat d k) (c : Fin k → ℝ) (hP : Principal X Y c) :
    ∃ P Q : Mat d k, (∀ i j, c i < 1 → c j < 1 → (Pᴴ * P) i j = (1 : Mat k k) i j ∧
        (Qᴴ * Q) i j = (1 : Mat k k) i j ∧ (Pᴴ * Q) i j = 0) ∧
      X * Xᴴ - Y * Yᴴ =
        P * (lkD fun i => sig (c i)) * Pᴴ - Q * (lkD fun i => sig (c i)) * Qᴴ := by
  obtain ⟨U, hXU, hUU, hYeq⟩ := frame_split X Y c hP
  obtain ⟨hX, -, -, -, h0, h1⟩ := hP
  have hX' : Xᴴ * X = 1 := hX
  obtain ⟨α, hα⟩ : ∃ α : Fin k → ℝ, ∀ i, α i = Real.sqrt ((1 + sig (c i)) / 2) :=
    ⟨_, fun i => rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : Fin k → ℝ, ∀ i, β i = Real.sqrt ((1 - sig (c i)) / 2) :=
    ⟨_, fun i => rfl⟩
  have hα2 : ∀ i, α i ^ 2 = (1 + sig (c i)) / 2 := fun i => by
    rw [hα i, Real.sq_sqrt (by linarith [sig_nonneg (c i)])]
  have hβ2 : ∀ i, β i ^ 2 = (1 - sig (c i)) / 2 := fun i => by
    rw [hβ i, Real.sq_sqrt (by linarith [sig_le_one (c i)])]
  have hs2 : ∀ i, sig (c i) ^ 2 = 1 - c i ^ 2 := fun i => sig_sq _ (h0 i) (h1 i)
  have hαβ : ∀ i, α i * β i = c i / 2 := by
    intro i
    have h : (α i * β i) ^ 2 = (c i / 2) ^ 2 := by
      rw [mul_pow, hα2, hβ2]
      nlinarith [hs2 i]
    refine (sq_eq_sq₀ (mul_nonneg ?_ ?_) (by linarith [h0 i])).1 h
    · rw [hα i]
      exact Real.sqrt_nonneg _
    · rw [hβ i]
      exact Real.sqrt_nonneg _
  obtain ⟨P, hPd⟩ : ∃ P : Mat d k, P = X * lkD α + U * lkD (fun i => -β i) := ⟨_, rfl⟩
  obtain ⟨Q, hQd⟩ : ∃ Q : Mat d k, Q = X * lkD β + U * lkD α := ⟨_, rfl⟩
  refine ⟨P, Q, fun i j hi hj => ?_, ?_⟩
  · have hPP : Pᴴ * P = lkD fun i => α i * α i + -β i * (if c i < 1 then 1 else 0) * -β i := by
      rw [hPd]
      exact comb_gram X U _ hX' hXU hUU _ _ _ _
    have hQQ : Qᴴ * Q = lkD fun i => β i * β i + α i * (if c i < 1 then 1 else 0) * α i := by
      rw [hQd]
      exact comb_gram X U _ hX' hXU hUU _ _ _ _
    have hPQ : Pᴴ * Q = lkD fun i => α i * β i + -β i * (if c i < 1 then 1 else 0) * α i := by
      rw [hPd, hQd]
      exact comb_gram X U _ hX' hXU hUU _ _ _ _
    rw [hPP, hQQ, hPQ]
    by_cases hij : i = j
    · subst hij
      simp only [lkD_app, Matrix.one_apply_eq, if_pos hi]
      refine ⟨?_, ?_, ?_⟩
      · rw [show α i * α i + -β i * 1 * -β i = 1 by nlinarith [hα2 i, hβ2 i], Complex.ofReal_one]
      · rw [show β i * β i + α i * 1 * α i = 1 by nlinarith [hα2 i, hβ2 i], Complex.ofReal_one]
      · rw [show α i * β i + -β i * 1 * α i = 0 by ring, Complex.ofReal_zero]
    · simp only [lkD_ne _ hij, Matrix.one_apply_ne hij, and_self]
  · have hYe : ∀ a i, Y a i = X a i * (c i : ℂ) + U a i * (sig (c i) : ℂ) := by
      intro a i
      conv_lhs => rw [hYeq]
      rw [Matrix.add_apply, mul_diagonal, mul_diagonal]
    have hPe : ∀ a i, P a i = X a i * (α i : ℂ) + U a i * ((-β i : ℝ) : ℂ) := by
      intro a i
      rw [hPd, Matrix.add_apply, mul_diagonal, mul_diagonal]
    have hQe : ∀ a i, Q a i = X a i * (β i : ℂ) + U a i * (α i : ℂ) := by
      intro a i
      rw [hQd, Matrix.add_apply, mul_diagonal, mul_diagonal]
    ext a b
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
      Matrix.mul_apply, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : (α i : ℂ) ^ 2 - (β i : ℂ) ^ 2 = (sig (c i) : ℂ) := by
      have h : α i ^ 2 - β i ^ 2 = sig (c i) := by rw [hα2, hβ2]; ring
      exact_mod_cast h
    have e2 : 2 * (α i : ℂ) * (β i : ℂ) = (c i : ℂ) := by
      have h : 2 * α i * β i = c i := by rw [mul_assoc, hαβ]; ring
      exact_mod_cast h
    have e3 : (sig (c i) : ℂ) ^ 2 = 1 - (c i : ℂ) ^ 2 := by exact_mod_cast hs2 i
    simp only [conjTranspose_apply, mul_diagonal, hYe, hPe, hQe, star_add, star_mul',
      Complex.star_def, Complex.conj_ofReal, Complex.ofReal_neg, map_neg]
    linear_combination (-(X a i * (starRingEnd ℂ) (X b i))) * e3 +
      ((sig (c i) : ℂ) * (U a i * (starRingEnd ℂ) (U b i) -
        X a i * (starRingEnd ℂ) (X b i))) * e1 +
      ((sig (c i) : ℂ) * (X a i * (starRingEnd ℂ) (U b i) +
        U a i * (starRingEnd ℂ) (X b i))) * e2
private theorem extend_family {ι : Type*} {d : ℕ} (f : ι → Fin d) (hf : Function.Injective f)
    (v : ι → EuclideanSpace ℂ (Fin d)) (s : Set ι) (hv : Orthonormal ℂ (s.domRestrict v)) :
    ∃ b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)), ∀ i ∈ s, b (f i) = v i := by
  classical
  have hV : Orthonormal ℂ ((f '' s).domRestrict (Function.extend f v 0)) := by
    refine orthonormal_iff_ite.2 ?_
    rintro ⟨_, i, hi, rfl⟩ ⟨_, j, hj, rfl⟩
    have h := orthonormal_iff_ite.1 hv ⟨i, hi⟩ ⟨j, hj⟩
    show inner ℂ (Function.extend f v 0 (f i)) (Function.extend f v 0 (f j)) = _
    rw [hf.extend_apply, hf.extend_apply]
    refine h.trans ?_
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg fun e => hij (congrArg Subtype.val e),
        if_neg fun e => hij (hf (congrArg Subtype.val e))]
  obtain ⟨b, hb⟩ := hV.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  refine ⟨b, fun i hi => ?_⟩
  rw [hb (f i) ⟨i, hi, rfl⟩, hf.extend_apply]
private theorem proj_diag {d k r : ℕ} (X Y : Mat d k) (c : Fin k → ℝ) (hP : Principal X Y c)
    (hrk : r ≤ k) (hr : ∀ i : Fin k, c i < 1 ↔ (i : ℕ) < r) :
    2 * r ≤ d ∧ ∃ W : Mat d d, Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      X * Xᴴ - Y * Yᴴ = W * (lkD fun i : Fin d => vfun d c i) * Wᴴ := by
  obtain ⟨P, Q, hG, hD⟩ := planes X Y c hP
  have h1 : ∀ i, c i ≤ 1 := hP.2.2.2.2.2
  have hz := sn_zero c h1 hr
  obtain ⟨ι, hι⟩ : ∃ ι : Fin r → Fin k, ι = Fin.castLE hrk := ⟨_, rfl⟩
  have hιv : ∀ j, (ι j : ℕ) = j := fun j => by rw [hι]; rfl
  have hinj : Function.Injective ι := by
    rw [hι]
    exact Fin.castLE_injective hrk
  have hc : ∀ j, c (ι j) < 1 := fun j => (hr _).2 (by rw [hιv]; exact j.2)
  obtain ⟨g, hg⟩ : ∃ g : Fin r ⊕ Fin r → EuclideanSpace ℂ (Fin d),
      g = Sum.elim (fun j => lkVec P (ι j)) (fun j => lkVec Q (ι j)) := ⟨_, rfl⟩
  have hone : ∀ a b : Fin r, (1 : Mat k k) (ι a) (ι b) = if a = b then 1 else 0 := by
    intro a b
    rw [Matrix.one_apply]
    simp only [hinj.eq_iff]
  have horth : Orthonormal ℂ g := by
    refine orthonormal_iff_ite.2 ?_
    rintro (a | a) (b | b)
    · rw [hg]
      simp only [Sum.elim_inl, Sum.inl.injEq]
      rw [lk_inner_vec, (hG _ _ (hc a) (hc b)).1, hone]
    · rw [hg]
      simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, if_false]
      rw [lk_inner_vec, (hG _ _ (hc a) (hc b)).2.2]
    · rw [hg]
      simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, if_false]
      have h : Qᴴ * P = (Pᴴ * Q)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
      rw [lk_inner_vec, h, conjTranspose_apply, (hG _ _ (hc b) (hc a)).2.2, star_zero]
    · rw [hg]
      simp only [Sum.elim_inr, Sum.inr.injEq]
      rw [lk_inner_vec, (hG _ _ (hc a) (hc b)).2.1, hone]
  have h2r : 2 * r ≤ d := by
    have h := horth.linearIndependent.fintype_card_le_finrank
    rw [Fintype.card_sum, Fintype.card_fin, finrank_euclideanSpace_fin] at h
    omega
  obtain ⟨F, hF1, hF2⟩ : ∃ F : Fin r ⊕ Fin r → Fin d,
      (∀ j : Fin r, (F (Sum.inl j) : ℕ) = j) ∧
      (∀ j : Fin r, (F (Sum.inr j) : ℕ) = d - 1 - j) :=
    ⟨Sum.elim (fun j => ⟨j, by omega⟩) (fun j => ⟨d - 1 - j, by omega⟩), fun j => rfl,
      fun j => rfl⟩
  have hFinj : Function.Injective F := by
    rintro (a | a) (b | b) h
    all_goals have h' := congrArg Fin.val h
    all_goals simp only [hF1, hF2] at h'
    · exact congrArg Sum.inl (Fin.ext h')
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  obtain ⟨b, hb⟩ := extend_family F hFinj g Set.univ (horth.comp _ Subtype.val_injective)
  have hW1 : (lkMat b)ᴴ * lkMat b = 1 := (lk_orth (lkMat b)).1 b.orthonormal
  refine ⟨h2r, lkMat b, hW1, mul_eq_one_comm.1 hW1, ?_⟩
  rw [hD]
  ext x y
  have hentry : ∀ (W : Mat d d) (v : Fin d → ℝ),
      (W * lkD v * Wᴴ) x y = ∑ i, W x i * (v i : ℂ) * star (W y i) := by
    intro W v
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_diagonal, conjTranspose_apply]
  have hentry' : ∀ (R : Mat d k), (R * (lkD fun i => sig (c i)) * Rᴴ) x y =
      ∑ j : Fin r, R x (ι j) * (sig (c (ι j)) : ℂ) * star (R y (ι j)) := by
    intro R
    rw [Matrix.mul_apply]
    refine (Fintype.sum_of_injective ι hinj _ _ (fun i hi => ?_) (fun j => ?_)).symm
    · have h : r ≤ (i : ℕ) := by
        by_contra hn
        exact hi ⟨⟨i, not_le.1 hn⟩, Fin.ext (by rw [hιv])⟩
      have h0 : sig (c i) = 0 := (sn_fin c i).symm.trans (hz _ h)
      rw [mul_diagonal]
      dsimp only
      rw [h0, Complex.ofReal_zero, mul_zero, zero_mul]
    · rw [mul_diagonal, conjTranspose_apply]
  have hW : (lkMat b * (lkD fun i : Fin d => vfun d c i) * (lkMat b)ᴴ) x y =
      ∑ a : Fin r ⊕ Fin r, lkMat b x (F a) * (vfun d c (F a) : ℂ) * star (lkMat b y (F a)) := by
    rw [hentry]
    refine (Fintype.sum_of_injective F hFinj _ _ (fun i hi => ?_) (fun a => rfl)).symm
    have h3 : r ≤ (i : ℕ) := by
      by_contra hn
      exact hi ⟨Sum.inl ⟨i, not_le.1 hn⟩, Fin.ext (by rw [hF1])⟩
    have h4 : r ≤ d - 1 - (i : ℕ) := by
      by_contra hn
      have hid := i.2
      exact hi ⟨Sum.inr ⟨d - 1 - i, not_le.1 hn⟩, Fin.ext (by rw [hF2]; show d - 1 - (d - 1 - (i : ℕ)) = i; omega)⟩
    have h0 : vfun d c i = 0 := by
      unfold vfun
      rw [hz _ h3, hz _ h4, sub_zero]
    rw [h0, Complex.ofReal_zero, mul_zero, zero_mul]
  have hcol : ∀ a, lkMat b x (F a) = (g a).ofLp x ∧ lkMat b y (F a) = (g a).ofLp y := by
    intro a
    have h := hb a (Set.mem_univ a)
    exact ⟨congrArg (fun w : EuclideanSpace ℂ (Fin d) => w.ofLp x) h,
      congrArg (fun w : EuclideanSpace ℂ (Fin d) => w.ofLp y) h⟩
  have hsig : ∀ j : Fin r, sn c j = sig (c (ι j)) := fun j => by
    rw [← sn_fin, hιv]
  have vP : ∀ j : Fin r, vfun d c (F (Sum.inl j)) = sig (c (ι j)) := by
    intro j
    have := j.2
    unfold vfun
    rw [hF1, hz (d - 1 - j) (by omega), sub_zero, hsig]
  have vQ : ∀ j : Fin r, vfun d c (F (Sum.inr j)) = -sig (c (ι j)) := by
    intro j
    have := j.2
    unfold vfun
    rw [hF2, show d - 1 - (d - 1 - (j : ℕ)) = j by omega, hz (d - 1 - j) (by omega), zero_sub,
      hsig]
  rw [Matrix.sub_apply, hentry', hentry', hW, Fintype.sum_sum_type, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
    (Finset.sum_congr rfl fun j _ => ?_)
  · rw [(hcol _).1, (hcol _).2, vP, hg]
    rfl
  · rw [(hcol _).1, (hcol _).2, vQ, hg, Complex.ofReal_neg, mul_neg, neg_mul]
    rfl
private theorem principalChange_proved : PrincipalChange := by
  intro d k X Y hX hY
  have hX' : Xᴴ * X = 1 := hX
  have hY' : Yᴴ * Y = 1 := hY
  obtain ⟨U, V, c, hU1, hU2, hV1, hV2, hc, hc0, hd⟩ := lk_svd (Xᴴ * Y)
  have hiso : ∀ (Z : Mat d k) (W : Mat k k), Zᴴ * Z = 1 → Wᴴ * W = 1 →
      (Z * W)ᴴ * (Z * W) = 1 := by
    intro Z W hZ hW
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Zᴴ, hZ, Matrix.one_mul, hW]
  have hXY : (X * U)ᴴ * (Y * V) = lkD c := by
    rw [← hd, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  exact ⟨U, V, c, hU1, hU2, hV1, hV2, hiso X U hX' hU1, hiso Y V hY' hV1, hXY, hc, hc0,
    lk_cos_le _ _ c (hiso X U hX' hU1) (hiso Y V hY' hV1) hXY⟩
private theorem projectionSpectrum_proved : ProjectionSpectrum := by
  intro d k X Y c hD hP
  have hm : Monotone c := hP.2.2.2.1
  have h0 : ∀ i, 0 ≤ c i := hP.2.2.2.2.1
  have h1 : ∀ i, c i ≤ 1 := hP.2.2.2.2.2
  obtain ⟨r, hrk, hr⟩ := exists_rank c hm
  obtain ⟨h2r, W, -, hW2, hW⟩ := proj_diag X Y c hP hrk hr
  rw [spectralVector_eq c h0 h1 hr hrk h2r]
  refine List.ext_getElem (by rw [eigs_length, List.length_ofFn]) fun i hi hi' => ?_
  have hid : i < d := by simpa using hi'
  have h := lk_eigs_of_diag _ W hD (fun j : Fin d => vfun d c j) (vfun_anti d c hm h0) hW2 hW
    ⟨i, hid⟩
  rw [List.getD_eq_getElem _ _ hi] at h
  rw [List.getElem_ofFn]
  exact h
private theorem take_sum_getD (l : List ℝ) : ∀ j, (l.take j).sum = ∑ i ∈ Finset.range j, l.getD i 0 := by
  induction l with
  | nil => intro j; simp
  | cons a l ih =>
    intro j
    cases j with
    | zero => simp
    | succ j =>
      rw [List.take_succ_cons, List.sum_cons, ih, Finset.sum_range_succ']
      simp [add_comm]
private theorem majorized_iff {d k : ℕ} (X Y : Mat d k) (c : Fin k → ℝ) (hP : Principal X Y c)
    (D : Mat d d) (hD : D.IsHermitian) :
    Majorized (eigs D hD) (spectralVector d c) ↔
      (∀ j ≤ d, ∑ i ∈ Finset.range j, (eigs D hD).getD i 0 ≤
          ∑ i ∈ Finset.range j, vfun d c i) ∧
        ∑ i ∈ Finset.range d, (eigs D hD).getD i 0 = 0 := by
  have hm : Monotone c := hP.2.2.2.1
  have h0 : ∀ i, 0 ≤ c i := hP.2.2.2.2.1
  have h1 : ∀ i, c i ≤ 1 := hP.2.2.2.2.2
  obtain ⟨r, hrk, hr⟩ := exists_rank c hm
  obtain ⟨h2r, -⟩ := proj_diag X Y c hP hrk hr
  have hv := spectralVector_eq (d := d) c h0 h1 hr hrk h2r
  have hlen : (spectralVector d c).length = d := by rw [hv, List.length_ofFn]
  have hlen' : (eigs D hD).length = d := eigs_length _ _
  have htake : ∀ j ≤ d, ((spectralVector d c).take j).sum =
      ∑ i ∈ Finset.range j, vfun d c i := by
    intro j hj
    rw [take_sum_getD]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hid : i < d := lt_of_lt_of_le (Finset.mem_range.1 hi) hj
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hid)]
    simp only [hv, List.getElem_ofFn]
  have hsumE : (eigs D hD).sum = ∑ i ∈ Finset.range d, (eigs D hD).getD i 0 := by
    rw [← take_sum_getD, List.take_of_length_le hlen'.le]
  have hsumV : (spectralVector d c).sum = 0 := by
    have h := htake d le_rfl
    rwa [List.take_of_length_le hlen.le, sum_vfun] at h
  unfold Majorized
  rw [hlen, hlen', hsumE, hsumV]
  constructor
  · rintro ⟨-, h2, h3⟩
    refine ⟨fun j hj => ?_, h2⟩
    have h := h3 j hj
    rwa [take_sum_getD, htake j hj] at h
  · rintro ⟨h3, h2⟩
    refine ⟨rfl, h2, fun j hj => ?_⟩
    rw [take_sum_getD, htake j hj]
    exact h3 j hj
private def Rc {d k : ℕ} (A : Mat d d) (hA : A.IsHermitian) (c : Fin k → ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, spread A hA (j + 1) * sn c j
private theorem dot_vfun {d k r : ℕ} (A : Mat d d) (hA : A.IsHermitian) (c : Fin k → ℝ)
    (h1 : ∀ i, c i ≤ 1) (hr : ∀ i : Fin k, c i < 1 ↔ (i : ℕ) < r) (hrk : r ≤ k)
    (h2r : 2 * r ≤ d) :
    ∑ i ∈ Finset.range d, (eigs A hA).getD i 0 * vfun d c i = Rc A hA c := by
  have hz := sn_zero c h1 hr
  have hrefl : ∑ i ∈ Finset.range d, (eigs A hA).getD i 0 * sn c (d - 1 - i) =
      ∑ i ∈ Finset.range d, (eigs A hA).getD (d - 1 - i) 0 * sn c i := by
    rw [← Finset.sum_range_reflect (fun i => (eigs A hA).getD (d - 1 - i) 0 * sn c i) d]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [show d - 1 - (d - 1 - i) = i by omega]
  have hL : ∑ i ∈ Finset.range d, (eigs A hA).getD i 0 * vfun d c i =
      ∑ i ∈ Finset.range r, ((eigs A hA).getD i 0 - (eigs A hA).getD (d - 1 - i) 0) * sn c i := by
    simp only [vfun, mul_sub]
    rw [Finset.sum_sub_distrib, hrefl, ← Finset.sum_sub_distrib]
    simp only [← sub_mul]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
    rw [hz i (by simpa using hi), mul_zero]
  have hR : Rc A hA c = ∑ j ∈ Finset.range r, spread A hA (j + 1) * sn c j := by
    symm
    refine Finset.sum_subset (Finset.range_mono hrk) fun i _ hi => ?_
    rw [hz i (by simpa using hi), mul_zero]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.1 hj
  unfold spread
  rw [if_pos (⟨by omega, by omega⟩ : 1 ≤ j + 1 ∧ 2 * (j + 1) ≤ d), Nat.add_sub_cancel,
    show d - (j + 1) = d - 1 - j by omega]
private theorem trace_le_Rc {d k : ℕ} (X Y : Mat d k) (c : Fin k → ℝ) (hP : Principal X Y c)
    (A D : Mat d d) (hA : A.IsHermitian) (hD : D.IsHermitian) (hd : 0 < d)
    (hmaj : Majorized (eigs D hD) (spectralVector d c)) : (A * D).trace.re ≤ Rc A hA c := by
  obtain ⟨hle, htot⟩ := (majorized_iff X Y c hP D hD).1 hmaj
  have hm : Monotone c := hP.2.2.2.1
  have h1 : ∀ i, c i ≤ 1 := hP.2.2.2.2.2
  obtain ⟨r, hrk, hr⟩ := exists_rank c hm
  obtain ⟨h2r, -⟩ := proj_diag X Y c hP hrk hr
  refine (sp_trace_le_eigs A D hA hD).trans ?_
  rw [← dot_vfun A hA c h1 hr hrk h2r]
  have hd' : d - 1 + 1 = d := by omega
  have h := abel_majorisation (fun i => (eigs A hA).getD i 0) (fun i => (eigs D hD).getD i 0)
    (fun i => vfun d c i) (d - 1)
    (fun i hi => sp_getD_antitone A hA i (i + 1) (by omega) (by omega))
    (fun p hp => hle p (by omega)) (by rw [hd', htot, sum_vfun])
  rwa [hd'] at h
private theorem tr_conj {k : ℕ} (U : Mat k k) (hU : Uᴴ * U = 1) (a : Fin k → ℝ) :
    (U * lkD a * Uᴴ).trace.re = ∑ i, a i := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, lk_tr_D]
private theorem contraction_trace_le {k p : ℕ} (K N : Mat k k) (hK : K.IsHermitian) (hN : N.IsHermitian)
    (hc : ∀ i : Fin k, |(eigs N hN).getD i.val 0| ≤ 1) (h1p : 1 ≤ p) (hpk : p + 1 ≤ k)
    (htr : N.trace = (((k : ℝ) - 2 * p : ℝ) : ℂ)) :
    (K * N).trace.re ≤
      ∑ i ∈ Finset.range k, (if i < k - p then (1 : ℝ) else -1) * (eigs K hK).getD i 0 := by
  have h1 := sp_trace_le_eigs K N hK hN
  have h2 : ∑ i ∈ Finset.range k, (eigs N hN).getD i 0 = (k : ℝ) - 2 * p := by
    rw [← sp_trace_eq_eigs N hN, htr, Complex.ofReal_re]
  have h3 : ∑ i ∈ Finset.range k, (if i < k - p then (1 : ℝ) else -1) = (k : ℝ) - 2 * p := by
    have hsplit : ∑ i ∈ Finset.range k, (if i < k - p then (1 : ℝ) else -1) =
        ∑ i ∈ Finset.range (k - p + p), (if i < k - p then (1 : ℝ) else -1) := by
      rw [show k - p + p = k by omega]
    have hfirst : ∑ i ∈ Finset.range (k - p), (if i < k - p then (1 : ℝ) else -1) =
        ((k - p : ℕ) : ℝ) := by
      rw [Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.1 hi)]
      simp
    have hlast : ∑ i ∈ Finset.range p, (if k - p + i < k - p then (1 : ℝ) else -1) =
        -(p : ℝ) := by
      rw [Finset.sum_congr rfl fun i _ => if_neg (by omega : ¬ k - p + i < k - p)]
      simp
    rw [hsplit, Finset.sum_range_add, hfirst, hlast, Nat.cast_sub (by omega : p ≤ k)]
    ring
  obtain ⟨t, ht⟩ : ∃ t, t = (eigs K hK).getD (k - p) 0 := ⟨_, rfl⟩
  have h4 : 0 ≤ ∑ i ∈ Finset.range k, ((eigs K hK).getD i 0 - t) *
      ((if i < k - p then (1 : ℝ) else -1) - (eigs N hN).getD i 0) := by
    refine Finset.sum_nonneg fun i hi => ?_
    have hik := Finset.mem_range.1 hi
    have hn := abs_le.1 (hc ⟨i, hik⟩)
    split_ifs with h
    · refine mul_nonneg (sub_nonneg.2 ?_) (sub_nonneg.2 hn.2)
      rw [ht]
      exact sp_getD_antitone K hK i (k - p) h.le (by omega)
    · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 ?_) (by linarith [hn.1])
      rw [ht]
      exact sp_getD_antitone K hK (k - p) i (not_lt.1 h) hik
  have h5 : ∑ i ∈ Finset.range k, ((eigs K hK).getD i 0 - t) *
      ((if i < k - p then (1 : ℝ) else -1) - (eigs N hN).getD i 0) =
      ∑ i ∈ Finset.range k, (if i < k - p then (1 : ℝ) else -1) * (eigs K hK).getD i 0 -
        ∑ i ∈ Finset.range k, (eigs K hK).getD i 0 * (eigs N hN).getD i 0 -
        t * (∑ i ∈ Finset.range k, (if i < k - p then (1 : ℝ) else -1) -
          ∑ i ∈ Finset.range k, (eigs N hN).getD i 0) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h5, h2, h3, sub_self, mul_zero, sub_zero] at h4
  linarith
private theorem level_le (hCert : PrincipalCertP) {d k p : ℕ} (A : Mat d d) (X Y : Mat d k)
    (c : Fin k → ℝ) (hA : A.IsHermitian) (hP : Principal X Y c)
    (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian) (h1p : 1 ≤ p)
    (hpk : p + 1 ≤ k) : phi (change hX hY) p ≤ Rc A hA c := by
  obtain ⟨U, h, -, hg, hU1, hU2, hdH⟩ := sp_diag (Xᴴ * A * X) hX
  obtain ⟨e, he⟩ : ∃ e : Fin p → Fin k, ∀ j, (e j : ℕ) = k - p + j :=
    ⟨fun j => ⟨k - p + j, by omega⟩, fun j => rfl⟩
  have hinj : Function.Injective e := by
    intro a b hab
    have h' := congrArg Fin.val hab
    rw [he, he] at h'
    exact Fin.ext (by omega)
  obtain ⟨Ap, hAp⟩ : ∃ Ap : Mat k p, Ap = U.submatrix id e := ⟨_, rfl⟩
  have hApA : Apᴴ * Ap = 1 := by
    rw [hAp]
    exact lk_isom_sub U hU1 e hinj
  obtain ⟨m, hm⟩ : ∃ m : Fin k → ℝ, ∀ i, m i = if (i : ℕ) < k - p then 1 else -1 :=
    ⟨_, fun i => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin k → ℝ, ∀ i, q i = if (i : ℕ) < k - p then 0 else 1 :=
    ⟨_, fun i => rfl⟩
  have hproj : Ap * Apᴴ = U * lkD q * Uᴴ := by
    ext a b
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_of_injective e hinj _ _ (fun i hi => ?_) (fun j => ?_)
    · have hik : (i : ℕ) < k - p := by
        by_contra hn
        have hi2 := i.2
        refine hi ⟨⟨i - (k - p), by omega⟩, Fin.ext ?_⟩
        rw [he]
        show k - p + ((i : ℕ) - (k - p)) = i
        omega
      rw [mul_diagonal, hq, if_pos hik, Complex.ofReal_zero, mul_zero, zero_mul]
    · have h' : q (e j) = 1 := by
        rw [hq, if_neg]
        rw [he]
        omega
      rw [mul_diagonal, h', Complex.ofReal_one, mul_one, hAp]
      rfl
  have hmq : (1 : Mat k k) - (2 : ℂ) • lkD q = lkD m := by
    ext a b
    by_cases hab : a = b
    · subst hab
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, lkD_app, lkD_app, hm, hq,
        smul_eq_mul]
      split_ifs <;> push_cast <;> ring
    · rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hab, lkD_ne _ hab,
        lkD_ne _ hab, smul_zero, sub_zero]
  have hM : reflP Ap = U * lkD m * Uᴴ := by
    unfold reflP
    rw [hproj, ← hmq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU2, Matrix.mul_smul,
      Matrix.smul_mul]
  obtain ⟨N, hN, hNc, hNt, hD, hmaj⟩ := hCert X Y c Ap h1p hpk hP hApA
  have hd : 0 < d := by
    have := sp_isometry_le X hP.1
    omega
  have hbound := trace_le_Rc X Y c hP A _ hA hD hd hmaj
  have htr : (A * diff X Y (reflP Ap) N).trace =
      (reflP Ap * (Xᴴ * A * X)).trace - (N * (Yᴴ * A * Y)).trace := by
    unfold diff
    rw [Matrix.mul_sub, trace_sub, lk_tr_move, lk_tr_move]
  have hMH : (reflP Ap * (Xᴴ * A * X)).trace.re = ∑ i, m i * h i := by
    have h' : reflP Ap * (Xᴴ * A * X) = U * lkD (fun i => m i * h i) * Uᴴ := by
      have h2 : (U * lkD m * Uᴴ) * (U * lkD h * Uᴴ) = U * (lkD m * (Uᴴ * U) * lkD h) * Uᴴ := by
        simp only [Matrix.mul_assoc]
      rw [hM, hdH, h2, hU1, Matrix.mul_one, lkD_mul]
    rw [h', tr_conj U hU1]
  have hNK : (N * (Yᴴ * A * Y)).trace.re ≤
      ∑ i : Fin k, m i * (eigs _ hY).getD i.val 0 := by
    have h' := contraction_trace_le (Yᴴ * A * Y) N hY hN hNc h1p hpk hNt
    rw [Matrix.trace_mul_comm] at h'
    rw [← Fin.sum_univ_eq_sum_range (fun i => (if i < k - p then (1 : ℝ) else -1) *
      (eigs _ hY).getD i 0) k] at h'
    simpa only [hm] using h'
  have hphi : phi (change hX hY) p =
      ∑ i, m i * h i - ∑ i : Fin k, m i * (eigs _ hY).getD i.val 0 := by
    unfold phi
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : Endpoint.change hX hY i = h i - (eigs _ hY).getD i.val 0 := by
      unfold Endpoint.change
      rw [hg i]
    rw [hc, hm]
    split_ifs <;> ring
  rw [htr, Complex.sub_re, hMH] at hbound
  rw [hphi]
  linarith
private theorem Principal.symm {d k : ℕ} {X Y : Mat d k} {c : Fin k → ℝ} (h : Principal X Y c) :
    Principal Y X c :=
  ⟨h.2.1, h.1, lk_cos_symm X Y c h.2.2.1, h.2.2.2⟩
private theorem change_swap {d k : ℕ} {A : Mat d d} {X Y : Mat d k} (hX : (Xᴴ * A * X).IsHermitian)
    (hY : (Yᴴ * A * Y).IsHermitian) (i : Fin k) : change hY hX i = -change hX hY i := by
  unfold Endpoint.change
  rw [neg_sub]
private theorem phi_swap {d k : ℕ} {A : Mat d d} {X Y : Mat d k} (hX : (Xᴴ * A * X).IsHermitian)
    (hY : (Yᴴ * A * Y).IsHermitian) (p : ℕ) :
    phi (change hY hX) p = -phi (change hX hY) p := by
  unfold phi
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [change_swap hX hY]
  split_ifs <;> rfl
private theorem level_abs (hCert : PrincipalCertP) {d k p : ℕ} (A : Mat d d) (X Y : Mat d k)
    (c : Fin k → ℝ) (hA : A.IsHermitian) (hP : Principal X Y c)
    (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian) (h1p : 1 ≤ p)
    (hpk : p + 1 ≤ k) : |phi (change hX hY) p| ≤ Rc A hA c := by
  refine abs_le.2 ⟨?_, level_le hCert A X Y c hA hP hX hY h1p hpk⟩
  have h := level_le hCert A Y X c hA hP.symm hY hX h1p hpk
  rw [phi_swap hX hY] at h
  linarith
private theorem sum_abs_le {d k : ℕ} (A : Mat d d) (X Y : Mat d k) (c : Fin k → ℝ) (hA : A.IsHermitian)
    (hP : Principal X Y c) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian) :
    |∑ i, change hX hY i| ≤ Rc A hA c := by
  have key : ∀ (X Y : Mat d k), Principal X Y c → ∀ (hX : (Xᴴ * A * X).IsHermitian)
      (hY : (Yᴴ * A * Y).IsHermitian), ∑ i, change hX hY i ≤ Rc A hA c := by
    intro X Y hP hX hY
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp [Rc]
    have hd : 0 < d := lt_of_lt_of_le hk (sp_isometry_le X hP.1)
    have hD : (X * Xᴴ - Y * Yᴴ).IsHermitian :=
      (isHermitian_mul_conjTranspose_self X).sub (isHermitian_mul_conjTranspose_self Y)
    have hmaj : Majorized (eigs _ hD) (spectralVector d c) := by
      rw [projectionSpectrum_proved X Y c hD hP]
      exact ⟨rfl, rfl, fun j _ => le_rfl⟩
    have h := trace_le_Rc X Y c hP A _ hA hD hd hmaj
    have htr : ∀ Z : Mat d k, (A * (Z * Zᴴ)).trace = (Zᴴ * A * Z).trace := by
      intro Z
      have h' := lk_tr_move A Z 1
      rwa [Matrix.mul_one, Matrix.one_mul] at h'
    have hsum : ∀ (H : Mat k k) (hH : H.IsHermitian),
        H.trace.re = ∑ i : Fin k, (eigs H hH).getD i.val 0 := by
      intro H hH
      rw [sp_trace_eq_eigs H hH, ← Fin.sum_univ_eq_sum_range (fun i => (eigs H hH).getD i 0) k]
    rw [Matrix.mul_sub, trace_sub, htr, htr, Complex.sub_re, hsum _ hX, hsum _ hY,
      ← Finset.sum_sub_distrib] at h
    exact h
  refine abs_le.2 ⟨?_, key X Y hP hX hY⟩
  have h := key Y X hP.symm hY hX
  simp only [change_swap hX hY, Finset.sum_neg_distrib] at h
  linarith
private theorem phi_abs_le_principal (hCert : PrincipalCertP) {d k p : ℕ} (A : Mat d d) (X Y : Mat d k)
    (c : Fin k → ℝ) (hA : A.IsHermitian) (hP : Principal X Y c)
    (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian) (hp : p ≤ k) :
    |phi (change hX hY) p| ≤ Rc A hA c := by
  by_cases h0 : p = 0
  · have h : phi (change hX hY) p = ∑ i, change hX hY i := by
      unfold phi
      refine Finset.sum_congr rfl fun i _ => if_pos ?_
      have := i.2
      omega
    rw [h]
    exact sum_abs_le A X Y c hA hP hX hY
  by_cases hk : p = k
  · have h : phi (change hX hY) p = -∑ i, change hX hY i := by
      unfold phi
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => if_neg ?_
      omega
    rw [h, abs_neg]
    exact sum_abs_le A X Y c hA hP hX hY
  exact level_abs hCert A X Y c hA hP hX hY (by omega) (by omega)
private theorem phi_abs_le (hCert : PrincipalCertP) {d k p : ℕ} (A : Mat d d) (X Y : Mat d k)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Xᴴ * X = 1) (hYY : Yᴴ * Y = 1)
    (hp : p ≤ k) : |phi (change hX hY) p| ≤ rhs hA hM k := by
  obtain ⟨U, V, c, hU1, hU2, hV1, hV2, hP⟩ := principalChange_proved X Y hXX hYY
  have hform : ∀ (Z : Mat d k) (W : Mat k k),
      (Z * W)ᴴ * A * (Z * W) = Wᴴ * (Zᴴ * A * Z) * W := by
    intro Z W
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hX' := isHermitian_conjTranspose_mul_mul (X * U) hA
  have hY' := isHermitian_conjTranspose_mul_mul (Y * V) hA
  have heig : ∀ (Z : Mat d k) (W : Mat k k), Wᴴ * W = 1 → W * Wᴴ = 1 →
      ∀ (h1 : ((Z * W)ᴴ * A * (Z * W)).IsHermitian) (h2 : (Zᴴ * A * Z).IsHermitian)
      (i : Fin k), (eigs _ h1).getD i.val 0 = (eigs _ h2).getD i.val 0 := by
    intro Z W hW1 hW2 h1 h2 i
    have h3 := isHermitian_conjTranspose_mul_mul W h2
    rw [lk_eigs_congr (hform Z W) h1 h3]
    exact lk_eigs_unitary _ W hW1 hW2 h2 h3 i i.2
  have hchange : change hX' hY' = change hX hY := by
    funext i
    unfold Endpoint.change
    rw [heig X U hU1 hU2 hX' hX i, heig Y V hV1 hV2 hY' hY i]
  have hrhs : Rc A hA c = rhs hA hM k := by
    unfold Rc rhs
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk := Finset.mem_range.1 hj
    have hM' := isHermitian_conjTranspose_mul_self ((X * U)ᴴ * (Y * V))
    have h1 : (sines (X * U) (Y * V) hM').getD j 0 = sn c j := by
      have h := lk_sines_principal (X * U) (Y * V) c hP.2.2.2.1 hP.2.2.2.2.1 hP.2.2.1 hM' ⟨j, hjk⟩
      exact h.trans (sn_fin c ⟨j, hjk⟩).symm
    have h2 : ((X * U)ᴴ * (Y * V))ᴴ * ((X * U)ᴴ * (Y * V)) =
        Vᴴ * ((Xᴴ * Y)ᴴ * (Xᴴ * Y)) * V := by
      have h3 : (X * U)ᴴ * (Y * V) = Uᴴ * (Xᴴ * Y) * V := by
        rw [conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      have h4 : (Uᴴ * (Xᴴ * Y) * V)ᴴ * (Uᴴ * (Xᴴ * Y) * V) =
          Vᴴ * ((Xᴴ * Y)ᴴ * ((U * Uᴴ) * (Xᴴ * Y))) * V := by
        rw [conjTranspose_mul, conjTranspose_mul Uᴴ, conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
      rw [h3, h4, hU2, Matrix.one_mul]
    have h5 := isHermitian_conjTranspose_mul_mul V hM
    have h6 : (sines (X * U) (Y * V) hM').getD j 0 = (sines X Y hM).getD j 0 := by
      rw [lk_sines_getD _ _ hM' j hjk, lk_sines_getD _ _ hM j hjk, lk_eigs_congr h2 hM' h5,
        lk_eigs_unitary _ V hV1 hV2 hM h5 _ (by omega)]
    rw [← h1, h6]
  rw [← hchange, ← hrhs]
  exact phi_abs_le_principal hCert A (X * U) (Y * V) c hA hP hX' hY' hp
end
end OMA.R_g_knyazev_argentati_sine_R1.Endpoint
end
section
namespace OMA.R_g_knyazev_argentati_sine_R1.Endpoint
open Matrix OMA.R_g_knyazev_argentati_sine_R1.K3
noncomputable section
private theorem lkC_of_eigs {k : ℕ} (N : Mat k k) (hN : N.IsHermitian)
    (h : ∀ i : Fin k, |(eigs N hN).getD i.val 0| ≤ 1) : LkC N := by
  obtain ⟨W, n, -, hg, -, hW2, hd⟩ := sp_diag N hN
  refine ⟨hN, fun v => ?_⟩
  have h1 : lkR v (N *ᵥ v) = ∑ j, n j * ‖spCoord W j v‖ ^ 2 := (sp_coord_form N W n hd v).symm
  have h2 : lkN v = ∑ j, ‖spCoord W j v‖ ^ 2 := (sp_coord_norm W hW2 v).symm
  rw [h1, h2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (sq_nonneg ‖spCoord W j v‖)]
  have h3 : |n j| ≤ 1 := by
    rw [← hg j]
    exact h j
  exact mul_le_of_le_one_left (sq_nonneg _) h3
private theorem eigs_of_lkC {k : ℕ} (N : Mat k k) (h : LkC N) (i : Fin k) :
    |(eigs N h.1).getD i.val 0| ≤ 1 := by
  obtain ⟨W, n, -, hg, hW1, hW2, hd⟩ := sp_diag N h.1
  obtain ⟨v, hv⟩ : ∃ v : Fin k → ℂ, v = W *ᵥ Pi.single i 1 := ⟨_, rfl⟩
  have hco : ∀ j, ‖spCoord W j v‖ ^ 2 = if j = i then (1 : ℝ) else 0 := by
    intro j
    rw [spCoord_apply, hv, mulVec_mulVec, hW1, one_mulVec, Pi.single_apply]
    split_ifs <;> simp
  have h1 : lkR v (N *ᵥ v) = n i := by
    have h' : lkR v (N *ᵥ v) = ∑ j, n j * ‖spCoord W j v‖ ^ 2 := (sp_coord_form N W n hd v).symm
    rw [h']
    simp [hco]
  have h2 : lkN v = 1 := by
    have h' : lkN v = ∑ j, ‖spCoord W j v‖ ^ 2 := (sp_coord_norm W hW2 v).symm
    rw [h']
    simp [hco]
  have h3 := h.2 v
  rw [h1, h2] at h3
  rw [hg i]
  exact h3
private theorem complete_split {d k : ℕ} (X Y : Mat d k) (c : Fin k → ℝ) (hP : Principal X Y c)
    (hd : 2 * k ≤ d) : ∃ U : Mat d k, Xᴴ * U = 0 ∧ Uᴴ * U = 1 ∧
      Y = X * lkD c + U * lkD fun i => sig (c i) := by
  obtain ⟨U0, hXU, hUU, hY⟩ := frame_split X Y c hP
  have hX : Xᴴ * X = 1 := hP.1
  have h1 : ∀ i, c i ≤ 1 := hP.2.2.2.2.2
  obtain ⟨f, hf1, hf2⟩ : ∃ f : Fin k ⊕ Fin k → Fin d, (∀ i : Fin k, (f (Sum.inl i) : ℕ) = i) ∧
      (∀ i : Fin k, (f (Sum.inr i) : ℕ) = k + i) :=
    ⟨Sum.elim (fun i => ⟨i, by omega⟩) (fun i => ⟨k + i, by omega⟩), fun i => rfl, fun i => rfl⟩
  have hf : Function.Injective f := by
    rintro (a | a) (b | b) h
    all_goals have h' := congrArg Fin.val h
    all_goals simp only [hf1, hf2] at h'
    all_goals have ha := a.2
    all_goals have hb := b.2
    · exact congrArg Sum.inl (Fin.ext h')
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  obtain ⟨g, hg⟩ : ∃ g : Fin k ⊕ Fin k → EuclideanSpace ℂ (Fin d),
      g = Sum.elim (lkVec X) (lkVec U0) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : Set (Fin k ⊕ Fin k),
      s = {x | Sum.elim (fun _ => True) (fun i => c i < 1) x} := ⟨_, rfl⟩
  have hUX : U0ᴴ * X = 0 := by
    have h := congrArg conjTranspose hXU
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at h
  have horth : Orthonormal ℂ (s.domRestrict g) := by
    classical
    refine orthonormal_iff_ite.2 ?_
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    show inner ℂ (g a) (g b) = _
    simp only [Subtype.mk.injEq]
    rw [hg]
    rcases a with a | a <;> rcases b with b | b
    · simp only [Sum.elim_inl, Sum.inl.injEq]
      rw [lk_inner_vec, hX, Matrix.one_apply]
    · simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, if_false]
      rw [lk_inner_vec, hXU, Matrix.zero_apply]
    · simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, if_false]
      rw [lk_inner_vec, hUX, Matrix.zero_apply]
    · have hca : c a < 1 := by
        rw [hs] at ha
        exact ha
      simp only [Sum.elim_inr, Sum.inr.injEq]
      rw [lk_inner_vec, hUU]
      by_cases hab : a = b
      · subst hab
        rw [lkD_app, if_pos hca, if_pos rfl, Complex.ofReal_one]
      · rw [lkD_ne _ hab, if_neg hab]
  obtain ⟨b, hb⟩ := extend_family f hf g s horth
  obtain ⟨u, hu⟩ : ∃ u : Fin k → EuclideanSpace ℂ (Fin d), u = fun i => b (f (Sum.inr i)) :=
    ⟨_, rfl⟩
  have huo : Orthonormal ℂ u := by
    rw [hu]
    exact b.orthonormal.comp (fun i => f (Sum.inr i))
      (fun i j h => Sum.inr_injective (hf h))
  refine ⟨lkMat u, ?_, (lk_orth (lkMat u)).1 huo, ?_⟩
  · ext i j
    rw [← lk_inner_vec, Matrix.zero_apply, lkVec_mat]
    have h2 : b (f (Sum.inl i)) = lkVec X i := by
      have h := hb (Sum.inl i) (by rw [hs]; exact trivial)
      rw [h, hg]
      rfl
    have h3 : f (Sum.inl i) ≠ f (Sum.inr j) := fun h => Sum.inl_ne_inr (hf h)
    rw [← h2, hu]
    exact b.orthonormal.2 h3
  · have h2 : (lkMat u * lkD fun i => sig (c i)) = U0 * lkD fun i => sig (c i) := by
      ext a i
      rw [mul_diagonal, mul_diagonal]
      dsimp only
      by_cases h : c i < 1
      · have h3 : b (f (Sum.inr i)) = lkVec U0 i := by
          have h' := hb (Sum.inr i) (by rw [hs]; exact h)
          rw [h', hg]
          rfl
        have h4 : lkMat u a i = U0 a i := by
          show (u i).ofLp a = _
          rw [hu]
          show (b (f (Sum.inr i))).ofLp a = _
          rw [h3]
          rfl
        rw [h4]
      · rw [le_antisymm (h1 i) (not_lt.1 h), sig_one, Complex.ofReal_zero, mul_zero, mul_zero]
    rw [h2]
    exact hY
private theorem limit_step (hGen : GenericCertP) {d k p : ℕ} (X Y : Mat d k) (c : Fin k → ℝ)
    (A : Mat k p) (hd : 2 * k ≤ d) (h1p : 1 ≤ p) (hpk : p + 1 ≤ k) (hP : Principal X Y c)
    (hA : Aᴴ * A = 1) : CertP X Y c A := by
  obtain ⟨U, hXU, hUU, hY⟩ := complete_split X Y c hP hd
  have hX : Xᴴ * X = 1 := hP.1
  have hm : Monotone c := hP.2.2.2.1
  have h0 : ∀ i, 0 ≤ c i := hP.2.2.2.2.1
  have h1 : ∀ i, c i ≤ 1 := hP.2.2.2.2.2
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin k → ℝ, ∀ i : Fin k, γ i = ((i : ℕ) + 1) / (k + 1) :=
    ⟨_, fun i => rfl⟩
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have hγ0 : ∀ i, 0 < γ i := fun i => by
    rw [hγ]
    positivity
  have hγ1 : ∀ i, γ i < 1 := fun i => by
    rw [hγ, div_lt_one hk1]
    have h : ((i : ℕ) : ℝ) < k := by exact_mod_cast i.2
    linarith
  have hγm : StrictMono γ := fun i j hij => by
    rw [hγ, hγ, div_lt_div_iff_of_pos_right hk1]
    have h : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
    linarith
  obtain ⟨ct, hct⟩ : ∃ ct : ℝ → Fin k → ℝ, ∀ t i, ct t i = (1 - |t|) * c i + |t| * γ i :=
    ⟨_, fun t i => rfl⟩
  obtain ⟨Yt, hYt⟩ : ∃ Yt : ℝ → Mat d k, ∀ t,
      Yt t = X * lkD (ct t) + U * lkD (fun i => sig (ct t i)) := ⟨_, fun t => rfl⟩
  have habs : ∀ t ∈ Set.Icc (0 : ℝ) 1, |t| = t := fun t ht => abs_of_nonneg ht.1
  have hprin : ∀ t ∈ Set.Icc (0 : ℝ) 1, Principal X (Yt t) (ct t) := by
    intro t ht
    have ht0 := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
    have hb0 : ∀ i, 0 ≤ ct t i := fun i => by
      rw [hct, habs t ht]
      exact add_nonneg (mul_nonneg ht1 (h0 i)) (mul_nonneg ht0 (hγ0 i).le)
    have hb1 : ∀ i, ct t i ≤ 1 := fun i => by
      rw [hct, habs t ht]
      nlinarith [mul_le_mul_of_nonneg_left (h1 i) ht1, mul_le_mul_of_nonneg_left (hγ1 i).le ht0]
    have hYY : (Yt t)ᴴ * Yt t = 1 := by
      have hUU' : Uᴴ * U = lkD fun _ : Fin k => (1 : ℝ) := by
        rw [hUU, lkD_one (fun _ : Fin k => (1 : ℝ)) fun _ => rfl]
      rw [hYt, comb_gram X U _ hX hXU hUU']
      refine lkD_one _ fun i => ?_
      nlinarith [sig_sq _ (hb0 i) (hb1 i)]
    have hXY : Xᴴ * Yt t = lkD (ct t) := by
      rw [hYt, Matrix.mul_add, ← Matrix.mul_assoc, hX, Matrix.one_mul, ← Matrix.mul_assoc, hXU,
        Matrix.zero_mul, add_zero]
    refine ⟨hX, hYY, hXY, fun i j hij => ?_, hb0, hb1⟩
    rw [hct, hct, habs t ht]
    exact add_le_add (mul_le_mul_of_nonneg_left (hm hij) ht1)
      (mul_le_mul_of_nonneg_left (hγm.monotone hij) ht0)
  have hct0 : ct 0 = c := funext fun i => by
    rw [hct, abs_zero, sub_zero, one_mul, zero_mul, add_zero]
  have hY0 : Yt 0 = Y := by
    rw [hYt, hct0]
    exact hY.symm
  obtain ⟨H, hH⟩ : ∃ H : ℝ × Mat k k → Mat d d, ∀ q, H q =
      diff X (Yt q.1) (reflP A) ((((1 / 2 : ℝ)) : ℂ) • (q.2 + q.2ᴴ)) := ⟨_, fun q => rfl⟩
  have hsym : ∀ N : Mat k k, ((((1 / 2 : ℝ)) : ℂ) • (N + Nᴴ)).IsHermitian := by
    intro N
    show (_ : Mat k k)ᴴ = _
    rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm Nᴴ,
      Complex.star_def, Complex.conj_ofReal]
  have hsym' : ∀ N : Mat k k, N.IsHermitian → (((1 / 2 : ℝ)) : ℂ) • (N + Nᴴ) = N := by
    intro N hN
    rw [hN.eq, ← two_smul ℂ N, smul_smul]
    have h : (((1 / 2 : ℝ)) : ℂ) * 2 = 1 := by push_cast; norm_num
    rw [h, one_smul]
  have hHh : ∀ q, (H q).IsHermitian := fun q => by
    rw [hH]
    exact diff_herm _ _ _ _ (reflP_herm A) (hsym _)
  have hctc : ∀ i, Continuous fun t => ct t i := by
    intro i
    simp only [hct]
    fun_prop
  have hsigc : ∀ i, Continuous fun t => sig (ct t i) := by
    intro i
    have h := hctc i
    unfold sig
    fun_prop
  have hdiag : ∀ f : ℝ → Fin k → ℝ, (∀ i, Continuous fun t => f t i) →
      Continuous fun t => lkD (f t) := fun f hf =>
    Continuous.matrix_diagonal (continuous_pi fun i => Complex.continuous_ofReal.comp (hf i))
  have hYtc : Continuous Yt := by
    have h : Yt = fun t => X * lkD (ct t) + U * lkD (fun i => sig (ct t i)) := funext hYt
    rw [h]
    exact (continuous_const.matrix_mul (hdiag ct hctc)).add
      (continuous_const.matrix_mul (hdiag (fun t i => sig (ct t i)) hsigc))
  have hHc : Continuous H := by
    have h : H = fun q => diff X (Yt q.1) (reflP A) ((((1 / 2 : ℝ)) : ℂ) • (q.2 + q.2ᴴ)) :=
      funext hH
    rw [h]
    unfold diff
    have hY1 : Continuous fun q : ℝ × Mat k k => Yt q.1 := hYtc.comp continuous_fst
    have hN1 : Continuous fun q : ℝ × Mat k k => (((1 / 2 : ℝ)) : ℂ) • (q.2 + q.2ᴴ) :=
      by
        have h2 : Continuous fun q : ℝ × Mat k k => q.2 + q.2ᴴ :=
          continuous_snd.add continuous_snd.matrix_conjTranspose
        exact h2.const_smul (((1 / 2 : ℝ)) : ℂ)
    exact continuous_const.sub ((hY1.matrix_mul hN1).matrix_mul hY1.matrix_conjTranspose)
  have hsn : ∀ i, Continuous fun t => sn (ct t) i := by
    intro i
    unfold sn
    split_ifs with h
    · exact hsigc ⟨i, h⟩
    · exact continuous_const
  have heig : ∀ i < d, Continuous fun q => (eigs (H q) (hHh q)).getD i 0 := fun i hi =>
    lk_eigs_cont H hHc hHh i hi
  have hsum : ∀ j ≤ d,
      Continuous fun q => ∑ i ∈ Finset.range j, (eigs (H q) (hHh q)).getD i 0 := fun j hj =>
    continuous_finsetSum _ fun i hi => heig i (lt_of_lt_of_le (Finset.mem_range.1 hi) hj)
  have hvs : ∀ j, Continuous fun q : ℝ × Mat k k =>
      ∑ i ∈ Finset.range j, vfun d (ct q.1) i := fun j =>
    continuous_finsetSum _ fun i _ =>
      ((hsn i).comp continuous_fst).sub ((hsn (d - 1 - i)).comp continuous_fst)
  obtain ⟨cond, hcond⟩ : ∃ cond : Set (ℝ × Mat k k), cond =
      {q | LkC q.2} ∩ {q | q.2.trace = (((k : ℝ) - 2 * p : ℝ) : ℂ)} ∩
      (⋂ j, ⋂ (_ : j ≤ d), {q | ∑ i ∈ Finset.range j, (eigs (H q) (hHh q)).getD i 0 ≤
        ∑ i ∈ Finset.range j, vfun d (ct q.1) i}) ∩
      {q | ∑ i ∈ Finset.range d, (eigs (H q) (hHh q)).getD i 0 = 0} := ⟨_, rfl⟩
  have hclosed : IsClosed cond := by
    rw [hcond]
    refine IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_
    · exact lkC_closed Prod.snd continuous_snd
    · exact isClosed_eq continuous_snd.matrix_trace continuous_const
    · exact isClosed_iInter fun j => isClosed_iInter fun hj => isClosed_le (hsum j hj) (hvs j)
    · exact isClosed_eq (hsum d le_rfl) continuous_const
  have hcomp : IsCompact ((Set.Icc (0 : ℝ) 1 ×ˢ {N : Mat k k | ∀ i j, ‖N i j‖ ≤ 2}) ∩ cond) :=
    (isCompact_Icc.prod (lk_box_mat 2)).of_isClosed_subset
      ((isClosed_Icc.prod (lk_box_mat 2).isClosed).inter hclosed) Set.inter_subset_left
  have hIoc : Set.Ioc (0 : ℝ) 1 ⊆
      Prod.fst '' ((Set.Icc (0 : ℝ) 1 ×ˢ {N : Mat k k | ∀ i j, ‖N i j‖ ≤ 2}) ∩ cond) := by
    intro t ht
    have htI : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
    have ht0 := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
    have hstrict : StrictMono (ct t) := by
      intro i j hij
      rw [hct, hct, habs t htI]
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hm hij.le) ht1)
        (mul_lt_mul_of_pos_left (hγm hij) ht0)
    have hopen : ∀ i, 0 < ct t i ∧ ct t i < 1 := by
      intro i
      rw [hct, habs t htI]
      constructor
      · exact add_pos_of_nonneg_of_pos (mul_nonneg ht1 (h0 i)) (mul_pos ht0 (hγ0 i))
      · nlinarith [mul_le_mul_of_nonneg_left (h1 i) ht1, mul_lt_mul_of_pos_left (hγ1 i) ht0]
    obtain ⟨N, hN, hNc, hNt, hD, hmaj⟩ :=
      hGen X (Yt t) (ct t) A hd h1p hpk (hprin t htI) hstrict hopen hA
    have hC := lkC_of_eigs N hN hNc
    have hHN : H (t, N) = diff X (Yt t) (reflP A) N := by
      rw [hH]
      show diff X (Yt t) (reflP A) ((((1 / 2 : ℝ)) : ℂ) • (N + Nᴴ)) = _
      rw [hsym' N hN]
    obtain ⟨hle, htot⟩ := (majorized_iff X (Yt t) (ct t) (hprin t htI) _ hD).1 hmaj
    have he := lk_eigs_congr hHN (hHh (t, N)) hD
    refine ⟨(t, N), ⟨⟨htI, fun i j => lkC_entry N hC i j⟩, ?_⟩, rfl⟩
    rw [hcond]
    refine ⟨⟨⟨hC, hNt⟩, ?_⟩, ?_⟩
    · refine Set.mem_iInter.2 fun j => Set.mem_iInter.2 fun hj => ?_
      show ∑ i ∈ Finset.range j, (eigs (H (t, N)) (hHh (t, N))).getD i 0 ≤ _
      rw [he]
      exact hle j hj
    · show ∑ i ∈ Finset.range d, (eigs (H (t, N)) (hHh (t, N))).getD i 0 = 0
      rw [he]
      exact htot
  have h00 : (0 : ℝ) ∈
      Prod.fst '' ((Set.Icc (0 : ℝ) 1 ×ˢ {N : Mat k k | ∀ i j, ‖N i j‖ ≤ 2}) ∩ cond) := by
    have h := closure_minimal hIoc (hcomp.image continuous_fst).isClosed
    rw [closure_Ioc (zero_ne_one (α := ℝ))] at h
    exact h ⟨le_rfl, zero_le_one⟩
  obtain ⟨⟨t, N⟩, ⟨-, hq⟩, ht⟩ := h00
  have ht' : t = 0 := ht
  subst ht'
  rw [hcond] at hq
  obtain ⟨⟨⟨hC, hNt⟩, hle⟩, htot⟩ := hq
  have hN : N.IsHermitian := hC.1
  have hHN : H (0, N) = diff X Y (reflP A) N := by
    rw [hH]
    show diff X (Yt 0) (reflP A) ((((1 / 2 : ℝ)) : ℂ) • (N + Nᴴ)) = _
    rw [hsym' N hN, hY0]
  have hD : (diff X Y (reflP A) N).IsHermitian := diff_herm _ _ _ _ (reflP_herm A) hN
  have he := lk_eigs_congr hHN (hHh (0, N)) hD
  refine ⟨N, hN, eigs_of_lkC N hC, hNt, hD, ?_⟩
  refine (majorized_iff X Y c hP _ hD).2 ⟨fun j hj => ?_, ?_⟩
  · have h := Set.mem_iInter.1 (Set.mem_iInter.1 hle j) hj
    change ∑ i ∈ Finset.range j, (eigs (H (0, N)) (hHh (0, N))).getD i 0 ≤
      ∑ i ∈ Finset.range j, vfun d (ct 0) i at h
    rwa [he, hct0] at h
  · change ∑ i ∈ Finset.range d, (eigs (H (0, N)) (hHh (0, N))).getD i 0 = 0 at htot
    rwa [he] at htot
private theorem sum_neg_reflect (f : ℕ → ℝ) (n m : ℕ) (hm : m ≤ n)
    (h : ∑ i ∈ Finset.range n, f i = 0) :
    ∑ i ∈ Finset.range m, -f (n - 1 - i) = ∑ i ∈ Finset.range (n - m), f i := by
  have h1 : ∑ i ∈ Finset.range m, f (n - 1 - i) = ∑ i ∈ Finset.range m, f (n - m + i) := by
    rw [← Finset.sum_range_reflect (fun i => f (n - m + i)) m]
    refine Finset.sum_congr rfl fun i hi => congrArg f ?_
    have := Finset.mem_range.1 hi
    omega
  have h2 := Finset.sum_range_add f (n - m) m
  rw [show n - m + m = n by omega, h] at h2
  rw [Finset.sum_neg_distrib, h1]
  linarith
private theorem descend {d e k p : ℕ} (J : Mat e d) (hJ : Jᴴ * J = 1) (X Y : Mat d k) (c : Fin k → ℝ)
    (A : Mat k p) (hA : Aᴴ * A = 1) (hP : Principal X Y c) (hC : CertP (J * X) (J * Y) c A) :
    CertP X Y c A := by
  have hg : ∀ (Z W : Mat d k), (J * Z)ᴴ * (J * W) = Zᴴ * W := by
    intro Z W
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul]
  have hP' : Principal (J * X) (J * Y) c :=
    ⟨(hg X X).trans hP.1, (hg Y Y).trans hP.2.1, (hg X Y).trans hP.2.2.1, hP.2.2.2⟩
  obtain ⟨N, hN, hNc, hNt, hD', hmaj⟩ := hC
  have hD : (diff X Y (reflP A) N).IsHermitian := diff_herm _ _ _ _ (reflP_herm A) hN
  refine ⟨N, hN, hNc, hNt, hD, ?_⟩
  have hde := sp_isometry_le J hJ
  have hpad : diff (J * X) (J * Y) (reflP A) N = J * diff X Y (reflP A) N * Jᴴ := by
    unfold diff
    simp only [conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hcomp : Jᴴ * diff (J * X) (J * Y) (reflP A) N * J = diff X Y (reflP A) N := by
    have h : Jᴴ * (J * diff X Y (reflP A) N * Jᴴ) * J =
        (Jᴴ * J) * diff X Y (reflP A) N * (Jᴴ * J) := by
      simp only [Matrix.mul_assoc]
    rw [hpad, h, hJ, Matrix.one_mul, Matrix.mul_one]
  have hcompn : Jᴴ * (-diff (J * X) (J * Y) (reflP A) N) * J = -diff X Y (reflP A) N := by
    rw [Matrix.mul_neg, Matrix.neg_mul, hcomp]
  have hint : ∀ i < d, (eigs _ hD).getD i 0 ≤ (eigs _ hD').getD i 0 := by
    intro i hi
    have hQ := isHermitian_conjTranspose_mul_mul J hD'
    have h := (sp_interlacing _ hD' J hJ hQ).1 i hi
    rwa [lk_eigs_congr hcomp hQ hD] at h
  have hintn : ∀ i < d, (eigs _ hD.neg).getD i 0 ≤ (eigs _ hD'.neg).getD i 0 := by
    intro i hi
    have hQ := isHermitian_conjTranspose_mul_mul J hD'.neg
    have h := (sp_interlacing _ hD'.neg J hJ hQ).1 i hi
    rwa [lk_eigs_congr hcompn hQ hD.neg] at h
  have htr : (diff X Y (reflP A) N).trace = 0 → ∑ i ∈ Finset.range d, (eigs _ hD).getD i 0 = 0 := by
    intro h
    rw [← sp_trace_eq_eigs _ hD, h, Complex.zero_re]
  have htot : ∑ i ∈ Finset.range d, (eigs _ hD).getD i 0 = 0 := by
    refine htr ?_
    have hiso : ∀ (Z : Mat d k), Zᴴ * Z = 1 → ∀ M : Mat k k, (Z * M * Zᴴ).trace = M.trace := by
      intro Z hZ M
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hZ, Matrix.one_mul]
    have hrank : (reflP A).trace = N.trace := by
      rw [hNt]
      unfold reflP
      rw [trace_sub, trace_smul, Matrix.trace_mul_comm, hA, trace_one, trace_one,
        Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
      push_cast
      ring
    unfold diff
    rw [trace_sub, hiso X hP.1, hiso Y hP.2.1, hrank, sub_self]
  obtain ⟨hle, htot'⟩ := (majorized_iff (J * X) (J * Y) c hP' _ hD').1 hmaj
  have hm : Monotone c := hP.2.2.2.1
  have h1 : ∀ i, c i ≤ 1 := hP.2.2.2.2.2
  obtain ⟨r, hrk, hr⟩ := exists_rank c hm
  obtain ⟨h2r, -⟩ := proj_diag X Y c hP hrk hr
  have hz := sn_zero c h1 hr
  have hvW : ∀ n m, ∑ i ∈ Finset.range m, vfun n c i ≤ ∑ i ∈ Finset.range m, sn c i := by
    intro n m
    exact Finset.sum_le_sum fun i _ => sub_le_self _ (sn_nonneg c _)
  have hW : ∀ m, r ≤ m → ∑ i ∈ Finset.range m, sn c i = ∑ i ∈ Finset.range r, sn c i := by
    intro m hrm
    symm
    refine Finset.sum_subset (Finset.range_mono hrm) fun i _ hi => ?_
    exact hz i (by simpa using hi)
  have hA1 : ∀ j ≤ d, ∑ i ∈ Finset.range j, (eigs _ hD).getD i 0 ≤
      ∑ i ∈ Finset.range j, sn c i := by
    intro j hj
    refine le_trans (Finset.sum_le_sum fun i hi => ?_) ((hle j (hj.trans hde)).trans (hvW e j))
    exact hint i (lt_of_lt_of_le (Finset.mem_range.1 hi) hj)
  have hA2 : ∀ j ≤ d, ∑ i ∈ Finset.range j, (eigs _ hD).getD i 0 ≤
      ∑ i ∈ Finset.range (d - j), sn c i := by
    intro j hj
    have e1 : ∑ i ∈ Finset.range j, (eigs _ hD).getD i 0 =
        ∑ i ∈ Finset.range (d - j), (eigs _ hD.neg).getD i 0 := by
      have h := sum_neg_reflect (fun i => (eigs _ hD).getD i 0) d (d - j) (by omega) htot
      rw [show d - (d - j) = j by omega] at h
      rw [← h]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      exact (lk_eigs_neg _ hD hD.neg i (by omega)).symm
    have hm' : d - j ≤ e := le_trans (Nat.sub_le _ _) hde
    have e2 : ∑ i ∈ Finset.range (d - j), (eigs _ hD'.neg).getD i 0 =
        ∑ i ∈ Finset.range (e - (d - j)), (eigs _ hD').getD i 0 := by
      have h := sum_neg_reflect (fun i => (eigs _ hD').getD i 0) e (d - j) hm' htot'
      rw [← h]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      exact lk_eigs_neg _ hD' hD'.neg i (by omega)
    have e3 : ∑ i ∈ Finset.range (e - (d - j)), vfun e c i =
        ∑ i ∈ Finset.range (d - j), vfun e c i := by
      have h := sum_neg_reflect (vfun e c) e (d - j) hm' (sum_vfun e c)
      rw [← h]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      rw [vfun_reflect c (by omega : i < e), neg_neg]
    rw [e1]
    refine le_trans (Finset.sum_le_sum fun i hi => hintn i ?_) ?_
    · have := Finset.mem_range.1 hi
      omega
    rw [e2]
    exact (hle _ (Nat.sub_le _ _)).trans (e3.le.trans (hvW e _))
  refine (majorized_iff X Y c hP _ hD).2 ⟨fun j hj => ?_, htot⟩
  have hsplit : ∑ i ∈ Finset.range j, vfun d c i = ∑ i ∈ Finset.range j, sn c i +
      ∑ i ∈ Finset.range (d - j), sn c i - ∑ i ∈ Finset.range r, sn c i := by
    have h2 : ∑ i ∈ Finset.range j, sn c (d - 1 - i) =
        ∑ i ∈ Finset.range d, sn c i - ∑ i ∈ Finset.range (d - j), sn c i := by
      have h3 : ∑ i ∈ Finset.range j, sn c (d - 1 - i) =
          ∑ i ∈ Finset.range j, sn c (d - j + i) := by
        rw [← Finset.sum_range_reflect (fun i => sn c (d - j + i)) j]
        refine Finset.sum_congr rfl fun i hi => congrArg (sn c) ?_
        have := Finset.mem_range.1 hi
        omega
      have h4 := Finset.sum_range_add (sn c) (d - j) j
      rw [show d - j + j = d by omega] at h4
      rw [h3, h4]
      ring
    unfold vfun
    rw [Finset.sum_sub_distrib, h2, hW d (by omega)]
    ring
  rw [hsplit]
  rcases le_total r j with h | h
  · rw [hW j h]
    linarith [hA2 j hj]
  · rw [hW (d - j) (by omega)]
    linarith [hA1 j hj]
private theorem principalCert_of_generic (hGen : GenericCertP) : PrincipalCertP := by
  intro d k p X Y c A h1p hpk hP hA
  obtain ⟨e, hde, hke⟩ : ∃ e, d ≤ e ∧ 2 * k ≤ e :=
    ⟨max d (2 * k), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨J, hJ⟩ : ∃ J : Mat e d, Jᴴ * J = 1 :=
    ⟨_, lk_isom_sub (1 : Mat e e) (by rw [conjTranspose_one, Matrix.one_mul]) (Fin.castLE hde)
      (Fin.castLE_injective hde)⟩
  have hg : ∀ (Z W : Mat d k), (J * Z)ᴴ * (J * W) = Zᴴ * W := by
    intro Z W
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul]
  have hP' : Principal (J * X) (J * Y) c :=
    ⟨(hg X X).trans hP.1, (hg Y Y).trans hP.2.1, (hg X Y).trans hP.2.2.1, hP.2.2.2⟩
  exact descend J hJ X Y c A hA hP (limit_step hGen (J * X) (J * Y) c A hke h1p hpk hP' hA)
end
end OMA.R_g_knyazev_argentati_sine_R1.Endpoint
end
section
namespace OMA.R_g_knyazev_argentati_sine_R1.Endpoint
open Matrix OMA.R_g_knyazev_argentati_sine_R1.K3
noncomputable section
private theorem reflect_eq_reflP {k p : ℕ} (A : Matrix (Fin k) (Fin p) ℂ) : reflect A = reflP A := by
  unfold reflect reflP projector
  rw [two_mul, two_smul]
private theorem genericCertP_of (h : GenericPrefixCertificate) : GenericCertP := by
  intro d k p X Y c A hd h1p hpk hP hm hopen hA
  have h' := h X Y A c ⟨h1p, by omega, hd, hA, hP, hm, hopen⟩
  unfold PrefixCertificateData at h'
  rw [reflect_eq_reflP] at h'
  exact h'
private theorem phi_bound (hGen : GenericPrefixCertificate) {d k p : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (X Y : Matrix (Fin d) (Fin k) ℂ) (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian)
    (hY : (Yᴴ * A * Y).IsHermitian) (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian)
    (hXX : Xᴴ * X = 1) (hYY : Yᴴ * Y = 1) (hp : p ≤ k) :
    |phi (change hX hY) p| ≤ ∑ j ∈ Finset.range k, spread A hA (j + 1) * (sines X Y hM).getD j 0 :=
  phi_abs_le (principalCert_of_generic (genericCertP_of hGen)) A X Y hA hX hY hM hXX hYY hp
private theorem registry_one_sign_change (hGen : GenericPrefixCertificate) (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (X Y : Matrix (Fin d) (Fin k) ℂ) (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian)
    (hY : (Yᴴ * A * Y).IsHermitian) (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian)
    (hXX : Xᴴ * X = 1) (hYY : Yᴴ * Y = 1) (q : ℕ) (hq : q ≤ k) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hfirst : ∀ i : Fin k, (i : ℕ) < q → 0 ≤ s * ((eigs _ hX).getD i 0 - (eigs _ hY).getD i 0))
    (hrest : ∀ i : Fin k, q ≤ (i : ℕ) → s * ((eigs _ hX).getD i 0 - (eigs _ hY).getD i 0) ≤ 0) :
    topSum ((List.finRange k).map fun i => |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0|) k ≤
      ∑ j ∈ Finset.range k, spread A hA (j + 1) * (sines X Y hM).getD j 0 := by
  simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map,
    Function.comp_def]
  refine topSum_map_finRange_le _ k le_rfl _ fun I hI => ?_
  have hI' : I = Finset.univ := Finset.eq_univ_of_card I (by rw [hI, Fintype.card_fin])
  subst hI'
  have hs1 : |s| = 1 := by
    rcases hs with h | h <;> simp [h]
  have heq : ∑ i : Fin k, |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0| =
      s * phi (change hX hY) (k - q) := by
    unfold phi
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : Endpoint.change hX hY i = (eigs _ hX).getD i 0 - (eigs _ hY).getD i 0 := rfl
    rw [hc, show k - (k - q) = q by omega]
    have habs : ∀ x : ℝ, |x| = |s * x| := fun x => by rw [abs_mul, hs1, one_mul]
    split_ifs with h
    · rw [habs, abs_of_nonneg (hfirst i h)]
    · rw [habs, abs_of_nonpos (hrest i (not_lt.1 h)), mul_neg]
  rw [heq]
  refine le_trans (le_abs_self _) ?_
  rw [abs_mul, hs1, one_mul]
  exact phi_bound hGen A X Y hA hX hY hM hXX hYY (Nat.sub_le k q)
end
end OMA.R_g_knyazev_argentati_sine_R1.Endpoint
end
section
namespace OMA.R_g_knyazev_argentati_sine_R1.Endpoint
open Matrix OMA.R_g_knyazev_argentati_sine_R1.K3
private theorem genericPrefixCertificate_proved : GenericPrefixCertificate :=
  genericPrefixCertificate lemma1ClassInertia formula2Counts lemma2Coordinate lemma3OneCrossing
theorem ritz_one_sign_change (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (X Y : Matrix (Fin d) (Fin k) ℂ) (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian)
    (hY : (Yᴴ * A * Y).IsHermitian) (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian)
    (hXX : Xᴴ * X = 1) (hYY : Yᴴ * Y = 1) (q : ℕ) (hq : q ≤ k) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hfirst : ∀ i : Fin k, (i : ℕ) < q → 0 ≤ s * ((eigs _ hX).getD i 0 - (eigs _ hY).getD i 0))
    (hrest : ∀ i : Fin k, q ≤ (i : ℕ) → s * ((eigs _ hX).getD i 0 - (eigs _ hY).getD i 0) ≤ 0) :
    topSum ((List.finRange k).map fun i => |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0|) k ≤
      ∑ j ∈ Finset.range k, spread A hA (j + 1) * (sines X Y hM).getD j 0 :=
  registry_one_sign_change genericPrefixCertificate_proved d k A X Y hA hX hY hM hXX hYY q hq s hs
    hfirst hrest
end OMA.R_g_knyazev_argentati_sine_R1.Endpoint
end
