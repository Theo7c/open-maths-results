import TSALLIS.Defs
import TSALLIS.Pinch

/-! Inequality (8) of Besenyei and Petz for every real `q > 1`. -/

open Matrix Kronecker
open scoped ComplexOrder MatrixOrder

namespace TSALLIS

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- `S` read as a matrix from the first factor to the rest. -/
def re (S : Matrix (n × m) (n × m) ℂ) : Matrix n (m × (n × m)) ℂ := Matrix.of fun i p => S (i, p.1) p.2

lemma re_conj_right {S : Matrix (n × m) (n × m) ℂ} (hS : S.IsHermitian)
    (X : Matrix (n × m) (n × m) ℂ) :
    re S * ((1 : Matrix m m ℂ) ⊗ₖ X) * (re S)ᴴ = ptr2 (S * X * S) := by
  ext i i'
  simp only [mul_apply, re, of_apply, conjTranspose_apply, ptr2, kroneckerMap_apply,
    Fintype.sum_prod_type (α₁ := m) (α₂ := n × m)]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_
  rw [hS.apply]; congr 1
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [one_apply, hk]
  · simp

lemma re_conj_left {S : Matrix (n × m) (n × m) ℂ} (hS : S.IsHermitian) (P : Matrix m m ℂ) :
    re S * (Pᵀ ⊗ₖ (1 : Matrix (n × m) (n × m) ℂ)) * (re S)ᴴ
      = ptr2 (S * S * ((1 : Matrix n n ℂ) ⊗ₖ P)) := by
  have e1 : ∀ (i : n) (j : m) (c : n × m),
      (re S * (Pᵀ ⊗ₖ (1 : Matrix (n × m) (n × m) ℂ))) i (j, c) = ∑ k, S (i, k) c * P j k := by
    intro i j c
    simp only [mul_apply, re, of_apply, kroneckerMap_apply, transpose_apply,
      Fintype.sum_prod_type (α₁ := m) (α₂ := n × m)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single c]
    · simp
    · intro d _ hd; simp [one_apply, hd]
    · simp
  have e2 : ∀ (i i' : n) (j : m), (S * S * ((1 : Matrix n n ℂ) ⊗ₖ P)) (i, j) (i', j)
      = ∑ k, (S * S) (i, j) (i', k) * P k j := by
    intro i i' j
    rw [mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i']
    · simp
    · intro d _ hd; simp [one_apply, hd]
    · simp
  ext i i'
  rw [mul_apply, Fintype.sum_prod_type]
  simp only [e1]
  simp only [ptr2, e2, conjTranspose_apply, re, of_apply, hS.apply]
  simp only [mul_apply (M := S), Finset.sum_mul]
  refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun c _ => by ring

set_option maxHeartbeats 800000 in
/-- The operator inequality behind (8): `T` has disappeared. -/
theorem operator_ineq {ρ : Matrix (n × m) (n × m) ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    {r : ℝ} (hr : 0 < r) :
    0 ≤ ptr2 ρ + ptr2 (ρ * pw r ρ) - ptr2 (ρ * ((1 : Matrix n n ℂ) ⊗ₖ pw r (ptr1 ρ)))
      - ptr2 ρ * pw r (ptr2 ρ) := by
  have hρ0 : 0 ≤ ρ := psd.2 hρ
  have hSh : (pw (1 / 2) ρ).IsHermitian := cfc_herm _ _
  have hSS : pw (1 / 2) ρ * pw (1 / 2) ρ = ρ := half_sq hρ0
  have hSpS : pw (1 / 2) ρ * pw r ρ * pw (1 / 2) ρ = ρ * pw r ρ := by
    have c : pw r ρ * pw (1 / 2) ρ = pw (1 / 2) ρ * pw r ρ := by
      simp only [pw]; rw [fc_mul, fc_mul]; exact fc_congr fun x _ => mul_comm _ _
    rw [Matrix.mul_assoc, c, ← Matrix.mul_assoc, hSS]
  set S := pw (1 / 2) ρ
  set V := re S with hV
  have hVV : V * Vᴴ = ptr2 ρ := by
    have := re_conj_right hSh 1
    rwa [one_kronecker_one, Matrix.mul_one, Matrix.mul_one, hSS] at this
  have h1h : (ptr2 ρ).IsHermitian := hVV ▸ isHermitian_mul_conjTranspose_self V
  -- second marginal
  have h2p : (ptr1 ρ).PosSemidef := by
    have : ptr1 ρ = ∑ i, ρ.submatrix (Prod.mk i) (Prod.mk i) := by
      ext j j'; simp [ptr1, Matrix.sum_apply]
    rw [this]; exact posSemidef_sum _ fun i _ => hρ.submatrix _
  have hP := h2p.transpose
  have hPh := hP.1
  set U : Matrix m m ℂ := (hPh.eigenvectorUnitary : Matrix m m ℂ) with hU
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hPh.eigenvectorUnitary
  have hUU' : Uᴴ * U = 1 := Unitary.coe_star_mul_self hPh.eigenvectorUnitary
  have spec : ∀ f : ℝ → ℝ, cfc f (ptr1 ρ)ᵀ
      = U * diagonal (fun i => ((f (hPh.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := fun f => by
    rw [hPh.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]; rfl
  set K : Matrix (m × (n × m)) (m × (n × m)) ℂ := U ⊗ₖ 1 with hK
  have hKK : K * Kᴴ = 1 := by
    rw [hK, conjTranspose_kronecker, ← mul_kronecker_mul, hUU]; simp
  set V' := V * K with hV'
  have hVV' : V' * V'ᴴ = ptr2 ρ := by
    rw [hV', conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc K, hKK, Matrix.one_mul, hVV]
  set w := V'ᴴ * V' with hw
  have hw0 : 0 ≤ w := psd.2 (posSemidef_conjTranspose_mul_self V')
  -- entries of `w`
  have hwe : w = Kᴴ * (Vᴴ * V) * K := by
    rw [hw, hV', conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have hKl : ∀ (Z : Matrix (m × (n × m)) (m × (n × m)) ℂ) (j j' : m) (c c' : n × m),
      (Kᴴ * Z * K) (j, c) (j', c') = (Uᴴ * (Matrix.of fun k k' => Z (k, c) (k', c')) * U) j j' := by
    intro Z j j' c c'
    have a1 : ∀ (k' : m) (d : n × m), (Kᴴ * Z) (j, c) (k', d)
        = ∑ k, Uᴴ j k * Z (k, c) (k', d) := by
      intro k' d
      rw [mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single c]
      · simp [hK, conjTranspose_kronecker, kroneckerMap_apply]
      · intro d _ hd; simp [hK, conjTranspose_kronecker, kroneckerMap_apply, one_apply, hd]
      · simp
    rw [mul_apply, Fintype.sum_prod_type, mul_apply]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Finset.sum_eq_single c']
    · rw [a1, mul_apply]; simp [hK, kroneckerMap_apply]
    · intro d _ hd; simp [hK, kroneckerMap_apply, one_apply, hd]
    · simp
  have hVe : ∀ (k k' : m) (c c' : n × m), (Vᴴ * V) (k, c) (k', c')
      = ∑ i, S c (i, k) * S (i, k') c' := by
    intro k k' c c'
    simp only [mul_apply, hV, re, of_apply, conjTranspose_apply, hSh.apply]
  -- marginals of `w`
  have hbt : ∀ j, (bl w j).trace = ((hPh.eigenvalues j : ℝ) : ℂ) := by
    intro j
    have a1 : (bl w j).trace = (Uᴴ * (ptr1 ρ)ᵀ * U) j j := by
      have a2 : (ptr1 ρ)ᵀ = ∑ c, Matrix.of fun k k' => (Vᴴ * V) (k, c) (k', c) := by
        ext k k'
        simp only [transpose_apply, Matrix.sum_apply, of_apply, hVe]
        rw [Finset.sum_comm]
        simp only [ptr1]
        refine Finset.sum_congr rfl fun i _ => ?_
        nth_rw 1 [← hSS]; rw [mul_apply]
        exact Finset.sum_congr rfl fun c _ => mul_comm _ _
      rw [a2, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
      simp only [trace, diag_apply, bl, submatrix_apply]
      exact Finset.sum_congr rfl fun c _ => by rw [hwe, hKl]
    have a3 := spec fun x => x
    rw [fc_id hPh] at a3
    rw [a1]; nth_rw 1 [a3]
    have : Uᴴ * (U * diagonal (fun i => ((hPh.eigenvalues i : ℝ) : ℂ)) * Uᴴ) * U
        = diagonal fun i => ((hPh.eigenvalues i : ℝ) : ℂ) := by
      calc _ = (Uᴴ * U) * diagonal (fun i => ((hPh.eigenvalues i : ℝ) : ℂ)) * (Uᴴ * U) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
    rw [this, diagonal_apply_eq]
  have hmB : mB w = ρ := by
    ext c c'
    simp only [mB, Matrix.sum_apply, bl, submatrix_apply]
    have a1 : ∑ j, w (j, c) (j, c')
        = (Uᴴ * (Matrix.of fun k k' => (Vᴴ * V) (k, c) (k', c')) * U).trace := by
      simp only [trace, diag_apply]; exact Finset.sum_congr rfl fun j _ => by rw [hwe, hKl]
    rw [a1, trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
    simp only [trace, diag_apply, of_apply, hVe]
    rw [← congrFun (congrFun hSS c) c', mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  have hsum : ∑ j, hPh.eigenvalues j = 1 := by
    rw [← tr_eig hPh, trace_transpose]
    have : (ptr1 ρ).trace = ρ.trace := by
      simp only [ptr1, trace, diag_apply, Fintype.sum_prod_type]; exact Finset.sum_comm
    rw [this, htr, Complex.one_re]
  have L := conj_mono (Lr hw0 (a := hPh.eigenvalues) (fun j => by rw [hbt, Complex.ofReal_re])
    hsum hr) V'
  rw [hmB] at L
  -- the block diagonal matrix as a sum
  have hbd : (bd fun j => (1 - hPh.eigenvalues j ^ r) • 1 + pw r ρ)
      = 1 - diagonal (fun i => ((hPh.eigenvalues i ^ r : ℝ) : ℂ)) ⊗ₖ (1 : Matrix (n × m) (n × m) ℂ)
        + (1 : Matrix m m ℂ) ⊗ₖ pw r ρ := by
    ext ⟨j, c⟩ ⟨j', c'⟩
    by_cases h : j = j'
    · subst h
      by_cases h' : c = c' <;> simp [bd, kroneckerMap_apply, one_apply, h']
    · simp [bd, kroneckerMap_apply, one_apply, h]
  have t1 : V' * pw r w * V'ᴴ = ptr2 ρ * pw r (ptr2 ρ) := by
    have : V' * pw r w = pw r (ptr2 ρ) * V' :=
      intertwine _ (psd.1 hw0).1 h1h V' (by rw [← hVV', hw, Matrix.mul_assoc V'])
    rw [this, Matrix.mul_assoc, hVV']
    have h0 : 0 ≤ ptr2 ρ := hVV ▸ psd.2 (posSemidef_self_mul_conjTranspose V)
    rw [(pw_mul_self h0 hr.le).1, (pw_mul_self h0 hr.le).2]
  have t2 : V' * (diagonal (fun i => ((hPh.eigenvalues i ^ r : ℝ) : ℂ)) ⊗ₖ
      (1 : Matrix (n × m) (n × m) ℂ)) * V'ᴴ = ptr2 (ρ * ((1 : Matrix n n ℂ) ⊗ₖ pw r (ptr1 ρ))) := by
    have a1 : K * (diagonal (fun i => ((hPh.eigenvalues i ^ r : ℝ) : ℂ)) ⊗ₖ
        (1 : Matrix (n × m) (n × m) ℂ)) * Kᴴ = (pw r (ptr1 ρ))ᵀ ⊗ₖ 1 := by
      rw [hK, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, pw,
        ← cfc_transpose _ h2p.1, spec]
      simp
    have b := re_conj_left hSh (pw r (ptr1 ρ))
    rw [hSS, ← hV, ← a1] at b
    rw [← b, hV', conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have t3 : V' * ((1 : Matrix m m ℂ) ⊗ₖ pw r ρ) * V'ᴴ = ptr2 (ρ * pw r ρ) := by
    have a1 : K * ((1 : Matrix m m ℂ) ⊗ₖ pw r ρ) * Kᴴ = (1 : Matrix m m ℂ) ⊗ₖ pw r ρ := by
      rw [hK, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, hUU]
      simp
    have b := re_conj_right hSh (pw r ρ)
    rw [hSpS, ← hV, ← a1] at b
    rw [← b, hV', conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hbd, t1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, t2, t3,
    Matrix.mul_one, hVV'] at L
  rw [← sub_nonneg] at L
  convert L using 1; abel

lemma trace_ptr2 (T : Matrix n n ℂ) (M : Matrix (n × m) (n × m) ℂ) :
    ((T ⊗ₖ (1 : Matrix m m ℂ)) * M).trace = (T * ptr2 M).trace := by
  simp only [trace, diag_apply, mul_apply, Fintype.sum_prod_type, ptr2, kroneckerMap_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hl; simp [one_apply, Ne.symm hl]
  · simp

lemma ptr2_mul (M : Matrix (n × m) (n × m) ℂ) (X : Matrix n n ℂ) :
    ptr2 (M * (X ⊗ₖ (1 : Matrix m m ℂ))) = ptr2 M * X := by
  ext i i'
  simp only [mul_apply, Fintype.sum_prod_type, ptr2, kroneckerMap_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hl; simp [one_apply, hl]
  · simp

lemma sub_kron (X Y : Matrix n n ℂ) (Z : Matrix m m ℂ) : (X - Y) ⊗ₖ Z = X ⊗ₖ Z - Y ⊗ₖ Z := by
  ext; simp [kroneckerMap_apply, sub_mul]

lemma kron_sub (X : Matrix n n ℂ) (Y Z : Matrix m m ℂ) : X ⊗ₖ (Y - Z) = X ⊗ₖ Y - X ⊗ₖ Z := by
  ext; simp [kroneckerMap_apply, mul_sub]

lemma trace_mul_nn {T N : Matrix n n ℂ} (hT : T.PosSemidef) (hN : 0 ≤ N) : 0 ≤ (T * N).trace := by
  have h := (psd.1 (hconj_nn hN (cfc_herm (fun x : ℝ => x ^ (1 / 2 : ℝ)) T))).trace_nonneg
  have e := half_sq (psd.2 hT)
  rw [pw] at e
  rwa [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, e, trace_mul_comm] at h

/-- Any finite index types. -/
theorem partial_subadditivity {q : ℝ} (hq : 1 < q) {ρ : Matrix (n × m) (n × m) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) {T : Matrix n n ℂ} (hT : T.PosSemidef) :
    0 ≤ ((T ⊗ₖ (1 : Matrix m m ℂ)) * ρ *
      (logq q ρ - logq q (ptr2 ρ) ⊗ₖ (1 : Matrix m m ℂ)
        - (1 : Matrix n n ℂ) ⊗ₖ logq q (ptr1 ρ))).trace := by
  have hr : 0 < q - 1 := by linarith
  have N := trace_mul_nn hT (operator_ineq hρ htr hr)
  have e1 : logq q ρ - logq q (ptr2 ρ) ⊗ₖ (1 : Matrix m m ℂ)
        - (1 : Matrix n n ℂ) ⊗ₖ logq q (ptr1 ρ)
      = (q - 1)⁻¹ • (1 + pw (q - 1) ρ - (1 : Matrix n n ℂ) ⊗ₖ pw (q - 1) (ptr1 ρ)
          - pw (q - 1) (ptr2 ρ) ⊗ₖ (1 : Matrix m m ℂ)) := by
    simp only [logq, pw, smul_kronecker, kronecker_smul, sub_kron, kron_sub,
      one_kronecker_one]
    module
  have e2 : ∀ X Y : Matrix (n × m) (n × m) ℂ, ptr2 (X + Y) = ptr2 X + ptr2 Y := fun X Y => by
    ext i j; simp [ptr2, Finset.sum_add_distrib]
  have e3 : ∀ X Y : Matrix (n × m) (n × m) ℂ, ptr2 (X - Y) = ptr2 X - ptr2 Y := fun X Y => by
    ext i j; simp [ptr2, Finset.sum_sub_distrib]
  rw [e1, Matrix.mul_smul, trace_smul, Matrix.mul_assoc, trace_ptr2, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.mul_add, Matrix.mul_one, e3, e3, e2, ptr2_mul]
  exact smul_nonneg (inv_pos.2 hr).le N

/-- **Besenyei-Petz, inequality (8), for every real `q > 1`.** -/
theorem main : PartialSubadditivity := fun _ _ _ hq _ hρ htr _ hT =>
  partial_subadditivity hq hρ htr hT

end TSALLIS

#print axioms TSALLIS.main
