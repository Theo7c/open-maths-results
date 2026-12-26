/- Uncompiled proof draft for the k = 3 algebraic core. -/
import RitzK3.Foundations

namespace OMA.S_g_knyazev_argentati_sine.K3

open Matrix
open scoped ComplexOrder

private abbrev CoreMat := Matrix (Fin 3) (Fin 3) ℂ
private abbrev coreDiag (d : Fin 3 → ℝ) : CoreMat :=
  diagonal fun i => (d i : ℂ)

private theorem core_sandwich_mul (Q A B : CoreMat) (hQ : Q * Qᴴ = 1) :
    (Qᴴ * A * Q) * (Qᴴ * B * Q) = Qᴴ * (A * B) * Q := by
  calc
    _ = Qᴴ * A * (Q * Qᴴ) * B * Q := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hQ, mul_one, Matrix.mul_assoc Qᴴ A B]

private theorem core_hermitian_entry {A : CoreMat} (hA : A.IsHermitian) (i j : Fin 3) :
    (starRingEnd ℂ) (A i j) = A j i :=
  congrArg (fun B : CoreMat => B j i) hA.eq

private theorem core_row_energy (B : CoreMat) (hB : B.IsHermitian)
    (hB0 : (1 - B * B).PosSemidef) (i : Fin 3) :
    (∑ j, Complex.normSq (B i j)) ≤ 1 := by
  have hd := (Complex.le_def.mp (hB0.diag_nonneg (i := i))).1
  have he : (B * B) i i = (∑ j, (Complex.normSq (B i j) : ℂ)) := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [← core_hermitian_entry hB i j]
    exact Complex.mul_conj (B i j)
  have he' : (B * B) i i = ((∑ j, Complex.normSq (B i j) : ℝ) : ℂ) := by
    push_cast
    exact he
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, he', Complex.zero_re, Complex.sub_re,
    Complex.one_re, Complex.ofReal_re] at hd
  exact sub_nonneg.mp hd

private theorem core_untied_multiplier (Q A : CoreMat) (d e : Fin 3 → ℝ)
    (hQ : Qᴴ * Q = 1) (hA : A.IsHermitian) (hA0 : (1 - A * A).PosSemidef)
    (he : ∀ i, e i = 1 ∨ e i = -1)
    (htie : ∀ i j, d i = d j → e i = e j)
    (htrace : ∀ t : ℝ,
      (A * (Q * diagonal (fun i => if d i = t then (1 : ℂ) else 0) * Qᴴ)).trace =
        ∑ i, if d i = t then (e i : ℂ) else 0) :
    A = Q * coreDiag e * Qᴴ := by
  let B := Qᴴ * A * Q
  have hQQ : Q * Qᴴ = 1 := mul_eq_one_comm.mp hQ
  have hB : B.IsHermitian := by
    change (Qᴴ * A * Q)ᴴ = Qᴴ * A * Q
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hA.eq,
      Matrix.mul_assoc]
  have hB0 : (1 - B * B).PosSemidef := by
    have hs := hA0.conjTranspose_mul_mul_same Q
    rw [mul_sub, sub_mul, mul_one, hQ, ← core_sandwich_mul Q A A hQQ] at hs
    exact hs
  have hreal (i : Fin 3) : (↑(B i i).re : ℂ) = B i i :=
    Complex.conj_eq_iff_re.mp (core_hermitian_entry hB i i)
  have hnorm (i : Fin 3) : Complex.normSq (B i i) = (B i i).re ^ 2 := by
    conv_lhs => rw [← hreal i]
    simp [Complex.normSq_apply, pow_two]
  have hbounds (i : Fin 3) : -1 ≤ (B i i).re ∧ (B i i).re ≤ 1 := by
    have hs : Complex.normSq (B i i) ≤ ∑ j, Complex.normSq (B i j) :=
      Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (B i j)) (Finset.mem_univ i)
    have hsq := hs.trans (core_row_energy B hB hB0 i)
    rw [hnorm] at hsq
    constructor <;> nlinarith only [hsq, sq_nonneg ((B i i).re + 1), sq_nonneg ((B i i).re - 1)]
  have hsum (t : ℝ) :
      (∑ j, if d j = t then (B j j).re else 0) = ∑ j, if d j = t then e j else 0 := by
    let P : CoreMat := diagonal fun j => if d j = t then 1 else 0
    have ht : (B * P).trace = ∑ j, if d j = t then (e j : ℂ) else 0 := calc
      _ = (Qᴴ * (A * (Q * P))).trace := by simp only [B, Matrix.mul_assoc]
      _ = (A * (Q * P * Qᴴ)).trace := by
        rw [Matrix.trace_mul_comm]
        congr 1
        simp only [Matrix.mul_assoc]
      _ = _ := htrace t
    have ht' := congrArg Complex.re ht
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, P, Complex.re_sum] at ht'
    convert ht' using 1 <;>
      exact Finset.sum_congr rfl (fun j _ => by by_cases hj : d j = t <;> simp [hj])
  have hdiag (i : Fin 3) : (B i i).re = e i := by
    have ht := hsum (d i)
    have zero_of_nonneg (f : Fin 3 → ℝ) (hf : ∀ j ∈ Finset.univ, 0 ≤ f j)
        (hs : ∑ j, f j = 0) : f i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hf).mp hs i (Finset.mem_univ i)
    rcases he i with hi | hi
    · let f : Fin 3 → ℝ := fun j => if d j = d i then e j - (B j j).re else 0
      have hs : ∑ j, f j = 0 := calc
        _ = ∑ j, ((if d j = d i then e j else 0) -
            (if d j = d i then (B j j).re else 0)) :=
          Finset.sum_congr rfl fun j _ => by by_cases hj : d j = d i <;> simp [f, hj]
        _ = 0 := by rw [Finset.sum_sub_distrib, ht, sub_self]
      have hz := zero_of_nonneg f (fun j _ => by
        by_cases hj : d j = d i
        · simpa [f, hj, htie j i hj, hi] using sub_nonneg.mpr (hbounds j).2
        · simp [f, hj]) hs
      exact (sub_eq_zero.mp (by simpa [f] using hz)).symm
    · let f : Fin 3 → ℝ := fun j => if d j = d i then (B j j).re - e j else 0
      have hs : ∑ j, f j = 0 := calc
        _ = ∑ j, ((if d j = d i then (B j j).re else 0) -
            (if d j = d i then e j else 0)) :=
          Finset.sum_congr rfl fun j _ => by by_cases hj : d j = d i <;> simp [f, hj]
        _ = 0 := by rw [Finset.sum_sub_distrib, ht, sub_self]
      have hz := zero_of_nonneg f (fun j _ => by
        by_cases hj : d j = d i
        · simpa [f, hj, htie j i hj, hi] using sub_nonneg.mpr (hbounds j).1
        · simp [f, hj]) hs
      exact sub_eq_zero.mp (by simpa [f] using hz)
  have hBD : B = coreDiag e := by
    ext i j
    by_cases hij : i = j
    · subst j
      simpa [coreDiag, hdiag i] using (hreal i).symm
    · have hself : Complex.normSq (B i i) = 1 := by
        rw [hnorm, hdiag]
        rcases he i with h | h <;> rw [h] <;> norm_num
      have hs : (∑ k ∈ Finset.univ.erase i, Complex.normSq (B i k)) + 1 ≤ 1 := calc
        _ = ∑ k, Complex.normSq (B i k) := by
          rw [← Finset.sum_erase_add Finset.univ (fun k => Complex.normSq (B i k))
            (Finset.mem_univ i), hself]
        _ ≤ 1 := core_row_energy B hB hB0 i
      have hj : Complex.normSq (B i j) ≤ ∑ k ∈ Finset.univ.erase i, Complex.normSq (B i k) :=
        Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (B i k))
          (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
      have hz : Complex.normSq (B i j) = 0 :=
        le_antisymm (by linarith only [hj, hs]) (Complex.normSq_nonneg _)
      simpa [coreDiag, hij] using Complex.normSq_eq_zero.mp hz
  calc
    A = Q * B * Qᴴ := calc
      A = (Q * Qᴴ) * A * (Q * Qᴴ) := by rw [hQQ, one_mul, mul_one]
      _ = Q * B * Qᴴ := by simp only [B, Matrix.mul_assoc]
    _ = _ := by rw [hBD]

private theorem core_sign_cases (D : CoreData) (i : Fin 3) : D.e i = 1 ∨ D.e i = -1 := by
  rw [D.e_eq i]
  split <;> simp

private theorem core_sign_pos (D : CoreData) (i : Fin 3) (hi : D.e i = 1) :
    D.kap i < D.h i := by
  by_contra hn
  rw [D.e_eq i, if_neg hn] at hi
  norm_num at hi

private theorem core_sign_neg (D : CoreData) (i : Fin 3) (hi : D.e i = -1) :
    D.h i < D.kap i := by
  have hn : ¬ D.kap i < D.h i := by
    intro h
    rw [D.e_eq i, if_pos h] at hi
    norm_num at hi
  exact lt_of_le_of_ne (le_of_not_gt hn) (D.delta_ne i)

/-- The ordered Ritz spectra have no shared value at positions with opposite signs. -/
theorem core_opposite_disjoint (D : CoreData) (i j : Fin 3) (hne : D.e i ≠ D.e j) :
    D.h i ≠ D.kap j := by
  rcases core_sign_cases D i with hi | hi <;> rcases core_sign_cases D j with hj | hj
  · exact (hne (hi.trans hj.symm)).elim
  · cases le_total i j with
    | inl hij => exact ne_of_gt ((D.kap_antitone hij).trans_lt (core_sign_pos D i hi))
    | inr hji => exact ne_of_lt ((D.h_antitone hji).trans_lt (core_sign_neg D j hj))
  · cases le_total i j with
    | inl hij => exact ne_of_gt ((core_sign_pos D j hj).trans_le (D.h_antitone hij))
    | inr hji => exact ne_of_lt ((core_sign_neg D i hi).trans_le (D.kap_antitone hji))
  · exact (hne (hi.trans hj.symm)).elim

/-- Each equal-value cluster carries a single sign. -/
def CoreUntied (d e : Fin 3 → ℝ) : Prop := ∀ i j, d i = d j → e i = e j

private theorem core_basis_right (Q A L : CoreMat) (hQ : Qᴴ * Q = 1)
    (hA : A = Q * L * Qᴴ) : A * Q = Q * L := by
  rw [hA, Matrix.mul_assoc (Q * L), hQ, mul_one]

private theorem core_basis_left (Q A L : CoreMat) (hQ : Qᴴ * Q = 1)
    (hA : A = Q * L * Qᴴ) : Qᴴ * A = L * Qᴴ := by
  rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ, one_mul]

private theorem core_basis_hermitian (Q : CoreMat) (d : Fin 3 → ℝ) :
    (Q * coreDiag d * Qᴴ).IsHermitian := by
  have hd : (coreDiag d)ᴴ = coreDiag d := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [coreDiag, Matrix.conjTranspose_apply, Complex.star_def]
    · simp [coreDiag, Matrix.conjTranspose_apply, Complex.star_def, h, Ne.symm h]
  change (Q * coreDiag d * Qᴴ)ᴴ = _
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hd, Matrix.mul_assoc]

private theorem core_diag_comm (a b : Fin 3 → ℝ) :
    coreDiag a * coreDiag b = coreDiag b * coreDiag a := by
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : i = j
  · subst j
    simp [coreDiag, mul_comm]
  · simp [coreDiag, h]

/-- Theorem U, step 1, in the two Ritz bases. -/
theorem core_untied_intertwining (D : CoreData)
    (hh : CoreUntied D.h D.e) (hk : CoreUntied D.kap D.e) :
    D.N * coreDiag D.c = coreDiag D.c * D.M := by
  let C := coreDiag D.c
  let G := coreDiag D.g
  let E := coreDiag D.e
  let L := coreDiag D.h
  let P := coreDiag D.kap
  let W := D.Vᴴ * C * D.U
  let Z := D.Vᴴ * (C * G) * D.U
  have hM : D.M = D.U * E * D.Uᴴ :=
    core_untied_multiplier D.U D.M D.h D.e D.U_unitary D.M_herm D.M_contraction
      (core_sign_cases D) hh D.M_trace
  have hN : D.N = D.V * E * D.Vᴴ :=
    core_untied_multiplier D.V D.N D.kap D.e D.V_unitary D.N_herm D.N_contraction
      (core_sign_cases D) hk D.N_trace
  have hHU : D.H * D.U = D.U * L := core_basis_right _ _ _ D.U_unitary D.H_eq
  have hMU : D.M * D.U = D.U * E := core_basis_right _ _ _ D.U_unitary hM
  have hVN : D.Vᴴ * D.N = E * D.Vᴴ := core_basis_left _ _ _ D.V_unitary hN
  have hVK : D.Vᴴ * D.K = P * D.Vᴴ := core_basis_left _ _ _ D.V_unitary D.K_eq
  have hCG : G * C = C * G := core_diag_comm D.g D.c
  have hXY : D.N * C * D.H * D.M - D.N * C * G =
      D.N * D.K * C * D.M + G * C * D.M := calc
    _ = D.N * (C * (D.H * D.M - G)) := by simp only [mul_sub, Matrix.mul_assoc]
    _ = (D.N * D.T) * D.M := by rw [← D.eqX, Matrix.mul_assoc]
    _ = _ := by rw [D.eqY]; simp only [add_mul, Matrix.mul_assoc]; rfl
  have hw : E * W * L * E - E * Z = E * P * W * E + Z * E := calc
    _ = D.Vᴴ * (D.N * C * D.H * D.M - D.N * C * G) * D.U := by
      rw [mul_sub, sub_mul]
      have h1 : E * W * L * E = (D.Vᴴ * D.N) * C * (D.H * (D.M * D.U)) := calc
        _ = E * D.Vᴴ * C * (D.H * D.U) * E := by
          rw [hHU]
          simp only [W, Matrix.mul_assoc]
        _ = _ := by rw [hVN, hMU]; simp only [Matrix.mul_assoc]
      have h2 : E * Z = (D.Vᴴ * D.N) * C * G * D.U := by
        rw [hVN]
        simp only [Z, Matrix.mul_assoc]
      rw [h1, h2]
      simp only [Matrix.mul_assoc]
    _ = D.Vᴴ * (D.N * D.K * C * D.M + G * C * D.M) * D.U := by rw [hXY]
    _ = _ := by
      rw [mul_add, add_mul, hCG]
      have h1 : ((D.Vᴴ * D.N) * D.K) * C * (D.M * D.U) = E * P * W * E := by
        rw [hVN, Matrix.mul_assoc E, hVK, hMU]
        simp only [W, Matrix.mul_assoc]
      have h2 : D.Vᴴ * (C * G) * (D.M * D.U) = Z * E := by
        rw [hMU]
        simp only [Z, Matrix.mul_assoc]
      rw [← h1, ← h2]
      simp only [Matrix.mul_assoc]
  have hw' : E * W = W * E := by
    ext i j
    have heq := congrArg (fun A : CoreMat => A i j) hw
    rw [Matrix.mul_assoc E P W] at heq
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      E, L, P, coreDiag] at heq ⊢
    by_cases hij : D.e i = D.e j
    · rw [hij, mul_comm]
    · have hn : (D.h j : ℂ) - (D.kap i : ℂ) ≠ 0 := by
        exact sub_ne_zero.mpr fun h => core_opposite_disjoint D j i (Ne.symm hij)
          (Complex.ofReal_injective h)
      have hz : W i j = 0 := by
        apply (mul_eq_zero.mp (show W i j * ((D.h j : ℂ) - (D.kap i : ℂ)) = 0 from ?_)).resolve_right hn
        rcases core_sign_cases D i with hi | hi <;> rcases core_sign_cases D j with hj | hj
        · exact (hij (hi.trans hj.symm)).elim
        · simp only [hi, hj, Complex.ofReal_one, Complex.ofReal_neg] at heq
          linear_combination -heq
        · simp only [hi, hj, Complex.ofReal_one, Complex.ofReal_neg] at heq
          linear_combination -heq
        · exact (hij (hi.trans hj.symm)).elim
      simp [hz]
  have hUU : D.U * D.Uᴴ = 1 := mul_eq_one_comm.mp D.U_unitary
  have hVV : D.V * D.Vᴴ = 1 := mul_eq_one_comm.mp D.V_unitary
  change D.N * C = C * D.M
  calc
    _ = D.V * (E * W) * D.Uᴴ := by
      rw [hN]
      have h : (D.V * E * D.Vᴴ) * C * (D.U * D.Uᴴ) = D.V * (E * W) * D.Uᴴ := by
        simp only [W, Matrix.mul_assoc]
      rw [hUU, mul_one] at h
      exact h
    _ = D.V * (W * E) * D.Uᴴ := by rw [hw']
    _ = _ := by
      rw [hM]
      have h : (D.V * D.Vᴴ) * C * (D.U * E * D.Uᴴ) = D.V * (W * E) * D.Uᴴ := by
        simp only [W, Matrix.mul_assoc]
      rw [hVV, one_mul] at h
      exact h.symm


private theorem core_diag_sign_sq (D : CoreData) : coreDiag D.e * coreDiag D.e = 1 := by
  ext i j
  by_cases hij : i = j
  · subst j
    rcases core_sign_cases D i with hi | hi <;> simp [Matrix.diagonal_mul, coreDiag, hi]
  · simp [Matrix.diagonal_mul, coreDiag, Matrix.one_apply, hij]

private theorem core_reflection_sq (Q A E : CoreMat) (hQ : Qᴴ * Q = 1)
    (hA : A = Q * E * Qᴴ) (hE : E * E = 1) : A * A = 1 := calc
  _ = Q * E * (Qᴴ * Q) * E * Qᴴ := by rw [hA]; simp only [Matrix.mul_assoc]
  _ = Q * (E * E) * Qᴴ := by rw [hQ, mul_one, Matrix.mul_assoc Q E E]
  _ = _ := by rw [hE, mul_one]; exact mul_eq_one_comm.mp hQ

private theorem core_cos_sq_ne (D : CoreData) (i j : Fin 3) (hij : i ≠ j) :
    (D.c i : ℂ) ^ 2 ≠ (D.c j : ℂ) ^ 2 := by
  have hn (k : Fin 3) : 0 ≤ D.c k := by
    fin_cases k
    · exact D.c_zero
    · exact D.c_zero.trans D.c_01.le
    · exact D.c_zero.trans (D.c_01.trans D.c_12).le
  have hc : D.c i ≠ D.c j := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | exact D.c_01.ne
      | exact D.c_01.ne'
      | exact D.c_12.ne
      | exact D.c_12.ne'
      | exact (D.c_01.trans D.c_12).ne
      | exact (D.c_01.trans D.c_12).ne'
  intro h
  have hr : D.c i ^ 2 = D.c j ^ 2 := by exact_mod_cast h
  have hp : (D.c i - D.c j) * (D.c i + D.c j) = 0 := by linear_combination hr
  rcases mul_eq_zero.mp hp with hp | hp
  · exact hc (sub_eq_zero.mp hp)
  · exact hc (by linarith only [hp, hn i, hn j])

private theorem core_comm_sq_offdiag (D : CoreData) (A : CoreMat)
    (hA : A * (coreDiag D.c * coreDiag D.c) = (coreDiag D.c * coreDiag D.c) * A)
    (i j : Fin 3) (hij : i ≠ j) : A i j = 0 := by
  have h := congrArg (fun B : CoreMat => B i j) hA
  simp only [coreDiag, Matrix.diagonal_mul_diagonal, Matrix.mul_diagonal,
    Matrix.diagonal_mul] at h
  have hz : A i j * ((D.c i : ℂ) ^ 2 - (D.c j : ℂ) ^ 2) = 0 := by
    linear_combination -h
  exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr (core_cos_sq_ne D i j hij))

/-- Theorem U, steps 1 to 3. Every principal plane decouples in the absence of opposite-sign ties. -/
theorem core_untied_decouples (D : CoreData)
    (hh : CoreUntied D.h D.e) (hk : CoreUntied D.kap D.e) :
    ∀ i j : Fin 3, i ≠ j → D.H i j = 0 ∧ D.K i j = 0 ∧ D.T i j = 0 := by
  let C := coreDiag D.c
  let G := coreDiag D.g
  have hC : Cᴴ = C := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [C, coreDiag, Matrix.conjTranspose_apply, Complex.star_def]
    · simp [C, coreDiag, Matrix.conjTranspose_apply, Complex.star_def, h, Ne.symm h]
  have hNC : D.N * C = C * D.M := core_untied_intertwining D hh hk
  have hCN : C * D.N = D.M * C := by
    have h := congrArg Matrix.conjTranspose hNC
    simpa only [Matrix.conjTranspose_mul, hC, D.N_herm.eq, D.M_herm.eq] using h
  have hMS : D.M * (C * C) = (C * C) * D.M := calc
    _ = (D.M * C) * C := (Matrix.mul_assoc _ _ _).symm
    _ = C * (D.N * C) := by rw [← hCN, Matrix.mul_assoc]
    _ = _ := by rw [hNC, Matrix.mul_assoc]
  have hNS : D.N * (C * C) = (C * C) * D.N := calc
    _ = (D.N * C) * C := (Matrix.mul_assoc _ _ _).symm
    _ = C * (D.M * C) := by rw [hNC, Matrix.mul_assoc]
    _ = _ := by rw [← hCN, Matrix.mul_assoc]
  have hMM : D.M * D.M = 1 :=
    core_reflection_sq _ _ _ D.U_unitary
      (core_untied_multiplier D.U D.M D.h D.e D.U_unitary D.M_herm D.M_contraction
        (core_sign_cases D) hh D.M_trace) (core_diag_sign_sq D)
  have hNN : D.N * D.N = 1 :=
    core_reflection_sq _ _ _ D.V_unitary
      (core_untied_multiplier D.V D.N D.kap D.e D.V_unitary D.N_herm D.N_contraction
        (core_sign_cases D) hk D.N_trace) (core_diag_sign_sq D)
  have hTX : D.T = C * (D.H - G * D.M) := calc
    _ = (D.T * D.M) * D.M := by rw [Matrix.mul_assoc, hMM, mul_one]
    _ = _ := by
      rw [D.eqX]
      change (C * (D.H * D.M - G)) * D.M = _
      rw [Matrix.mul_assoc, sub_mul, Matrix.mul_assoc D.H, hMM, mul_one]
  have hTY : D.T = (D.K + D.N * G) * C := calc
    _ = D.N * (D.N * D.T) := by rw [← Matrix.mul_assoc, hNN, one_mul]
    _ = _ := by
      rw [D.eqY]
      change D.N * ((D.N * D.K + G) * C) = _
      rw [← Matrix.mul_assoc, mul_add, ← Matrix.mul_assoc D.N D.N, hNN, one_mul]
  have hentry (i j : Fin 3) (hij : i ≠ j) :
      D.T i j = (D.c i : ℂ) * D.H i j ∧ D.T i j = D.K i j * (D.c j : ℂ) := by
    have hm := core_comm_sq_offdiag D D.M hMS i j hij
    have hn := core_comm_sq_offdiag D D.N hNS i j hij
    constructor
    · have hx := congrArg (fun B : CoreMat => B i j) hTX
      simpa only [C, G, coreDiag, Matrix.diagonal_mul, Matrix.sub_apply, hm, mul_zero,
        sub_zero] using hx
    · have hy := congrArg (fun B : CoreMat => B i j) hTY
      simpa only [C, G, coreDiag, Matrix.mul_diagonal, Matrix.add_apply, hn, zero_mul,
        add_zero] using hy
  have hH : D.H.IsHermitian := by rw [D.H_eq]; exact core_basis_hermitian D.U D.h
  have hK : D.K.IsHermitian := by rw [D.K_eq]; exact core_basis_hermitian D.V D.kap
  intro i j hij
  obtain ⟨hx, hy⟩ := hentry i j hij
  obtain ⟨hx', hy'⟩ := hentry j i hij.symm
  have h1 := hx.symm.trans hy
  have h2 := congrArg (starRingEnd ℂ) (hx'.symm.trans hy')
  simp only [map_mul, Complex.conj_ofReal, core_hermitian_entry hH,
    core_hermitian_entry hK] at h2
  have hzero : ((D.c i : ℂ) ^ 2 - (D.c j : ℂ) ^ 2) * D.H i j = 0 := by
    linear_combination (D.c i : ℂ) * h1 - (D.c j : ℂ) * h2
  have hHij := (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (core_cos_sq_ne D i j hij))
  have kzero : ((D.c i : ℂ) ^ 2 - (D.c j : ℂ) ^ 2) * D.K i j = 0 := by
    linear_combination (D.c j : ℂ) * h1 - (D.c i : ℂ) * h2
  have hKij := (mul_eq_zero.mp kzero).resolve_left (sub_ne_zero.mpr (core_cos_sq_ne D i j hij))
  exact ⟨hHij, hKij, by rw [hx, hHij, mul_zero]⟩

theorem core_untied_impossible (D : CoreData)
    (hh : CoreUntied D.h D.e) (hk : CoreUntied D.kap D.e) : False := by
  apply D.no_decoupling
  refine ⟨0, fun j hj => ?_⟩
  obtain ⟨h, k, t⟩ := core_untied_decouples D hh hk 0 j hj.symm
  exact ⟨h, k, t, (core_untied_decouples D hh hk j 0 hj).2.2⟩

private theorem core_prefix_untied (d e : Fin 3 → ℝ) (hd : Antitone d)
    (h0 : e 0 = 1) (h1 : e 1 = 1) (h2 : e 2 = -1) (hs : d 2 < d 1) :
    CoreUntied d e := by
  have hs0 : d 2 < d 0 := hs.trans_le (hd (show (0 : Fin 3) ≤ 1 by decide))
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact h0.trans h1.symm
    | exact h1.trans h0.symm
    | exact (hs.ne h).elim
    | exact (hs.ne h.symm).elim
    | exact (hs0.ne h).elim
    | exact (hs0.ne h.symm).elim

/-- Step 13, via the stronger untied theorem. -/
theorem core_prefix_simple_proved (D : CoreData) (h0 : D.e 0 = 1) (h1 : D.e 1 = 1)
    (h2 : D.e 2 = -1) (hsimple : D.kap 2 < D.kap 1) : False := by
  have hs : D.h 2 < D.h 1 :=
    ((core_sign_neg D 2 h2).trans hsimple).trans (core_sign_pos D 1 h1)
  exact core_untied_impossible D (core_prefix_untied D.h D.e D.h_antitone h0 h1 h2 hs)
    (core_prefix_untied D.kap D.e D.kap_antitone h0 h1 h2 hsimple)

/-- Step 15, quantified over both choices of the tied Ritz spectrum and all mixed sign patterns. -/
def CoreExactlyOneTied : Prop := ∀ D : CoreData,
  ((CoreUntied D.h D.e ∧ ¬ CoreUntied D.kap D.e) ∨
    (¬ CoreUntied D.h D.e ∧ CoreUntied D.kap D.e)) → False

/-- Step 16a. Each spectrum has a tie between positions with opposite signs. -/
def CoreBothTied : Prop := ∀ D : CoreData,
  ¬ CoreUntied D.h D.e → ¬ CoreUntied D.kap D.e → False

theorem core_impossible_of_tied (one : CoreExactlyOneTied) (both : CoreBothTied) :
    CoreImpossible := by
  intro D
  by_cases hh : CoreUntied D.h D.e <;> by_cases hk : CoreUntied D.kap D.e
  · exact core_untied_impossible D hh hk
  · exact one D (Or.inl ⟨hh, hk⟩)
  · exact one D (Or.inr ⟨hh, hk⟩)
  · exact both D hh hk


/-- Step 15B, (Sym) in the triple-tie normalization K = 0. -/
theorem core_15B_symmetry (D : CoreData) (a : Fin 3 → ℂ) (hK : D.K = 0)
    (hMM : D.M * D.M = 1)
    (ha : ∀ i j, i ≠ j → D.M i j = -2 * a i * (starRingEnd ℂ) (a j))
    (i j : Fin 3) (hij : i ≠ j) :
    let f := fun k => (D.g k : ℂ) * (D.c k : ℂ) ^ 2
    D.H i j * (f j - f i) +
      2 * a i * (starRingEnd ℂ) (a j) * ((D.g j : ℂ) * f j - (D.g i : ℂ) * f i) = 0 := by
  let C := coreDiag D.c
  let G := coreDiag D.g
  let f : Fin 3 → ℂ := fun k => (D.g k : ℂ) * (D.c k : ℂ) ^ 2
  let F : CoreMat := diagonal f
  let B := D.H - G * D.M
  have diag_adj (x : Fin 3 → ℝ) : (coreDiag x)ᴴ = coreDiag x := by
    ext k l
    by_cases h : k = l
    · subst l
      simp [coreDiag, Matrix.conjTranspose_apply, Complex.star_def]
    · simp [coreDiag, Matrix.conjTranspose_apply, Complex.star_def, h, Ne.symm h]
  have hC : Cᴴ = C := diag_adj D.c
  have hG : Gᴴ = G := diag_adj D.g
  have hF : C * (G * C) = F := by
    ext k l
    by_cases h : k = l
    · subst l
      simp only [C, G, F, f, coreDiag, Matrix.diagonal_mul, Matrix.diagonal_apply_eq]
      ring
    · simp [C, G, F, coreDiag, Matrix.diagonal_mul, h]
  have hF' : Fᴴ = F := by
    rw [← hF, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hC, hG, Matrix.mul_assoc]
  have hH : D.H.IsHermitian := by rw [D.H_eq]; exact core_basis_hermitian D.U D.h
  have hB : Bᴴ = D.H - D.M * G := by
    simp only [B, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hH.eq, D.M_herm.eq, hG]
  have hTX : D.T = C * B := calc
    _ = (D.T * D.M) * D.M := by rw [Matrix.mul_assoc, hMM, mul_one]
    _ = _ := by
      rw [D.eqX]
      change (C * (D.H * D.M - G)) * D.M = _
      rw [Matrix.mul_assoc, sub_mul, Matrix.mul_assoc D.H, hMM, mul_one]
  have hTY : D.N * D.T = G * C := by
    rw [D.eqY, hK, mul_zero, zero_add]
  have ht : D.Tᴴ * D.N * D.T = Bᴴ * F := by
    rw [Matrix.mul_assoc, hTY, hTX, Matrix.conjTranspose_mul, hC, Matrix.mul_assoc, hF]
  have hS : (D.Tᴴ * D.N * D.T)ᴴ = D.Tᴴ * D.N * D.T := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      D.N_herm.eq, Matrix.mul_assoc]
  have hSym : Bᴴ * F = F * B := calc
    _ = D.Tᴴ * D.N * D.T := ht.symm
    _ = (D.Tᴴ * D.N * D.T)ᴴ := hS.symm
    _ = (Bᴴ * F)ᴴ := congrArg Matrix.conjTranspose ht
    _ = _ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hF']
  rw [hB] at hSym
  have h := congrArg (fun A : CoreMat => A i j) hSym
  simp only [B, F, C, G, coreDiag, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sub_apply,
    ha i j hij] at h
  change D.H i j * (f j - f i) +
    2 * a i * (starRingEnd ℂ) (a j) * ((D.g j : ℂ) * f j - (D.g i : ℂ) * f i) = 0
  linear_combination h

/-- Step 15B, the equal weighted-cosine case of (Sym) cannot occur when both entries of
the reflection vector are nonzero. Here the subscripts are zero-based. -/
theorem core_15B_weights_ne (g₀ g₁ c₀ c₁ : ℝ) (x y : ℂ)
    (hg : g₁ < g₀) (hg₁ : 0 < g₁) (hc₀ : 0 < c₀) (hx : x ≠ 0)
    (hsym : y * (↑(g₁ * c₁ ^ 2 - g₀ * c₀ ^ 2) : ℂ) +
      2 * x * (↑(g₁ * (g₁ * c₁ ^ 2) - g₀ * (g₀ * c₀ ^ 2)) : ℂ) = 0) :
    g₁ * c₁ ^ 2 ≠ g₀ * c₀ ^ 2 := by
  intro he
  have hp : g₁ * (g₁ * c₁ ^ 2) - g₀ * (g₀ * c₀ ^ 2) ≠ 0 := by
    rw [he, ← sub_mul]
    exact mul_ne_zero (sub_ne_zero.mpr hg.ne) (ne_of_gt (mul_pos (hg₁.trans hg) (pow_pos hc₀ 2)))
  have hc : (↑(g₁ * (g₁ * c₁ ^ 2) - g₀ * (g₀ * c₀ ^ 2)) : ℂ) ≠ 0 := by
    exact_mod_cast hp
  have hd : (↑(g₁ * c₁ ^ 2 - g₀ * c₀ ^ 2) : ℂ) = 0 := by simp [he]
  have hs : 2 * x * (↑(g₁ * (g₁ * c₁ ^ 2) - g₀ * (g₀ * c₀ ^ 2)) : ℂ) = 0 := by
    simpa only [hd, mul_zero, zero_add] using hsym
  exact (mul_ne_zero (mul_ne_zero (by norm_num) hx) hc) hs

/-- Step 15B, the scalar contradiction when the last diagonal entry of H vanishes.
Here u represents the sum of the first two squared coordinates of the reflection vector. -/
theorem core_15B_zero_last (g₀ g₁ C₀ C₁ rho u : ℝ)
    (hg₀ : g₀ ≠ 0) (hg₁ : g₁ ≠ 0) (hC : C₁ ≠ C₀) (hu : u ≠ 0)
    (htrace : rho * u + (1 - u) * (g₀ + g₁) = g₀ + g₁)
    (hrho : rho * (g₁ * C₁ - g₀ * C₀) = g₁ * (g₁ * C₁) - g₀ * (g₀ * C₀)) :
    False := by
  have hz : (rho - (g₀ + g₁)) * u = 0 := by linear_combination htrace
  have hr := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hu)
  rw [hr] at hrho
  have hp : g₀ * g₁ * (C₁ - C₀) = 0 := by linear_combination hrho
  exact (mul_ne_zero (mul_ne_zero hg₀ hg₁) (sub_ne_zero.mpr hC)) hp

/-- Step 15B with a nonzero last diagonal entry of H. The four equations are the entries
of N' C' B' = C' G'. Taking the diagonal after multiplying by the adjugate avoids an inverse. -/
theorem core_15B_det_contradiction
    (c₀ c₁ g₀ g₁ b₀₀ b₀₁ b₁₀ b₁₁ n₀₀ n₀₁ n₁₀ n₁₁ : ℂ)
    (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hg₀ : g₀ ≠ 0) (hg₁ : g₁ ≠ 0)
    (h₀₀ : n₀₀ * c₀ * b₀₀ + n₀₁ * c₁ * b₁₀ = c₀ * g₀)
    (h₀₁ : n₀₀ * c₀ * b₀₁ + n₀₁ * c₁ * b₁₁ = 0)
    (h₁₀ : n₁₀ * c₀ * b₀₀ + n₁₁ * c₁ * b₁₀ = 0)
    (h₁₁ : n₁₀ * c₀ * b₀₁ + n₁₁ * c₁ * b₁₁ = c₁ * g₁)
    (htr : n₀₀ + n₁₁ = 1)
    (hdet : b₀₀ * b₁₁ - b₀₁ * b₁₀ = g₀ * b₁₁ + g₁ * b₀₀ - g₀ * g₁) :
    False := by
  let detB := b₀₀ * b₁₁ - b₀₁ * b₁₀
  have h0 : detB * n₀₀ = g₀ * b₁₁ := by
    apply mul_left_cancel₀ hc₀
    dsimp only [detB]
    linear_combination b₁₁ * h₀₀ - b₁₀ * h₀₁
  have h1 : detB * n₁₁ = g₁ * b₀₀ := by
    apply mul_left_cancel₀ hc₁
    dsimp only [detB]
    linear_combination b₀₀ * h₁₁ - b₀₁ * h₁₀
  change detB = _ at hdet
  have hz : g₀ * g₁ = 0 := by linear_combination -h0 - h1 + detB * htr + hdet
  exact (mul_ne_zero hg₀ hg₁) hz

end OMA.S_g_knyazev_argentati_sine.K3
