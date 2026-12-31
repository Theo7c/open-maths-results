import SketchReal.HaarMore

/-! Generalised Nyström approximation for one embedding of the domain: averages over the left
embedding. -/

open MeasureTheory ProbabilityTheory Module WithLp Matrix
open scoped ENNReal ComplexOrder

namespace SketchReal
set_option linter.unusedSectionVars false

variable {𝕜 : Type} [RCLike 𝕜] {d n l k m : ℕ}

/-- `(M* M)⁻¹ M*`, the pseudoinverse of a matrix with independent columns. -/
noncomputable def lin {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ 𝕜) : Matrix κ ι 𝕜 := (Mᴴ * M)⁻¹ * Mᴴ

section alg
variable {ι κ ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ρ] [DecidableEq ρ]

theorem lin_mul {M : Matrix ι κ 𝕜} (h : IsUnit (Mᴴ * M).det) : lin M * M = 1 := by
  rw [lin, Matrix.mul_assoc, nonsing_inv_mul _ h]

theorem gram_unit_mul {M : Matrix ι κ 𝕜} {T : Matrix κ κ 𝕜} (hT : IsUnit T.det) :
    IsUnit ((M * T)ᴴ * (M * T)).det ↔ IsUnit (Mᴴ * M).det := by
  have hT' : IsUnit (Tᴴ).det := by rw [det_conjTranspose]; exact hT.star
  have e : (M * T)ᴴ * (M * T) = Tᴴ * (Mᴴ * M) * T := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [e, det_mul, det_mul]
  constructor
  · intro h; exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h)
  · intro h; exact (hT'.mul h).mul hT

theorem lin_comp {M : Matrix ι κ 𝕜} {T : Matrix κ κ 𝕜} (hT : IsUnit T.det) :
    T * lin (M * T) = lin M := by
  have hT' : IsUnit (Tᴴ).det := by rw [det_conjTranspose]; exact hT.star
  have e : (M * T)ᴴ * (M * T) = Tᴴ * ((Mᴴ * M) * T) := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [lin, e, Matrix.mul_inv_rev, Matrix.mul_inv_rev, conjTranspose_mul, lin]
  calc _ = (T * T⁻¹) * (Mᴴ * M)⁻¹ * ((Tᴴ)⁻¹ * Tᴴ) * Mᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [mul_nonsing_inv _ hT, nonsing_inv_mul _ hT', Matrix.one_mul, Matrix.mul_one]

/-- Gauss–Markov: `lin N` has the smallest norm among left inverses of `N`. -/
theorem lin_min {N : Matrix ι κ 𝕜} (h : IsUnit (Nᴴ * N).det) (L : Matrix κ ι 𝕜) (hL : L * N = 1) :
    frobSq (lin N) ≤ frobSq L := by
  have h0 : (L - lin N) * N = 0 := by rw [Matrix.sub_mul, hL, lin_mul h, sub_self]
  have h1 : (lin N)ᴴᴴ * (L - lin N)ᴴ = 0 := by
    have e : lin N * (L - lin N)ᴴ = (Nᴴ * N)⁻¹ * ((L - lin N) * N)ᴴ := by
      rw [conjTranspose_mul, ← Matrix.mul_assoc, ← lin]
    rw [conjTranspose_conjTranspose, e, h0]; simp
  have h2 := frob_pyth h1
  rw [← conjTranspose_add, add_sub_cancel, frobSq_conjTranspose, frobSq_conjTranspose,
    frobSq_conjTranspose] at h2
  linarith [frobSq_nonneg (L - lin N)]

theorem frob_lin {N : Matrix ι κ 𝕜} : frobSq (lin N) = RCLike.re ((Nᴴ * N)⁻¹).trace := by
  have := frob_quot N (1 : Matrix κ κ 𝕜)
  rw [conjTranspose_one, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one] at this
  rw [← this, ← frobSq_conjTranspose, lin, conjTranspose_mul, conjTranspose_conjTranspose,
    gram_inv_star]
end alg

/-- Generalised Nyström from `Ψ`, `Y = A Ω`, `Z = Ψ* A`. -/
noncomputable def gnf (Ψ : Matrix (Fin d) (Fin k) 𝕜) (Y : Matrix (Fin d) (Fin l) 𝕜)
    (Z : Matrix (Fin k) (Fin n) 𝕜) : Matrix (Fin d) (Fin n) 𝕜 := Y * lin (Ψᴴ * Y) * Z

/-- The improved method: project onto `{X : Ψ* X = Z}`. -/
noncomputable def gnp (Ψ : Matrix (Fin d) (Fin k) 𝕜) (Y : Matrix (Fin d) (Fin l) 𝕜)
    (Z : Matrix (Fin k) (Fin n) 𝕜) : Matrix (Fin d) (Fin n) 𝕜 :=
  gnf Ψ Y Z + Ψ * (Z - Ψᴴ * gnf Ψ Y Z)

theorem gnf_meas {X : Type*} [MeasurableSpace X] {f : X → Matrix (Fin d) (Fin k) 𝕜}
    {g : X → Matrix (Fin d) (Fin l) 𝕜} {h : X → Matrix (Fin k) (Fin n) 𝕜} (hf : Measurable f)
    (hg : Measurable g) (hh : Measurable h) : Measurable fun x => gnf (f x) (g x) (h x) := by
  have hM := meas_mul (meas_star hf) hg
  exact meas_mul (meas_mul hg (meas_mul (meas_inv (meas_mul (meas_star hM) hM)) (meas_star hM))) hh

theorem meas_add {X ι κ : Type*} [MeasurableSpace X] {f g : X → Matrix ι κ 𝕜} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => f x + g x := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  exact hf.eval_matrix.add hg.eval_matrix

theorem gnp_meas {X : Type*} [MeasurableSpace X] {f : X → Matrix (Fin d) (Fin k) 𝕜}
    {g : X → Matrix (Fin d) (Fin l) 𝕜} {h : X → Matrix (Fin k) (Fin n) 𝕜} (hf : Measurable f)
    (hg : Measurable g) (hh : Measurable h) : Measurable fun x => gnp (f x) (g x) (h x) := by
  have h1 := gnf_meas hf hg hh
  exact meas_add h1 (meas_mul hf (meas_sub hh (meas_mul (meas_star hf) h1)))

/-- The error operator: `A - GN = errop A`. -/
noncomputable def errop (Ψ : Matrix (Fin d) (Fin k) 𝕜) (Q : Matrix (Fin d) (Fin l) 𝕜) :
    Matrix (Fin d) (Fin d) 𝕜 := 1 - Q * lin (Ψᴴ * Q) * Ψᴴ

theorem gnf_err (Ψ : Matrix (Fin d) (Fin k) 𝕜) (Y : Matrix (Fin d) (Fin l) 𝕜)
    (A : Matrix (Fin d) (Fin n) 𝕜) : A - gnf Ψ Y (Ψᴴ * A) = errop Ψ Y * A := by
  rw [errop, gnf, Matrix.sub_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]

theorem gnp_err {Ψ : Matrix (Fin d) (Fin k) 𝕜} (Y : Matrix (Fin d) (Fin l) 𝕜)
    (A : Matrix (Fin d) (Fin n) 𝕜) :
    A - gnp Ψ Y (Ψᴴ * A) = (1 - Ψ * Ψᴴ) * (errop Ψ Y * A) := by
  rw [← gnf_err, gnp, ← Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]; abel

theorem errop_comp (Ψ : Matrix (Fin d) (Fin k) 𝕜) (Q : Matrix (Fin d) (Fin l) 𝕜)
    {T : Matrix (Fin l) (Fin l) 𝕜} (hT : IsUnit T.det) : errop Ψ (Q * T) = errop Ψ Q := by
  rw [errop, errop, ← Matrix.mul_assoc, Matrix.mul_assoc Q, lin_comp hT]

theorem errop_kill {Ψ : Matrix (Fin d) (Fin k) 𝕜} {Q : Matrix (Fin d) (Fin l) 𝕜}
    (h : IsUnit ((Ψᴴ * Q)ᴴ * (Ψᴴ * Q)).det) : errop Ψ Q * Q = 0 := by
  rw [errop, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc _ Ψᴴ, Matrix.mul_assoc Q, lin_mul h,
    Matrix.mul_one, sub_self]

/-- Resolution of the identity from a frame and its complement. -/
theorem frame_res {a b c : ℕ} {Q : Matrix (Fin a) (Fin b) 𝕜} {D : Matrix (Fin a) (Fin c) 𝕜}
    (hQ : Qᴴ * Q = 1) (hD : Dᴴ * D = 1) (hDQ : Dᴴ * Q = 0)
    (hf : ∀ {τ : Type} [Fintype τ] (M : Matrix (Fin a) τ 𝕜), Dᴴ * M = 0 →
      ∃ X : Matrix (Fin b) τ 𝕜, M = Q * X) : Q * Qᴴ + D * Dᴴ = 1 := by
  obtain ⟨X, hX⟩ := hf (1 - D * Dᴴ) (by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hD, Matrix.one_mul, Matrix.mul_one, sub_self])
  have hQD : Qᴴ * D = 0 := by
    have := congrArg conjTranspose hDQ
    simpa [conjTranspose_mul] using this
  have h1 : Qᴴ * (1 - D * Dᴴ) = X := by rw [hX, ← Matrix.mul_assoc, hQ, Matrix.one_mul]
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, hQD, Matrix.zero_mul, sub_zero, Matrix.mul_one] at h1
  rw [h1, ← hX, sub_add_cancel]

theorem frob_one : frobSq (1 : Matrix (Fin m) (Fin m) 𝕜) = m := by
  rw [frob_re]; simp

theorem frob_iso {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {D : Matrix ι κ 𝕜} (hD : Dᴴ * D = 1) : frobSq D = Fintype.card κ := by
  rw [frob_re, hD]; simp

section frames
variable {Q : Matrix (Fin d) (Fin l) 𝕜} {D : Matrix (Fin d) (Fin m) 𝕜}

theorem errop_emb {Ψ : Matrix (Fin d) (Fin k) 𝕜} (hD : Dᴴ * D = 1) (hDQ : Dᴴ * Q = 0)
    (hQD : Q * Qᴴ + D * Dᴴ = 1) (W : unitaryGroup (Fin m) 𝕜) (A : Matrix (Fin d) (Fin n) 𝕜)
    (hu : IsUnit ((Ψᴴ * Q)ᴴ * (Ψᴴ * Q)).det) :
    errop (emb D W.1 * Ψ) Q * A = emb D W.1 * (errop Ψ Q * D * W.1ᴴ * (Dᴴ * A)) := by
  have hW : W.1 * W.1ᴴ = 1 := mem_unitaryGroup_iff.1 W.2
  have h1 : emb D W.1 * Q = Q := emb_fix hDQ _
  have h2 : emb D W.1ᴴ * Q = Q := emb_fix hDQ _
  have h3 : emb D W.1 * emb D W.1ᴴ = 1 := by rw [emb_mul hD, hW, emb_one]
  have h4 : (emb D W.1 * Ψ)ᴴ = Ψᴴ * emb D W.1ᴴ := by rw [conjTranspose_mul, emb_star]
  have h5 : emb D W.1ᴴ = D * W.1ᴴ * Dᴴ + Q * Qᴴ := by
    rw [emb, ← hQD, add_sub_cancel_right]
  have h6 : errop Ψ Q * emb D W.1ᴴ = errop Ψ Q * D * W.1ᴴ * Dᴴ := by
    rw [h5, Matrix.mul_add, ← Matrix.mul_assoc _ Q, errop_kill hu, Matrix.zero_mul, add_zero]
    simp only [Matrix.mul_assoc]
  have h7 : errop (emb D W.1 * Ψ) Q = emb D W.1 * (errop Ψ Q * emb D W.1ᴴ) := by
    rw [errop, h4, Matrix.mul_assoc Ψᴴ, h2, errop, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      h3]
    congr 1
    calc _ = (emb D W.1 * Q) * lin (Ψᴴ * Q) * (Ψᴴ * emb D W.1ᴴ) := by rw [h1]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [h7, h6]; simp only [Matrix.mul_assoc]

theorem emb_iso (hD : Dᴴ * D = 1) (W : unitaryGroup (Fin m) 𝕜) :
    (emb D W.1)ᴴ * emb D W.1 = 1 := by
  rw [emb_star, emb_mul hD, show W.1ᴴ * W.1 = 1 from mem_unitaryGroup_iff'.1 W.2, emb_one]

theorem avg_gn {Ψ : Matrix (Fin d) (Fin k) 𝕜} (hm : 0 < m) (hD : Dᴴ * D = 1) (hDQ : Dᴴ * Q = 0)
    (hQD : Q * Qᴴ + D * Dᴴ = 1) (A : Matrix (Fin d) (Fin n) 𝕜)
    (hu : IsUnit ((Ψᴴ * Q)ᴴ * (Ψᴴ * Q)).det) :
    ∫⁻ W : unitaryGroup (Fin m) 𝕜, ENNReal.ofReal (frobSq (errop (emb D W.1 * Ψ) Q * A))
        ∂(haarU 𝕜 (Fin m)) =
      ENNReal.ofReal (frobSq (errop Ψ Q * D) * frobSq (Dᴴ * A) / m) := by
  rw [← haar_second hm]
  refine lintegral_congr fun W => ?_
  rw [errop_emb hD hDQ hQD W A hu, frobSq_unitary_mul _ (emb_iso hD W)]

theorem avg_gp {Ψ : Matrix (Fin d) (Fin k) 𝕜} (hm : 0 < m) (hD : Dᴴ * D = 1) (hDQ : Dᴴ * Q = 0)
    (hQD : Q * Qᴴ + D * Dᴴ = 1) (A : Matrix (Fin d) (Fin n) 𝕜)
    (hu : IsUnit ((Ψᴴ * Q)ᴴ * (Ψᴴ * Q)).det) :
    ∫⁻ W : unitaryGroup (Fin m) 𝕜, ENNReal.ofReal (frobSq
        ((1 - (emb D W.1 * Ψ) * (emb D W.1 * Ψ)ᴴ) * (errop (emb D W.1 * Ψ) Q * A)))
        ∂(haarU 𝕜 (Fin m)) =
      ENNReal.ofReal (frobSq ((1 - Ψ * Ψᴴ) * (errop Ψ Q * D)) * frobSq (Dᴴ * A) / m) := by
  rw [← haar_second hm]
  refine lintegral_congr fun W => ?_
  have h1 := emb_iso hD W
  have h2 : (1 - (emb D W.1 * Ψ) * (emb D W.1 * Ψ)ᴴ) * emb D W.1 =
      emb D W.1 * (1 - Ψ * Ψᴴ) := by
    rw [conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    congr 1
    calc _ = emb D W.1 * (Ψ * (Ψᴴ * ((emb D W.1)ᴴ * emb D W.1))) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, Matrix.mul_one]
  rw [errop_emb hD hDQ hQD W A hu, ← Matrix.mul_assoc, h2, Matrix.mul_assoc,
    frobSq_unitary_mul _ h1]
  simp only [Matrix.mul_assoc]

/-! Values of the two constants for a fixed left embedding. -/

theorem frob_left {N : Matrix (Fin k) (Fin l) 𝕜} {E : Matrix (Fin k) (Fin m) 𝕜}
    (hE : E * Eᴴ = 1 - N * Nᴴ) {L : Matrix (Fin l) (Fin k) 𝕜} (hL : L * N = 1) :
    frobSq (L * E) = frobSq L - l := by
  have h1 : (L * E) * (L * E)ᴴ = L * Lᴴ - 1 := by
    calc _ = L * (E * Eᴴ) * Lᴴ := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = L * Lᴴ - (L * N) * (L * N)ᴴ := by
        rw [hE, conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul]
        simp only [Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul]
      _ = _ := by rw [hL]; simp
  rw [frob_re', h1, trace_sub, map_sub, ← frob_re']; simp

theorem frob_errop {Ψ : Matrix (Fin d) (Fin k) 𝕜} (hQ : Qᴴ * Q = 1) (hD : Dᴴ * D = 1)
    (hDQ : Dᴴ * Q = 0) :
    frobSq (errop Ψ Q * D) = m + frobSq (lin (Ψᴴ * Q) * Ψᴴ * D) := by
  have h1 : errop Ψ Q * D = D + -(Q * (lin (Ψᴴ * Q) * Ψᴴ * D)) := by
    rw [errop, Matrix.sub_mul, Matrix.one_mul, sub_eq_add_neg]; simp only [Matrix.mul_assoc]
  rw [h1, frob_pyth (by rw [Matrix.mul_neg, ← Matrix.mul_assoc, hDQ, Matrix.zero_mul, neg_zero]),
    frob_iso hD, Fintype.card_fin]
  congr 1
  have h2 : ∀ M : Matrix (Fin d) (Fin m) 𝕜, frobSq (-M) = frobSq M := by
    intro M; simp [frobSq]
  rw [h2, frobSq_unitary_mul _ hQ]

/-- Error constant of generalised Nyström, for an embedding with orthonormal columns times `S`. -/
theorem const_gn {Ψ : Matrix (Fin d) (Fin k) 𝕜} {S : Matrix (Fin k) (Fin k) 𝕜} (hΨ : Ψᴴ * Ψ = 1)
    (hS : IsUnit S.det) (hQ : Qᴴ * Q = 1) (hD : Dᴴ * D = 1) (hDQ : Dᴴ * Q = 0)
    (hQD : Q * Qᴴ + D * Dᴴ = 1) (hu : IsUnit ((Ψᴴ * Q)ᴴ * (Ψᴴ * Q)).det)
    (hu' : IsUnit (((Ψ * S)ᴴ * Q)ᴴ * ((Ψ * S)ᴴ * Q)).det) :
    m + (frobSq (lin (Ψᴴ * Q)) - l) ≤ frobSq (errop (Ψ * S) Q * D) := by
  have hE : (Ψᴴ * D) * (Ψᴴ * D)ᴴ = 1 - (Ψᴴ * Q) * (Ψᴴ * Q)ᴴ := by
    have h1 : (Ψᴴ * Q) * (Ψᴴ * Q)ᴴ + (Ψᴴ * D) * (Ψᴴ * D)ᴴ = Ψᴴ * (Q * Qᴴ + D * Dᴴ) * Ψ := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_add,
        Matrix.add_mul]
      simp only [Matrix.mul_assoc]
    rw [hQD, Matrix.mul_one, hΨ] at h1
    rw [← h1, add_sub_cancel_left]
  have hL : lin ((Ψ * S)ᴴ * Q) * Sᴴ * (Ψᴴ * Q) = 1 := by
    rw [← lin_mul hu']
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have h2 : lin ((Ψ * S)ᴴ * Q) * (Ψ * S)ᴴ * D = lin ((Ψ * S)ᴴ * Q) * Sᴴ * (Ψᴴ * D) := by
    conv_lhs => rw [Matrix.mul_assoc, conjTranspose_mul Ψ S, Matrix.mul_assoc Sᴴ]
    rw [conjTranspose_mul Ψ S]; simp only [Matrix.mul_assoc]
  rw [frob_errop hQ hD hDQ, h2, frob_left hE hL]
  linarith [lin_min hu _ hL]

/-- Error constant of the improved method. -/
theorem const_gp {Ψ : Matrix (Fin d) (Fin k) 𝕜} (hΨ : Ψᴴ * Ψ = 1)
    (hQ : Qᴴ * Q = 1) (hD : Dᴴ * D = 1) (hDQ : Dᴴ * Q = 0)
    (hQD : Q * Qᴴ + D * Dᴴ = 1) (hu : IsUnit ((Ψᴴ * Q)ᴴ * (Ψᴴ * Q)).det) :
    frobSq ((1 - Ψ * Ψᴴ) * (errop Ψ Q * D)) = m + (frobSq (lin (Ψᴴ * Q)) - l) - (k - l) := by
  set N := Ψᴴ * Q with hN
  set E := Ψᴴ * D with hEd
  have hE : E * Eᴴ = 1 - N * Nᴴ := by
    have h1 : N * Nᴴ + E * Eᴴ = Ψᴴ * (Q * Qᴴ + D * Dᴴ) * Ψ := by
      rw [hN, hEd, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        Matrix.mul_add, Matrix.add_mul]
      simp only [Matrix.mul_assoc]
    rw [hQD, Matrix.mul_one, hΨ] at h1
    rw [← h1, add_sub_cancel_left]
  set K := errop Ψ Q * D with hK
  have h1 : frobSq K = frobSq ((1 - Ψ * Ψᴴ) * K) + frobSq (Ψᴴ * K) := by
    have e : K = (1 - Ψ * Ψᴴ) * K + Ψ * (Ψᴴ * K) := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]; abel
    conv_lhs => rw [e]
    rw [frob_pyth, frobSq_unitary_mul _ hΨ]
    have h2 : (1 - Ψ * Ψᴴ)ᴴ * Ψ = 0 := by
      rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose,
        Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hΨ, Matrix.mul_one, sub_self]
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ Ψ, h2]; simp
  have h2 : frobSq K = m + (frobSq (lin N) - l) := by
    rw [hK, frob_errop hQ hD hDQ, Matrix.mul_assoc, ← hN, ← hEd, frob_left hE (lin_mul hu)]
  have h3 : Ψᴴ * K = (1 - prj N) * E := by
    rw [hK, errop, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.sub_mul, Matrix.one_mul,
      ← hEd]
    congr 1
    rw [prj, lin, ← hN, hEd, hN]; simp only [Matrix.mul_assoc]
  have hP : prj N * N = N := by
    rw [prj, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
  have hPs : (1 - prj N)ᴴ = 1 - prj N := by rw [conjTranspose_sub, prj_star, conjTranspose_one]
  have h4 : frobSq (Ψᴴ * K) = k - l := by
    have e : ((1 - prj N) * E) * ((1 - prj N) * E)ᴴ = 1 - prj N := by
      calc _ = (1 - prj N) * (E * Eᴴ) * (1 - prj N) := by
            rw [conjTranspose_mul, hPs]; simp only [Matrix.mul_assoc]
        _ = (1 - prj N) * (1 - prj N) - ((1 - prj N) * N) * Nᴴ * (1 - prj N) := by
            rw [hE, Matrix.mul_sub (1 - prj N) 1 (N * Nᴴ), Matrix.mul_one,
              Matrix.sub_mul (1 - prj N) _ (1 - prj N)]
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [Matrix.sub_mul 1 (prj N) N, hP, Matrix.one_mul, sub_self, Matrix.zero_mul,
              Matrix.zero_mul, sub_zero, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, prj_sq]
            simp
    have ht : (prj N).trace = l := by
      rw [prj, trace_mul_comm, ← Matrix.mul_assoc, mul_nonsing_inv _ hu]; simp
    rw [h3, frob_re', e, trace_sub, ht]; simp
  linarith
end frames

/-! The average over the left embedding. -/

/-- `E tr(B₁ (B₂* B₂)⁻¹ B₁*)` for a Gaussian `d × ℓ` matrix with blocks of `d - k` and `k` rows. -/
noncomputable def kapd (𝕜 : Type) [RCLike 𝕜] (p k l : ℕ) : ℝ≥0∞ :=
  ∫⁻ h, ENNReal.ofReal (chi (col h)) ∂(gam 𝕜 (Fin p ⊕ Fin k) l)

theorem kapd_lt {p : ℕ} (h : l + alpha 𝕜 < k) : kapd 𝕜 p k l < ⊤ :=
  (trace_gauss_le (by simpa using h)).trans_lt ENNReal.ofReal_lt_top

section
variable {p : ℕ} {Ψ : Matrix (Fin d) (Fin k) 𝕜} {Φ : Matrix (Fin d) (Fin p) 𝕜}

theorem chi_eq (hΨΦ : Ψ * Ψᴴ + Φ * Φᴴ = 1) {X : Matrix (Fin d) (Fin l) 𝕜} (hX : Xᴴ * X = 1)
    (hu : IsUnit ((Ψᴴ * X)ᴴ * (Ψᴴ * X)).det) :
    chi (fromRows Φᴴ Ψᴴ * X) = frobSq (lin (Ψᴴ * X)) - l := by
  have h1 : top (fromRows Φᴴ Ψᴴ * X) = Φᴴ * X := by
    ext i j; simp [top, mul_apply]
  have h2 : bot (fromRows Φᴴ Ψᴴ * X) = Ψᴴ * X := by
    ext i j; simp [bot, mul_apply]
  rw [chi, h1, h2, frob_lin]
  set G := (Ψᴴ * X)ᴴ * (Ψᴴ * X) with hG
  have h3 : (Φᴴ * X)ᴴ * (Φᴴ * X) = 1 - G := by
    have : (Φᴴ * X)ᴴ * (Φᴴ * X) + G = Xᴴ * (Ψ * Ψᴴ + Φ * Φᴴ) * X := by
      rw [hG, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        conjTranspose_conjTranspose, Matrix.mul_add, Matrix.add_mul, add_comm]
      simp only [Matrix.mul_assoc]
    rw [hΨΦ, Matrix.mul_one, hX] at this
    rw [← this, add_sub_cancel_right]
  rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, h3, Matrix.mul_sub, Matrix.mul_one,
    nonsing_inv_mul _ hu, trace_sub, map_sub]
  simp

theorem rows_iso (hΨ : Ψᴴ * Ψ = 1) (hΦ : Φᴴ * Φ = 1) (hΦΨ : Φᴴ * Ψ = 0) :
    fromRows Φᴴ Ψᴴ * (fromRows Φᴴ Ψᴴ)ᴴ = (1 : Matrix (Fin p ⊕ Fin k) (Fin p ⊕ Fin k) 𝕜) := by
  have h : Ψᴴ * Φ = 0 := by
    have := congrArg conjTranspose hΦΨ
    simpa [conjTranspose_mul] using this
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul_fromCols,
    conjTranspose_conjTranspose, conjTranspose_conjTranspose, hΨ, hΦ, hΦΨ, h, fromBlocks_one]

theorem haar_chi (hld : l ≤ d) (hΨ : Ψᴴ * Ψ = 1) (hΦ : Φᴴ * Φ = 1) (hΦΨ : Φᴴ * Ψ = 0)
    {Q : Matrix (Fin d) (Fin l) 𝕜} (hQ : Qᴴ * Q = 1) :
    ∫⁻ U : unitaryGroup (Fin d) 𝕜, ENNReal.ofReal (chi (fromRows Φᴴ Ψᴴ * (U.1ᴴ * Q)))
      ∂(haarU 𝕜 (Fin d)) = kapd 𝕜 p k l := by
  have hm : Measurable fun X : Matrix (Fin p ⊕ Fin k) (Fin l) 𝕜 => ENNReal.ofReal (chi X) :=
    meas_chi.ennreal_ofReal
  have h1 := haar_gauss (by simpa using hld) Q hQ
    (fun X => ENNReal.ofReal (chi (fromRows Φᴴ Ψᴴ * X)))
    (hm.comp (meas_mul measurable_const measurable_id)) (fun B T hT => by
      have a1 : top (fromRows Φᴴ Ψᴴ * (B * T)) = top (fromRows Φᴴ Ψᴴ * B) * T := by
        rw [← Matrix.mul_assoc]; rfl
      have a2 : bot (fromRows Φᴴ Ψᴴ * (B * T)) = bot (fromRows Φᴴ Ψᴴ * B) * T := by
        rw [← Matrix.mul_assoc]; rfl
      simp only [chi]
      rw [a1, a2, quot_inv _ _ _ hT])
  exact h1.trans (gam_int _ (rows_iso hΨ hΦ hΦΨ) (fun X => ENNReal.ofReal (chi X)) hm)

set_option maxHeartbeats 1600000 in
theorem gram_ae (hlk : l ≤ k) (hkd : k ≤ d) (hΨ : Ψᴴ * Ψ = 1)
    {Q : Matrix (Fin d) (Fin l) 𝕜} (hQ : Qᴴ * Q = 1) :
    ∀ᵐ U : unitaryGroup (Fin d) 𝕜 ∂(haarU 𝕜 (Fin d)),
      IsUnit ((Ψᴴ * (U.1ᴴ * Q))ᴴ * (Ψᴴ * (U.1ᴴ * Q))).det := by
  have hms : MeasurableSet {X : Matrix (Fin d) (Fin l) 𝕜 |
      IsUnit ((Ψᴴ * X)ᴴ * (Ψᴴ * X)).det} := by
    have h1 : Measurable fun X : Matrix (Fin d) (Fin l) 𝕜 => ((Ψᴴ * X)ᴴ * (Ψᴴ * X)).det := by
      have := meas_mul (measurable_const (a := Ψᴴ)) (measurable_id (α := Matrix (Fin d) (Fin l) 𝕜))
      exact meas_det (meas_mul (meas_star this) this)
    have h2 : {X : Matrix (Fin d) (Fin l) 𝕜 | IsUnit ((Ψᴴ * X)ᴴ * (Ψᴴ * X)).det} =
        (fun X : Matrix (Fin d) (Fin l) 𝕜 => ((Ψᴴ * X)ᴴ * (Ψᴴ * X)).det) ⁻¹' {0}ᶜ := by
      ext X; simp [isUnit_iff_ne_zero]
    rw [h2]; exact h1 (measurableSet_singleton 0).compl
  refine haar_ae (by simpa using hlk.trans hkd) Q hQ hms (fun B T hT => ?_) ?_
  · simp only [Set.mem_setOf_eq]
    rw [← Matrix.mul_assoc Ψᴴ B T]
    exact gram_unit_mul hT
  · exact gam_ae Ψᴴ (by rw [conjTranspose_conjTranspose, hΨ])
      (s := fun M => IsUnit (Mᴴ * M).det) (ae_indep (𝕜 := 𝕜) (ι := Fin k) (by simpa using hlk))
end

/-- Averages over `U(d)` can first be averaged over the matrices that fix a subspace. -/
theorem stab_avg {D : Matrix (Fin d) (Fin m) 𝕜} (hD : Dᴴ * D = 1) (Ψ : Matrix (Fin d) (Fin k) 𝕜)
    {F : Matrix (Fin d) (Fin k) 𝕜 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ U : unitaryGroup (Fin d) 𝕜, F (U.1 * Ψ) ∂(haarU 𝕜 (Fin d)) =
      ∫⁻ U : unitaryGroup (Fin d) 𝕜, ∫⁻ W : unitaryGroup (Fin m) 𝕜, F (emb D W.1 * (U.1 * Ψ))
        ∂(haarU 𝕜 (Fin m)) ∂(haarU 𝕜 (Fin d)) := by
  have h1 : ∀ W : unitaryGroup (Fin m) 𝕜,
      ∫⁻ U : unitaryGroup (Fin d) 𝕜, F (emb D W.1 * (U.1 * Ψ)) ∂(haarU 𝕜 (Fin d)) =
        ∫⁻ U : unitaryGroup (Fin d) 𝕜, F (U.1 * Ψ) ∂(haarU 𝕜 (Fin d)) := by
    intro W
    let V : unitaryGroup (Fin d) 𝕜 := ⟨emb D W.1, mem_unitaryGroup_iff'.2 (by
      have hW : W.1ᴴ * W.1 = 1 := mem_unitaryGroup_iff'.1 W.2
      rw [star_eq_conjTranspose, emb_star, emb_mul hD, hW, emb_one])⟩
    have := lintegral_mul_left_eq_self (μ := haarU 𝕜 (Fin d))
      (fun U : unitaryGroup (Fin d) 𝕜 => F (U.1 * Ψ)) V
    rw [← this]
    refine lintegral_congr fun U => ?_
    rw [← Matrix.mul_assoc]; rfl
  have hj : Measurable fun x : unitaryGroup (Fin d) 𝕜 × unitaryGroup (Fin m) 𝕜 =>
      F (emb D x.2.1 * (x.1.1 * Ψ)) :=
    hF.comp (meas_mul ((meas_emb D).comp measurable_snd)
      (meas_mul (meas_unitary.comp measurable_fst) measurable_const))
  rw [lintegral_lintegral_swap hj.aemeasurable]
  simp_rw [h1]; simp

/-- Error of generalised Nyström, set to zero where the sketch is degenerate. -/
noncomputable def lowF (A : Matrix (Fin d) (Fin n) 𝕜) (Y : Matrix (Fin d) (Fin l) 𝕜)
    (Ψ : Matrix (Fin d) (Fin k) 𝕜) : ℝ≥0∞ :=
  open Classical in if ((Ψᴴ * Y)ᴴ * (Ψᴴ * Y)).det = 0 then 0 else
    ENNReal.ofReal (frobSq (A - gnf Ψ Y (Ψᴴ * A)))

theorem lowF_meas {X : Type*} [MeasurableSpace X] {a : X → Matrix (Fin d) (Fin n) 𝕜}
    {y : X → Matrix (Fin d) (Fin l) 𝕜} {ψ : X → Matrix (Fin d) (Fin k) 𝕜} (ha : Measurable a)
    (hy : Measurable y) (hψ : Measurable ψ) : Measurable fun x => lowF (a x) (y x) (ψ x) := by
  have hM := meas_mul (meas_star hψ) hy
  unfold lowF
  exact Measurable.ite (meas_det (meas_mul (meas_star hM) hM) (measurableSet_singleton 0))
    measurable_const (meas_frob (meas_sub ha (gnf_meas hψ hy
      (meas_mul (meas_star hψ) ha)))).ennreal_ofReal

theorem chi_nonneg {p : ℕ} (B : Matrix (Fin p ⊕ Fin k) (Fin l) 𝕜) : 0 ≤ chi B := by
  rw [chi, ← frob_quot]; exact frobSq_nonneg _

theorem affine_avg {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) {K : ℝ≥0∞} (hK : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = K)
    (hKt : K ≠ ⊤) {c r m : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) (hm : 0 < m) :
    ∫⁻ x, ENNReal.ofReal ((c + f x) * r / m) ∂μ =
      ENNReal.ofReal ((c + K.toReal) / m) * ENNReal.ofReal r := by
  have h1 : ∀ x, ENNReal.ofReal ((c + f x) * r / m) =
      (ENNReal.ofReal c + ENNReal.ofReal (f x)) * ENNReal.ofReal (r / m) := by
    intro x
    rw [← ENNReal.ofReal_add hc (hf0 x), ← ENNReal.ofReal_mul (add_nonneg hc (hf0 x)), mul_div_assoc]
  simp_rw [h1]
  rw [lintegral_mul_const (f := fun x => ENNReal.ofReal c + ENNReal.ofReal (f x)) _
      (measurable_const.add hf.ennreal_ofReal),
    lintegral_add_left (f := fun _ => ENNReal.ofReal c) measurable_const, hK, lintegral_const, measure_univ, mul_one]
  conv_lhs => rw [← ENNReal.ofReal_toReal hKt]
  rw [← ENNReal.ofReal_add hc ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

theorem prj_frame {Y : Matrix (Fin d) (Fin l) 𝕜} {T : Matrix (Fin l) (Fin l) 𝕜} (hT : IsUnit T.det)
    (hQ : (Y * T)ᴴ * (Y * T) = 1) : prj Y = (Y * T) * (Y * T)ᴴ := by
  have := quot_inv Y Y T hT
  rw [hQ, inv_one, Matrix.mul_one] at this
  rw [this, prj]

section main
variable {p : ℕ} (hlk : l < k) (hpk : p + k = d) (hal : l + alpha 𝕜 < k)
include hlk hpk hal

/-- Lower bound for generalised Nyström with an arbitrary full-rank left embedding. -/
theorem gn_lower {Ψ : Matrix (Fin d) (Fin k) 𝕜} (hΨ : IsUnit (Ψᴴ * Ψ).det)
    {Y : Matrix (Fin d) (Fin l) 𝕜} (hY : IsUnit (Yᴴ * Y).det) (A : Matrix (Fin d) (Fin n) 𝕜) :
    ENNReal.ofReal (((d - l : ℝ) + (kapd 𝕜 p k l).toReal) / (d - l)) *
        ENNReal.ofReal (frobSq ((1 - prj Y) * A)) ≤
      ∫⁻ U : unitaryGroup (Fin d) 𝕜, lowF A Y (U.1 * Ψ) ∂(haarU 𝕜 (Fin d)) := by
  obtain ⟨T, hT, hQ⟩ := exists_orth Y hY
  obtain ⟨S, hS, hΨ₀⟩ := exists_orth Ψ hΨ
  have hprj := prj_frame hT hQ
  set Q := Y * T with hQd
  set Ψ₀ := Ψ * S with hΨ₀d
  have hS' : IsUnit (S⁻¹).det := isUnit_nonsing_inv_det S hS
  have hΨS : Ψ = Ψ₀ * S⁻¹ := by
    rw [hΨ₀d, Matrix.mul_assoc, mul_nonsing_inv _ hS, Matrix.mul_one]
  obtain ⟨m, hmd⟩ : ∃ m, m + l = d := ⟨d - l, by omega⟩
  have hm : 0 < m := by omega
  have hmr : (d : ℝ) - l = m := by rw [← hmd]; push_cast; ring
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨D, hD, hDQ, hDf⟩ := exists_frame (p := m) Q (by rw [hQ]; simp) (by simpa using hmd)
  obtain ⟨Φ, hΦ, hΦΨ, hΦf⟩ := exists_frame (p := p) Ψ₀ (by rw [hΨ₀]; simp) (by simpa using hpk)
  have hQD := frame_res hQ hD hDQ hDf
  have hres := frame_res hΨ₀ hΦ hΦΨ hΦf
  have hR : frobSq ((1 - prj Y) * A) = frobSq (Dᴴ * A) := by
    rw [hprj, ← hQD, add_sub_cancel_left, Matrix.mul_assoc, frobSq_unitary_mul _ hD]
  rw [hR, hmr]
  have hFm : Measurable fun X : Matrix (Fin d) (Fin k) 𝕜 => lowF A Y X :=
    lowF_meas measurable_const measurable_const measurable_id
  rw [stab_avg hD Ψ hFm]
  have hχ : Measurable fun U : unitaryGroup (Fin d) 𝕜 => chi (fromRows Φᴴ Ψ₀ᴴ * (U.1ᴴ * Q)) :=
    meas_chi.comp (meas_mul measurable_const (meas_mul (meas_star meas_unitary) measurable_const))
  rw [← affine_avg hχ (fun _ => chi_nonneg _) (haar_chi (by omega) hΨ₀ hΦ hΦΨ hQ)
    (kapd_lt hal).ne hm'.le (frobSq_nonneg _) hm']
  refine lintegral_mono_ae ?_
  filter_upwards [gram_ae hlk.le (by omega) hΨ₀ hQ] with U hU
  have hU1 : U.1ᴴ * U.1 = 1 := mem_unitaryGroup_iff'.1 U.2
  have hU2 : U.1 * U.1ᴴ = 1 := mem_unitaryGroup_iff.1 U.2
  have hX : (U.1ᴴ * Q)ᴴ * (U.1ᴴ * Q) = 1 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc U.1,
      hU2, Matrix.one_mul, hQ]
  set Ψ₁ := U.1 * Ψ₀ with hΨ₁
  have hΨ₁i : Ψ₁ᴴ * Ψ₁ = 1 := by
    rw [hΨ₁, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ U.1, hU1, Matrix.one_mul, hΨ₀]
  have hN : Ψ₁ᴴ * Q = Ψ₀ᴴ * (U.1ᴴ * Q) := by rw [hΨ₁, conjTranspose_mul, Matrix.mul_assoc]
  have hu : IsUnit ((Ψ₁ᴴ * Q)ᴴ * (Ψ₁ᴴ * Q)).det := by rw [hN]; exact hU
  have hUΨ : U.1 * Ψ = Ψ₁ * S⁻¹ := by
    calc U.1 * Ψ = U.1 * (Ψ₀ * S⁻¹) := congrArg _ hΨS
      _ = Ψ₁ * S⁻¹ := (Matrix.mul_assoc _ _ _).symm
  have hu' : IsUnit (((Ψ₁ * S⁻¹)ᴴ * Q)ᴴ * ((Ψ₁ * S⁻¹)ᴴ * Q)).det := by
    rw [gram_unit_iff] at hu ⊢
    intro v hv
    apply hu
    have h1 : (Ψ₁ * S⁻¹)ᴴ * Q = (S⁻¹)ᴴ * (Ψ₁ᴴ * Q) := by
      rw [conjTranspose_mul, Matrix.mul_assoc]
    have h2 : Sᴴ * (S⁻¹)ᴴ = 1 := by
      rw [← conjTranspose_mul, nonsing_inv_mul _ hS, conjTranspose_one]
    have h3 := congrArg (Sᴴ *ᵥ ·) hv
    simp only [h1, mulVec_mulVec, mulVec_zero] at h3
    rwa [← Matrix.mul_assoc, h2, Matrix.one_mul] at h3
  have hin : ∀ W : unitaryGroup (Fin m) 𝕜, lowF A Y (emb D W.1 * (U.1 * Ψ)) =
      ENNReal.ofReal (frobSq (errop (emb D W.1 * (Ψ₁ * S⁻¹)) Q * A)) := by
    intro W
    rw [hUΨ, lowF, if_neg, gnf_err, ← errop_comp _ Y hT]
    have h1 : (emb D W.1 * (Ψ₁ * S⁻¹))ᴴ * Q = (Ψ₁ * S⁻¹)ᴴ * Q := by
      rw [conjTranspose_mul, Matrix.mul_assoc, emb_star, emb_fix hDQ]
    have h2 := hu'
    rw [← h1, hQd, ← Matrix.mul_assoc _ Y T, gram_unit_mul hT] at h2
    exact h2.ne_zero
  simp_rw [hin]
  rw [avg_gn hm hD hDQ hQD A hu']
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := const_gn hΨ₁i hS' hQ hD hDQ hQD hu hu'
  have h2 := chi_eq hres hX hU
  rw [h2]
  rw [hN] at h1
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (frobSq_nonneg _)) hm'.le

/-- Exact error of the improved method with a random orthonormal left embedding. -/
theorem gp_upper {Ψ : Matrix (Fin d) (Fin k) 𝕜} (hΨ : Ψᴴ * Ψ = 1)
    {Y : Matrix (Fin d) (Fin l) 𝕜} (hY : IsUnit (Yᴴ * Y).det) (A : Matrix (Fin d) (Fin n) 𝕜) :
    ∫⁻ U : unitaryGroup (Fin d) 𝕜, ENNReal.ofReal (frobSq
        (A - gnp (U.1 * Ψ) Y ((U.1 * Ψ)ᴴ * A))) ∂(haarU 𝕜 (Fin d)) =
      ENNReal.ofReal (((d - k : ℝ) + (kapd 𝕜 p k l).toReal) / (d - l)) *
        ENNReal.ofReal (frobSq ((1 - prj Y) * A)) := by
  obtain ⟨T, hT, hQ⟩ := exists_orth Y hY
  have hprj := prj_frame hT hQ
  set Q := Y * T with hQd
  obtain ⟨m, hmd⟩ : ∃ m, m + l = d := ⟨d - l, by omega⟩
  have hm : 0 < m := by omega
  have hmr : (d : ℝ) - l = m := by rw [← hmd]; push_cast; ring
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hpr : (d : ℝ) - k = p := by rw [← hpk]; push_cast; ring
  obtain ⟨D, hD, hDQ, hDf⟩ := exists_frame (p := m) Q (by rw [hQ]; simp) (by simpa using hmd)
  obtain ⟨Φ, hΦ, hΦΨ, hΦf⟩ := exists_frame (p := p) Ψ (by rw [hΨ]; simp) (by simpa using hpk)
  have hQD := frame_res hQ hD hDQ hDf
  have hres := frame_res hΨ hΦ hΦΨ hΦf
  have hR : frobSq ((1 - prj Y) * A) = frobSq (Dᴴ * A) := by
    rw [hprj, ← hQD, add_sub_cancel_left, Matrix.mul_assoc, frobSq_unitary_mul _ hD]
  rw [hR, hmr, hpr]
  have hFm : Measurable fun X : Matrix (Fin d) (Fin k) 𝕜 =>
      ENNReal.ofReal (frobSq (A - gnp X Y (Xᴴ * A))) :=
    (meas_frob (meas_sub measurable_const (gnp_meas measurable_id measurable_const
      (meas_mul (meas_star measurable_id) measurable_const)))).ennreal_ofReal
  rw [stab_avg hD Ψ hFm]
  have hχ : Measurable fun U : unitaryGroup (Fin d) 𝕜 => chi (fromRows Φᴴ Ψᴴ * (U.1ᴴ * Q)) :=
    meas_chi.comp (meas_mul measurable_const (meas_mul (meas_star meas_unitary) measurable_const))
  rw [← affine_avg hχ (fun _ => chi_nonneg _) (haar_chi (by omega) hΨ hΦ hΦΨ hQ)
    (kapd_lt hal).ne (Nat.cast_nonneg p) (frobSq_nonneg _) hm']
  refine lintegral_congr_ae ?_
  filter_upwards [gram_ae hlk.le (by omega) hΨ hQ] with U hU
  have hU1 : U.1ᴴ * U.1 = 1 := mem_unitaryGroup_iff'.1 U.2
  have hU2 : U.1 * U.1ᴴ = 1 := mem_unitaryGroup_iff.1 U.2
  have hX : (U.1ᴴ * Q)ᴴ * (U.1ᴴ * Q) = 1 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc U.1,
      hU2, Matrix.one_mul, hQ]
  set Ψ₁ := U.1 * Ψ with hΨ₁
  have hΨ₁i : Ψ₁ᴴ * Ψ₁ = 1 := by
    rw [hΨ₁, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ U.1, hU1, Matrix.one_mul, hΨ]
  have hN : Ψ₁ᴴ * Q = Ψᴴ * (U.1ᴴ * Q) := by rw [hΨ₁, conjTranspose_mul, Matrix.mul_assoc]
  have hu : IsUnit ((Ψ₁ᴴ * Q)ᴴ * (Ψ₁ᴴ * Q)).det := by rw [hN]; exact hU
  have hin : ∀ W : unitaryGroup (Fin m) 𝕜, ENNReal.ofReal (frobSq
        (A - gnp (emb D W.1 * Ψ₁) Y ((emb D W.1 * Ψ₁)ᴴ * A))) =
      ENNReal.ofReal (frobSq ((1 - (emb D W.1 * Ψ₁) * (emb D W.1 * Ψ₁)ᴴ) *
        (errop (emb D W.1 * Ψ₁) Q * A))) := by
    intro W
    rw [gnp_err, ← errop_comp _ Y hT]
  simp_rw [hin]
  rw [avg_gp hm hD hDQ hQD A hu, const_gp hΨ₁i hQ hD hDQ hQD hu, chi_eq hres hX hU, ← hN]
  congr 3
  have : (m : ℝ) = d - l := hmr.symm
  rw [this, ← hpr]; ring
end main

end SketchReal
