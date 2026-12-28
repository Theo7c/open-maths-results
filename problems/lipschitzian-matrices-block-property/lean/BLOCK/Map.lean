import BLOCK.Basic
/-! The piecewise linear map `f(x) = x⁺ - A x⁻`, its linear pieces, change of basis,
and the local form near a point. -/
namespace BLOCK
open Matrix Topology Filter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Positive and negative parts. -/
def ps (x : ι → ℝ) : ι → ℝ := fun i => max (x i) 0
def ng (x : ι → ℝ) : ι → ℝ := fun i => max (-x i) 0

/-- The map `f_A`. -/
def f (A : Matrix ι ι ℝ) (x : ι → ℝ) : ι → ℝ := ps x - A *ᵥ ng x

omit [Fintype ι] [DecidableEq ι] in
lemma ps_sub_ng (x : ι → ℝ) : ps x - ng x = x := by
  ext i; simp only [ps, ng, Pi.sub_apply]
  rcases le_total (x i) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

omit [DecidableEq ι] in
lemma continuous_f (A : Matrix ι ι ℝ) : Continuous (f A) := by
  have h1 : Continuous (ps : (ι → ℝ) → ι → ℝ) := by unfold ps; fun_prop
  have h2 : Continuous (ng : (ι → ℝ) → ι → ℝ) := by unfold ng; fun_prop
  exact h1.sub (Continuous.matrix_mulVec continuous_const h2)

omit [DecidableEq ι] in
lemma f_smul (A : Matrix ι ι ℝ) (c : ℝ) (hc : 0 ≤ c) (x : ι → ℝ) : f A (c • x) = c • f A x := by
  have h1 : ps (c • x) = c • ps x := by
    ext i; simp [ps, mul_max_of_nonneg _ _ hc]
  have h2 : ng (c • x) = c • ng x := by
    ext i; simp [ng, mul_max_of_nonneg _ _ hc]
  rw [f, h1, h2, mulVec_smul, ← smul_sub]; rfl

omit [DecidableEq ι] in
lemma f_nonneg (A : Matrix ι ι ℝ) (x : ι → ℝ) (hx : 0 ≤ x) : f A x = x := by
  have h2 : ng x = 0 := by
    ext i; exact max_eq_right (by have := hx i; simp at this ⊢; exact this)
  have := ps_sub_ng x
  rw [h2, sub_zero] at this
  rw [f, h2, this, mulVec_zero, sub_zero]

omit [DecidableEq ι] in
lemma f_zero (A : Matrix ι ι ℝ) : f A 0 = 0 := f_nonneg A 0 le_rfl

/-! Solutions of the complementarity problem are the points of the fibres of `f`. -/
omit [DecidableEq ι] in
lemma sol_of_f (A : Matrix ι ι ℝ) (x : ι → ℝ) : ng x ∈ Sol A (f A x) := by
  have h : A *ᵥ ng x + f A x = ps x := by rw [f]; abel
  refine ⟨fun i => le_max_right _ _, ?_, ?_⟩
  · rw [h]; exact fun i => le_max_right _ _
  · rw [h, dotProduct]
    apply Finset.sum_eq_zero
    intro i _
    simp only [ps, ng]
    rcases le_total (x i) 0 with h | h
    · rw [max_eq_right h, zero_mul]
    · rw [max_eq_right (a := -x i) (by linarith), mul_zero]

omit [DecidableEq ι] in
lemma f_of_sol (A : Matrix ι ι ℝ) (q z : ι → ℝ) (h : z ∈ Sol A q) :
    f A (A *ᵥ z + q - z) = q ∧ ng (A *ᵥ z + q - z) = z := by
  obtain ⟨h0, h1, h2⟩ := h
  have hc : ∀ i, (A *ᵥ z + q) i * z i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (h1 i) (h0 i))).1 h2 i (Finset.mem_univ i)
  set w := A *ᵥ z + q with hw
  have hn : ng (w - z) = z := by
    ext i
    have a : 0 ≤ w i := h1 i
    have b : 0 ≤ z i := h0 i
    simp only [ng, Pi.sub_apply]
    rcases mul_eq_zero.1 (hc i) with h | h
    · rw [h, max_eq_left (by linarith)]; ring
    · rw [h, max_eq_right (by linarith)]
  have hp : ps (w - z) = w := by
    have := ps_sub_ng (w - z)
    rw [hn] at this
    exact sub_left_injective this
  exact ⟨by rw [f, hp, hn, hw]; abel, hn⟩

omit [DecidableEq ι] in
lemma K_eq (A : Matrix ι ι ℝ) : K A = Set.range (f A) := by
  ext q; constructor
  · rintro ⟨z, hz⟩; exact ⟨_, (f_of_sol A q z hz).1⟩
  · rintro ⟨x, rfl⟩; exact ⟨_, sol_of_f A x⟩

/-! Linear pieces. -/
/-- The closed orthant: nonpositive on `γ`, nonnegative elsewhere. -/
def Orth (γ : Finset ι) : Set (ι → ℝ) := {x | ∀ i, (i ∈ γ → x i ≤ 0) ∧ (i ∉ γ → 0 ≤ x i)}

/-- The matrix of `f` on `Orth γ`: columns of `A` on `γ`, unit vectors elsewhere. -/
def Fm (γ : Finset ι) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ := (Dr γ Aᵀ)ᵀ

lemma det_Fm (A : Matrix ι ι ℝ) (γ : Finset ι) : (Fm γ A).det = pminor A γ := by
  rw [Fm, det_transpose, det_Dr, pminor, pminor, ← det_transpose]; rfl

lemma f_orth (A : Matrix ι ι ℝ) (γ : Finset ι) (x : ι → ℝ) (hx : x ∈ Orth γ) :
    f A x = Fm γ A *ᵥ x := by
  have h1 : Fm γ A *ᵥ x = (1 : Matrix ι ι ℝ) *ᵥ ps x - A *ᵥ ng x := by
    ext i
    simp only [mulVec, dotProduct, Pi.sub_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ γ
    · have := (hx j).1 hj
      simp only [Fm, Dr, transpose_apply, hj, ite_true, ps, ng]
      rw [max_eq_right this, max_eq_left (by linarith)]; ring
    · have := (hx j).2 hj
      simp only [Fm, Dr, transpose_apply, hj, ite_false, ps, ng, Matrix.one_apply, eq_comm]
      rw [max_eq_left this, max_eq_right (by linarith)]; ring
  rw [h1, one_mulVec]; rfl

/-- The set of negative coordinates. -/
noncomputable def neg (x : ι → ℝ) : Finset ι := Finset.univ.filter fun i => x i < 0
omit [DecidableEq ι] in
lemma mem_neg {x : ι → ℝ} {i : ι} : i ∈ neg x ↔ x i < 0 := by simp [neg]
omit [DecidableEq ι] in
lemma orth_neg (x : ι → ℝ) : x ∈ Orth (neg x) := fun i =>
  ⟨fun h => (mem_neg.1 h).le, fun h => not_lt.1 fun h' => h (mem_neg.2 h')⟩

lemma Fm_inv {A : Matrix ι ι ℝ} (hA : Nondegenerate A) (γ : Finset ι) (x : ι → ℝ) :
    (Fm γ A)⁻¹ *ᵥ (Fm γ A *ᵥ x) = x := by
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (by rw [det_Fm]; exact hA γ)), one_mulVec]

lemma Fm_inv' {A : Matrix ι ι ℝ} (hA : Nondegenerate A) (γ : Finset ι) (x : ι → ℝ) :
    Fm γ A *ᵥ ((Fm γ A)⁻¹ *ᵥ x) = x := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (by rw [det_Fm]; exact hA γ)), one_mulVec]

omit [Fintype ι] [DecidableEq ι] in
lemma isClosed_orth (γ : Finset ι) : IsClosed (Orth γ : Set (ι → ℝ)) := by
  have : (Orth γ : Set (ι → ℝ)) = ⋂ i, {x | (i ∈ γ → x i ≤ 0) ∧ (i ∉ γ → 0 ≤ x i)} := by
    ext x; simp [Orth]
  rw [this]
  refine isClosed_iInter fun i => ?_
  by_cases h : i ∈ γ
  · simpa [h] using isClosed_le (continuous_apply i) continuous_const
  · simpa [h] using isClosed_le continuous_const (continuous_apply i)

/-- `f(Orth γ)` as a closed set. -/
def Cone (A : Matrix ι ι ℝ) (γ : Finset ι) : Set (ι → ℝ) := {q | (Fm γ A)⁻¹ *ᵥ q ∈ Orth γ}

lemma isClosed_Cone (A : Matrix ι ι ℝ) (γ : Finset ι) : IsClosed (Cone A γ) :=
  (isClosed_orth γ).preimage (Continuous.matrix_mulVec continuous_const continuous_id)

lemma mem_Cone {A : Matrix ι ι ℝ} (hA : Nondegenerate A) {γ : Finset ι} {q : ι → ℝ} :
    q ∈ Cone A γ ↔ ∃ x ∈ Orth γ, f A x = q := by
  constructor
  · intro h; exact ⟨_, h, by rw [f_orth A γ _ h, Fm_inv' hA]⟩
  · rintro ⟨x, hx, rfl⟩
    change _ ∈ Orth γ
    rw [f_orth A γ x hx, Fm_inv hA]; exact hx

lemma mem_K_iff {A : Matrix ι ι ℝ} (hA : Nondegenerate A) {q : ι → ℝ} :
    q ∈ K A ↔ ∃ γ, q ∈ Cone A γ := by
  rw [K_eq]; constructor
  · rintro ⟨x, rfl⟩; exact ⟨neg x, (mem_Cone hA).2 ⟨x, orth_neg x, rfl⟩⟩
  · rintro ⟨γ, h⟩; obtain ⟨x, -, h⟩ := (mem_Cone hA).1 h; exact ⟨x, h⟩

lemma isClosed_K {A : Matrix ι ι ℝ} (hA : Nondegenerate A) : IsClosed (K A) := by
  have : K A = ⋃ γ, Cone A γ := by ext q; simp [mem_K_iff hA]
  rw [this]; exact isClosed_iUnion_of_finite fun γ => isClosed_Cone A γ

omit [DecidableEq ι] in
lemma mulVec_bound (M : Matrix ι ι ℝ) : ∃ C, 0 ≤ C ∧ ∀ v, ‖M *ᵥ v‖ ≤ C * ‖v‖ := by
  refine ⟨‖(Matrix.mulVecLin M).toContinuousLinearMap‖, norm_nonneg _, fun v => ?_⟩
  exact (Matrix.mulVecLin M).toContinuousLinearMap.le_opNorm v

lemma f_bound {A : Matrix ι ι ℝ} (hA : Nondegenerate A) :
    ∃ C, 0 ≤ C ∧ ∀ x, ‖x‖ ≤ C * ‖f A x‖ := by
  choose C h0 hC using fun γ => mulVec_bound (Fm γ A)⁻¹
  refine ⟨∑ γ, C γ, Finset.sum_nonneg fun γ _ => h0 γ, fun x => ?_⟩
  have h1 := hC (neg x) (f A x)
  rw [f_orth A _ x (orth_neg x), Fm_inv hA, ← f_orth A _ x (orth_neg x)] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun γ _ => h0 γ) (Finset.mem_univ _)) (norm_nonneg _))

/-! Change of basis. -/
/-- Reverse the signs of the coordinates in `γ`. -/
def flip (γ : Finset ι) (x : ι → ℝ) : ι → ℝ := fun i => if i ∈ γ then -x i else x i

/-- The matrix `C_γ`. -/
def Cm (γ : Finset ι) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Fm γ A * diagonal (fun i => if i ∈ γ then -1 else 1)

lemma det_Cm {A : Matrix ι ι ℝ} (hA : Nondegenerate A) (γ : Finset ι) : (Cm γ A).det ≠ 0 := by
  rw [Cm, det_mul, det_Fm, det_diagonal]
  refine mul_ne_zero (hA γ) (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
  split_ifs <;> norm_num

omit [Fintype ι] in
lemma flip_flip (γ : Finset ι) (x : ι → ℝ) : flip γ (flip γ x) = x := by
  ext i; by_cases h : i ∈ γ <;> simp [flip, h]

omit [Fintype ι] in
lemma continuous_flip (γ : Finset ι) : Continuous (flip γ : (ι → ℝ) → ι → ℝ) := by
  refine continuous_pi fun i => ?_
  by_cases h : i ∈ γ
  · simp only [flip, h, ite_true]; exact (continuous_apply i).neg
  · simpa [flip, h] using continuous_apply i

lemma Cm_mul_ppt (A : Matrix ι ι ℝ) (γ : Finset ι) (h : pminor A γ ≠ 0) :
    Cm γ A * ppt A γ = fun i j => if j ∈ γ then -(1 : Matrix ι ι ℝ) i j else A i j := by
  set P : Matrix ι ι ℝ := diagonal (fun i => if i ∈ γ then 1 else 0) with hP
  have h1 : Dr γ A = P * A + (1 - P) := by
    ext i j; by_cases hi : i ∈ γ <;> by_cases hij : i = j <;>
      simp [Dr, hP, hi, hij, Matrix.one_apply, diagonal_apply] <;> simp_all
  have h2 : Dr γᶜ A = (1 - P) * A + P := by
    ext i j; by_cases hi : i ∈ γ <;> by_cases hij : i = j <;>
      simp [Dr, hP, hi, hij, Matrix.one_apply, diagonal_apply, sub_mul] <;> simp_all
  have h3 : Cm γ A = (1 - P) - A * P := by
    ext i j; by_cases hi : j ∈ γ <;> by_cases hij : i = j <;>
      simp [Cm, Fm, Dr, hP, hi, hij, Matrix.one_apply, diagonal_apply] <;> simp_all [eq_comm]
  have h4 : (fun i j => if j ∈ γ then -(1 : Matrix ι ι ℝ) i j else A i j) = (A * (1 - P) - P : Matrix ι ι ℝ) := by
    ext i j; by_cases hi : j ∈ γ <;> by_cases hij : i = j <;>
      simp [hP, hi, hij, Matrix.one_apply, diagonal_apply, mul_sub] <;> simp_all
  have hPP : P * P = P := by
    rw [hP, diagonal_mul_diagonal]; congr 1; ext i; split_ifs <;> simp
  have hPA : ∀ X : Matrix ι ι ℝ, P * (P * X) = P * X := fun X => by rw [← Matrix.mul_assoc, hPP]
  have hu : IsUnit (Dr γ A).det := isUnit_iff_ne_zero.2 (by rwa [det_Dr])
  have key : Cm γ A * ppt A γ * Dr γ A = (A * (1 - P) - P) * Dr γ A := by
    rw [Matrix.mul_assoc, ppt_mul_Dr A γ h, h1, h2, h3]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc, hPP, hPA]
    abel
  rw [h4]
  calc _ = Cm γ A * ppt A γ * Dr γ A * (Dr γ A)⁻¹ := by
        rw [Matrix.mul_assoc _ (Dr γ A), mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = _ := by rw [key, Matrix.mul_assoc _ (Dr γ A), mul_nonsing_inv _ hu, Matrix.mul_one]

lemma f_flip (A : Matrix ι ι ℝ) (γ : Finset ι) (h : pminor A γ ≠ 0) (x : ι → ℝ) :
    Cm γ A *ᵥ f (ppt A γ) (flip γ x) = f A x := by
  rw [f, mulVec_sub, mulVec_mulVec, Cm_mul_ppt A γ h]
  have e1 : ∀ i j, Cm γ A i j = if j ∈ γ then -A i j else (1 : Matrix ι ι ℝ) i j := by
    intro i j; by_cases hj : j ∈ γ <;> simp [Cm, Fm, Dr, hj, Matrix.one_apply, eq_comm]
  have e2 : f A x = (1 : Matrix ι ι ℝ) *ᵥ ps x - A *ᵥ ng x := by rw [one_mulVec]; rfl
  rw [e2]
  ext i
  simp only [mulVec, dotProduct, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [e1]
  by_cases hj : j ∈ γ
  · simp only [hj, ite_true, ps, ng, flip, neg_neg]; ring
  · simp only [hj, ite_false, ps, ng, flip]

lemma K_ppt {A : Matrix ι ι ℝ} (h : Nondegenerate A) (γ : Finset ι) (q : ι → ℝ) :
    Cm γ A *ᵥ q ∈ K A ↔ q ∈ K (ppt A γ) := by
  rw [K_eq, K_eq]
  have hu : IsUnit (Cm γ A).det := isUnit_iff_ne_zero.2 (det_Cm h γ)
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨flip γ x, ?_⟩
    rw [← f_flip A γ (h γ)] at hx
    have := congrArg ((Cm γ A)⁻¹ *ᵥ ·) hx
    simpa [mulVec_mulVec, nonsing_inv_mul _ hu] using this
  · rintro ⟨x, rfl⟩
    exact ⟨flip γ x, by rw [← f_flip A γ (h γ), flip_flip]⟩

/-! Openness of `f` at a point. -/
def Op (A : Matrix ι ι ℝ) (x : ι → ℝ) : Prop := 𝓝 (f A x) ≤ map (f A) (𝓝 x)

lemma Op_of_ppt {A : Matrix ι ι ℝ} (h : Nondegenerate A) (γ : Finset ι) (x : ι → ℝ)
    (hO : Op (ppt A γ) (flip γ x)) : Op A x := by
  have hu : IsUnit (Cm γ A).det := isUnit_iff_ne_zero.2 (det_Cm h γ)
  let C : (ι → ℝ) ≃ₜ (ι → ℝ) :=
    { toFun := (Cm γ A *ᵥ ·), invFun := ((Cm γ A)⁻¹ *ᵥ ·)
      left_inv := fun v => by simp [mulVec_mulVec, nonsing_inv_mul _ hu]
      right_inv := fun v => by simp [mulVec_mulVec, mul_nonsing_inv _ hu]
      continuous_toFun := Continuous.matrix_mulVec continuous_const continuous_id
      continuous_invFun := Continuous.matrix_mulVec continuous_const continuous_id }
  let F : (ι → ℝ) ≃ₜ (ι → ℝ) :=
    { toFun := flip γ, invFun := flip γ
      left_inv := flip_flip γ, right_inv := flip_flip γ
      continuous_toFun := continuous_flip γ, continuous_invFun := continuous_flip γ }
  have e : f A = C ∘ f (ppt A γ) ∘ F := funext fun x => (f_flip A γ (h γ) x).symm
  unfold Op at *
  rw [e, ← Filter.map_map, ← Filter.map_map, F.map_nhds_eq]
  change 𝓝 (C (f (ppt A γ) (F x))) ≤ _
  rw [← C.map_nhds_eq]
  exact Filter.map_mono hO

/-! The local form (4). -/
def res (ν : Finset ι) (x : ι → ℝ) : ν → ℝ := fun i => x i

/-- The point with coordinates `u` on `ν` and with prescribed values `p` of `f` off `ν`. -/
def lift (A : Matrix ι ι ℝ) (ν : Finset ι) (u : ν → ℝ) (p : ι → ℝ) : ι → ℝ := fun i =>
  if h : i ∈ ν then u ⟨i, h⟩ else p i + ∑ j : ν, A i j * ng u j

omit [Fintype ι] in
lemma res_lift (A : Matrix ι ι ℝ) (ν : Finset ι) (u : ν → ℝ) (p : ι → ℝ) :
    res ν (lift A ν u p) = u := by ext i; simp [res, lift, i.2]

lemma mulVec_ng (A : Matrix ι ι ℝ) (ν : Finset ι) (x : ι → ℝ) (hx : ∀ i ∉ ν, 0 ≤ x i) (i : ι) :
    (A *ᵥ ng x) i = ∑ j : ν, A i j * ng (res ν x) j := by
  rw [mulVec, dotProduct, sum_split ν, Finset.sum_eq_zero (s := νᶜ), add_zero]
  · rfl
  · intro j hj
    have := hx j (Finset.mem_compl.1 hj)
    simp only [ng]; rw [max_eq_right (by linarith), mul_zero]

lemma f_res (A : Matrix ι ι ℝ) (ν : Finset ι) (x : ι → ℝ) (hx : ∀ i ∉ ν, 0 ≤ x i) :
    f (blk A ν ν) (res ν x) = res ν (f A x) := by
  ext i
  simp only [res, f, Pi.sub_apply]
  rw [mulVec_ng A ν x hx]
  rfl

lemma f_off (A : Matrix ι ι ℝ) (ν : Finset ι) (x : ι → ℝ) (hx : ∀ i ∉ ν, 0 < x i) :
    lift A ν (res ν x) (f A x) = x := by
  ext i
  by_cases h : i ∈ ν
  · simp [lift, h, res]
  · simp only [lift, h, dite_false, f, Pi.sub_apply]
    rw [mulVec_ng A ν x (fun i h => (hx i h).le), ps, max_eq_left (hx i h).le]; ring

lemma f_lift (A : Matrix ι ι ℝ) (ν : Finset ι) (u : ν → ℝ) (p : ι → ℝ)
    (hu : f (blk A ν ν) u = res ν p) (hx : ∀ i ∉ ν, 0 < lift A ν u p i) :
    f A (lift A ν u p) = p := by
  ext i
  by_cases h : i ∈ ν
  · have := congrFun (f_res A ν _ fun i h => (hx i h).le) ⟨i, h⟩
    rw [res_lift, hu] at this
    exact this.symm
  · have := congrFun (f_off A ν _ hx) i
    rw [res_lift] at this
    simp only [lift, h, dite_false] at this ⊢
    simpa [lift] using this

lemma lift_dist (A : Matrix ι ι ℝ) (ν : Finset ι) : ∃ C, 0 ≤ C ∧ ∀ (u u' : ν → ℝ) (p p' : ι → ℝ),
    ‖lift A ν u p - lift A ν u' p'‖ ≤ C * (‖u - u'‖ + ‖p - p'‖) := by
  have hS : 0 ≤ ∑ i, ∑ j, |A i j| :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ⟨1 + ∑ i, ∑ j, |A i j|, by linarith, fun u u' p p' => ?_⟩
  have a := norm_nonneg (u - u')
  have b := norm_nonneg (p - p')
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  by_cases h : i ∈ ν
  · have h1 : ‖u ⟨i, h⟩ - u' ⟨i, h⟩‖ ≤ ‖u - u'‖ := norm_le_pi_norm (u - u') ⟨i, h⟩
    simp only [lift, h, dite_true, Pi.sub_apply]
    nlinarith [mul_nonneg hS (add_nonneg a b)]
  · have h1 : ‖p i - p' i‖ ≤ ‖p - p'‖ := norm_le_pi_norm (p - p') i
    have h2 : |∑ j : ν, A i j * ng u j - ∑ j : ν, A i j * ng u' j| ≤
        (∑ i, ∑ j, |A i j|) * ‖u - u'‖ := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h3 : ∀ j : ν, |A i j * ng u j - A i j * ng u' j| ≤ |A i j| * ‖u - u'‖ := by
        intro j
        rw [← mul_sub, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine le_trans ?_ (norm_le_pi_norm (u - u') j)
        simp only [ng]
        refine (abs_max_sub_max_le_abs _ _ _).trans ?_
        rw [Pi.sub_apply, Real.norm_eq_abs, ← abs_neg]; apply le_of_eq; congr 1; ring
      refine (Finset.sum_le_sum fun j _ => h3 j).trans ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ a
      rw [Finset.sum_coe_sort ν (fun j => |A i j|)]
      refine (Finset.sum_le_univ_sum_of_nonneg fun j => abs_nonneg _).trans ?_
      exact Finset.single_le_sum (f := fun i => ∑ j, |A i j|)
        (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)
    simp only [lift, h, dite_false, Pi.sub_apply]
    have h4 : p i + ∑ j : ν, A i j * ng u j - (p' i + ∑ j : ν, A i j * ng u' j) =
      (p i - p' i) + (∑ j : ν, A i j * ng u j - ∑ j : ν, A i j * ng u' j) := by ring
    rw [h4]
    refine (norm_add_le _ _).trans ?_
    rw [Real.norm_eq_abs (∑ j : ν, A i j * ng u j - _)]
    nlinarith [mul_nonneg hS b]
end BLOCK
