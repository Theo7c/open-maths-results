import RitzEnd.Coordinate

/-! Lemma 3: the matrix truncation has a single crossing. -/

namespace OMA.S_g_knyazev_argentati_sine.Endpoint

open Matrix
open scoped ComplexOrder

noncomputable section

/-! ## The scalar pivot and the update `J` -/

/-- The conjugate transpose of row `i` of the frame. -/
def rowStar {k p : ℕ} (A : Mat k p) (i : Fin k) : Fin p → ℂ := Aᴴ *ᵥ Pi.single i 1

theorem rowStar_apply {k p : ℕ} (A : Mat k p) (i : Fin k) (j : Fin p) :
    rowStar A i j = star (A i j) := by
  simp [rowStar, Matrix.conjTranspose_apply]

theorem herm_dot {p : ℕ} {W : Mat p p} (hW : W.IsHermitian) (a b : Fin p → ℂ) :
    star a ⬝ᵥ (W *ᵥ b) = star (star b ⬝ᵥ (W *ᵥ a)) := by
  rw [Matrix.star_dotProduct, Matrix.star_mulVec, hW.eq, Matrix.dotProduct_mulVec]

theorem minimizeStep_identity {k p : ℕ} (A : Mat k p) (i : Fin k) {W : Mat p p}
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

theorem minimizeStep_le {k p : ℕ} (A : Mat k p) (i : Fin k) {W : Mat p p} (hW : W.IsHermitian)
    {b : ℝ} (hd : 0 < b + form W (rowStar A i)) (v : Fin p → ℂ) (ξ : ℂ) :
    form (minimizeStep A i W b) v ≤ b * ‖ξ‖ ^ 2 + form W (v + ξ • rowStar A i) := by
  rw [minimizeStep_identity A i hW b hd.ne' v ξ]
  exact le_add_of_nonneg_left (mul_nonneg hd.le (sq_nonneg _))

theorem minimizeStep_attain {k p : ℕ} (A : Mat k p) (i : Fin k) {W : Mat p p}
    (hW : W.IsHermitian) {b : ℝ} (hd : 0 < b + form W (rowStar A i)) (v : Fin p → ℂ) :
    ∃ ξ : ℂ, form (minimizeStep A i W b) v = b * ‖ξ‖ ^ 2 + form W (v + ξ • rowStar A i) := by
  refine ⟨-((star (rowStar A i) ⬝ᵥ (W *ᵥ v)) / ((b + form W (rowStar A i) : ℝ) : ℂ)), ?_⟩
  rw [minimizeStep_identity A i hW b hd.ne' v, neg_add_cancel, norm_zero]
  simp

/-! ## Spectral truncation -/

theorem spectralMin_data {p : ℕ} {Y : Mat p p} (hY : Y.IsHermitian) (g : ℝ) :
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

/-! ## The remaining form after `r` eliminations -/

def tailGe {k : ℕ} (r : ℕ) (x : Fin k → ℂ) : Fin k → ℂ := fun j => if r ≤ j.val then x j else 0

def Qf {k p : ℕ} (A : Mat k p) (Δ : Fin k → Mat p p) (b : Fin k → ℝ) (r : ℕ) (W : Mat p p)
    (x : Fin k → ℂ) : ℝ :=
  ∑ j, (if r ≤ j.val then b j * ‖x j‖ ^ 2 else 0) + form W (Aᴴ *ᵥ tailGe r x) -
    ∑ t : Fin k, (if r ≤ t.val then form (Δ t) (Aᴴ *ᵥ tailv t x) else 0)

theorem Qf_mono {k p : ℕ} (A : Mat k p) (Δ : Fin k → Mat p p) (b : Fin k → ℝ) (r : ℕ)
    {W W' : Mat p p} (h : ∀ v, form W v ≤ form W' v) :
    formIndex (Qf A Δ b r W) ≤ formIndex (Qf A Δ b r W') := by
  apply formIndex_mono
  intro x
  unfold Qf
  linarith [h (Aᴴ *ᵥ tailGe r x)]

theorem Qf_split {k p : ℕ} (A : Mat k p) (Δ : Fin k → Mat p p) (b : Fin k → ℝ) (i : Fin k)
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

theorem formIndex_le_add_one {ι : Type*} [Fintype ι] {F G : (ι → ℂ) → ℝ}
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

theorem Qf_elim_le {k p : ℕ} (A : Mat k p) (Δ : Fin k → Mat p p) (b : Fin k → ℝ) (i : Fin k)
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

theorem Qf_elim_ge {k p : ℕ} (A : Mat k p) (Δ : Fin k → Mat p p) (b : Fin k → ℝ) (i : Fin k)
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

theorem Qf_nonpos {k p : ℕ} (A : Mat k p) (Δ : Fin k → Mat p p) (hΔ : ∀ t, (Δ t).PosSemidef)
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

theorem Qf_inactive {k p : ℕ} (A : Mat k p) (Δ : Fin k → Mat p p) (b : Fin k → ℝ) (r : ℕ)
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

/-! ## Lemma 3 -/

theorem lam_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : 0 < lam u ∧ sig u < 1 ∧ 0 < sig u := by
  have hu2 : u ^ 2 < 1 := by nlinarith
  have hσ0 : 0 < sig u := Real.sqrt_pos.2 (by linarith)
  have hσ2 : sig u ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by linarith)
  have hσ1 : sig u < 1 := by nlinarith [pow_pos hu0 2]
  exact ⟨div_pos (mul_pos two_pos hσ0) (by linarith), hσ1, hσ0⟩

theorem lam_anti {u v : ℝ} (hu0 : 0 < u) (huv : u ≤ v) (hv1 : v < 1) : lam v ≤ lam u := by
  have hu1 : u < 1 := lt_of_le_of_lt huv hv1
  have h1 := lam_pos hu0 hu1
  have h2 := lam_pos (hu0.trans_le huv) hv1
  have hs : sig v ≤ sig u := Real.sqrt_le_sqrt (by nlinarith)
  unfold lam
  rw [div_le_div_iff₀ (by linarith [h2.2.1]) (by linarith [h1.2.1])]
  nlinarith

theorem lemma3OneCrossing : Lemma3OneCrossing := by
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
  -- Bounds on the state of the recursion.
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
  · -- `u < uStar`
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
    -- one elimination step, below the crossing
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
  · -- `uStar < u`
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
end OMA.S_g_knyazev_argentati_sine.Endpoint
