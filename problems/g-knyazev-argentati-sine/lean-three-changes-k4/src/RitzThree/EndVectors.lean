import RitzThree.PlusPlusMinus

/-!
Module S4: the vectors for `(+,-,+)` when the third index is the last one. Dimension count only.
-/

namespace OMA.S_g_knyazev_argentati_sine.Endpoint.Three

open Matrix OMA.S_g_knyazev_argentati_sine.K3

noncomputable section

theorem diag_ge {k : ℕ} (c : Fin k → ℝ) (c0 : ℝ) (h0 : 0 ≤ c0) (h : ∀ i, c0 ≤ c i)
    (v : Fin k → ℂ) :
    c0 ^ 2 * (star v ⬝ᵥ v).re ≤ (star (lkD c *ᵥ v) ⬝ᵥ (lkD c *ᵥ v)).re := by
  rw [sp_norm_dot, sp_norm_dot, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mulVec_diagonal, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 (h i) 2) (sq_nonneg _)

theorem norm_smul_dot {k : ℕ} (a : ℂ) (v : Fin k → ℂ) :
    (star (a • v) ⬝ᵥ (a • v)).re = ‖a‖ ^ 2 * (star v ⬝ᵥ v).re := by
  have h := form_smul (1 : Mat k k) a v
  rwa [one_mulVec, one_mulVec] at h

/-- If `C v` lies on the line of `C x - ρ y` with `|ρ|` below the smallest cosine and `v ⟂ x`,
then `v = 0`. -/
theorem far_zero {k : ℕ} (c : Fin k → ℝ) (c0 : ℝ) (h : ∀ i, c0 ≤ c i) (x y v : Fin k → ℂ)
    (a ρ : ℂ) (hρ : ‖ρ‖ < c0) (hx : ip x x = 1) (hy : ip y y = 1) (hxv : ip x v = 0)
    (hv : lkD c *ᵥ v = a • (lkD c *ᵥ x - ρ • y)) : v = 0 := by
  by_contra hv0
  have hpos : 0 < (star v ⬝ᵥ v).re := sp_dot_pos v hv0
  have hc0 : 0 < c0 := lt_of_le_of_lt (norm_nonneg _) hρ
  have h1 := diag_ge c c0 hc0.le h (v + (-a) • x)
  have h2 : lkD c *ᵥ (v + (-a) • x) = (-(a * ρ)) • y := by
    rw [mulVec_add, mulVec_smul, hv, smul_sub, smul_smul, neg_smul, neg_smul]
    abel
  have hx' : star x ⬝ᵥ x = 1 := hx
  have hy' : star y ⬝ᵥ y = 1 := hy
  have hxv' : star x ⬝ᵥ v = 0 := hxv
  have hvx' : star v ⬝ᵥ x = 0 := ip_symm_zero hxv
  have h3 : (star (v + (-a) • x) ⬝ᵥ (v + (-a) • x)).re = (star v ⬝ᵥ v).re + ‖a‖ ^ 2 := by
    have h4 : star (v + (-a) • x) ⬝ᵥ (v + (-a) • x) = star v ⬝ᵥ v + star (-a) * (-a) := by
      rw [star_add, star_smul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
        smul_dotProduct, dotProduct_smul, dotProduct_smul, hx', hxv', hvx', smul_zero, smul_zero,
        add_zero, zero_add, smul_eq_mul, smul_eq_mul, mul_one]
    rw [h4, sp_star_mul, Complex.add_re, Complex.ofReal_re, norm_neg]
  rw [h2, h3, norm_smul_dot, hy', Complex.one_re, mul_one, norm_neg, norm_mul, mul_pow] at h1
  have h5 : ‖ρ‖ ^ 2 ≤ c0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hρ.le 2
  have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg ‖a‖)
  have h7 := mul_pos (pow_pos hc0 2) hpos
  nlinarith

theorem colsOf_mulVec {k n : ℕ} (G : Fin n → Fin k → ℂ) (z : Fin n → ℂ) :
    colsOf G *ᵥ z = ∑ q, z q • G q := by
  funext s
  rw [Finset.sum_apply]
  show ∑ q, G q s * z q = _
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]

theorem ip_sub_smul {k : ℕ} (u p q : Fin k → ℂ) (a : ℂ) :
    ip u (p - a • q) = ip u p - a * ip u q := by
  show star u ⬝ᵥ (p - a • q) = _
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rfl

theorem ip_add {k : ℕ} (u p q : Fin k → ℂ) : ip u (p + q) = ip u p + ip u q :=
  dotProduct_add _ _ _

theorem last_col {k : ℕ} (g : Mat k k) (hg : gᴴ * g = 1) (l : Fin k) (y : Fin k → ℂ)
    (hy : y = fun s => g s l) :
    ip y y = 1 ∧ y ∈ high g l.val ∧ ∀ v, spCoord g l v = ip y v := by
  subst hy
  have h : ∀ a, ip (fun s => g s a) (fun s => g s l) = (gᴴ * g) a l := fun a => rfl
  refine ⟨by rw [h l, hg, Matrix.one_apply_eq], (mem_high_coord g hg _ _).2 fun a ha => ?_,
    fun v => ip_col g l v⟩
  have h1 : spCoord g a (fun s => g s l) = (gᴴ * g) a l := (ip_col g a _).trans (h a)
  rw [h1, hg, Matrix.one_apply_ne]
  intro hal
  rw [hal] at ha
  exact lt_irrefl _ ha

/-- All vectors of the alternating step. -/
theorem end_vectors {k : ℕ} (f g : Mat k k) (hf : fᴴ * f = 1) (hg : gᴴ * g = 1) (c : Fin k → ℝ)
    (hpos : ∀ i, 0 < c i) (c0 : ℝ) (hc : ∀ i, c0 ≤ c i) (i j l : Fin k) (hij : i < j)
    (hjl : j < l) (hl : l.val + 1 = k) (x y : Fin k → ℂ) (hy : y = fun s => g s l)
    (hx : ip x x = 1) (hxl : x ∈ low f (i.val + 1)) (hCx : lkD c *ᵥ x ∈ high g i.val)
    (hfar : ‖ip x (lkD c *ᵥ y)‖ < c0) :
    ∃ (u u' w w' : Fin k → ℂ) (Z : Mat 3 3),
      (ip x x = 1 ∧ ip u u = 1 ∧ ip u' u' = 1 ∧ ip x u = 0 ∧ ip x u' = 0 ∧ ip u u' = 0) ∧
      (ip y y = 1 ∧ ip w w = 1 ∧ ip w' w' = 1 ∧ ip y w = 0 ∧ ip y w' = 0 ∧ ip w w' = 0) ∧
      (u' ∈ high f j.val ∧ y ∈ high g l.val ∧ w ∈ high g i.val ∧ w' ∈ low g (j.val + 1)) ∧
      ip u' (lkD c *ᵥ y) = 0 ∧ ip w' (lkD c *ᵥ x) = 0 ∧
      lkD c * colsOf ![x, u, u'] = colsOf ![y, w, w'] * Z := by
  have hij' : i.val < j.val := Fin.lt_def.1 hij
  have hjl' : j.val < l.val := Fin.lt_def.1 hjl
  obtain ⟨hyy, hyh, hgy⟩ := last_col g hg l y hy
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ip y (lkD c *ᵥ x) := ⟨_, rfl⟩
  have hρn : ‖ρ‖ < c0 := by
    rw [hρ, ← ip_diag c y x, ip_swap x (lkD c *ᵥ y), norm_star]
    exact hfar
  have hxne : x ≠ 0 := by
    intro h0
    rw [h0] at hx
    exact one_ne_zero (hx.symm.trans (dotProduct_zero _))
  -- the vector `w`
  have hw0 : lkD c *ᵥ x - ρ • y ≠ 0 := by
    intro h0
    have h1 := diag_ge c c0 ((norm_nonneg _).trans hρn.le) hc x
    have h2 : star x ⬝ᵥ x = 1 := hx
    have h3 : star y ⬝ᵥ y = 1 := hyy
    rw [sub_eq_zero.1 h0, norm_smul_dot, h2, h3, Complex.one_re, mul_one, mul_one] at h1
    have h4 := pow_lt_pow_left₀ hρn (norm_nonneg _) (two_ne_zero)
    linarith
  obtain ⟨t, ht, hw⟩ := normalize _ hw0
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  obtain ⟨w, hwdef⟩ : ∃ w, w = (t : ℂ) • (lkD c *ᵥ x - ρ • y) := ⟨_, rfl⟩
  rw [← hwdef] at hw
  have hyw : ip y w = 0 := by
    rw [hwdef, ip_smul_right, ip_sub_smul, ← hρ, hyy, mul_one, sub_self, mul_zero]
  have hwh : w ∈ high g i.val := by
    rw [hwdef]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hCx
      (Submodule.smul_mem _ _ (high_anti g (hij'.trans hjl').le hyh)))
  have hCx' : lkD c *ᵥ x = ρ • y + (t : ℂ)⁻¹ • w := by
    rw [hwdef, smul_smul, inv_mul_cancel₀ ht', one_smul]
    abel
  -- the vector `u'`
  obtain ⟨F, hFl, hFa⟩ : ∃ F : Fin k → (Fin k → ℂ) →ₗ[ℂ] ℂ, F l = ipL (lkD c *ᵥ y) ∧
      ∀ a, a ≠ l → F a = spCoord g a ∘ₗ cut c w :=
    ⟨fun a => if a = l then ipL (lkD c *ᵥ y) else spCoord g a ∘ₗ cut c w, if_pos rfl,
      fun a ha => if_neg ha⟩
  have hcard : (Finset.Iio j).card + (Finset.Ioi j).card < Module.finrank ℂ (Fin k → ℂ) := by
    rw [Fin.card_Ioi, Fin.card_Iio, Module.finrank_fin_fun]
    have := j.2
    omega
  obtain ⟨p, hp0, hp1, hp2⟩ := sp_exists_two (spCoord f) F _ _ hcard
  have hph : p ∈ high f j.val := (mem_high_coord f hf _ _).2 fun a ha =>
    hp1 a (Finset.mem_Iio.2 (Fin.lt_def.2 ha))
  have hpy : ip (lkD c *ᵥ y) p = 0 := by
    have h := hp2 l (Finset.mem_Ioi.2 hjl)
    rw [hFl] at h
    exact h
  have hxp : ip x p = 0 :=
    (mem_high_iff f hf _ p).1 hph x (low_mono f (Nat.succ_le_of_lt hij') hxl)
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = ip w (lkD c *ᵥ p) := ⟨_, rfl⟩
  have hcut : cut c w p = lkD c *ᵥ p - τ • w := by rw [cut_apply, hτ]
  have hyq : ip y (cut c w p) = 0 := by
    rw [hcut, ip_sub_smul, ← ip_diag c y p, hpy, hyw, mul_zero, sub_zero]
  have hwq : ip w (cut c w p) = 0 := ip_cut c w p hw
  have hql : cut c w p ∈ low g (j.val + 1) := by
    refine (mem_low_coord g hg _ _).2 fun a ha => ?_
    by_cases hal : a = l
    · rw [hal, hgy, hyq]
    · have h := hp2 a (Finset.mem_Ioi.2 (Fin.lt_def.2 ha))
      rw [hFa a hal] at h
      exact h
  have hq0 : cut c w p ≠ 0 := by
    intro h0
    rw [hcut] at h0
    refine hp0 (far_zero c c0 hc x y p (τ * t) ρ hρn hx hyy hxp ?_)
    rw [sub_eq_zero.1 h0, hwdef, smul_smul]
  obtain ⟨r, hr, hu'⟩ := normalize p hp0
  obtain ⟨s, hs, hw'⟩ := normalize _ hq0
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  obtain ⟨u', hu'def⟩ : ∃ u', u' = (r : ℂ) • p := ⟨_, rfl⟩
  obtain ⟨w', hw'def⟩ : ∃ w', w' = (s : ℂ) • cut c w p := ⟨_, rfl⟩
  rw [← hu'def] at hu'
  rw [← hw'def] at hw'
  have hyw' : ip y w' = 0 := by rw [hw'def, ip_smul_right, hyq, mul_zero]
  have hww' : ip w w' = 0 := by rw [hw'def, ip_smul_right, hwq, mul_zero]
  have hxu' : ip x u' = 0 := by rw [hu'def, ip_smul_right, hxp, mul_zero]
  have hCu' : lkD c *ᵥ u' = ((r : ℂ) * τ) • w + ((r : ℂ) * (s : ℂ)⁻¹) • w' := by
    have h1 : lkD c *ᵥ p = cut c w p + τ • w := by rw [hcut, sub_add_cancel]
    rw [hu'def, mulVec_smul, h1, hw'def, smul_smul, mul_assoc, inv_mul_cancel₀ hs', mul_one,
      smul_add, smul_smul, add_comm]
  -- the vector `u`
  have hEo : ip y y = 1 ∧ ip w w = 1 ∧ ip w' w' = 1 ∧ ip y w = 0 ∧ ip y w' = 0 ∧ ip w w' = 0 :=
    ⟨hyy, hw, hw', hyw, hyw', hww'⟩
  have hE := ortho_three y w w' hEo
  obtain ⟨D, hD⟩ : ∃ D : Mat k k, D = lkD fun a => (c a)⁻¹ := ⟨_, rfl⟩
  have hCD : lkD c * D = 1 := by
    rw [hD, lkD_mul]
    exact lkD_one _ fun a => mul_inv_cancel₀ (hpos a).ne'
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin 3 → ℂ) →ₗ[ℂ] (Fin k → ℂ),
      ∀ v, φ v = D *ᵥ (colsOf ![y, w, w'] *ᵥ v) :=
    ⟨D.mulVecLin ∘ₗ (colsOf ![y, w, w']).mulVecLin, fun _ => rfl⟩
  obtain ⟨v, hv0, hv⟩ := sp_exists_ne_zero (E := Fin 3 → ℂ) ![ipL x ∘ₗ φ, ipL u' ∘ₗ φ] (by
    rw [Fintype.card_fin, Module.finrank_fin_fun]
    norm_num)
  have hv1 : ip x (φ v) = 0 := hv 0
  have hv2 : ip u' (φ v) = 0 := hv 1
  have hCφ : lkD c *ᵥ φ v = colsOf ![y, w, w'] *ᵥ v := by
    rw [hφ, mulVec_mulVec, hCD, one_mulVec]
  have hφ0 : φ v ≠ 0 := by
    intro h0
    rw [h0, mulVec_zero] at hCφ
    have h1 : (colsOf ![y, w, w'])ᴴ *ᵥ (colsOf ![y, w, w'] *ᵥ v) = v := by
      rw [mulVec_mulVec, hE, one_mulVec]
    rw [← hCφ, mulVec_zero] at h1
    exact hv0 h1.symm
  obtain ⟨q, hq, hu⟩ := normalize _ hφ0
  obtain ⟨u, hudef⟩ : ∃ u, u = (q : ℂ) • φ v := ⟨_, rfl⟩
  rw [← hudef] at hu
  have hxu : ip x u = 0 := by rw [hudef, ip_smul_right, hv1, mul_zero]
  have huu' : ip u u' = 0 := by
    refine ip_symm_zero ?_
    rw [hudef, ip_smul_right, hv2, mul_zero]
  obtain ⟨z, hz⟩ : ∃ z : Fin 3 → ℂ, z = (q : ℂ) • v := ⟨_, rfl⟩
  have hCu : lkD c *ᵥ u = z 0 • y + z 1 • w + z 2 • w' := by
    have h1 : lkD c *ᵥ u = colsOf ![y, w, w'] *ᵥ z := by
      rw [hudef, mulVec_smul, hCφ, hz, mulVec_smul]
    rw [h1, colsOf_mulVec, Fin.sum_univ_three]
    rfl
  refine ⟨u, u', w, w', Matrix.of fun a b => ![![ρ, (t : ℂ)⁻¹, 0] a, z a,
      ![0, (r : ℂ) * τ, (r : ℂ) * (s : ℂ)⁻¹] a] b,
    ⟨hx, hu, hu', hxu, hxu', huu'⟩, hEo, ⟨?_, hyh, hwh, ?_⟩, ?_, ?_, ?_⟩
  · rw [hu'def]
    exact Submodule.smul_mem _ _ hph
  · rw [hw'def]
    exact Submodule.smul_mem _ _ hql
  · refine ip_symm_zero ?_
    rw [hu'def, ip_smul_right, hpy, mul_zero]
  · rw [hCx', ip_add, ip_smul_right, ip_smul_right, ip_symm_zero hyw', ip_symm_zero hww', mul_zero,
      mul_zero, add_zero]
  · refine colsOf_factor c _ _ _ fun b => ?_
    rw [Fin.sum_univ_three]
    fin_cases b
    · show lkD c *ᵥ x = ρ • y + (t : ℂ)⁻¹ • w + (0 : ℂ) • w'
      rw [zero_smul, add_zero]
      exact hCx'
    · exact hCu
    · show lkD c *ᵥ u' = (0 : ℂ) • y + ((r : ℂ) * τ) • w + ((r : ℂ) * (s : ℂ)⁻¹) • w'
      rw [zero_smul, zero_add]
      exact hCu'

end

end OMA.S_g_knyazev_argentati_sine.Endpoint.Three

#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.end_vectors
