import LPMEAN.Mean

/-! One step of the comparison: raising the matrices to a power `r ∈ [1,2]`. -/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace LPMEAN
variable {m n : ℕ} {D Y Q M S : Mat m} {s : ℝ} {w : Fin n → ℝ} {C : Fin n → Mat m}

lemma one_le_rpow (hS : S.PosDef) (h : 1 ≤ S) {u : ℝ} (hu : 0 ≤ u) : 1 ≤ S ^ u := by
  have hs := hS.isHermitian.isSelfAdjoint
  have h1 : ∀ x ∈ spectrum ℝ S, 1 ≤ x := by
    apply (algebraMap_le_iff_le_spectrum (R := ℝ) hs).1
    simpa using h
  rw [CFC.rpow_eq_cfc_real (sp hS).nonneg, ← cfc_const_one ℝ S hs]
  refine cfc_mono (fun x hx => Real.one_le_rpow (h1 x hx) hu) (by fun_prop) ?_
  exact fun x hx => (Real.continuousAt_rpow_const x u
    (Or.inl (by linarith [h1 x hx]))).continuousWithinAt

/-- Raising the order of the mean equation gives a subsolution. -/
lemma raise (hw : ∀ j, 0 < w j) (hw1 : ∑ j, w j = 1) (hC : ∀ j, (C j).PosDef) {s' : ℝ}
    (h0 : 0 < s') (hs : s' ≤ s) (h : IsMean s' w C Q) : Q ≤ Fm s w C Q := by
  have hs0 : 0 < s := h0.trans_le hs
  have hZ : ∀ j, (sand Q⁻¹ (C j)).PosDef := fun j => pd_sand h.1.inv (hC j)
  have hT := pd_sum hw hw1 fun j => pd_rpow (hZ j) s
  have hθ : s' / s ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hs0).2 hs⟩
  have h1 := (CFC.concaveOn_rpow (A := Mat m) hθ).le_map_sum (t := Finset.univ) (w := w)
    (p := fun j => sand Q⁻¹ (C j) ^ s) (fun j _ => (hw j).le) hw1
    (fun j _ => (sp (pd_rpow (hZ j) s)).nonneg)
  have h2 : ∑ j, w j • (sand Q⁻¹ (C j) ^ s) ^ (s' / s) = 1 := by
    rw [← mean_norm h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [rpow_mul' (hZ j), mul_div_cancel₀ _ hs0.ne']
  have h3 : (1 : Mat m) ≤ (∑ j, w j • sand Q⁻¹ (C j) ^ s) ^ (s' / s) := h2.symm.le.trans h1
  have h4 := one_le_rpow (pd_rpow hT _) h3 (u := s / s') (by positivity)
  rw [rpow_mul' hT, div_mul_div_cancel₀ hs0.ne', div_self h0.ne', rpow_one' hT] at h4
  have h5 := sand_mono h.1 h4
  rwa [sand_one h.1, ← Fm_norm h.1] at h5

/-- `D^{1/2} (D^{1/2} Y D^{1/2})^{r-1} D^{1/2}`. -/
noncomputable def cf (r : ℝ) (Y D : Mat m) : Mat m := sand D (sand D Y ^ (r - 1))

lemma pd_cf (r : ℝ) (hY : Y.PosDef) (hD : D.PosDef) : (cf r Y D).PosDef :=
  pd_sand hD (pd_rpow (pd_sand hD hY) _)

lemma sand_cf (r : ℝ) (hY : Y.PosDef) (hD : D.PosDef) : sand Y (cf r Y D) = sand Y D ^ r := by
  rw [sand_eq_sq hY hD, push (unit_hh hY hD), ← sand_eq_sq' hY hD, cf, conjTranspose_mul,
    herm_rpow hY, herm_rpow hD]
  rw [sand, sand.eq_def D (sand D Y ^ (r - 1))]
  simp only [Matrix.mul_assoc]

lemma cf_mono {r : ℝ} (h1 : 1 ≤ r) (h2 : r ≤ 2) {Z : Mat m} (hD : D.PosDef) (h : Y ≤ Z) :
    cf r Y D ≤ cf r Z D :=
  sand_mono hD (rpow_le (by linarith) (by linarith) (sand_mono hD h))

lemma cf_const (r : ℝ) (hD : D.PosDef) {c : ℝ} (hc : 0 < c) :
    cf r (c • 1) D = c ^ (r - 1) • D ^ r := by
  rw [cf, sand_smul, sand_one hD, smul_rpow hD hc, sand_smul, sand_rpow_self hD, add_sub_cancel]

lemma eig_sand3 (hM : M.PosDef) (hY : Y.PosDef) (hD : D.PosDef) :
    eigDown (sand (sand Y D) M) = eigDown (sand D (sand Y M)) := by
  rw [eig_sand (pd_sand hY hD) hM]
  let G := M ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) * D ^ (1 / 2 : ℝ)
  have hG : Gᴴ = D ^ (1 / 2 : ℝ) * (Y ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ)) := by
    rw [conjTranspose_mul, conjTranspose_mul, herm_rpow hM, herm_rpow hY, herm_rpow hD]
  have e1 : sand M (sand Y D) = G * Gᴴ := by
    rw [hG, sand, sand]
    conv_lhs => rw [← mul_rpow_half hD]
    simp only [G, Matrix.mul_assoc]
  have e2 : sand D (sand Y M) = Gᴴ * G := by
    rw [hG, sand, sand]
    conv_lhs => rw [← mul_rpow_half hM]
    simp only [G, Matrix.mul_assoc]
  rw [e1, e2, eig_comm]

lemma prod_le_one_of_sum {x : Fin m → ℝ} (hx : ∀ i, 0 < x i) (h : ∑ i, x i ≤ m) :
    ∏ i, x i ≤ 1 := by
  calc ∏ i, x i ≤ ∏ i, Real.exp (x i - 1) := Finset.prod_le_prod₀ (fun i _ => (hx i).le)
        fun i _ => by linarith [Real.add_one_le_exp (x i - 1)]
    _ = Real.exp (∑ i, (x i - 1)) := (Real.exp_sum _ _).symm
    _ ≤ 1 := by
      rw [Real.exp_le_one_iff, Finset.sum_sub_distrib]; simpa using h

lemma trace_sum (hC : ∀ j, (C j).PosDef) :
    (∑ j, w j • C j).trace.re = ∑ j, w j * ∑ i, eigDown (C j) i := by
  rw [trace_sum', Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [trace_smul, Complex.smul_re, trace_eig (hC j).isHermitian, smul_eq_mul]
where
  trace_sum' : (∑ j, w j • C j).trace = ∑ j, (w j • C j).trace := Matrix.trace_sum _ _

/-- The determinant bound. `Q` is the mean of order `s/r` of the `cf r Y (D j)`. -/
lemma det_bound (hw : ∀ j, 0 < w j) {D : Fin n → Mat m}
    (hD : ∀ j, (D j).PosDef) (hY : Y.PosDef) (h0 : 0 < s) (h1 : s ≤ 1) {r : ℝ} (hr : 1 ≤ r)
    (hDs : ∑ j, w j • D j ^ s = 1) (hQ : IsMean (s / r) w (fun j => cf r Y (D j)) Q) :
    rdet Y ^ (r - 1) ≤ rdet Q := by
  have hr0 : 0 < r := by linarith
  have hA : ∀ j, (sand Y (D j)).PosDef := fun j => pd_sand hY (hD j)
  have hX := pd_sand hY hQ.1
  have hm : IsMean (s / r) w (fun j => sand Y (D j) ^ r) (sand Y Q) := by
    refine ⟨hX, ?_⟩
    have e : Q = Fm (s / r) w (fun j => cf r Y (D j)) Q := hQ.2
    nth_rw 1 [e]
    rw [← Fm_sand hY hQ.1 fun j => pd_cf r hY (hD j), Fm]
    exact Finset.sum_congr rfl fun j _ => by rw [sand_cf r hY (hD j)]
  let M := (sand Y Q)⁻¹ ^ (1 / r)
  have hM : M.PosDef := pd_rpow hX.inv _
  have hN := pd_sand hY hM
  have t1 : (m : ℝ) = ∑ j, w j * ∑ i, eigDown (sand (sand Y Q)⁻¹ (sand Y (D j) ^ r)) i ^ (s / r) := by
    have := congrArg (fun Z : Mat m => Z.trace.re) (mean_norm hm)
    rw [trace_sum fun j => pd_rpow (pd_sand hX.inv (pd_rpow (hA j) r)) _] at this
    rw [trace_one, Fintype.card_fin, Complex.natCast_re] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun i _ =>
      eig_rpow (pd_sand hX.inv (pd_rpow (hA j) r)) (by positivity) i
  have t2 : ∀ j, ∑ i, eigDown (sand (D j ^ s) (sand Y M ^ s)) i
      ≤ ∑ i, eigDown (sand (sand Y Q)⁻¹ (sand Y (D j) ^ r)) i ^ (s / r) := fun j => by
    have a1 := alt_sum (hD j) hN h0.le h1 zero_le_one
    have a2 := alt_sum (pd_rpow (hA j) r) hX.inv (t := 1 / r) (q := s) (by positivity)
      ((div_le_one hr0).2 hr) h0.le
    simp only [Real.rpow_one, mul_one] at a1
    rw [rpow_mul' (hA j), mul_one_div_cancel hr0.ne', rpow_one' (hA j)] at a2
    change ∑ i, eigDown (sand (sand Y (D j)) M) i ^ s ≤ _ at a2
    rw [eig_sand3 hM hY (hD j), eig_sand (pd_rpow (hA j) r) hX.inv,
      show 1 / r * s = s / r by ring] at a2
    exact a1.trans a2
  have t3 : ∑ i, eigDown (sand Y M ^ s) i ≤ m := by
    have hNs := pd_rpow hN s
    have e : sand (sand Y M ^ s) (∑ j, w j • D j ^ s) = sand Y M ^ s := by rw [hDs, sand_one hNs]
    rw [sand_sum] at e
    rw [← trace_eig hNs.isHermitian, ← e, trace_sum fun j => pd_sand hNs (pd_rpow (hD j) s), t1]
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw j).le
    rw [eig_sand hNs (pd_rpow (hD j) s)]
    exact t2 j
  have t4 := prod_le_one_of_sum (eig_pos (pd_rpow hN s)) t3
  rw [← det_eig (pd_rpow hN s).isHermitian] at t4
  change rdet _ ≤ 1 at t4
  have y0 := rdet_pos hY
  have q0 := rdet_pos hQ.1
  rw [rdet_rpow hN h0.le, Real.rpow_le_one_iff_of_pos (rdet_pos hN)] at t4
  have t5 : rdet (sand Y M) ≤ 1 := by
    rcases t4 with h | h
    · linarith [h.2]
    · exact h.1
  rw [rdet_sand hY hM, rdet_rpow hX.inv (by positivity), rdet_inv hX, rdet_sand hY hQ.1,
    Real.inv_rpow (by positivity), ← div_eq_mul_inv, div_le_one (by positivity)] at t5
  have t6 := Real.rpow_le_rpow y0.le t5 hr0.le
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr0.ne', Real.rpow_one] at t6
  rw [Real.rpow_sub_one y0.ne', div_le_iff₀ y0]
  linarith

/-- The comparison for one step `r ∈ [1,2]`. -/
theorem core (hw : ∀ j, 0 < w j) (hw1 : ∑ j, w j = 1) {B : Fin n → Mat m}
    (hB : ∀ j, (B j).PosDef) (h0 : 0 < s) (h1 : s ≤ 1) {r : ℝ} (hr : 1 ≤ r) (hr2 : r ≤ 2)
    {P R : Mat m} (hP : IsMean s w B P) (hR : IsMean s w (fun j => B j ^ r) R) {k : ℕ}
    (hkm : k ≤ m) : top k R⁻¹ ≤ top k P⁻¹ ^ r := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [top_zero]
  have hr0 : 0 < r := by linarith
  have pP := hP.1
  have pPi := pP.inv
  obtain ⟨c, L, hc, hL, hPL, hcL, hdet⟩ := trunc pPi hk hkm
  have hYP : L⁻¹ ≤ P := by
    have := inv_anti pPi hPL
    rwa [Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det P).1 pP.isUnit)] at this
  have hYc : L⁻¹ ≤ c⁻¹ • (1 : Mat m) := by
    have := inv_anti (pd_smul Matrix.PosDef.one hc) hcL
    rwa [smul_one_inv hc] at this
  have hY := hL.inv
  have hD : ∀ j, (sand P⁻¹ (B j)).PosDef := fun j => pd_sand pPi (hB j)
  have hC : ∀ j, (cf r L⁻¹ (sand P⁻¹ (B j))).PosDef := fun j => pd_cf r hY (hD j)
  have hBr : ∀ j, (B j ^ r).PosDef := fun j => pd_rpow (hB j) r
  have hs' : 0 < s / r := by positivity
  have hs's : s / r ≤ s := div_le_self h0.le hr
  obtain ⟨Q, hQ⟩ := mean_exists hw hw1 hC hs' (hs's.trans h1)
  have eQ : Q = Fm (s / r) w _ Q := hQ.2
  have eR : R = Fm s w _ R := hR.2
  have he : 0 < c⁻¹ ^ (r - 1) := Real.rpow_pos_of_pos (inv_pos.2 hc) _
  -- upper bound for Q
  have ha : Q ≤ c⁻¹ ^ (r - 1) • (1 : Mat m) := by
    have pe := pd_smul (Matrix.PosDef.one (n := Fin m) (R := ℂ)) he
    refine cmp hw hC hs' (hs's.trans h1) hQ.1 pe eQ.le ?_
    calc Fm (s / r) w (fun j => cf r L⁻¹ (sand P⁻¹ (B j))) (c⁻¹ ^ (r - 1) • 1)
        ≤ Fm (s / r) w (fun j => c⁻¹ ^ (r - 1) • sand P⁻¹ (B j) ^ r) (c⁻¹ ^ (r - 1) • 1) :=
          Fm_mono hw hC hs'.le (hs's.trans h1) pe le_rfl fun j => by
            rw [← cf_const r (hD j) (inv_pos.2 hc)]
            exact cf_mono hr hr2 (hD j) hYc
      _ = c⁻¹ ^ (r - 1) • ∑ j, w j • sand P⁻¹ (B j) ^ s := by
          rw [Fm, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [geo_smul Matrix.PosDef.one (pd_rpow (hD j) r) he, geo_one, rpow_mul' (hD j),
            mul_div_cancel₀ _ hr0.ne', smul_comm]
      _ ≤ _ := by rw [mean_norm hP]
  -- comparison with R
  have hb : sand P Q ≤ R := by
    refine cmp hw hBr h0 h1 (pd_sand pP hQ.1) hR.1 ?_ eR.ge
    calc sand P Q ≤ sand P (Fm s w (fun j => cf r P (sand P⁻¹ (B j))) Q) :=
          sand_mono pP ((raise hw hw1 hC hs' hs's hQ).trans
            (Fm_mono hw hC h0.le h1 hQ.1 le_rfl fun j => cf_mono hr hr2 (hD j) hYP))
      _ = _ := by
          rw [← Fm_sand pP hQ.1 fun j => pd_cf r pP (hD j), Fm, Fm]
          exact Finset.sum_congr rfl fun j _ => by
            rw [sand_cf r pP (hD j), sand_sand_inv pP]
  have hdQ := det_bound hw hD hY h0 h1 hr (mean_norm hP) hQ
  have pE := pd_sand pPi hQ.1.inv
  have hRE : R⁻¹ ≤ sand P⁻¹ Q⁻¹ := by
    rw [← sand_inv pP]; exact inv_anti (pd_sand pP hQ.1) hb
  have hEc : c ^ (r - 1) • P⁻¹ ≤ sand P⁻¹ Q⁻¹ := by
    have := inv_anti hQ.1 ha
    rw [smul_one_inv he, Real.inv_rpow hc.le, inv_inv] at this
    have := sand_mono pPi this
    rwa [sand_smul, sand_one pPi] at this
  have hcr : 0 < c ^ (r - 1) := Real.rpow_pos_of_pos hc _
  refine (Finset.prod_le_prod₀ (fun i _ => (eig_pos hR.1.inv i).le) fun i _ =>
    eig_mono hR.1.inv.isHermitian pE.isHermitian hRE i).trans ?_
  apply comb (g := fun i => c ^ (r - 1) * eigDown P⁻¹ i) (eig_pos pE)
    (fun i => mul_pos hcr (eig_pos pPi i))
  · intro i _
    have := eig_mono (pd_smul pPi hcr).isHermitian pE.isHermitian hEc i
    rwa [eig_smul pPi hcr] at this
  · rw [← det_eig pE.isHermitian]
    change rdet _ ≤ _
    have T := top_pos pPi k
    have hdL := rdet_pos hL
    have g1 : (rdet Q)⁻¹ ≤ rdet L ^ (r - 1) := by
      rw [rdet_inv hL, Real.inv_rpow hdL.le] at hdQ
      exact inv_le_of_inv_le₀ (Real.rpow_pos_of_pos hdL _) hdQ
    have g2 : rdet P⁻¹ = top k P⁻¹ * ∏ i with ¬ i.val < k, eigDown P⁻¹ i := by
      rw [rdet, det_eig pPi.isHermitian, top, Finset.prod_filter_mul_prod_filter_not]
    have g3 : rdet L ^ (r - 1)
        = top k P⁻¹ ^ (r - 1) * ∏ i : Fin m with ¬ i.val < k, c ^ (r - 1) := by
      rw [hdet, Real.mul_rpow T.le (Finset.prod_nonneg fun _ _ => hc.le),
        Real.finsetProd_rpow _ _ fun _ _ => hc.le]
    have g4 : top k P⁻¹ ^ r = top k P⁻¹ * top k P⁻¹ ^ (r - 1) := by
      rw [Real.rpow_sub_one T.ne']; field_simp
    rw [rdet_sand pPi hQ.1.inv, rdet_inv hQ.1]
    refine (mul_le_mul_of_nonneg_left g1 (rdet_pos pPi).le).trans_eq ?_
    rw [g2, g3, g4, Finset.prod_mul_distrib]; ring

end LPMEAN
