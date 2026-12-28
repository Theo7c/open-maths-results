import LPMEAN.Eig

/-! Truncation and the Araki-Lieb-Thirring log-majorization, proved without exterior powers. -/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace LPMEAN
variable {m : ℕ} {A B a v W : Mat m}

/-- Product of the `k` largest eigenvalues. -/
noncomputable def top (k : ℕ) (X : Mat m) : ℝ := ∏ i with i.val < k, eigDown X i

/-- `a^{1/2} v a^{1/2}`. -/
noncomputable def sand (a v : Mat m) : Mat m := a ^ (1 / 2 : ℝ) * v * a ^ (1 / 2 : ℝ)

lemma sand_eq (ha : a.PosDef) (v : Mat m) :
    sand a v = a ^ (1 / 2 : ℝ) * v * (a ^ (1 / 2 : ℝ))ᴴ := by rw [herm_rpow ha]; rfl

lemma pd_sand (ha : a.PosDef) (hv : v.PosDef) : (sand a v).PosDef := by
  rw [sand_eq ha]; exact pd_conj hv (pd_rpow ha _).isUnit

lemma sand_mono (ha : a.PosDef) (h : A ≤ B) : sand a A ≤ sand a B := by
  rw [sand_eq ha, sand_eq ha]; exact conj_le _ h

lemma sand_smul (c : ℝ) : sand a (c • v) = c • sand a v := by simp [sand]

lemma sand_one (ha : a.PosDef) : sand a 1 = a := by rw [sand, Matrix.mul_one, mul_rpow_half ha]

lemma inv_half (ha : a.PosDef) : a⁻¹ ^ (1 / 2 : ℝ) = a ^ (-(1 / 2) : ℝ) := inv_rpow' ha _

lemma sand_inv_sand (ha : a.PosDef) (v : Mat m) : sand a⁻¹ (sand a v) = v := by
  rw [sand, sand, inv_half ha]
  calc _ = (a ^ (-(1 / 2) : ℝ) * a ^ (1 / 2 : ℝ)) * v * (a ^ (1 / 2 : ℝ) * a ^ (-(1 / 2) : ℝ)) := by
        simp only [Matrix.mul_assoc]
    _ = v := by rw [neg_half ha, half_neg ha]; simp

lemma sand_sand_inv (ha : a.PosDef) (v : Mat m) : sand a (sand a⁻¹ v) = v := by
  rw [sand, sand, inv_half ha]
  calc _ = (a ^ (1 / 2 : ℝ) * a ^ (-(1 / 2) : ℝ)) * v * (a ^ (-(1 / 2) : ℝ) * a ^ (1 / 2 : ℝ)) := by
        simp only [Matrix.mul_assoc]
    _ = v := by rw [neg_half ha, half_neg ha]; simp

lemma sand_rpow (ha : a.PosDef) (s t : ℝ) : sand (a ^ s) (a ^ t) = a ^ (s + t) := by
  rw [sand, rpow_mul' ha, rpow_add' ha, rpow_add' ha]; congr 1; ring

lemma sand_rpow_self (ha : a.PosDef) (t : ℝ) : sand a (a ^ t) = a ^ (1 + t) := by
  simpa [rpow_one' ha] using sand_rpow ha 1 t

lemma sand_inv (ha : a.PosDef) : (sand a v)⁻¹ = sand a⁻¹ v⁻¹ := by
  rw [sand, sand, Matrix.mul_inv_rev, Matrix.mul_inv_rev, rpow_inv' ha, inv_half ha,
    Matrix.mul_assoc]

lemma rdet_sand (ha : a.PosDef) (hv : v.PosDef) : rdet (sand a v) = rdet a * rdet v := by
  rw [sand, rdet_mul3 (pd_rpow ha _) hv, rdet_rpow ha (by norm_num)]
  have := Real.rpow_add (rdet_pos ha) (1 / 2) (1 / 2)
  norm_num at this ⊢
  linear_combination (-rdet v) * this

lemma eig_comm (G : Mat m) : eigDown (G * Gᴴ) = eigDown (Gᴴ * G) :=
  eig_congr (isHermitian_mul_conjTranspose_self G) (isHermitian_conjTranspose_mul_self G)
    (charpoly_mul_comm _ _)

lemma sand_eq_sq (ha : a.PosDef) (hv : v.PosDef) :
    sand a v = (a ^ (1 / 2 : ℝ) * v ^ (1 / 2 : ℝ)) * (a ^ (1 / 2 : ℝ) * v ^ (1 / 2 : ℝ))ᴴ := by
  rw [conjTranspose_mul, herm_rpow ha, herm_rpow hv]
  calc _ = a ^ (1 / 2 : ℝ) * (v ^ (1 / 2 : ℝ) * v ^ (1 / 2 : ℝ)) * a ^ (1 / 2 : ℝ) := by
        rw [mul_rpow_half hv]; rfl
    _ = _ := by simp only [Matrix.mul_assoc]

lemma sand_eq_sq' (ha : a.PosDef) (hv : v.PosDef) :
    sand v a = (a ^ (1 / 2 : ℝ) * v ^ (1 / 2 : ℝ))ᴴ * (a ^ (1 / 2 : ℝ) * v ^ (1 / 2 : ℝ)) := by
  rw [conjTranspose_mul, herm_rpow ha, herm_rpow hv]
  calc _ = v ^ (1 / 2 : ℝ) * (a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ)) * v ^ (1 / 2 : ℝ) := by
        rw [mul_rpow_half ha]; rfl
    _ = _ := by simp only [Matrix.mul_assoc]

lemma unit_hh (ha : a.PosDef) (hv : v.PosDef) : IsUnit (a ^ (1 / 2 : ℝ) * v ^ (1 / 2 : ℝ)) :=
  (pd_rpow ha _).isUnit.mul (pd_rpow hv _).isUnit

lemma eig_sand (ha : a.PosDef) (hv : v.PosDef) : eigDown (sand a v) = eigDown (sand v a) := by
  rw [sand_eq_sq ha hv, sand_eq_sq' ha hv, eig_comm]

lemma eig_one (i : Fin m) : eigDown (1 : Mat m) i = 1 := by
  have := eig_rpow (A := (1 : Mat m)) Matrix.PosDef.one (le_refl 0) i
  rwa [one_rpow', Real.rpow_zero] at this

lemma comb {f g : Fin m → ℝ} (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i) (k : ℕ)
    (hle : ∀ i : Fin m, ¬ i.val < k → g i ≤ f i) {T : ℝ}
    (h : ∏ i, f i ≤ T * ∏ i with ¬ i.val < k, g i) : ∏ i with i.val < k, f i ≤ T := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m => i.val < k)] at h
  have h1 : ∏ i with ¬ i.val < k, g i ≤ ∏ i with ¬ i.val < k, f i :=
    Finset.prod_le_prod₀ (fun i _ => (hg i).le) fun i hi => hle i (Finset.mem_filter.1 hi).2
  have h2 : 0 < ∏ i with ¬ i.val < k, g i := Finset.prod_pos fun i _ => hg i
  have h3 : 0 < ∏ i with i.val < k, f i := Finset.prod_pos fun i _ => hf i
  exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left h1 h3.le).trans h) h2

/-- Raise all eigenvalues below the `k`-th one up to it. -/
lemma trunc (hW : W.PosDef) {k : ℕ} (hk : 0 < k) (hkm : k ≤ m) :
    ∃ (c : ℝ) (L : Mat m), 0 < c ∧ L.PosDef ∧ W ≤ L ∧ c • (1 : Mat m) ≤ L ∧
      rdet L = top k W * ∏ i : Fin m with ¬ i.val < k, c := by
  let c := eigDown W ⟨k - 1, by omega⟩
  have hc : 0 < c := eig_pos hW _
  have hs := hW.isHermitian.isSelfAdjoint
  have h1 : W ≤ cfc (fun x : ℝ => max x c) W := by
    nth_rw 1 [← cfc_id' ℝ W hs]
    exact cfc_mono fun x _ => le_max_left _ _
  have h2 : c • (1 : Mat m) ≤ cfc (fun x : ℝ => max x c) W := by
    rw [← Algebra.algebraMap_eq_smul_one, ← cfc_const c W hs]
    exact cfc_mono fun x _ => le_max_right _ _
  have hL := pd_of_le hW h1
  refine ⟨c, _, hc, hL, h1, h2, ?_⟩
  rw [rdet, det_eig hL.isHermitian,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m => i.val < k), top]
  have he : ∀ i, eigDown (cfc (fun x : ℝ => max x c) W) i = max (eigDown W i) c := fun i => by
    rw [eig_cfc hW.isHermitian]
    intro x _ y _ hxy; exact max_le_max_right c hxy
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hi := (Finset.mem_filter.1 hi).2
    rw [he, max_eq_left]
    exact eig_anti W (Fin.le_def.2 (by simp only; omega))
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hi := (Finset.mem_filter.1 hi).2
    rw [he, max_eq_right]
    exact eig_anti W (Fin.le_def.2 (by simp only; omega))

lemma top_zero (X : Mat m) : top 0 X = 1 := by simp [top]
lemma top_pos (hW : W.PosDef) (k : ℕ) : 0 < top k W := Finset.prod_pos fun i _ => eig_pos hW i

/-- Araki-Lieb-Thirring, as a log-majorization. -/
theorem alt (ha : a.PosDef) (hv : v.PosDef) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {k : ℕ}
    (hkm : k ≤ m) : top k (sand (a ^ t) (v ^ t)) ≤ top k (sand a v) ^ t := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [top_zero]
  have hW := pd_sand ha hv
  obtain ⟨c, L, hc, hL, hWL, hcL, hdet⟩ := trunc hW hk hkm
  have hZ := pd_sand ha.inv hL
  have hat := pd_rpow ha t
  have hE := pd_sand hat (pd_rpow hZ t)
  have e1 : sand (a ^ t) (v ^ t) ≤ sand (a ^ t) (sand a⁻¹ L ^ t) := by
    apply sand_mono hat; apply rpow_le h0 h1
    rw [← sand_inv_sand ha v]; exact sand_mono ha.inv hWL
  have e2 : c ^ t • (1 : Mat m) ≤ sand (a ^ t) (sand a⁻¹ L ^ t) := by
    have : c • a⁻¹ ≤ sand a⁻¹ L := by
      have := sand_mono ha.inv hcL
      rwa [sand_smul, sand_one ha.inv] at this
    have := sand_mono hat (rpow_le h0 h1 this)
    rw [smul_rpow ha.inv hc, sand_smul, inv_rpow' ha, sand_rpow ha, add_neg_cancel,
      rpow_zero' ha] at this
    exact this
  have hct : 0 < c ^ t := Real.rpow_pos_of_pos hc t
  calc top k (sand (a ^ t) (v ^ t)) ≤ top k (sand (a ^ t) (sand a⁻¹ L ^ t)) :=
        Finset.prod_le_prod₀ (fun i _ => (eig_pos (pd_sand hat (pd_rpow hv t)) i).le) fun i _ =>
          eig_mono (pd_sand hat (pd_rpow hv t)).isHermitian hE.isHermitian e1 i
    _ ≤ _ := by
      apply comb (g := fun _ => c ^ t) (eig_pos hE) (fun _ => hct)
      · intro i _
        have := eig_mono (pd_smul Matrix.PosDef.one hct).isHermitian hE.isHermitian e2 i
        rwa [eig_smul Matrix.PosDef.one hct, eig_one, mul_one] at this
      · rw [← det_eig hE.isHermitian]
        change rdet _ ≤ _
        rw [rdet_sand hat (pd_rpow hZ t), rdet_rpow ha h0, rdet_rpow hZ h0, rdet_sand ha.inv hL,
          rdet_inv ha, ← Real.mul_rpow (rdet_pos ha).le
            (mul_pos (inv_pos.2 (rdet_pos ha)) (rdet_pos hL)).le,
          mul_inv_cancel_left₀ (rdet_pos ha).ne', hdet,
          Real.mul_rpow (top_pos hW k).le (Finset.prod_nonneg fun _ _ => hc.le),
          Real.finsetProd_rpow _ _ fun _ _ => hc.le]

lemma abel : ∀ (m : ℕ) (c d : Fin m → ℝ), Antitone c →
    (∀ k ≤ m, 0 ≤ ∑ i with i.val < k, d i) → ∀ e : ℝ, 0 ≤ e → (∀ i, e ≤ c i) →
    e * ∑ i, d i ≤ ∑ i, c i * d i
  | 0, c, d, _, _, e, _, _ => by simp
  | m + 1, c, d, hc, hd, e, he, hec => by
    have hd' : ∀ k ≤ m, 0 ≤ ∑ i : Fin m with i.val < k, d i.castSucc := fun k hk => by
      have := hd k (by omega)
      rw [Finset.sum_filter, Fin.sum_univ_castSucc] at this
      rw [Finset.sum_filter]
      simpa [show ¬ m < k by omega] using this
    have ih := abel m (fun i => c i.castSucc) (fun i => d i.castSucc)
      (fun i j hij => hc (Fin.castSucc_le_castSucc_iff.2 hij)) hd' (c (Fin.last m))
      (he.trans (hec _)) fun i => hc (Fin.le_last _)
    have hS := hd (m + 1) le_rfl
    rw [Finset.filter_true_of_mem fun i _ => i.isLt, Fin.sum_univ_castSucc] at hS
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    nlinarith [mul_le_mul_of_nonneg_right (hec (Fin.last m)) hS]

/-- Weak log-majorization gives inequality of sums of powers. -/
lemma sum_pow_le {x y : Fin m → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hxa : Antitone x)
    (h : ∀ k ≤ m, ∏ i with i.val < k, x i ≤ ∏ i with i.val < k, y i) {q : ℝ} (hq : 0 ≤ q) :
    ∑ i, x i ^ q ≤ ∑ i, y i ^ q := by
  have h1 := abel m (fun i => x i ^ q) (fun i => Real.log (y i) - Real.log (x i))
    (fun i j hij => Real.rpow_le_rpow (hx j).le (hxa hij) hq)
    (fun k hk => by
      rw [Finset.sum_sub_distrib, ← Real.log_prod fun i _ => (hy i).ne',
        ← Real.log_prod fun i _ => (hx i).ne']
      exact sub_nonneg.2 (Real.log_le_log (Finset.prod_pos fun i _ => hx i) (h k hk)))
    0 le_rfl fun i => (Real.rpow_pos_of_pos (hx i) q).le
  rw [zero_mul] at h1
  have h2 : ∀ i, x i ^ q + q * (x i ^ q * (Real.log (y i) - Real.log (x i))) ≤ y i ^ q := by
    intro i
    have e : y i ^ q = x i ^ q * Real.exp (q * (Real.log (y i) - Real.log (x i))) := by
      rw [Real.rpow_def_of_pos (hx i), Real.rpow_def_of_pos (hy i), ← Real.exp_add]
      congr 1; ring
    rw [e]
    nlinarith [Real.add_one_le_exp (q * (Real.log (y i) - Real.log (x i))),
      Real.rpow_pos_of_pos (hx i) q]
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h3
  nlinarith [mul_nonneg hq h1]

/-- Araki-Lieb-Thirring for sums of powers of eigenvalues. -/
theorem alt_sum (ha : a.PosDef) (hv : v.PosDef) {t q : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hq : 0 ≤ q) :
    ∑ i, eigDown (sand (a ^ t) (v ^ t)) i ^ q ≤ ∑ i, eigDown (sand a v) i ^ (t * q) := by
  have hW := pd_sand ha hv
  have := sum_pow_le (x := eigDown (sand (a ^ t) (v ^ t))) (y := fun i => eigDown (sand a v) i ^ t)
    (eig_pos (pd_sand (pd_rpow ha t) (pd_rpow hv t)))
    (fun i => Real.rpow_pos_of_pos (eig_pos hW i) t) (eig_anti _)
    (fun k hk => by
      have := alt ha hv h0 h1 hk
      rwa [top, top, ← Real.finsetProd_rpow _ _ fun i _ => (eig_pos hW i).le] at this) hq
  refine this.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [← Real.rpow_mul (eig_pos hW i).le]

end LPMEAN
