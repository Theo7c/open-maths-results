/- PORT to Lean 4.34.1 of `B301Sharp/RowStep.lean` from the public package `lean-sharp-rate` of
`mo-485413-large-power` (Lean 4.33.1; AI-assisted, Apache-2.0, see README). Cut down to what step M3
needs; proofs changed only where Mathlib changed. -/
/- Bridge A7, analytic core: adding one Gaussian row changes the Wishart weight for `k` rows
into the Wishart weight for `k + 1` rows. -/
import B301Sharp.RankOne
import B301Sharp.DaConst

open MeasureTheory Set Finset Matrix
open scoped ENNReal BigOperators

namespace B301Sharp

variable {k : ℕ}

/-- The old eigenvalues together with the eigenvalue `0`. -/
def zcons (a : Fin k → ℝ) : Fin (k + 1) → ℝ := Fin.cons 0 a

/-- Increasing positive vectors. -/
def ordPos (k : ℕ) : Set (Fin k → ℝ) := {a | StrictMono a ∧ ∀ i, 0 < a i}

/-- The unnormalised Wishart weight. -/
noncomputable def wishW (p : ℝ) (a : Fin k → ℝ) : ℝ :=
  (∏ i, a i) ^ p * Real.exp (-(∑ i, a i) / 2) * |(vandermonde a).det|

/-- The unnormalised density of the weights `(|kernel part|², g_1², …, g_k²)`. -/
noncomputable def rowW (p : ℝ) (y : Fin (k + 1) → ℝ) : ℝ :=
  y 0 ^ (p - 1 / 2) * Real.exp (-(∑ i, y i) / 2) * ∏ i : Fin k, (√(y i.succ))⁻¹

lemma zcons_strictMono {a : Fin k → ℝ} (ha : a ∈ ordPos k) : StrictMono (zcons a) := by
  intro i j hij
  refine Fin.cases (motive := fun i => i < j → zcons a i < zcons a j) ?_ (fun i => ?_) i hij
  · refine Fin.cases (fun h => absurd h (lt_irrefl _)) (fun j _ => ?_) j
    exact ha.2 j
  · refine Fin.cases (fun h => absurd h (Fin.not_lt_zero _)) (fun j h => ?_) j
    exact ha.1 (Fin.succ_lt_succ_iff.1 h)

lemma det_zcons (a : Fin k → ℝ) :
    (vandermonde (zcons a)).det = (∏ i, a i) * (vandermonde a).det := by
  rw [det_vandermonde, det_vandermonde, Fin.prod_univ_succ, Fin.prod_Ioi_zero]
  simp only [Fin.prod_Ioi_succ, zcons, Fin.cons_zero, Fin.cons_succ, sub_zero]

/-- The weights add up to the change of the trace. -/
lemma sum_secMap {n : ℕ} {c : Fin n → ℝ} (hc : StrictMono c) {x : Fin n → ℝ}
    (hx : x ∈ interlace c) : ∑ i, secMap (secC c) c x i = ∑ i, x i - ∑ i, c i := by
  have h1 := charpoly_rank_one hc.injective (fun i => √(secMap (secC c) c x i)) x
    fun i => (Real.sq_sqrt (secMap_pos hc hx i).le).symm
  have h2 := Matrix.trace_eq_neg_charpoly_nextCoeff
    (Matrix.diagonal c + vecMulVec (fun i => √(secMap (secC c) c x i))
      fun i => √(secMap (secC c) c x i))
  rw [h1, Polynomial.prod_X_sub_C_nextCoeff, neg_neg, Matrix.trace_add, Matrix.trace_diagonal]
    at h2
  have h3 : (vecMulVec (fun i => √(secMap (secC c) c x i))
      fun i => √(secMap (secC c) c x i)).trace = ∑ i, secMap (secC c) c x i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply]
    exact Finset.sum_congr rfl fun i _ => Real.mul_self_sqrt (secMap_pos hc hx i).le
  rw [h3] at h2
  linarith

/-- The product of all weights. -/
lemma prod_secMap {n : ℕ} {c : Fin n → ℝ} (hc : StrictMono c) {x : Fin n → ℝ}
    (hx : x ∈ interlace c) : ∏ i, secMap (secC c) c x i =
      (∏ i, ∏ j, |x j - c i|) / |(vandermonde c).det| ^ 2 := by
  have h4 : ∏ i, secMap (secC c) c x i = |∏ i, secMap (secC c) c x i| :=
    (abs_of_pos (Finset.prod_pos fun i _ => secMap_pos hc hx i)).symm
  have h5 : ∀ i, |secMap (secC c) c x i| =
      (∏ j ∈ univ.erase i, |c j - c i|)⁻¹ * ∏ j, |x j - c i| := by
    intro i
    rw [secMap, secC, abs_mul, abs_inv, Finset.abs_prod, Finset.abs_prod]
  rw [h4, Finset.abs_prod, Finset.prod_congr rfl fun i _ => h5 i, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib, prod_off_diag]
  ring

/-- The weight of the kernel. -/
lemma secMap_zcons_zero (a : Fin k → ℝ) (x : Fin (k + 1) → ℝ) :
    secMap (secC (zcons a)) (zcons a) x 0 = (∏ j, x j) / ∏ i, a i := by
  have h1 : ∏ j ∈ univ.erase (0 : Fin (k + 1)), (zcons a j - zcons a 0) = ∏ i, a i := by
    rw [Fin.univ_succ, Finset.erase_cons, Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    change a i - 0 = a i
    exact sub_zero _
  rw [secMap, secC, h1]
  change (∏ i, a i)⁻¹ * ∏ j, (x j - 0) = _
  simp only [sub_zero]
  rw [div_eq_mul_inv, mul_comm]

/-- The real-number bookkeeping: all powers of `A = ∏ a` cancel. -/
lemma row_bookkeeping {A X D V R p Sa Sx : ℝ} (hA : 0 < A) (hX : 0 < X) (hD : 0 < D) (hR : 0 < R) :
    A ^ p * Real.exp (-Sa / 2) * D * (V / (A * D) *
      ((X / A) ^ (p - 1 / 2) * Real.exp (-(Sx - Sa) / 2) * (√(R / (A * D ^ 2)))⁻¹)) =
    X ^ (p - 1 / 2) * Real.exp (-Sx / 2) * V * (D * (√R)⁻¹) := by
  have h1 : A ^ p = A ^ (p - 1 / 2) * √A := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hA]
    congr 1
    ring
  have h2 : √(R / (A * D ^ 2)) = √R / (√A * D) := by
    rw [Real.sqrt_div hR.le, Real.sqrt_mul hA.le, Real.sqrt_sq hD.le]
  have h3 : Real.exp (-Sx / 2) = Real.exp (-Sa / 2) * Real.exp (-(Sx - Sa) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h4 : 0 < A ^ (p - 1 / 2) := Real.rpow_pos_of_pos hA _
  have h5 : 0 < √A := Real.sqrt_pos.2 hA
  have h6 : 0 < √R := Real.sqrt_pos.2 hR
  have h7 : √A ^ 2 = A := Real.sq_sqrt hA.le
  rw [h1, h2, h3, Real.div_rpow hX.le hA.le]
  field_simp
  rw [h7]
  ring

/-- The pointwise identity. -/
lemma row_pointwise (p : ℝ) {a : Fin k → ℝ} (ha : a ∈ ordPos k) {x : Fin (k + 1) → ℝ}
    (hx : x ∈ interlace (zcons a)) :
    wishW p a * (|(vandermonde x).det| / |(vandermonde (zcons a)).det| *
        rowW p (secMap (secC (zcons a)) (zcons a) x)) =
      wishW (p - 1 / 2) x * (|(vandermonde a).det| * ∏ i, ∏ j, (√|x j - a i|)⁻¹) := by
  have hc := zcons_strictMono ha
  have hA : 0 < ∏ i, a i := Finset.prod_pos fun i _ => ha.2 i
  have hx0 : ∀ j, 0 < x j := fun j =>
    lt_of_le_of_lt (hc.monotone (Fin.zero_le j)) (hx.1 j)
  have hX : 0 < ∏ j, x j := Finset.prod_pos fun j _ => hx0 j
  have hD : 0 < |(vandermonde a).det| := abs_pos.2 (det_vandermonde_ne_zero_iff.2 ha.1.injective)
  have hy0 := secMap_pos hc hx
  have hdet : |(vandermonde (zcons a)).det| = (∏ i, a i) * |(vandermonde a).det| := by
    rw [det_zcons, abs_mul, abs_of_pos hA]
  have hR0 : 0 ≤ ∏ i, ∏ j, |x j - a i| :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => abs_nonneg _
  have h1 : ∏ i : Fin k, secMap (secC (zcons a)) (zcons a) x i.succ =
      (∏ i, ∏ j, |x j - a i|) / ((∏ i, a i) * |(vandermonde a).det| ^ 2) := by
    have h2 := prod_secMap hc hx
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ (fun i => ∏ j, |x j - zcons a i|),
      secMap_zcons_zero, hdet] at h2
    have h3 : ∏ j, |x j - zcons a 0| = ∏ j, x j :=
      Finset.prod_congr rfl fun j _ => by
        change |x j - 0| = x j
        rw [sub_zero, abs_of_pos (hx0 j)]
    have h4 : ∀ i : Fin k, zcons a i.succ = a i := fun i => rfl
    rw [h3] at h2
    simp only [h4] at h2
    have h5 : (∏ j, x j) / (∏ i, a i) ≠ 0 := (div_pos hX hA).ne'
    apply mul_left_cancel₀ h5
    rw [h2]
    field_simp
  have hR : 0 < ∏ i, ∏ j, |x j - a i| := by
    refine lt_of_le_of_ne hR0 fun h => ?_
    rw [← h, zero_div] at h1
    exact (Finset.prod_pos fun (i : Fin k) _ => hy0 i.succ).ne' h1
  have h2 : ∏ i, ∏ j, (√|x j - a i|)⁻¹ = (√(∏ i, ∏ j, |x j - a i|))⁻¹ := by
    rw [Finset.prod_congr rfl fun i _ => prod_inv_sqrt univ _ fun j _ => abs_nonneg _]
    exact prod_inv_sqrt univ _ fun i _ => Finset.prod_nonneg fun j _ => abs_nonneg _
  have h3 : ∑ i, zcons a i = ∑ i, a i := by
    rw [Fin.sum_univ_succ]
    change 0 + ∑ i, a i = _
    exact zero_add _
  rw [rowW, sum_secMap hc hx, h3, prod_inv_sqrt univ _ fun i _ => (hy0 _).le, h1,
    secMap_zcons_zero, h2, hdet]
  exact row_bookkeeping hA hX hD hR

/-- The region, described from either side. -/
lemma region_iff (a : Fin k → ℝ) (x : Fin (k + 1) → ℝ) :
    (a ∈ ordPos k ∧ x ∈ interlace (zcons a)) ↔ (x ∈ ordPos (k + 1) ∧ a ∈ between x) := by
  constructor
  · rintro ⟨ha, hx⟩
    refine ⟨⟨strictMono_of_interlace hx, fun j =>
      lt_of_le_of_lt ((zcons_strictMono ha).monotone (Fin.zero_le j)) (hx.1 j)⟩, fun i => ?_⟩
    exact ⟨hx.2 i.castSucc i.succ Fin.castSucc_lt_succ, hx.1 i.succ⟩
  · rintro ⟨hx, ha⟩
    have ha' : a ∈ ordPos k := by
      refine ⟨fun i j hij => ?_, fun i => (hx.2 _).trans (ha i).1⟩
      have h1 : i.succ ≤ j.castSucc := by
        rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
        exact hij
      exact ((ha i).2.trans_le (hx.1.monotone h1)).trans (ha j).1
    refine ⟨ha', fun i => ?_, fun i j hij => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact hx.2 0
      · exact (ha i).2
    · obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hij)
      have h1 : i ≤ l.castSucc := by
        rw [Fin.lt_def, Fin.val_succ] at hij
        rw [Fin.le_def, Fin.val_castSucc]
        omega
      exact (hx.1.monotone h1).trans_lt (ha l).1

lemma measurableSet_ordPos (k : ℕ) : MeasurableSet (ordPos k) := by
  have h : ordPos k = (⋂ i, ⋂ j, ⋂ (_ : i < j), {a | a i < a j}) ∩ ⋂ i, {a | 0 < a i} := by
    ext a
    simp [ordPos, StrictMono]
  rw [h]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => ?_) (MeasurableSet.iInter fun i => ?_)
  · exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  · exact measurableSet_lt measurable_const (measurable_pi_apply i)

lemma measurableSet_between (x : Fin (k + 1) → ℝ) : MeasurableSet (between x) := by
  have h : between x = ⋂ i, ({a | x i.castSucc < a i} ∩ {a | a i < x i.succ}) := by
    ext a
    simp [between]
  rw [h]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
      (measurableSet_lt (measurable_pi_apply i) measurable_const)

lemma measurableSet_region (k : ℕ) :
    MeasurableSet {q : (Fin k → ℝ) × (Fin (k + 1) → ℝ) | q.2 ∈ ordPos (k + 1) ∧ q.1 ∈ between q.2} := by
  have h : {q : (Fin k → ℝ) × (Fin (k + 1) → ℝ) | q.2 ∈ ordPos (k + 1) ∧ q.1 ∈ between q.2} =
      {q : (Fin k → ℝ) × (Fin (k + 1) → ℝ) | q.2 ∈ ordPos (k + 1)} ∩
        ⋂ i : Fin k, ({q : (Fin k → ℝ) × (Fin (k + 1) → ℝ) | q.2 (Fin.castSucc i) < q.1 i} ∩
          {q : (Fin k → ℝ) × (Fin (k + 1) → ℝ) | q.1 i < q.2 (Fin.succ i)}) := by
    ext q
    constructor
    · intro hq
      exact ⟨hq.1, Set.mem_iInter.2 fun i => ⟨(hq.2 i).1, (hq.2 i).2⟩⟩
    · intro hq
      exact ⟨hq.1, fun i => ⟨(Set.mem_iInter.1 hq.2 i).1, (Set.mem_iInter.1 hq.2 i).2⟩⟩
  have hf : ∀ i : Fin k, Measurable fun q : (Fin k → ℝ) × (Fin (k + 1) → ℝ) => q.1 i :=
    fun i => (measurable_pi_apply i).comp measurable_fst
  have hs : ∀ j : Fin (k + 1), Measurable fun q : (Fin k → ℝ) × (Fin (k + 1) → ℝ) => q.2 j :=
    fun j => (measurable_pi_apply j).comp measurable_snd
  have h0 : MeasurableSet {q : (Fin k → ℝ) × (Fin (k + 1) → ℝ) | q.2 ∈ ordPos (k + 1)} :=
    measurable_snd (measurableSet_ordPos (k + 1))
  rw [h]
  exact h0.inter (MeasurableSet.iInter fun i =>
    (measurableSet_lt (hs (Fin.castSucc i)) (hf i)).inter
      (measurableSet_lt (hf i) (hs (Fin.succ i))))

lemma measurable_absdet (n : ℕ) : Measurable fun a : Fin n → ℝ => |(vandermonde a).det| := by
  simp only [det_vandermonde]
  fun_prop

/-- **Adding one row.** Up to the constant `daConst k`, the weight with exponent `p` for `k`
eigenvalues becomes the weight with exponent `p - 1/2` for `k + 1` eigenvalues. -/
theorem row_step (p : ℝ) {F : (Fin (k + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ a in ordPos k, ENNReal.ofReal (wishW p a) * ∫⁻ x in interlace (zcons a),
        ENNReal.ofReal (|(vandermonde x).det| / |(vandermonde (zcons a)).det|) *
          (ENNReal.ofReal (rowW p (secMap (secC (zcons a)) (zcons a) x)) * F x) =
      daConst k * ∫⁻ x in ordPos (k + 1), ENNReal.ofReal (wishW (p - 1 / 2) x) * F x := by
  classical
  let T : Set ((Fin k → ℝ) × (Fin (k + 1) → ℝ)) :=
    {q | q.2 ∈ ordPos (k + 1) ∧ q.1 ∈ between q.2}
  let K : (Fin k → ℝ) × (Fin (k + 1) → ℝ) → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (wishW (p - 1 / 2) q.2) * F q.2 *
      ENNReal.ofReal (|(vandermonde q.1).det| * ∏ i, ∏ j, (√|q.2 j - q.1 i|)⁻¹)
  have hW : Measurable fun x : Fin (k + 1) → ℝ => wishW (p - 1 / 2) x := by
    unfold wishW
    exact Measurable.mul (by fun_prop) (measurable_absdet _)
  have hK : Measurable K := by
    refine Measurable.mul (Measurable.mul (hW.comp measurable_snd).ennreal_ofReal
      (hF.comp measurable_snd)) (Measurable.ennreal_ofReal (Measurable.mul
        ((measurable_absdet k).comp measurable_fst) ?_))
    fun_prop
  have hT : MeasurableSet T := measurableSet_region k
  have hw0 : ∀ (n : ℕ) (q : ℝ) (a : Fin n → ℝ), a ∈ ordPos n → 0 ≤ wishW q a := fun n q a ha =>
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (ha.2 i).le) _)
      (Real.exp_pos _).le) (abs_nonneg _)
  have hL : ∀ a, (ordPos k).indicator (fun a => ENNReal.ofReal (wishW p a) *
      ∫⁻ x in interlace (zcons a),
        ENNReal.ofReal (|(vandermonde x).det| / |(vandermonde (zcons a)).det|) *
          (ENNReal.ofReal (rowW p (secMap (secC (zcons a)) (zcons a) x)) * F x)) a =
      ∫⁻ x, T.indicator K (a, x) := by
    intro a
    by_cases ha : a ∈ ordPos k
    · rw [Set.indicator_of_mem ha, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_indicator (measurableSet_interlace _)]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ interlace (zcons a)
      · have hm : (a, x) ∈ T := (region_iff a x).1 ⟨ha, hx⟩
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hm]
        change _ = ENNReal.ofReal (wishW (p - 1 / 2) x) * F x * ENNReal.ofReal _
        rw [mul_right_comm, ← ENNReal.ofReal_mul (hw0 _ _ x hm.1), ← row_pointwise p ha hx,
          ENNReal.ofReal_mul (hw0 _ _ a ha), ENNReal.ofReal_mul (by positivity)]
        ring
      · have hm : (a, x) ∉ T := fun h => hx ((region_iff a x).2 h).2
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hm]
    · rw [Set.indicator_of_notMem ha]
      have h0 : ∀ x : Fin (k + 1) → ℝ, T.indicator K (a, x) = 0 := fun x =>
        Set.indicator_of_notMem (fun h : (a, x) ∈ T => ha ((region_iff a x).2 h).1) K
      rw [lintegral_congr h0, lintegral_zero]
  have hR : ∀ x, ∫⁻ a, T.indicator K (a, x) = (ordPos (k + 1)).indicator
      (fun x => ENNReal.ofReal (wishW (p - 1 / 2) x) * F x * daConst k) x := by
    intro x
    by_cases hx : x ∈ ordPos (k + 1)
    · have hm0 : Measurable fun a : Fin k → ℝ => ∏ i, ∏ j, (√|x j - a i|)⁻¹ := by fun_prop
      have hm1 : Measurable fun a : Fin k → ℝ =>
          ENNReal.ofReal (|(vandermonde a).det| * ∏ i, ∏ j, (√|x j - a i|)⁻¹) :=
        ((measurable_absdet k).mul hm0).ennreal_ofReal
      have hpull : ∫⁻ a in between x, ENNReal.ofReal (wishW (p - 1 / 2) x) * F x *
            ENNReal.ofReal (|(vandermonde a).det| * ∏ i, ∏ j, (√|x j - a i|)⁻¹) =
          ENNReal.ofReal (wishW (p - 1 / 2) x) * F x * daConst k :=
        (lintegral_const_mul (ENNReal.ofReal (wishW (p - 1 / 2) x) * F x) hm1).trans
          (congrArg (fun q : ℝ≥0∞ => ENNReal.ofReal (wishW (p - 1 / 2) x) * F x * q)
            (dixon_anderson hx.1))
      rw [Set.indicator_of_mem hx]
      let g : (Fin k → ℝ) → ℝ≥0∞ := fun a =>
        ENNReal.ofReal (wishW (p - 1 / 2) x) * F x *
          ENNReal.ofReal (|(vandermonde a).det| * ∏ i, ∏ j, (√|x j - a i|)⁻¹)
      have hKg : ∀ a : Fin k → ℝ, K (a, x) = g a := fun _ => rfl
      refine Eq.trans ?_ ((lintegral_indicator (measurableSet_between x) g).trans hpull)
      refine lintegral_congr fun a => ?_
      by_cases ha : a ∈ between x
      · have hm : (a, x) ∈ T := ⟨hx, ha⟩
        have h1 : T.indicator K (a, x) = K (a, x) := Set.indicator_of_mem hm K
        have h2 : (between x).indicator g a = g a := Set.indicator_of_mem ha g
        exact h1.trans ((hKg a).trans h2.symm)
      · have hm : (a, x) ∉ T := fun h => ha h.2
        have h1 : T.indicator K (a, x) = 0 := Set.indicator_of_notMem hm K
        have h2 : (between x).indicator g a = 0 := Set.indicator_of_notMem ha g
        exact h1.trans h2.symm
    · rw [Set.indicator_of_notMem hx]
      have h0 : ∀ a : Fin k → ℝ, T.indicator K (a, x) = 0 := fun a =>
        Set.indicator_of_notMem (fun h : (a, x) ∈ T => hx h.1) K
      rw [lintegral_congr h0, lintegral_zero]
  have hTK : Measurable (Function.uncurry fun a x => T.indicator K (a, x)) := hK.indicator hT
  rw [← lintegral_indicator (measurableSet_ordPos k), lintegral_congr hL,
    lintegral_lintegral_swap hTK.aemeasurable, lintegral_congr hR,
    lintegral_indicator (measurableSet_ordPos _), lintegral_mul_const' _ _ (daConst_ne_top k),
    mul_comm]

end B301Sharp

#print axioms B301Sharp.row_step
