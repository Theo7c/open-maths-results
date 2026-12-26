/- The base point: vectors `x` in dimension `m+1` for which the `m` roots of the reduced pencil
are real, nonzero and have pairwise distinct absolute values. This is the paper's "example with
pairwise distinct moduli". Induction: add a nearly orthogonal vector. -/
import B301Angle.Pencil

open Polynomial Matrix Filter Topology Set

namespace B301Angle

/-- Simple zeros with distinct absolute values persist under a continuous change. -/
lemma roots_persist {n : ℕ} {P : ℝ[X]} (hP : P ≠ 0) (hdeg : P.natDegree ≤ n) {F : Fin n → ℝ}
    (hF : Function.Injective fun i => |F i|) (hr : ∀ i, P.eval (F i) = 0) {h : ℝ → ℝ → ℝ}
    (hc1 : ∀ y, Continuous fun ε => h ε y) (hc2 : ∀ ε, Continuous (h ε))
    (h0 : ∀ y, h 0 y = P.eval y) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∃ F' : Fin n → ℝ, Function.Injective (fun i => |F' i|) ∧
      ∀ i, h ε (F' i) = 0 := by
  have hFi : Function.Injective F := fun i j hij => hF (by simp only [hij])
  have hsign : ∀ i, ∀ᶠ s in 𝓝[>] (0 : ℝ), P.eval (F i - s) * P.eval (F i + s) < 0 := by
    intro i
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 (hr i : P.IsRoot (F i))
    have hq0 : q ≠ 0 := by rintro rfl; exact hP (by simpa using hq)
    have hqd : q.natDegree < n := by
      have := natDegree_mul (X_sub_C_ne_zero (F i)) hq0
      rw [← hq, natDegree_X_sub_C] at this
      omega
    have hqi : q.eval (F i) ≠ 0 := by
      intro hzero
      refine hq0 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero q hFi (fun j => ?_)
        (by simpa using hqd))
      by_cases hj : j = i
      · rw [hj, hzero]
      · have h1 := hr j
        rw [hq, eval_mul, eval_sub, eval_X, eval_C] at h1
        exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 fun he => hj (hFi he))
    have hcont : Continuous fun s : ℝ => q.eval (F i - s) * q.eval (F i + s) := by fun_prop
    have hpos : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < q.eval (F i - s) * q.eval (F i + s) := by
      refine hcont.continuousAt.eventually (lt_mem_nhds ?_)
      simpa using mul_self_pos.2 hqi
    filter_upwards [hpos.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hs0
    have hs0' : 0 < s := hs0
    rw [hq]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    have : (F i - s - F i) * q.eval (F i - s) * ((F i + s - F i) * q.eval (F i + s)) =
        -(s ^ 2 * (q.eval (F i - s) * q.eval (F i + s))) := by ring
    rw [this, neg_lt_zero]
    positivity
  have hsep : ∀ i j, i ≠ j → ∀ᶠ s in 𝓝[>] (0 : ℝ), 2 * s < |(|F i| - |F j|)| := by
    intro i j hij
    have hcont : Continuous fun s : ℝ => 2 * s := by fun_prop
    refine (hcont.continuousAt.eventually (gt_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
    change 2 * (0 : ℝ) < _
    rw [mul_zero]
    exact abs_pos.2 (sub_ne_zero.2 fun he => hij (hF he))
  have hsep' : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → 2 * s < |(|F i| - |F j|)| :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases hij : i = j
      · exact Eventually.of_forall fun s hne => absurd hij hne
      · exact (hsep i j hij).mono fun s hs _ => hs
  obtain ⟨s, ⟨hs1, hs2⟩, hs0⟩ :=
    (((eventually_all.2 hsign).and hsep').and self_mem_nhdsWithin).exists
  have hs0' : 0 < s := hs0
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i, h ε (F i - s) * h ε (F i + s) < 0 := by
    refine eventually_all.2 fun i => ?_
    refine ((hc1 _).mul (hc1 _)).continuousAt.eventually (gt_mem_nhds ?_)
    change h 0 _ * h 0 _ < 0
    rw [h0, h0]
    exact hs1 i
  filter_upwards [hev] with ε hε
  have hroot : ∀ i, ∃ y, |y - F i| ≤ s ∧ h ε y = 0 := by
    intro i
    have h1 := intermediate_value_uIcc (a := F i - s) (b := F i + s) (hc2 ε).continuousOn
    have h2 : (0 : ℝ) ∈ uIcc (h ε (F i - s)) (h ε (F i + s)) := by
      rw [mem_uIcc]
      rcases mul_neg_iff.1 (hε i) with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inr ⟨hb.le, ha.le⟩
      · exact Or.inl ⟨ha.le, hb.le⟩
    obtain ⟨y, hy, hy0⟩ := h1 h2
    rw [uIcc_of_le (by linarith)] at hy
    exact ⟨y, abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩, hy0⟩
  choose F' hF1 hF2 using hroot
  refine ⟨F', fun i j hij => ?_, hF2⟩
  by_contra hne
  have h1 := hs2 i j hne
  have hij' : |F' i| = |F' j| := hij
  have h2 := abs_le.1 ((abs_abs_sub_abs_le (F' i) (F i)).trans (hF1 i))
  have h3 := abs_le.1 ((abs_abs_sub_abs_le (F' j) (F j)).trans (hF1 j))
  refine absurd h1 (not_lt.2 (abs_le.2 ⟨?_, ?_⟩)) <;> linarith [h2.1, h2.2, h3.1, h3.2]

/-- Add the vector `ε u + e_last`. -/
def extM {m : ℕ} (x : Fin (m + 1) → Fin (m + 1) → ℝ) (u : Fin (m + 1) → ℝ) (ε : ℝ) :
    Fin (m + 2) → Fin (m + 2) → ℝ :=
  Fin.snoc (α := fun _ => Fin (m + 2) → ℝ) (fun i => Fin.snoc (α := fun _ => ℝ) (x i) 0)
    (Fin.snoc (α := fun _ => ℝ) (fun j => ε * u j) 1)

section Ext
variable {m : ℕ} (x : Fin (m + 1) → Fin (m + 1) → ℝ) (u : Fin (m + 1) → ℝ) (ε : ℝ)

@[simp] lemma extM_cc (i j) : extM x u ε (Fin.castSucc i) (Fin.castSucc j) = x i j := by
  simp [extM]
@[simp] lemma extM_cl (i) : extM x u ε (Fin.castSucc i) (Fin.last _) = 0 := by simp [extM]
@[simp] lemma extM_lc (j) : extM x u ε (Fin.last _) (Fin.castSucc j) = ε * u j := by simp [extM]
@[simp] lemma extM_ll : extM x u ε (Fin.last _) (Fin.last _) = 1 := by simp [extM]

lemma gr_cc (i j) : gr (extM x u ε) (Fin.castSucc i) (Fin.castSucc j) = gr x i j := by
  simp [gr, Fin.sum_univ_castSucc]

variable (hu : ∀ i, ∑ k, x i k * u k = 1)
include hu

lemma gr_cl (i) : gr (extM x u ε) (Fin.castSucc i) (Fin.last _) = ε := by
  have : ∑ k, x i k * (ε * u k) = ε * ∑ k, x i k * u k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  simp only [gr, Matrix.of_apply]
  rw [Fin.sum_univ_castSucc]
  simp only [extM_cc, extM_lc, extM_cl, zero_mul, add_zero]
  rw [this, hu, mul_one]

lemma gr_lc (j) : gr (extM x u ε) (Fin.last _) (Fin.castSucc j) = ε := by
  refine Eq.trans ?_ (gr_cl x u ε hu j)
  simp only [gr, Matrix.of_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma redDet_ext_zero (z : ℝ) : redDet (gr (extM x u 0)) z = z * redDet (gr x) z := by
  rw [← det_pen, redDet, Matrix.det_succ_column _ (Fin.last (m + 1)),
    Finset.sum_eq_single (Fin.last (m + 1))]
  · have h1 : redMat (gr (extM x u 0)) z (Fin.last (m + 1)) (Fin.last (m + 1)) = 1 := by
      simp [redMat, gr, Fin.sum_univ_castSucc]
    have h2 : (redMat (gr (extM x u 0)) z).submatrix (Fin.last (m + 1)).succAbove
        (Fin.last (m + 1)).succAbove = pen (gr x) z := by
      ext i j
      simp [redMat, pen, Fin.succAbove_last, gr_cc, Fin.castSucc_ne_last]
    rw [h1, h2, Even.neg_one_pow ⟨_, rfl⟩]
    ring
  · intro i _ hi
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hi
    have : redMat (gr (extM x u 0)) z i.castSucc (Fin.last (m + 1)) = 0 := by
      simp [redMat, gr_cl x u 0 hu]
    rw [this]
    ring
  · simp
end Ext

lemma det_extM {m : ℕ} (x : Fin (m + 1) → Fin (m + 1) → ℝ) (u : Fin (m + 1) → ℝ) (ε : ℝ)
    (hx : (Matrix.of x).det ≠ 0) : (Matrix.of (extM x u ε)).det ≠ 0 := by
  rw [Matrix.det_succ_column _ (Fin.last (m + 1)), Finset.sum_eq_single (Fin.last (m + 1))]
  · have h2 : (Matrix.of (extM x u ε)).submatrix (Fin.last (m + 1)).succAbove
        (Fin.last (m + 1)).succAbove = Matrix.of x := by
      ext i j
      simp [Fin.succAbove_last]
    rw [h2, Even.neg_one_pow ⟨_, rfl⟩]
    simpa using hx
  · intro i _ hi
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hi
    simp
  · simp

lemma continuous_redDet_ext {m : ℕ} (x : Fin (m + 1) → Fin (m + 1) → ℝ) (u : Fin (m + 1) → ℝ)
    (z : ℝ) : Continuous fun ε => redDet (gr (extM x u ε)) z := by
  have hent : ∀ i j, Continuous fun ε => extM x u ε i j := by
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;>
      simp only [extM_cc, extM_cl, extM_lc, extM_ll] <;> fun_prop
  have hgr : ∀ i j, Continuous fun ε => gr (extM x u ε) i j := by
    intro i j
    simp only [gr, Matrix.of_apply]
    exact continuous_finsetSum _ fun k _ => (hent i k).mul (hent j k)
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  simp only [redMat, Matrix.of_apply]
  split_ifs
  · exact continuous_const.mul (hgr i j)
  · exact hgr i j

/-- **The base point.** -/
theorem exists_base (m : ℕ) : ∃ x : Fin (m + 1) → Fin (m + 1) → ℝ,
    (Matrix.of x).det ≠ 0 ∧ (∀ i : Fin m, gr x i.castSucc i.succ ≠ 0) ∧
    gr x (Fin.last m) 0 ≠ 0 ∧ ∃ f : Fin m → ℝ, Function.Injective (fun i => |f i|) ∧
      ∀ i, redDet (gr x) (f i) = 0 := by
  induction m with
  | zero =>
    refine ⟨fun _ _ => 1, by simp, fun i => i.elim0, by simp [gr], fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨x, hdet, hsup, hlast, f, hf, hfr⟩ := ih
    have hred0 := redDet_zero_ne _ hsup hlast
    obtain ⟨u, hu⟩ : ∃ u : Fin (m + 1) → ℝ, ∀ i, ∑ k, x i k * u k = 1 := by
      refine ⟨(Matrix.of x)⁻¹ *ᵥ fun _ => 1, fun i => ?_⟩
      have h : Matrix.of x *ᵥ ((Matrix.of x)⁻¹ *ᵥ fun _ => (1 : ℝ)) = fun _ => 1 := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
          Matrix.one_mulVec]
      exact congrFun h i
    set P : ℝ[X] := X * redComp (gr x) 1 with hP
    have hPe : ∀ y, P.eval y = y * redDet (gr x) y := fun y => by
      rw [hP, eval_mul, eval_X, eval_redComp, one_mul]
    have hr0 : redComp (gr x) 1 ≠ 0 := by
      intro h
      have := eval_redComp (gr x) 1 0
      rw [h, eval_zero, one_mul] at this
      exact hred0 this.symm
    have hf0 : ∀ i, f i ≠ 0 := fun i h => hred0 (by
      have h1 := hfr i
      rwa [h] at h1)
    have hFinj : Function.Injective fun i => |(Fin.cons 0 f : Fin (m + 1) → ℝ) i| := by
      have : (fun i => |(Fin.cons 0 f : Fin (m + 1) → ℝ) i|) = Fin.cons 0 fun i => |f i| := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      rw [this]
      exact Fin.cons_injective_iff.2 ⟨by rintro ⟨i, hi⟩; exact hf0 i (abs_eq_zero.1 hi), hf⟩
    have hev := roots_persist (P := P) (n := m + 1) (F := Fin.cons 0 f)
      (h := fun ε y => redDet (gr (extM x u ε)) y) (mul_ne_zero X_ne_zero hr0)
      (natDegree_mul_le.trans (by
        have := natDegree_redComp_le (gr x) 1
        rw [natDegree_X]
        omega)) hFinj
      (fun i => by rw [hPe]; refine Fin.cases ?_ (fun j => ?_) i <;> simp [hfr])
      (continuous_redDet_ext x u)
      (fun ε => by
        have h := (redComp (gr (extM x u ε)) 1).continuous
        simpa only [eval_redComp, one_mul] using h)
      (fun y => by rw [hPe]; exact redDet_ext_zero x u hu y)
    obtain ⟨ε, ⟨F', hF', hF'r⟩, hε⟩ :=
      ((hev.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
    have hε0 : ε ≠ 0 := hε
    refine ⟨extM x u ε, det_extM x u ε hdet, fun i => ?_, ?_, F', hF', hF'r⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.succ_last, gr_cl x u ε hu]
        exact hε0
      · rw [Fin.succ_castSucc, gr_cc]
        exact hsup i
    · have : (0 : Fin (m + 2)) = Fin.castSucc 0 := rfl
      rw [this, gr_lc x u ε hu]
      exact hε0

end B301Angle

#print axioms B301Angle.exists_base
