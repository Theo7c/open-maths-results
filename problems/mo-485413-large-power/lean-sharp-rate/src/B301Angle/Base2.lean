/- Bridge E2, the example: vectors whose reduced pencil has real nonzero roots with all products of
two roots distinct. Same induction as `exists_base`, keeping track of how far the roots move. -/
import B301Angle.Base
import B301Angle.Ties

open Polynomial Matrix Filter Topology Set

namespace B301Angle

/-- Simple zeros persist, and stay close, under a continuous change. -/
lemma roots_persist_near {n : ℕ} {P : ℝ[X]} (hP : P ≠ 0) (hdeg : P.natDegree ≤ n) {F : Fin n → ℝ}
    (hFi : Function.Injective F) (hr : ∀ i, P.eval (F i) = 0) {h : ℝ → ℝ → ℝ}
    (hc1 : ∀ y, Continuous fun ε => h ε y) (hc2 : ∀ ε, Continuous (h ε))
    (h0 : ∀ y, h 0 y = P.eval y) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∃ F' : Fin n → ℝ, (∀ i, |F' i - F i| < η) ∧ ∀ i, h ε (F' i) = 0 := by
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
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < η := nhdsWithin_le_nhds (gt_mem_nhds hη)
  obtain ⟨s, ⟨hs1, hs2⟩, hs0⟩ :=
    (((eventually_all.2 hsign).and hsmall).and self_mem_nhdsWithin).exists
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
  exact ⟨F', fun i => (hF1 i).trans_lt hs2, hF2⟩

/-- Adding a small nonzero number keeps the products of pairs distinct. -/
lemma pairDistinct_near {m : ℕ} {f : Fin m → ℝ} (hf0 : ∀ i, f i ≠ 0) (hf : PairDistinct f) :
    ∃ η > 0, ∀ F : Fin (m + 1) → ℝ, (∀ i, |F i - (Fin.cons 0 f : Fin (m + 1) → ℝ) i| < η) →
      F 0 ≠ 0 → PairDistinct F := by
  have hop : ∀ g₁ g₂ : (Fin (m + 1) → ℝ) → ℝ, Continuous g₁ → Continuous g₂ →
      g₁ (Fin.cons 0 f) ≠ g₂ (Fin.cons 0 f) →
      ∀ᶠ F in 𝓝 (Fin.cons 0 f : Fin (m + 1) → ℝ), g₁ F ≠ g₂ F :=
    fun g₁ g₂ h₁ h₂ h => (isOpen_ne_fun h₁ h₂).mem_nhds h
  have hA : ∀ᶠ F in 𝓝 (Fin.cons 0 f : Fin (m + 1) → ℝ), ∀ i j k l : Fin m,
      s(i, j) ≠ s(k, l) → F i.succ * F j.succ ≠ F k.succ * F l.succ := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun k =>
      eventually_all.2 fun l => ?_
    by_cases h : s(i, j) = s(k, l)
    · exact Eventually.of_forall fun F h' => absurd h h'
    · refine (hop (fun F => F i.succ * F j.succ) (fun F => F k.succ * F l.succ)
        (by fun_prop) (by fun_prop) ?_).mono fun F hF _ => hF
      simp only [Fin.cons_succ]
      exact fun h' => h (hf _ _ _ _ h')
  have hB : ∀ᶠ F in 𝓝 (Fin.cons 0 f : Fin (m + 1) → ℝ), ∀ i j : Fin m,
      i ≠ j → F i.succ ≠ F j.succ := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun F h' => absurd h h'
    · refine (hop (fun F => F i.succ) (fun F => F j.succ)
        (by fun_prop) (by fun_prop) ?_).mono fun F hF _ => hF
      simp only [Fin.cons_succ]
      exact fun h' => h (hf.injective h')
  have hC : ∀ᶠ F in 𝓝 (Fin.cons 0 f : Fin (m + 1) → ℝ), ∀ i : Fin m, F 0 ≠ F i.succ := by
    refine eventually_all.2 fun i => hop (fun F => F 0) (fun F => F i.succ)
      (by fun_prop) (by fun_prop) ?_
    simp only [Fin.cons_succ, Fin.cons_zero]
    exact (hf0 i).symm
  have hD : ∀ᶠ F in 𝓝 (Fin.cons 0 f : Fin (m + 1) → ℝ), ∀ (a : Fin (m + 1)) (j k : Fin m),
      F 0 * F a ≠ F j.succ * F k.succ := by
    refine eventually_all.2 fun a => eventually_all.2 fun j => eventually_all.2 fun k =>
      hop (fun F => F 0 * F a) (fun F => F j.succ * F k.succ) (by fun_prop) (by fun_prop) ?_
    simp only [Fin.cons_succ, Fin.cons_zero, zero_mul]
    exact (mul_ne_zero (hf0 j) (hf0 k)).symm
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 ((hA.and hB).and (hC.and hD))
  refine ⟨η, hη, fun F hF hF0 => ?_⟩
  obtain ⟨⟨kA, kB⟩, kC, kD⟩ := hη' (y := F) ((dist_pi_lt_iff hη).2 fun i => by
    rw [Real.dist_eq]; exact hF i)
  have hcan : ∀ a b : Fin (m + 1), F 0 * F a = F 0 * F b → a = b := by
    intro a b h
    have h' : F a = F b := mul_left_cancel₀ hF0 h
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b, rfl⟩
    · rfl
    · exact absurd h' (kC b)
    · exact absurd h'.symm (kC a)
    · by_contra hne
      exact kB a b (fun hab => hne (by rw [hab])) h'
  -- the case where the first index of the first pair is 0
  have hzero : ∀ j k l : Fin (m + 1), F 0 * F j = F k * F l → s(0, j) = s(k, l) := by
    intro j k l h
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
    · rw [hcan _ _ h]
    · rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨l, rfl⟩
      · rw [mul_comm (F k.succ)] at h
        rw [hcan _ _ h, Sym2.eq_swap]
      · exact absurd h (kD j k l)
  intro i j k l h
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · exact hzero _ _ _ h
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
  · rw [Sym2.eq_swap]
    exact hzero _ _ _ ((mul_comm _ _).trans h)
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
  · exact (hzero _ _ _ h.symm).symm
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨l, rfl⟩
  · rw [Sym2.eq_swap (a := k.succ)]
    exact (hzero _ _ _ ((mul_comm _ _).trans h.symm)).symm
  by_contra hne
  refine kA i j k l (fun he => hne ?_) h
  exact congrArg (Sym2.map Fin.succ) he

/-- **The example for E2.** -/
theorem exists_base_pairs (m : ℕ) : ∃ x : Fin (m + 1) → Fin (m + 1) → ℝ,
    (Matrix.of x).det ≠ 0 ∧ (∀ i : Fin m, gr x i.castSucc i.succ ≠ 0) ∧
    gr x (Fin.last m) 0 ≠ 0 ∧ ∃ f : Fin m → ℝ, PairDistinct f ∧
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
    obtain ⟨η, hη, hnear⟩ := pairDistinct_near hf0 hf
    have hFinj : Function.Injective (Fin.cons 0 f : Fin (m + 1) → ℝ) :=
      Fin.cons_injective_iff.2 ⟨by rintro ⟨i, hi⟩; exact hf0 i hi, hf.injective⟩
    have hev := roots_persist_near (P := P) (n := m + 1) (F := Fin.cons 0 f)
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
      (fun y => by rw [hPe]; exact redDet_ext_zero x u hu y) hη
    obtain ⟨ε, ⟨F', hF', hF'r⟩, hε⟩ :=
      ((hev.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
    have hε0 : ε ≠ 0 := hε
    have hsup' : ∀ i : Fin (m + 1), gr (extM x u ε) i.castSucc i.succ ≠ 0 := by
      intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.succ_last, gr_cl x u ε hu]
        exact hε0
      · rw [Fin.succ_castSucc, gr_cc]
        exact hsup i
    have hlast' : gr (extM x u ε) (Fin.last (m + 1)) 0 ≠ 0 := by
      have : (0 : Fin (m + 2)) = Fin.castSucc 0 := rfl
      rw [this, gr_lc x u ε hu]
      exact hε0
    refine ⟨extM x u ε, det_extM x u ε hdet, hsup', hlast', F', hnear F' hF' fun h => ?_, hF'r⟩
    have h1 : redDet (gr (extM x u ε)) (F' 0) = 0 := hF'r 0
    rw [h] at h1
    exact redDet_zero_ne _ hsup' hlast' h1

end B301Angle

#print axioms B301Angle.exists_base_pairs
