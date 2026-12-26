/- Bridge E5. For `d ≥ 2`: along even powers the failure probability tends to `P(N_d)/2`, along odd
powers to `P(N_d)/2 + P(Neg_d)`, so the registry's limsup equals `P(N_d)/2 + P(Neg_d)`. -/
import B301Angle.HalfN

open MeasureTheory Set Filter Topology Polynomial Matrix
open OMA.S_mo_485413_large_power B301

namespace B301Angle

variable {d : ℕ}

/-- On `Good_d` failure stops (this is the B301 result). -/
lemma good_no_fail {v : Fin d → UnitSphere d} (hv : v ∈ GoodSet d) :
    ∀ᶠ s : ℕ in atTop, v ∉ FailSet d s := by
  filter_upwards [eventually_sq_le_trace (matA v) (domReal_of_good hv)] with s hs
  exact not_lt.2 hs

/-- On `Neg_d`, for large `s`, failure happens exactly at the odd powers. -/
theorem neg_fail_iff_odd {v : Fin d → UnitSphere d} (hv : v ∈ NegSet d) :
    ∀ᶠ s : ℕ in atTop, (v ∈ FailSet d s ↔ Odd s) := by
  obtain ⟨r, hr, hr1, hmult, hdom⟩ := hv
  obtain ⟨m, hm, hzm⟩ := roots_eq_cons hmult
  have hroots : (cx (matA v)).charpoly.roots = {((-r : ℝ) : ℂ)} + m := by
    rw [charpoly_cx, hm, Multiset.singleton_add]
  have h := trace_sub_frob (matA v) hr hr1 {((-r : ℝ) : ℂ)} m hroots (by
      intro y hy
      rw [Multiset.mem_singleton.1 hy, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_pos hr]) (by
      intro y hy
      refine hdom y (isRoot_of_mem (by rw [hm]; exact Multiset.mem_cons_of_mem hy)) ?_
      rintro rfl
      exact hzm hy)
  have h' : Tendsto (fun s : ℕ => ((matA v ^ s).trace - ∑ i, ∑ j, (matA v ^ s) i j ^ 2
      - r ^ s * (-1) ^ s) / r ^ s) atTop (𝓝 0) := by
    refine h.congr fun s => ?_
    rw [Multiset.map_singleton, Multiset.sum_singleton, ← Complex.ofReal_pow, Complex.ofReal_re,
      neg_pow r s, mul_comm ((-1 : ℝ) ^ s)]
  filter_upwards [sign_decides v hr h' one_pos] with s hs
  constructor
  · intro hf
    by_contra hodd
    exact hs.2 (Nat.not_odd_iff_even.1 hodd).neg_one_pow.ge hf
  · intro hodd
    exact hs.1 hodd.neg_one_pow.le

/-- Off `N_d`, `Neg_d` is, up to a null set, the event "failure at all large odd powers". -/
def OddFail (d : ℕ) : Set (Fin d → UnitSphere d) :=
  {v | ∀ᶠ k : ℕ in atTop, v ∈ FailSet d (2 * k + 1)} ∩ (NonrealSet d)ᶜ

lemma measurableSet_oddFail (d : ℕ) : MeasurableSet (OddFail d) := by
  have h : {v : Fin d → UnitSphere d | ∀ᶠ k : ℕ in atTop, v ∈ FailSet d (2 * k + 1)} =
      ⋃ N : ℕ, ⋂ k : ℕ, ⋂ _ : N ≤ k, FailSet d (2 * k + 1) := by
    ext v
    simp only [mem_ofPred_eq, eventually_atTop, mem_iUnion, mem_iInter]
  rw [OddFail, h]
  exact (MeasurableSet.iUnion fun N => MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    measurableSet_failSet d _).inter (measurableSet_nonrealSet d).compl

lemma tendsto_two_mul_add (c : ℕ) : Tendsto (fun k : ℕ => 2 * k + c) atTop atTop :=
  tendsto_atTop_mono (fun k => show k ≤ 2 * k + c by omega) tendsto_id

lemma oddFail_ae_eq (hd : 2 ≤ d) : OddFail d =ᵐ[law d] NegSet d := by
  filter_upwards [ae_mem_cover hd] with v hv
  refine propext ⟨?_, ?_⟩
  · rintro ⟨h1, h2⟩
    rcases hv with (hg | hn) | hneg
    · obtain ⟨k, h3, h4⟩ :=
        (Eventually.and h1 ((tendsto_two_mul_add 1).eventually (good_no_fail hg))).exists
      exact absurd h3 h4
    · exact absurd hn h2
    · exact hneg
  · intro hneg
    refine ⟨?_, fun hn => (Set.disjoint_left.1 (disjoint_neg_nonreal d)) hneg hn⟩
    filter_upwards [(tendsto_two_mul_add 1).eventually (neg_fail_iff_odd hneg)] with k hk
    exact hk.2 (odd_two_mul_add_one k)

lemma failProb_split (d s : ℕ) : failProb d s =
    law d (FailSet d s ∩ NonrealSet d) + law d (FailSet d s ∩ (NonrealSet d)ᶜ) := by
  rw [failProb_eq]
  change _ = _ + law d (FailSet d s \ NonrealSet d)
  exact (measure_inter_add_sdiff _ (measurableSet_nonrealSet d)).symm

/-- Along the odd powers. -/
theorem failProb_odd (hd : 2 ≤ d) : Tendsto (fun k : ℕ => failProb d (2 * k + 1)) atTop
    (𝓝 (law d (NonrealSet d) / 2 + law d (NegSet d))) := by
  have h1 := (fail_nonreal d).comp (tendsto_two_mul_add 1)
  have h2 : Tendsto (fun k : ℕ => law d (FailSet d (2 * k + 1) ∩ (NonrealSet d)ᶜ)) atTop
      (𝓝 (law d (OddFail d))) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
      (measurableSet_oddFail d)
      (fun k => (measurableSet_failSet d _).inter (measurableSet_nonrealSet d).compl) ?_
    filter_upwards [ae_mem_cover hd, (oddFail_ae_eq hd).mem_iff] with v hv hiff
    rcases hv with (hg | hn) | hneg
    · have h3 : v ∉ OddFail d := fun h =>
        Set.disjoint_left.1 (disjoint_good_neg d) hg (hiff.1 h)
      filter_upwards [(tendsto_two_mul_add 1).eventually (good_no_fail hg)] with k hk
      exact ⟨fun h => absurd h.1 hk, fun h => absurd h h3⟩
    · exact Eventually.of_forall fun k => ⟨fun h => absurd hn h.2, fun h => absurd hn h.2⟩
    · have h3 : v ∈ OddFail d := hiff.2 hneg
      filter_upwards [h3.1] with k hk
      exact ⟨fun _ => h3, fun _ => ⟨hk, h3.2⟩⟩
  rw [measure_congr (oddFail_ae_eq hd)] at h2
  exact (h1.add h2).congr fun k => (failProb_split d _).symm

/-- Along the even powers. -/
theorem failProb_even (hd : 2 ≤ d) : Tendsto (fun k : ℕ => failProb d (2 * k)) atTop
    (𝓝 (law d (NonrealSet d) / 2)) := by
  have hc : Tendsto (fun k : ℕ => 2 * k) atTop atTop := tendsto_two_mul_add 0
  have h1 := (fail_nonreal d).comp hc
  have h2 : Tendsto (fun k : ℕ => law d (FailSet d (2 * k) ∩ (NonrealSet d)ᶜ)) atTop
      (𝓝 (law d ∅)) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty
      (fun k => (measurableSet_failSet d _).inter (measurableSet_nonrealSet d).compl) ?_
    filter_upwards [ae_mem_cover hd] with v hv
    rcases hv with (hg | hn) | hneg
    · filter_upwards [hc.eventually (good_no_fail hg)] with k hk
      exact ⟨fun h => absurd h.1 hk, fun h => absurd h (notMem_empty v)⟩
    · exact Eventually.of_forall fun k =>
        ⟨fun h => absurd hn h.2, fun h => absurd h (notMem_empty v)⟩
    · filter_upwards [hc.eventually (neg_fail_iff_odd hneg)] with k hk
      exact ⟨fun h => absurd (hk.1 h.1) (Nat.not_odd_iff_even.2 (even_two_mul k)),
        fun h => absurd h (notMem_empty v)⟩
  rw [measure_empty] at h2
  have h3 := h1.add h2
  rw [add_zero] at h3
  exact h3.congr fun k => (failProb_split d _).symm

/-- If the even and odd subsequences converge, to `a ≤ b`, the limsup is `b`. -/
lemma limsup_even_odd {u : ℕ → ENNReal} {a b : ENNReal} (hab : a ≤ b)
    (h0 : Tendsto (fun k => u (2 * k)) atTop (𝓝 a))
    (h1 : Tendsto (fun k => u (2 * k + 1)) atTop (𝓝 b)) : limsup u atTop = b := by
  refine le_antisymm (le_of_forall_gt fun c hc => ?_) ?_
  · obtain ⟨c', hbc, hcc⟩ := exists_between hc
    refine lt_of_le_of_lt (limsup_le_of_le (by isBoundedDefault) ?_) hcc
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (h0.eventually (gt_mem_nhds (hab.trans_lt hbc)))
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hbc))
    filter_upwards [eventually_ge_atTop (2 * (N₀ + N₁) + 1)] with s hs
    rcases Nat.even_or_odd' s with ⟨k, rfl | rfl⟩
    · exact (hN₀ k (by omega)).le
    · exact (hN₁ k (by omega)).le
  · refine le_of_forall_lt fun c hc => ?_
    obtain ⟨c', hcc, hcb⟩ := exists_between hc
    refine lt_of_lt_of_le hcc (le_limsup_of_frequently_le' ?_)
    have h2 : ∃ᶠ k : ℕ in atTop, c' ≤ u (2 * k + 1) :=
      (h1.eventually (lt_mem_nhds hcb)).frequently.mono fun _ h => le_of_lt h
    exact (tendsto_two_mul_add 1).frequently h2

/-- **E5.** `F(d) = P(N_d)/2 + P(Neg_d)`, where `F(d)` is the registry's limsup. -/
theorem failLimsup_eq (hd : 2 ≤ d) : limsup (fun s : ℕ => failProb d s) atTop =
    law d (NonrealSet d) / 2 + law d (NegSet d) :=
  limsup_even_odd le_self_add (failProb_even hd) (failProb_odd hd)

end B301Angle

#print axioms B301Angle.neg_fail_iff_odd
#print axioms B301Angle.failProb_even
#print axioms B301Angle.failProb_odd
#print axioms B301Angle.failLimsup_eq
