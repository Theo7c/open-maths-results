import WidomJulia.Bern
import WidomJulia.Lift

/-! The blow-up. If monic polynomials exist whose sup norms on the Julia set tend to `1`, then after
composition with inverse branches of high iterates they converge, on a disc of fixed size that meets
the Julia set, to a function that is a power of the exterior coordinate. -/

open Set Filter Polynomial Topology Metric Bornology

namespace WidomJulia

/-- The hypothesis that is to be refuted: sup norms of monic polynomials arbitrarily close to 1. -/
def NearOne (P : ℂ[X]) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℂ[X], T.Monic ∧ 1 ≤ T.natDegree ∧ ∀ z ∈ julia P, ‖T.eval z‖ ≤ 1 + ε

/-- Powers give the same with degrees tending to infinity. -/
lemma NearOne.large {P : ℂ[X]} (hs : NearOne P) (j : ℕ) : ∃ (T : ℂ[X]) (M : ℝ), T.Monic ∧
    j + 1 ≤ T.natDegree ∧ (∀ z ∈ julia P, ‖T.eval z‖ ≤ M) ∧ 0 ≤ M ∧ M ≤ 2 ∧
    (j : ℝ) * (M ^ 2 - 1) ≤ 1 / ((j : ℝ) + 1) := by
  have hj : 0 < 1 / ((j : ℝ) + 1) ^ 2 := by positivity
  have hc : Tendsto (fun ε : ℝ => (1 + ε) ^ (j + 1)) (𝓝 0) (𝓝 1) := by
    have : Continuous fun ε : ℝ => (1 + ε) ^ (j + 1) := by fun_prop
    simpa using this.tendsto 0
  have hc2 : Tendsto (fun ε : ℝ => ((1 + ε) ^ (j + 1)) ^ 2) (𝓝 0) (𝓝 1) := by simpa using hc.pow 2
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, (1 + ε) ^ (j + 1) < 2 ∧
      ((1 + ε) ^ (j + 1)) ^ 2 < 1 + 1 / ((j : ℝ) + 1) ^ 2 :=
    ((hc.eventually_lt_const (by norm_num)).and
      (hc2.eventually_lt_const (by linarith))).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, ⟨h1, h2⟩, hε⟩ := (he.and self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hε
  obtain ⟨T, hT, hd, hb⟩ := hs ε hε0
  refine ⟨T ^ (j + 1), (1 + ε) ^ (j + 1), hT.pow _, ?_, fun z hz => ?_, by positivity, h1.le, ?_⟩
  · rw [hT.natDegree_pow]; exact Nat.le_mul_of_pos_right _ hd
  · rw [eval_pow, norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hb z hz) _
  · have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
    calc (j : ℝ) * (((1 + ε) ^ (j + 1)) ^ 2 - 1) ≤ ((j : ℝ) + 1) * (1 / ((j : ℝ) + 1) ^ 2) :=
          mul_le_mul (by linarith) (by linarith)
            (sub_nonneg.2 (one_le_pow₀ (one_le_pow₀ (by linarith)))) (by linarith)
      _ = 1 / ((j : ℝ) + 1) := by field_simp

lemma norm_exp_gt {a s : ℂ} (ha : ‖a‖ = 1) : 1 < ‖a * Complex.exp s‖ ↔ 0 < s.re := by
  rw [norm_mul, ha, one_mul, Complex.norm_exp, Real.one_lt_exp_iff]

/-- One index of the sequence. -/
lemma NearOne.step {P : ℂ[X]} {d : ℕ} {ψ : ℂ → ℂ} (h : Boett P d ψ) (hs : NearOne P)
    (s : ℕ → ℂ) (hs0 : ∀ i, 0 < (s i).re) (j : ℕ) :
    ∃ (T : ℂ[X]) (k : ℕ) (v : ℂ), (∀ z ∈ julia P, ‖T.eval z‖ ≤ 2) ∧ d ^ k ≤ T.natDegree ∧
      T.natDegree < d ^ (k + 1) ∧ ‖v‖ = 1 ∧ ∀ i < j,
        ‖wq T ψ (v * Complex.exp (s i / (d ^ k : ℕ)))⁻¹ - 1‖ ^ 2 ≤ 1 / ((j : ℝ) + 1) := by
  obtain ⟨T, M, hT, hd, hb, hM0, hM2, hMj⟩ := hs.large j
  have h2 := h.two
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (show 1 ≤ T.natDegree by omega)
    (show 1 < d by omega)
  have hN : (0 : ℝ) < ((d ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega) k
  have hN' : ((d ^ k : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos (by omega : 0 < d) k).ne'
  obtain ⟨ω, hω, hp⟩ := pick (wq_diff h T) (wq_zero hT ψ) (fun u hu => wq_le h hM0 hb hu)
    (fun i => Complex.exp (-(s i / (d ^ k : ℕ)))) (fun i => by
      rw [Complex.norm_exp, Real.exp_lt_one_iff, Complex.neg_re, neg_lt_zero,
        Complex.div_natCast_re]
      exact div_pos (hs0 i) hN) j
  refine ⟨T, k, ω⁻¹, fun z hz => (hb z hz).trans hM2, hk1, hk2, by rw [norm_inv, hω, inv_one],
    fun i hi => ?_⟩
  rw [mul_inv, inv_inv, ← Complex.exp_neg]
  exact (hp i hi).trans hMj

/-- A point outside the filled Julia set has a nearest point in the Julia set. -/
lemma exists_nearest {P : ℂ[X]} (hne : (filled P).Nonempty) {z : ℂ} (hz : z ∉ filled P) :
    ∃ y ∈ julia P, infDist z (filled P) = dist z y := by
  obtain ⟨y, hy, hd⟩ := exists_mem_frontier_infDist_compl_eq_dist (s := (filled P)ᶜ) hz
    (fun he => by obtain ⟨a, ha⟩ := hne; exact (he ▸ mem_univ a : a ∈ (filled P)ᶜ) ha)
  rw [frontier_compl, compl_compl] at *
  exact ⟨y, hy, hd⟩

theorem blow {P : ℂ[X]} {d : ℕ} {ψ : ℂ → ℂ} (h : Boett P d ψ) (hne : (filled P).Nonempty)
    (hyp : Disjoint (closure (postcrit P)) (julia P)) (hs : NearOne P) :
    ∃ (α β : ℂ) (x δ σ : ℝ) (F : ℂ → ℂ), ‖α‖ = 1 ∧ ‖β‖ = 1 ∧ 0 < x ∧ 0 < δ ∧ 0 < σ ∧
      DifferentiableOn ℂ F (ball (ψ (α * Complex.exp σ)) δ) ∧
      infDist (ψ (α * Complex.exp σ)) (filled P) < δ / 4 ∧
      ∀ᶠ s in 𝓝 (σ : ℂ), F (ψ (α * Complex.exp s)) = β * Complex.exp (x * s) := by
  classical
  have h2 := h.two
  -- the size of the disc
  have hJc : IsCompact (julia P) :=
    (isCompact_of_isClosed_isBounded h.isClosed_filled h.isBounded_filled).of_isClosed_subset
      isClosed_frontier h.isClosed_filled.frontier_subset
  obtain ⟨δ1, hδ1, hthick⟩ := hJc.exists_thickening_subset_open
    (isClosed_closure (s := postcrit P)).isOpen_compl
    (fun z hz hz2 => hyp.le_bot ⟨hz2, hz⟩)
  set δ := δ1 / 2 with hδd
  have hδ : 0 < δ := by positivity
  obtain ⟨r, hr1, hr⟩ := h.near_K (O := {z | infDist z (filled P) < δ / 4})
    (isOpen_lt (continuous_infDist_pt _) continuous_const)
    (fun z hz => by
      change infDist z (filled P) < δ / 4
      rw [infDist_zero_of_mem hz]; positivity)
  set σ := Real.log r with hσd
  have hσ : 0 < σ := Real.log_pos hr1
  have hnσ : ∀ a : ℂ, ‖a‖ = 1 → ‖a * Complex.exp σ‖ = r := fun a ha => by
    rw [norm_mul, ha, one_mul, Complex.norm_exp, Complex.ofReal_re, Real.exp_log (by linarith)]
  -- the dense sequence and the sequences of polynomials
  let H := {s : ℂ // 0 < s.re}
  have : Nonempty H := ⟨⟨1, by simp⟩⟩
  let s : ℕ → ℂ := fun i => (TopologicalSpace.denseSeq H i : ℂ)
  have hs0 : ∀ i, 0 < (s i).re := fun i => (TopologicalSpace.denseSeq H i).2
  choose T k v hT2 hk1 hk2 hv hq using hs.step h s hs0
  have hNpos : ∀ j, 0 < d ^ k j := fun j => pow_pos (by omega) _
  have hx : ∀ j, ((T j).natDegree : ℝ) / (d ^ k j : ℕ) ∈ Icc (1 : ℝ) d := fun j => by
    have hN : (0 : ℝ) < ((d ^ k j : ℕ) : ℝ) := by exact_mod_cast hNpos j
    constructor
    · rw [one_le_div hN]; exact_mod_cast hk1 j
    · rw [div_le_iff₀ hN]
      have := (hk2 j).le
      rw [pow_succ'] at this
      exact_mod_cast this
  obtain ⟨⟨α, β, x⟩, hmem, φ0, hφ0, hlim⟩ :=
    ((isCompact_sphere (0 : ℂ) 1).prod ((isCompact_sphere (0 : ℂ) 1).prod
      (isCompact_Icc (a := (1 : ℝ)) (b := d)))).tendsto_subseq
      (x := fun j => (v j ^ (d ^ k j), v j ^ (T j).natDegree,
        ((T j).natDegree : ℝ) / (d ^ k j : ℕ)))
      (fun j => ⟨by simp [hv j], by simp [hv j], hx j⟩)
  have hα : ‖α‖ = 1 := by simpa using hmem.1
  have hβ : ‖β‖ = 1 := by simpa using hmem.2.1
  have hx1 : 1 ≤ x := hmem.2.2.1
  have hlimα : Tendsto (fun j => v (φ0 j) ^ (d ^ k (φ0 j))) atTop (𝓝 α) :=
    (continuous_fst.tendsto _).comp hlim
  have hlimβ : Tendsto (fun j => v (φ0 j) ^ (T (φ0 j)).natDegree) atTop (𝓝 β) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have hlimx : Tendsto (fun j => ((T (φ0 j)).natDegree : ℝ) / (d ^ k (φ0 j) : ℕ)) atTop (𝓝 x) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hlim
  set z0 := ψ (α * Complex.exp σ) with hz0
  have h1z0 : 1 < ‖α * Complex.exp σ‖ := by rw [hnσ α hα]; exact hr1
  have hd0 : infDist z0 (filled P) < δ / 4 := hr _ h1z0 (hnσ α hα).le
  refine ⟨α, β, x, δ, σ, ?_⟩
  -- the disc avoids the postcritical set
  have havoid : ∀ z ∈ ball z0 δ, z ∉ postcrit P := fun z hz hzp => by
    obtain ⟨y, hy, hyd⟩ := exists_nearest hne (h.not_mem h1z0)
    refine hthick (mem_thickening_iff.2 ⟨y, hy, ?_⟩) (subset_closure hzp)
    have h3 := dist_triangle z z0 y
    have h4 : dist z z0 < δ := hz
    rw [← hyd] at h3
    linarith
  -- a neighbourhood on which everything is defined
  have hψc : ContinuousAt (fun p : ℂ × ℂ => ψ (p.1 * Complex.exp p.2)) (α, (σ : ℂ)) := by
    refine ContinuousAt.comp (f := fun p : ℂ × ℂ => p.1 * Complex.exp p.2) (g := ψ) ?_ (by fun_prop)
    exact h.diff.continuousOn.continuousAt ((isOpen_ext 1).mem_nhds h1z0)
  have hnb : ∀ᶠ p : ℂ × ℂ in 𝓝 (α, (σ : ℂ)), ψ (p.1 * Complex.exp p.2) ∈ ball z0 δ ∧ 0 < p.2.re :=
    (hψc.eventually_mem (ball_mem_nhds z0 hδ)).and ((Complex.continuous_re.comp continuous_snd).continuousAt
      (lt_mem_nhds (by simpa using hσ)))
  obtain ⟨η, hη, hU⟩ := Metric.eventually_nhds_iff.1 hnb
  have hU' : ∀ a t : ℂ, dist a α < η → t ∈ ball (σ : ℂ) η →
      ψ (a * Complex.exp t) ∈ ball z0 δ ∧ 0 < t.re := fun a t ha ht =>
    hU (y := (a, t)) (max_lt ha ht)
  have hσU : (σ : ℂ) ∈ ball (σ : ℂ) η := mem_ball_self hη
  -- the iterate on the circle of radius close to one
  have hpow : ∀ (j : ℕ) (t : ℂ), (v j * Complex.exp (t / (d ^ k j : ℕ))) ^ (d ^ k j)
      = v j ^ (d ^ k j) * Complex.exp t := fun j t => by
    have hN' : ((d ^ k j : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (hNpos j).ne'
    rw [mul_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hN']
  have hbig : ∀ (j : ℕ) (t : ℂ), 0 < t.re → 1 < ‖v j * Complex.exp (t / (d ^ k j : ℕ))‖ :=
    fun j t ht => by
      rw [norm_exp_gt (hv j), Complex.div_natCast_re]
      exact div_pos ht (by exact_mod_cast hNpos j)
  have hiter : ∀ (j : ℕ) (t : ℂ), 0 < t.re →
      (fun x => P.eval x)^[k j] (ψ (v j * Complex.exp (t / (d ^ k j : ℕ))))
        = ψ (v j ^ (d ^ k j) * Complex.exp t) := fun j t ht => by
    rw [h.iterate (hbig j t ht), hpow]
  -- inverse branches
  have hbr : ∀ j, ∃ g : ℂ → ℂ, dist (v j ^ (d ^ k j)) α < η →
      DifferentiableOn ℂ g (ball z0 δ) ∧ (∀ z ∈ ball z0 δ, (fun x => P.eval x)^[k j] (g z) = z) ∧
      ∀ t ∈ ball (σ : ℂ) η, g (ψ (v j ^ (d ^ k j) * Complex.exp t))
        = ψ (v j * Complex.exp (t / (d ^ k j : ℕ))) := fun j => by
    by_cases hj : dist (v j ^ (d ^ k j)) α < η
    · obtain ⟨g, hg, hg0, hgP⟩ := exists_inverse_branch isOpen_ball (convex_ball z0 δ) havoid
        (hU' _ _ hj hσU).1 (k j) _ (hiter j σ (by simpa using hσ))
      refine ⟨g, fun _ => ⟨hg, hgP, ?_⟩⟩
      have hc1 : ContinuousOn (fun t => ψ (v j ^ (d ^ k j) * Complex.exp t)) (ball (σ : ℂ) η) :=
        h.diff.continuousOn.comp (by fun_prop) fun t ht =>
          (norm_exp_gt (by rw [norm_pow, hv j, one_pow])).2 (hU' _ _ hj ht).2
      have hc2 : ContinuousOn (fun t => ψ (v j * Complex.exp (t / (d ^ k j : ℕ))))
          (ball (σ : ℂ) η) :=
        h.diff.continuousOn.comp (by fun_prop) fun t ht => hbig j t (hU' _ _ hj ht).2
      exact branch_unique (convex_ball _ _).isPreconnected
        (f := fun t => ψ (v j ^ (d ^ k j) * Complex.exp t))
        (fun t ht => havoid _ (hU' _ _ hj ht).1) hσU (k j)
        (fun t => g (ψ (v j ^ (d ^ k j) * Complex.exp t))) _
        (hg.continuousOn.comp hc1 fun t ht => (hU' _ _ hj ht).1) hc2
        (fun t ht => hgP _ (hU' _ _ hj ht).1) (fun t ht => hiter j t (hU' _ _ hj ht).2) hg0
    · exact ⟨id, fun h => absurd h hj⟩
  choose g hg using hbr
  have hgood : ∀ᶠ j in atTop, dist (v (φ0 j) ^ (d ^ k (φ0 j))) α < η :=
    (tendsto_iff_dist_tendsto_zero.1 hlimα).eventually_lt_const hη
  -- uniform bound
  obtain ⟨V, hV1, hV⟩ := h.exists_bound (‖z0‖ + δ)
  have hbound : ∀ᶠ j in atTop,
      DifferentiableOn ℂ (fun z => (T (φ0 j)).eval (g (φ0 j) z)) (ball z0 δ) ∧
      ∀ z ∈ ball z0 δ, ‖(T (φ0 j)).eval (g (φ0 j) z)‖ ≤ 2 * V ^ d := by
    filter_upwards [hgood] with j hj
    obtain ⟨hgd, hgP, -⟩ := hg _ hj
    refine ⟨(T (φ0 j)).differentiable.comp_differentiableOn hgd, fun z hz => ?_⟩
    have hV2 : 1 ≤ V ^ d := one_le_pow₀ hV1
    by_cases hzK : z ∈ filled P
    · have : g (φ0 j) z ∈ filled P := by
        rw [← iterate_mem_filled (k (φ0 j)), hgP z hz]; exact hzK
      exact (h.le_on_filled (hT2 _) _ this).trans (by linarith)
    · have : g (φ0 j) z ∉ filled P := by
        rw [← iterate_mem_filled (k (φ0 j)), hgP z hz]; exact hzK
      obtain ⟨w, hw, hwz⟩ := h.exists_of_not_mem this
      have e1 : ψ (w ^ d ^ k (φ0 j)) = z := by rw [← h.iterate hw, hwz, hgP z hz]
      have hwV : ‖w ^ d ^ k (φ0 j)‖ ≤ V := hV _ (h.one_lt_pow hw _) (by
        rw [e1]
        have h5 := norm_sub_norm_le z z0
        have h6 := mem_ball_iff_norm.1 hz
        linarith)
      have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
      rw [← hwz, wq_eq _ _ hw0, norm_mul, norm_pow]
      refine mul_le_mul (wq_le h (by norm_num) (hT2 _) (by
        rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hw)) ?_ (by positivity) (by norm_num)
      calc ‖w‖ ^ (T (φ0 j)).natDegree ≤ ‖w‖ ^ d ^ (k (φ0 j) + 1) :=
            pow_le_pow_right₀ hw.le (hk2 _).le
        _ = ‖w ^ d ^ k (φ0 j)‖ ^ d := by rw [norm_pow, ← pow_mul, pow_succ]
        _ ≤ V ^ d := pow_le_pow_left₀ (norm_nonneg _) hwV d
  obtain ⟨φ1, F, hφ1, hF, -, hFlim⟩ := montel hδ hbound
  refine ⟨F, hα, hβ, by linarith, hδ, hσ, hF, hd0, ?_⟩
  -- the identity at the points of the sequence
  have hpt : ∀ i, s i ∈ ball (σ : ℂ) η →
      F (ψ (α * Complex.exp (s i))) = β * Complex.exp (x * s i) := fun i hi => by
    have hαη : dist α α < η := by rwa [dist_self]
    have hy : Tendsto (fun j => ψ (v (φ0 (φ1 j)) ^ (d ^ k (φ0 (φ1 j))) * Complex.exp (s i))) atTop
        (𝓝 (ψ (α * Complex.exp (s i)))) := by
      have hc : ContinuousAt ψ (α * Complex.exp (s i)) :=
        h.diff.continuousOn.continuousAt ((isOpen_ext 1).mem_nhds
          ((norm_exp_gt hα).2 (hU' _ _ hαη hi).2))
      exact hc.tendsto.comp ((hlimα.comp hφ1.tendsto_atTop).mul_const _)
    have hl := hFlim _ (hU' _ _ hαη hi).1 _ hy
    have hq1 : Tendsto (fun j => wq (T (φ0 (φ1 j))) ψ
        (v (φ0 (φ1 j)) * Complex.exp (s i / (d ^ k (φ0 (φ1 j)) : ℕ)))⁻¹) atTop (𝓝 1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h0 : Tendsto (fun j => √(1 / (((φ0 (φ1 j) : ℕ) : ℝ) + 1))) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (hφ0.comp hφ1).tendsto_atTop
        have h9 := (Real.continuous_sqrt.tendsto 0).comp this
        rw [Real.sqrt_zero] at h9
        exact h9
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
      filter_upwards [(hφ0.comp hφ1).tendsto_atTop.eventually_gt_atTop i] with j hj
      exact Real.le_sqrt_of_sq_le (hq _ i hj)
    have hr1 : Tendsto (fun j => wq (T (φ0 (φ1 j))) ψ
        (v (φ0 (φ1 j)) * Complex.exp (s i / (d ^ k (φ0 (φ1 j)) : ℕ)))⁻¹
        * (v (φ0 (φ1 j)) ^ (T (φ0 (φ1 j))).natDegree
          * Complex.exp ((((T (φ0 (φ1 j))).natDegree : ℝ) / (d ^ k (φ0 (φ1 j)) : ℕ) : ℝ) * s i)))
        atTop (𝓝 (1 * (β * Complex.exp (x * s i)))) := by
      refine hq1.mul ((hlimβ.comp hφ1.tendsto_atTop).mul ?_)
      refine (Complex.continuous_exp.tendsto _).comp (Tendsto.mul_const _ ?_)
      exact (Complex.continuous_ofReal.tendsto _).comp (hlimx.comp hφ1.tendsto_atTop)
    rw [one_mul] at hr1
    refine tendsto_nhds_unique hl (hr1.congr' ?_)
    filter_upwards [hφ1.tendsto_atTop.eventually hgood] with j hj
    have hw := hbig (φ0 (φ1 j)) (s i) (hs0 i)
    rw [(hg _ hj).2.2 _ hi, wq_eq _ _ (norm_pos_iff.1 (by linarith)), mul_pow,
      ← Complex.exp_nat_mul]
    congr 3
    push_cast; ring
  -- and everywhere by density
  filter_upwards [ball_mem_nhds (σ : ℂ) hη] with t ht
  by_contra hcon
  have hαη : dist α α < η := by rwa [dist_self]
  have hct : ContinuousAt (fun t => F (ψ (α * Complex.exp t)) - β * Complex.exp (x * t)) t := by
    have h3 := hU' _ _ hαη ht
    have hc : ContinuousAt (fun t => ψ (α * Complex.exp t)) t :=
      ContinuousAt.comp (f := fun t => α * Complex.exp t) (g := ψ)
        (h.diff.continuousOn.continuousAt ((isOpen_ext 1).mem_nhds ((norm_exp_gt hα).2 h3.2)))
        (by fun_prop)
    exact (ContinuousAt.comp (f := fun t => ψ (α * Complex.exp t)) (g := F)
      (hF.continuousOn.continuousAt (isOpen_ball.mem_nhds h3.1)) hc).sub (by fun_prop)
  have hnear := (hct.eventually_ne (sub_ne_zero.2 hcon)).and
    ((isOpen_ball.mem_nhds ht : ball (σ : ℂ) η ∈ 𝓝 t))
  obtain ⟨O, hO, hOo, htO⟩ := _root_.mem_nhds_iff.1 hnear
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq H).exists_mem_open
    (hOo.preimage continuous_subtype_val) ⟨⟨t, (hU' _ _ hαη ht).2⟩, htO⟩
  obtain ⟨h4, h5⟩ := hO hi
  exact h4 (sub_eq_zero.2 (hpt i h5))

end WidomJulia

#print axioms WidomJulia.blow
