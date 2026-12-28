import DENSQ2.SDefs
import DENSQ2.Count

/-! # Theorem 1(b) for S-integers of number fields -/

namespace DENSQ2
open Set Filter Topology IsDedekindDomain NumberField HeightOneSpectrum
open scoped ENNReal

lemma log_bound {L : ℝ} (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → 1 + Real.log (N * L) / Real.log 2 ≤ C * (1 + Real.log N) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlL : 0 ≤ Real.log L := Real.log_nonneg hL
  refine ⟨1 + Real.log L / Real.log 2 + 1 / Real.log 2, by positivity, fun N hN => ?_⟩
  have hlN : 0 ≤ Real.log N := Real.log_nonneg hN
  rw [Real.log_mul (by positivity) (by positivity)]
  have e1 : 0 ≤ Real.log L / Real.log 2 := by positivity
  have e2 : 0 ≤ 1 / Real.log 2 := by positivity
  have e3 : (Real.log N + Real.log L) / Real.log 2 =
    Real.log N * (1 / Real.log 2) + Real.log L / Real.log 2 := by ring
  rw [e3]
  nlinarith [mul_nonneg e1 hlN]

lemma abs_grow {F : Type*} [Field F] (f : AbsoluteValue F ℝ) {s a : F} (hs : 1 < f s) (ha : a ≠ 0)
    (c : F) : Tendsto (fun m : ℕ => f (c + a * s ^ m)) atTop atTop := by
  have h1 : Tendsto (fun m : ℕ => f a * f s ^ m - f c) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      ((tendsto_pow_atTop_atTop_of_one_lt hs).const_mul_atTop (f.pos ha))
  refine tendsto_atTop_mono (fun m => ?_) h1
  have h2 := f.add_le (c + a * s ^ m) (-c)
  rw [f.map_neg, show c + a * s ^ m + -c = a * s ^ m by ring, f.map_mul, f.map_pow] at h2
  linarith

variable {K : Type*} [Field K] [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))} {n : ℕ}

lemma pabs_nonneg (v : InfinitePlace K ⊕ S) (x : K) : 0 ≤ pabs K S v x := by
  rcases v with w | v
  · exact pow_nonneg (apply_nonneg w x) _
  · exact (HeightOneSpectrum.adicAbv K v.1).nonneg x

lemma pabs_grow (v : InfinitePlace K ⊕ S) {s a : K} (hs : 1 < pabs K S v s) (ha : a ≠ 0) (c : K) :
    Tendsto (fun m : ℕ => pabs K S v (c + a * s ^ m)) atTop atTop := by
  rcases v with w | v
  · have h1 : 1 < w.1 s := by
      by_contra h
      exact absurd (pow_le_one₀ (w.1.nonneg s) (not_lt.1 h) (n := w.mult)) (not_le.2 hs)
    exact (tendsto_pow_atTop w.mult_ne_zero).comp (abs_grow w.1 h1 ha c)
  · exact abs_grow (HeightOneSpectrum.adicAbv K v.1) hs ha c

/-- An `S`-integer that is large at every place of `S`. -/
lemma exists_large : ∃ s : OS K S, ∀ v, 1 < pabs K S v (s : K) := by
  classical
  obtain ⟨a, ha0, ha⟩ := exists_gen S
  have haK : (algebraMap (𝓞 K) K a) ≠ 0 := by
    simpa using ha0
  set Q : ℕ := ∏ v ∈ S, Ideal.absNorm v.asIdeal with hQ
  have hQ0 : 1 ≤ Q := Finset.one_le_prod fun v _ => (one_lt_absNorm v).le
  obtain ⟨t, ht⟩ := exists_nat_gt (∑ w : InfinitePlace K, w (algebraMap (𝓞 K) K a))
  set M : ℕ := 1 + t * Q with hM
  have hMv : ∀ v ∈ S, ((M : ℕ) : 𝓞 K) ∉ v.asIdeal := by
    intro v hv h
    have h1 : ((Q : ℕ) : 𝓞 K) ∈ v.asIdeal := by
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun v : HeightOneSpectrum (𝓞 K) =>
        Ideal.absNorm v.asIdeal) hv
      rw [hQ, hq, Nat.cast_mul]
      exact v.asIdeal.mul_mem_right _ (Ideal.absNorm_mem _)
    apply v.isPrime.ne_top
    rw [Ideal.eq_top_iff_one]
    have h2 : (1 : 𝓞 K) = (M : 𝓞 K) - t * (Q : 𝓞 K) := by rw [hM]; push_cast; ring
    rw [h2]
    exact v.asIdeal.sub_mem h (v.asIdeal.mul_mem_left _ h1)
  refine ⟨⟨algebraMap (𝓞 K) K M / algebraMap (𝓞 K) K a, fun v hv => ?_⟩, ?_⟩
  · rw [map_div₀, (val_one_iff K v a).2 (fun h => hv ((ha v).1 h)), div_one]
    exact v.valuation_le_one _
  · rintro (w | ⟨v, hv⟩)
    · refine one_lt_pow₀ ?_ w.mult_ne_zero
      have h1 : 0 < w (algebraMap (𝓞 K) K a) := w.pos_iff.2 haK
      have h2 : w (algebraMap (𝓞 K) K a) ≤ ∑ w : InfinitePlace K, w (algebraMap (𝓞 K) K a) :=
        Finset.single_le_sum (f := fun w : InfinitePlace K => w (algebraMap (𝓞 K) K a))
          (fun w _ => apply_nonneg w _) (Finset.mem_univ w)
      have h3 : (t : ℝ) ≤ M := by
        have : t ≤ M := by rw [hM]; nlinarith
        exact_mod_cast this
      rw [map_div₀, one_lt_div h1, map_natCast, InfinitePlace.map_natCast]
      linarith
    · change 1 < HeightOneSpectrum.adicAbv K v _
      have h1 : HeightOneSpectrum.adicAbv K v (algebraMap (𝓞 K) K M) = 1 :=
        (v.adicAbv_coe_eq_one_iff (one_lt_absNorm_nnreal v) _).2 (hMv v hv)
      have h2 : HeightOneSpectrum.adicAbv K v (algebraMap (𝓞 K) K a) < 1 :=
        (v.adicAbv_coe_lt_one_iff (one_lt_absNorm_nnreal v) _).2 ((ha v).2 hv)
      rw [map_div₀, h1]
      exact (one_lt_div ((HeightOneSpectrum.adicAbv K v).pos haK)).2 h2

/-- `H(k) = prod_v max_i |k_i|_v`. -/
noncomputable def height (k : Fin n → OS K S) : ℝ := ∏ v, ⨆ i, pabs K S v (k i : K)

lemma height_ok [NeZero n] (j : ℕ) (c : Fin n → OS K S) (b : Ideal (OS K S)) (hb : b ≠ ⊥) :
    ¬ coset c b ⊆ {k | height k < 2 ^ j} := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  obtain ⟨s, hs⟩ := exists_large (K := K) (S := S)
  have haK : (a : K) ≠ 0 := fun h => ha0 (Subtype.ext h)
  obtain ⟨m, hm⟩ := (eventually_all.2 fun v =>
    (pabs_grow v (hs v) haK (c 0 : K)).eventually_ge_atTop ((2:ℝ) ^ j)).exists
  intro h
  have h1 := h (show (fun i => c i + a * s ^ m) ∈ coset c b from fun i => by
    simpa using b.mul_mem_right _ ha)
  have h2 : height (fun i => c i + a * s ^ m) < 2 ^ j := h1
  refine absurd h2 (not_lt.2 ?_)
  calc (2:ℝ) ^ j ≤ ((2:ℝ) ^ j) ^ Fintype.card (InfinitePlace K ⊕ S) :=
        le_self_pow₀ (one_le_pow₀ (by norm_num)) Fintype.card_ne_zero
    _ = ∏ _v : InfinitePlace K ⊕ S, (2:ℝ) ^ j := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun v _ =>
        (hm v).trans (le_ciSup (f := fun i => pabs K S v ((c i + a * s ^ m : OS K S) : K))
          (finite_range _).bddAbove 0)

omit [NumberField K] in
lemma norm_inf (w : InfinitePlace K) (x : K) : ‖algebraMap K w.Completion x‖ = w x :=
  InfinitePlace.Completion.norm_coe w (WithAbs.toAbs w.1 x)

lemma norm_fin (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    ‖algebraMap K (v.adicCompletion K) x‖ = HeightOneSpectrum.adicAbv K v x :=
  FinitePlace.norm_embedding v x

lemma pabs_le {x r : K} {b : FS K S} {R : ℝ} (hR : 1 ≤ R) (hb : ‖b‖ ≤ R)
    (h : toFS K S x = toFS K S r * b) (v : InfinitePlace K ⊕ S) :
    pabs K S v x ≤ pabs K S v r * R ^ 2 := by
  rcases v with w | v
  · have h1 := congrFun (congrArg Prod.fst h) w
    have h2 := congrArg norm h1
    simp only [toFS, Prod.fst_mul, Pi.mul_apply, norm_mul, norm_inf] at h2
    have h3 : ‖b.1 w‖ ≤ R := (norm_le_pi_norm _ w).trans ((norm_fst_le b).trans hb)
    have hm : w.mult ≤ 2 := by unfold InfinitePlace.mult; split_ifs <;> omega
    simp only [pabs]
    rw [h2, mul_pow]
    gcongr
    exact (pow_le_pow_left₀ (norm_nonneg _) h3 _).trans (pow_le_pow_right₀ hR hm)
  · have h1 := congrFun (congrArg Prod.snd h) v
    have h2 := congrArg norm h1
    simp only [toFS, Prod.snd_mul, Pi.mul_apply, norm_mul, norm_fin] at h2
    have h3 : ‖b.2 v‖ ≤ R := (norm_le_pi_norm _ v).trans ((norm_snd_le b).trans hb)
    simp only [pabs]
    rw [h2]
    have := (HeightOneSpectrum.adicAbv K v.1).nonneg r
    gcongr
    nlinarith

lemma NS_tendsto : Tendsto (NS K S) (rInfS K S) atTop := by
  classical
  rw [tendsto_atTop]
  intro T
  have hv : ∀ v : InfinitePlace K ⊕ S, ∀ᶠ r in rInfS K S, max T 1 ≤ pabs K S v r := fun v =>
    ((tendsto_comap (f := pabs K S v)).mono_left (iInf_le _ v)).eventually_ge_atTop _
  filter_upwards [eventually_all.2 hv] with r hr
  calc T ≤ max T 1 := le_max_left _ _
    _ ≤ (max T 1) ^ Fintype.card (InfinitePlace K ⊕ S) :=
        le_self_pow₀ (le_max_right _ _) Fintype.card_ne_zero
    _ = ∏ _v : InfinitePlace K ⊕ S, max T 1 := by simp
    _ ≤ NS K S r := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun v _ => hr v

/-- The limit `min_v |r|_v → ∞` is not vacuous. -/
lemma rInfS_neBot : (rInfS K S).NeBot := by
  obtain ⟨s, hs⟩ := exists_large (K := K) (S := S)
  have : Tendsto (fun m : ℕ => (0:K) + 1 * (s:K) ^ m) atTop (rInfS K S) :=
    tendsto_iInf.2 fun v => tendsto_comap_iff.2 (pabs_grow v (hs v) one_ne_zero 0)
  exact this.neBot

theorem theorem1bS (K : Type*) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (n : ℕ) (hn : 1 ≤ n) : Theorem1bS K S n := by
  have : NeZero n := ⟨by omega⟩
  intro ε h0 h1
  obtain ⟨X, h2, h3, h4, J, k, hX, hk⟩ := theorem1a_dedekind (OS K S) K n hn ε h0 h1
    (fun j => {k | height k < 2 ^ j}) height_ok
  refine ⟨X, h2, h3, h4, fun B hB => ?_⟩
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 ≤ R ∧ ∀ b ∈ B, ∀ m, ‖b m‖ ≤ R := by
    obtain ⟨R, hR⟩ := hB.exists_norm_le
    exact ⟨max R 1, le_max_right _ _, fun b hb m =>
      ((norm_le_pi_norm b m).trans (hR b hb)).trans (le_max_left _ _)⟩
  set L : ℝ := (R ^ 2) ^ Fintype.card (InfinitePlace K ⊕ S) with hL
  have hL1 : 1 ≤ L := one_le_pow₀ (one_le_pow₀ hR1)
  obtain ⟨C, hC0, hCb⟩ := log_bound hL1
  have hC : ∀ r : K, 1 ≤ NS K S r → (inBoxS X B r).Finite ∧
      ((inBoxS X B r).ncard : ℝ) ≤ C * (1 + Real.log (NS K S r)) := by
    intro r hr
    have hy : 1 ≤ NS K S r * L := by nlinarith
    have hs := sparse_count k (inBoxS X B r) hy (by
      rintro x ⟨hx, b, hb, hxb⟩
      rw [hX] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      refine ⟨j, rfl, ?_⟩
      have h5 : (2:ℝ) ^ j ≤ height (k j) := not_lt.1 (hk j hj)
      refine h5.trans ?_
      have h6 : NS K S r * L = ∏ v, pabs K S v r * R ^ 2 := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]; rfl
      rw [h6]
      exact Finset.prod_le_prod₀ (fun v _ => Real.iSup_nonneg fun i => pabs_nonneg v _)
        fun v _ => ciSup_le fun i => pabs_le hR1 (hR b hb i) (hxb i) v)
    exact ⟨hs.1, hs.2.trans (hCb _ hr)⟩
  refine ⟨⟨C, hC⟩, ?_⟩
  rintro ⟨c, hc0, hc⟩
  have hNn : ∀ r : K, 0 ≤ NS K S r := fun r => Finset.prod_nonneg fun v _ => pabs_nonneg v r
  have hnum : Tendsto (fun r : K => ((inBoxS X B r).ncard : ℝ) / NS K S r ^ n) (rInfS K S)
      (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun r => div_nonneg (by positivity)
      (pow_nonneg (hNn r) _)) ?_ ((log_ratio C).comp NS_tendsto)
    filter_upwards [NS_tendsto.eventually_ge_atTop 1] with r hr
    have hb := (hC r hr).2
    simp only [Function.comp]
    have hp : NS K S r ≤ NS K S r ^ n := le_self_pow₀ hr (by omega)
    exact (div_le_div_of_nonneg_left (by positivity) (by linarith) hp).trans (by gcongr)
  have h := hnum.div hc hc0.ne'
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [NS_tendsto.eventually_ge_atTop 1] with r hr
  have : NS K S r ^ n ≠ 0 := by positivity
  simp only [Pi.div_apply]
  field_simp

end DENSQ2
