import DENSQ2.FRing
import DENSQ2.SMain

/-! # Theorem 1(b) for S-integers of global function fields -/

namespace DENSQ2
open Set Filter Topology IsDedekindDomain
open scoped ENNReal

variable {F : Type*} [Field F] {S : Finset (Place F)} {n : ℕ}

/-- `H(k) = prod_v max_i |k_i|_v`. -/
noncomputable def heightF (k : Fin n → OF S) : ℝ := ∏ v : S, ⨆ i, (v : Place F).abv (k i : F)

lemma heightF_ok [NeZero n] (hS : S.Nonempty) {t : F} (htS : t ∈ OF S)
    (ht : ∀ v ∈ S, 1 < v.abv t) (j : ℕ) (c : Fin n → OF S) (b : Ideal (OF S)) (hb : b ≠ ⊥) :
    ¬ coset c b ⊆ {k | heightF k < 2 ^ j} := by
  have : Nonempty S := hS.to_subtype
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have haF : (a : F) ≠ 0 := fun h => ha0 (Subtype.ext h)
  obtain ⟨m, hm⟩ := (eventually_all.2 fun v : S =>
    (abs_grow (v : Place F).abv (ht v v.2) haF (c 0 : F)).eventually_ge_atTop ((2:ℝ) ^ j)).exists
  intro h
  let s : OF S := ⟨t, htS⟩
  have h1 := h (show (fun i => c i + a * s ^ m) ∈ coset c b from fun i => by
    simpa using b.mul_mem_right _ ha)
  have h2 : heightF (fun i => c i + a * s ^ m) < 2 ^ j := h1
  refine absurd h2 (not_lt.2 ?_)
  calc (2:ℝ) ^ j ≤ ((2:ℝ) ^ j) ^ Fintype.card S :=
        le_self_pow₀ (one_le_pow₀ (by norm_num)) Fintype.card_ne_zero
    _ = ∏ _v : S, (2:ℝ) ^ j := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun v _ =>
        (hm v).trans (le_ciSup (f := fun i => (v : Place F).abv ((c i + a * s ^ m : OF S) : F))
          (finite_range _).bddAbove 0)

lemma norm_toFSF (x : F) (v : S) : ‖toFSF S x v‖ = (v : Place F).abv x :=
  UniformSpace.Completion.norm_coe (E := WithAbs (v : Place F).abv) _

lemma abv_le {x r : F} {b : FSF S} {R : ℝ} (hb : ‖b‖ ≤ R)
    (h : toFSF S x = toFSF S r * b) (v : S) :
    (v : Place F).abv x ≤ (v : Place F).abv r * R := by
  have h2 := congrArg norm (congrFun h v)
  rw [Pi.mul_apply, norm_mul, norm_toFSF, norm_toFSF] at h2
  rw [h2]
  exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm b v).trans hb) ((v : Place F).abv.nonneg r)

lemma NF_tendsto (hS : S.Nonempty) : Tendsto (NF S) (rInfF S) atTop := by
  have : Nonempty S := hS.to_subtype
  rw [tendsto_atTop]
  intro T
  have hv : ∀ v : S, ∀ᶠ r in rInfF S, max T 1 ≤ (v : Place F).abv r := fun v =>
    ((tendsto_comap (f := (v : Place F).abv)).mono_left (iInf_le _ v)).eventually_ge_atTop _
  filter_upwards [eventually_all.2 hv] with r hr
  calc T ≤ max T 1 := le_max_left _ _
    _ ≤ (max T 1) ^ Fintype.card S := le_self_pow₀ (le_max_right _ _) Fintype.card_ne_zero
    _ = ∏ _v : S, max T 1 := by simp
    _ ≤ NF S r := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun v _ => hr v

/-- The limit `min_v |r|_v → ∞` is not vacuous. -/
lemma rInfF_neBot (k : Type*) [Field k] [Finite k] [Algebra k F] [IsFF k F] :
    (rInfF S).NeBot := by
  obtain ⟨t, -, ht⟩ := exists_large_F k S
  have : Tendsto (fun m : ℕ => (0:F) + 1 * t ^ m) atTop (rInfF S) :=
    tendsto_iInf.2 fun v => tendsto_comap_iff.2 (abs_grow _ (ht v v.2) one_ne_zero 0)
  exact this.neBot

theorem theorem1bF_aux (k : Type*) [Field k] [Finite k] [Algebra k F] [IsFF k F]
    (hS : S.Nonempty) (hn : 1 ≤ n) [IsDedekindDomain (OF S)] [IsFractionRing (OF S) F]
    [Ring.HasFiniteQuotients (OF S)] : Theorem1bF S n := by
  have : NeZero n := ⟨by omega⟩
  have : Nonempty S := hS.to_subtype
  have : Countable F := F_countable k
  have : Countable (OF S) := Subtype.val_injective.countable
  have : Infinite (HeightOneSpectrum (OF S)) := OF_infinite k S hS
  obtain ⟨t, htS, ht⟩ := exists_large_F k S
  intro ε h0 h1
  obtain ⟨X, h2, h3, h4, J, κ, hX, hk⟩ := theorem1a_dedekind (OF S) F n hn ε h0 h1
    (fun j => {k | heightF k < 2 ^ j}) (heightF_ok hS htS ht)
  refine ⟨X, h2, h3, h4, fun B hB => ?_⟩
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 ≤ R ∧ ∀ b ∈ B, ∀ m, ‖b m‖ ≤ R := by
    obtain ⟨R, hR⟩ := hB.exists_norm_le
    exact ⟨max R 1, le_max_right _ _, fun b hb m =>
      ((norm_le_pi_norm b m).trans (hR b hb)).trans (le_max_left _ _)⟩
  set L : ℝ := R ^ Fintype.card S with hL
  have hL1 : 1 ≤ L := one_le_pow₀ hR1
  obtain ⟨C, hC0, hCb⟩ := log_bound hL1
  have hC : ∀ r : F, 1 ≤ NF S r → (inBoxF X B r).Finite ∧
      ((inBoxF X B r).ncard : ℝ) ≤ C * (1 + Real.log (NF S r)) := by
    intro r hr
    have hy : 1 ≤ NF S r * L := by nlinarith
    have hs := sparse_count κ (inBoxF X B r) hy (by
      rintro x ⟨hx, b, hb, hxb⟩
      rw [hX] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      refine ⟨j, rfl, ?_⟩
      have h5 : (2:ℝ) ^ j ≤ heightF (κ j) := not_lt.1 (hk j hj)
      refine h5.trans ?_
      have h6 : NF S r * L = ∏ v : S, (v : Place F).abv r * R := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]; rfl
      rw [h6]
      exact Finset.prod_le_prod₀
        (fun v _ => Real.iSup_nonneg fun i => (v : Place F).abv.nonneg _)
        fun v _ => ciSup_le fun i => abv_le (hR b hb i) (hxb i) v)
    exact ⟨hs.1, hs.2.trans (hCb _ hr)⟩
  refine ⟨⟨C, hC⟩, ?_⟩
  rintro ⟨c, hc0, hc⟩
  have hNn : ∀ r : F, 0 ≤ NF S r := fun r => Finset.prod_nonneg fun v _ =>
    (v : Place F).abv.nonneg r
  have hnum : Tendsto (fun r : F => ((inBoxF X B r).ncard : ℝ) / NF S r ^ n) (rInfF S)
      (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun r => div_nonneg (by positivity)
      (pow_nonneg (hNn r) _)) ?_ ((log_ratio C).comp (NF_tendsto hS))
    filter_upwards [(NF_tendsto hS).eventually_ge_atTop 1] with r hr
    have hb := (hC r hr).2
    simp only [Function.comp]
    have hp : NF S r ≤ NF S r ^ n := le_self_pow₀ hr (by omega)
    exact (div_le_div_of_nonneg_left (by positivity) (by linarith) hp).trans (by gcongr)
  have h := hnum.div hc hc0.ne'
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [(NF_tendsto hS).eventually_ge_atTop 1] with r hr
  have : NF S r ^ n ≠ 0 := by positivity
  simp only [Pi.div_apply]
  field_simp

end DENSQ2
