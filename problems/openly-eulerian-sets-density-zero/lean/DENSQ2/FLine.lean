import DENSQ2.FMain

/-! # Theorem 1(b) for function fields is not vacuous

For `F = k(X)`, `S = {∞}` and `n = 1`, the closed unit ball satisfies (B1), with constant `|k|`. -/

namespace DENSQ2
open Set Filter Topology IsDedekindDomain Polynomial WithZero
open scoped ENNReal RatFunc

variable (k : Type*) [Field k] [Finite k]

noncomputable local instance : DecidableEq k⟮X⟯ := Classical.decEq _

instance : IsFF k k⟮X⟯ := by
  have : FunctionField k k⟮X⟯ := inferInstanceAs (FiniteDimensional k⟮X⟯ k⟮X⟯)
  exact isFF_of_functionField k k⟮X⟯

omit [Finite k] in
lemma infty_apply {x : k⟮X⟯} (hx : x ≠ 0) : RatFunc.inftyValuation k x = exp x.intDegree := by
  rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_nonzero k hx]

omit [Finite k] in
lemma X_notMem_infty : (RatFunc.X : k⟮X⟯) ∉ (RatFunc.inftyValuation k).valuationSubring := by
  rw [Valuation.mem_valuationSubring_iff, infty_apply k RatFunc.X_ne_zero, RatFunc.intDegree_X,
    ← exp_zero, exp_le_exp]
  norm_num

/-- The place at infinity of `k(X)`. -/
noncomputable def inftyPlace : Place k⟮X⟯ :=
  place_of_ne_top k (v := (RatFunc.inftyValuation k).valuationSubring)
    fun h => X_notMem_infty k (h ▸ ValuationSubring.mem_top _)

lemma mem_infty {x : k⟮X⟯} : x ∈ (inftyPlace k).ring ↔ RatFunc.inftyValuation k x ≤ 1 := Iff.rfl

lemma mem_infty' {x : k⟮X⟯} (hx : x ≠ 0) : x ∈ (inftyPlace k).ring ↔ x.intDegree ≤ 0 := by
  rw [mem_infty, infty_apply k hx, ← exp_zero, exp_le_exp]

lemma mem_max_infty (x : (inftyPlace k).ring) :
    x ∈ IsLocalRing.maximalIdeal (inftyPlace k).ring ↔ RatFunc.inftyValuation k (x : k⟮X⟯) < 1 := by
  have h := (RatFunc.inftyValuation k).mem_maximalIdeal_iff (a := x)
  exact h

/-- The residue field at infinity is `k`. -/
lemma q_infty : (inftyPlace k).q = Nat.card k := by
  let A := (inftyPlace k).ring
  have hc : ∀ c : k, algebraMap k k⟮X⟯ c ∈ A := const_mem _
  let e : k →+* IsLocalRing.ResidueField A :=
    (IsLocalRing.residue A).comp ((algebraMap k k⟮X⟯).codRestrict A.toSubring hc)
  refine (Nat.card_congr (Equiv.ofBijective e ⟨e.injective, fun y => ?_⟩)).symm
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  have key : ∃ c : k, RatFunc.inftyValuation k ((algebraMap k k⟮X⟯ c) - (x : k⟮X⟯)) < 1 := by
    by_cases hx : RatFunc.inftyValuation k (x : k⟮X⟯) < 1
    · exact ⟨0, by simpa [Valuation.map_neg] using hx⟩
    have hx1 : RatFunc.inftyValuation k (x : k⟮X⟯) = 1 := le_antisymm x.2 (not_lt.1 hx)
    have hx0 : (x : k⟮X⟯) ≠ 0 := by intro h; rw [h, map_zero] at hx1; exact zero_ne_one hx1
    set p := (x : k⟮X⟯).num with hp
    set q := (x : k⟮X⟯).denom with hq
    have hp0 : p ≠ 0 := RatFunc.num_ne_zero hx0
    have hq0 : q ≠ 0 := RatFunc.denom_ne_zero _
    have hd : p.natDegree = q.natDegree := by
      rw [infty_apply k hx0, ← exp_zero] at hx1
      have := exp_injective hx1
      change (p.natDegree : ℤ) - q.natDegree = 0 at this
      omega
    have hqF : algebraMap k[X] k⟮X⟯ q ≠ 0 := RatFunc.algebraMap_ne_zero hq0
    set c := p.leadingCoeff / q.leadingCoeff
    refine ⟨c, ?_⟩
    have hlq : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hq0
    have hc0 : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.2 hp0) hlq
    have h1 : algebraMap k k⟮X⟯ c - (x : k⟮X⟯) =
        algebraMap k[X] k⟮X⟯ (C c * q - p) / algebraMap k[X] k⟮X⟯ q := by
      conv_lhs => rw [← RatFunc.num_div_denom (x : k⟮X⟯)]
      rw [map_sub, map_mul, eq_div_iff hqF, sub_mul, div_mul_cancel₀ _ hqF,
        RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
    rw [h1, map_div₀]
    by_cases h0 : C c * q - p = 0
    · rw [h0, map_zero, map_zero, zero_div]; exact zero_lt_one
    have h2 : (C c * q - p).degree < q.degree := by
      have h3 : (C c * q).degree = p.degree := by
        rw [degree_C_mul hc0, degree_eq_natDegree hq0, degree_eq_natDegree hp0, hd]
      have h4 := degree_sub_lt_left h3 (by rw [Ne, mul_eq_zero, C_eq_zero]; tauto) (by
        rw [leadingCoeff_mul, leadingCoeff_C]; exact div_mul_cancel₀ _ hlq)
      rwa [degree_C_mul hc0] at h4
    have h3 := natDegree_lt_natDegree h0 h2
    rw [infty_apply k (RatFunc.algebraMap_ne_zero h0), infty_apply k hqF,
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial, div_lt_one₀ (zero_lt_iff.2 exp_ne_zero), exp_lt_exp]
    exact_mod_cast h3
  obtain ⟨c, hc'⟩ := key
  refine ⟨c, ?_⟩
  change IsLocalRing.residue A _ = IsLocalRing.residue A x
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  exact (mem_max_infty k _).2 hc'

lemma abv_infty_X : (inftyPlace k).abv RatFunc.X = Nat.card k := by
  have hX0 : (RatFunc.X : k⟮X⟯) ≠ 0 := RatFunc.X_ne_zero
  have hXi : (RatFunc.X : k⟮X⟯)⁻¹ ∈ (inftyPlace k).ring :=
    ((inftyPlace k).ring.mem_or_inv_mem _).resolve_left (X_notMem_infty k)
  let π : (inftyPlace k).ring := ⟨RatFunc.X⁻¹, hXi⟩
  have hvX : RatFunc.inftyValuation k (RatFunc.X : k⟮X⟯) = exp 1 := RatFunc.inftyValuation.X k
  have hgen : (IsDiscreteValuationRing.maximalIdeal (inftyPlace k).ring).asIdeal =
      Ideal.span {π} := by
    ext x
    change x ∈ IsLocalRing.maximalIdeal (inftyPlace k).ring ↔ _
    rw [mem_max_infty, Ideal.mem_span_singleton']
    constructor
    · intro h
      have h1 : RatFunc.X * (x : k⟮X⟯) ∈ (inftyPlace k).ring := by
        by_cases hx0 : (x : k⟮X⟯) = 0
        · rw [hx0, mul_zero]; exact zero_mem _
        rw [infty_apply k hx0, ← exp_zero, exp_lt_exp] at h
        rw [mem_infty, map_mul, hvX, infty_apply k hx0, ← exp_add, ← exp_zero, exp_le_exp]
        omega
      refine ⟨⟨_, h1⟩, Subtype.ext ?_⟩
      change (RatFunc.X : k⟮X⟯) * (x : k⟮X⟯) * (RatFunc.X : k⟮X⟯)⁻¹ = (x : k⟮X⟯)
      rw [mul_right_comm, mul_inv_cancel₀ hX0, one_mul]
    · rintro ⟨a, rfl⟩
      change RatFunc.inftyValuation k ((a : k⟮X⟯) * RatFunc.X⁻¹) < 1
      rw [map_mul, map_inv₀, hvX]
      have h1 : RatFunc.inftyValuation k (a : k⟮X⟯) ≤ 1 := a.2
      refine (mul_le_of_le_one_left' h1).trans_lt ?_
      rw [← exp_neg, ← exp_zero, exp_lt_exp]; norm_num
  have h1 : (inftyPlace k).abv (RatFunc.X⁻¹) = ((inftyPlace k).q : ℝ)⁻¹ := by
    have h2 := (IsDiscreteValuationRing.maximalIdeal (inftyPlace k).ring).adicAbv_of_algebraMap
      (inftyPlace k).one_lt_q (K := k⟮X⟯) π
    refine (show (inftyPlace k).abv (RatFunc.X⁻¹) = _ from h2).trans ?_
    have h3 := HeightOneSpectrum.intValuation_singleton _
      (by rintro h; exact inv_ne_zero hX0 (congrArg Subtype.val h)) hgen
    simp only [HeightOneSpectrum.intAdicAbv, HeightOneSpectrum.intAdicAbvDef]
    change ((WithZeroMulInt.toNNReal _ (HeightOneSpectrum.intValuation _ π) : NNReal) : ℝ) = _
    have h4 : ∀ {e : NNReal} (he : e ≠ 0), WithZeroMulInt.toNNReal he (exp (-1 : ℤ)) = e⁻¹ :=
      fun {e} he => ((WithZeroMulInt.toNNReal_neg_apply he exp_ne_zero).trans
        (show _ = e ^ (-1 : ℤ) from rfl)).trans (zpow_neg_one e)
    rw [h3, h4]
    simp
  rw [map_inv₀, inv_inj, q_infty] at h1
  exact h1

/-- `|x|_∞ = |k| ^ deg x`. -/
lemma abv_infty {x : k⟮X⟯} (hx : x ≠ 0) :
    (inftyPlace k).abv x = (Nat.card k : ℝ) ^ x.intDegree := by
  set d := x.intDegree
  have hX0 : (RatFunc.X : k⟮X⟯) ≠ 0 := RatFunc.X_ne_zero
  have hvX : RatFunc.inftyValuation k (RatFunc.X : k⟮X⟯) = exp 1 := RatFunc.inftyValuation.X k
  have h1 : RatFunc.inftyValuation k (x * RatFunc.X ^ (-d)) = 1 := by
    rw [map_mul, map_zpow₀, hvX, infty_apply k hx, ← exp_zsmul, ← exp_add, ← exp_zero]
    simp [d]
  have h2 : (inftyPlace k).abv (x * RatFunc.X ^ (-d)) = 1 := by
    refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
    · exact ((Place.one_lt_abv _ _).1 h) ((mem_infty k).2 h1.le)
    · have h3 : 1 < (inftyPlace k).abv (x * RatFunc.X ^ (-d))⁻¹ := by
        rw [map_inv₀]
        exact (one_lt_inv₀ ((inftyPlace k).abv.pos
          (mul_ne_zero hx (zpow_ne_zero _ hX0)))).2 h
      refine ((Place.one_lt_abv _ _).1 h3) ((mem_infty k).2 ?_)
      rw [map_inv₀, h1, inv_one]
  rw [map_mul, map_zpow₀, abv_infty_X, zpow_neg] at h2
  exact eq_of_mul_inv_eq_one h2

/-- The set of places `{∞}`. -/
noncomputable def Sinf : Finset (Place k⟮X⟯) := {inftyPlace k}

/-- The ring of `{∞}`-integers of `k(X)` is `k[X]`. -/
lemma mem_OF_infty {x : k⟮X⟯} : x ∈ OF (Sinf k) ↔ ∃ p : k[X], algebraMap k[X] k⟮X⟯ p = x := by
  constructor
  · intro h
    refine HeightOneSpectrum.mem_integers_of_valuation_le_one k⟮X⟯ x fun v => ?_
    have hX : (RatFunc.X : k⟮X⟯) ∈ (v.valuation k⟮X⟯).valuationSubring := by
      rw [Valuation.mem_valuationSubring_iff, ← RatFunc.algebraMap_X]
      exact v.valuation_le_one _
    have hne : (v.valuation k⟮X⟯).valuationSubring ≠ ⊤ := by
      rw [Ne, Valuation.valuationSubring_eq_top_iff, not_not]
      infer_instance
    exact h (place_of_ne_top k hne) fun hS => by
      have h1 := congrArg Place.ring (Finset.mem_singleton.1 hS)
      exact X_notMem_infty k (show (RatFunc.X : k⟮X⟯) ∈ (inftyPlace k).ring from h1 ▸ hX)
  · rintro ⟨p, rfl⟩ v hv
    by_cases hX : (RatFunc.X : k⟮X⟯) ∈ v.ring
    · have h1 := aeval_mem_cap (k := k) (T := {v.ring}) (w := (RatFunc.X : k⟮X⟯))
        (fun u hu => by rw [mem_singleton_iff.1 hu]; exact hX) p v.ring rfl
      rwa [← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply] at h1
    · exfalso
      apply hv
      refine Finset.mem_singleton.2 (Place.ring_injective ?_)
      -- both valuation rings contain `X⁻¹` as a nonunit
      have hle : ∀ y : k⟮X⟯, y ∈ (inftyPlace k).ring → y ∈ v.ring := by
        intro y hy
        by_cases hy0 : y = 0
        · rw [hy0]; exact zero_mem _
        have hvX : 1 < v.ring.valuation (RatFunc.X : k⟮X⟯) :=
          not_le.1 fun h => hX ((v.ring.valuation_le_one_iff _).1 h)
        rw [mem_infty' k hy0, RatFunc.intDegree] at hy
        have h1 : ∀ p : k[X], p ≠ 0 → v.ring.valuation (algebraMap k[X] k⟮X⟯ p) =
            v.ring.valuation (RatFunc.X : k⟮X⟯) ^ p.natDegree := by
          intro p hp
          rw [← val_aeval hX hp, ← RatFunc.algebraMap_X, aeval_algebraMap_apply,
            aeval_X_left_apply]
        rw [← v.ring.valuation_le_one_iff, ← RatFunc.num_div_denom y, map_div₀,
          h1 _ (RatFunc.num_ne_zero hy0), h1 _ (RatFunc.denom_ne_zero y)]
        exact div_le_one_of_le₀ (pow_le_pow_right₀ hvX.le (by omega)) zero_le
      exact (ValuationSubring.eq_of_le_of_ne_top _ hle v.ne_top).symm

/-- The closed unit ball of `F_∞`. -/
def ball : Set (Fin 1 → FSF (Sinf k)) := Metric.closedBall 0 1

lemma NF_infty (r : k⟮X⟯) : NF (Sinf k) r = (inftyPlace k).abv r := by
  rw [NF, Finset.prod_coe_sort (Sinf k) (fun v => v.abv r), Sinf, Finset.prod_singleton]

lemma mem_inBox_ball {r : k⟮X⟯} (hr : r ≠ 0) (x : Fin 1 → OF (Sinf k)) :
    x ∈ inBoxF univ (ball k) r ↔ (inftyPlace k).abv (x 0 : k⟮X⟯) ≤ (inftyPlace k).abv r := by
  have hmem : inftyPlace k ∈ Sinf k := Finset.mem_singleton_self _
  constructor
  · rintro ⟨-, b, hb, h⟩
    have h1 : ‖b 0‖ ≤ 1 := (norm_le_pi_norm b 0).trans (mem_closedBall_zero_iff.1 hb)
    simpa using abv_le h1 (h 0) ⟨_, hmem⟩
  · intro h
    refine ⟨mem_univ _, fun m => toFSF (Sinf k) ((x 0 : k⟮X⟯) / r), ?_, fun m => ?_⟩
    · refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun m =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 ?_)
      rintro ⟨v, hv⟩
      obtain rfl := Finset.mem_singleton.1 hv
      rw [norm_toFSF, map_div₀]
      exact div_le_one_of_le₀ h ((inftyPlace k).abv.nonneg _)
    · rw [Subsingleton.elim m 0]
      funext v
      have : (x 0 : k⟮X⟯) = r * ((x 0 : k⟮X⟯) / r) := by field_simp
      conv_lhs => rw [this]
      simp only [toFSF, Pi.mul_apply, WithAbs.toAbs_mul, map_mul]

lemma ncard_ball {r : k⟮X⟯} (hr : r ≠ 0) (hr0 : 0 ≤ r.intDegree) :
    ((inBoxF univ (ball k) r).ncard : ℝ) = Nat.card k * (inftyPlace k).abv r := by
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le hr0
  have hk1 : (1:ℝ) < Nat.card k := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card k)
  let f : degreeLT k (d + 1) → (Fin 1 → OF (Sinf k)) := fun p _ =>
    ⟨algebraMap k[X] k⟮X⟯ p, (mem_OF_infty k).2 ⟨p, rfl⟩⟩
  have hf : Function.Injective f := fun p q h => Subtype.ext
    (RatFunc.algebraMap_injective k (congrArg Subtype.val (congrFun h 0)))
  have hrange : inBoxF univ (ball k) r = range f := by
    ext x
    rw [mem_inBox_ball k hr]
    obtain ⟨p, hp⟩ := (mem_OF_infty k).1 (x 0).2
    have h1 : (inftyPlace k).abv (x 0 : k⟮X⟯) ≤ (inftyPlace k).abv r ↔ p ∈ degreeLT k (d + 1) := by
      rw [← hp, mem_degreeLT]
      by_cases hp0 : p = 0
      · simp only [hp0, map_zero, degree_zero]
        exact iff_of_true ((inftyPlace k).abv.nonneg _) (WithBot.bot_lt_coe _)
      rw [abv_infty k (RatFunc.algebraMap_ne_zero hp0), abv_infty k hr,
        zpow_le_zpow_iff_right₀ hk1, RatFunc.intDegree_polynomial, hd,
        degree_eq_natDegree hp0]
      norm_cast
      omega
    rw [h1]
    constructor
    · intro h
      exact ⟨⟨p, h⟩, funext fun m => by rw [Subsingleton.elim m 0]; exact Subtype.ext hp⟩
    · rintro ⟨p', rfl⟩
      have : p = p' := RatFunc.algebraMap_injective k hp
      rw [this]; exact p'.2
  have : Fintype k := Fintype.ofFinite k
  have h2 : Nat.card (degreeLT k (d + 1)) = Nat.card k ^ (d + 1) := by
    rw [Nat.card_congr (degreeLTEquiv k (d + 1)).toEquiv]; simp
  rw [hrange, ← image_univ, ncard_image_of_injective _ hf, ncard_univ, h2, abv_infty k hr, hd]
  push_cast
  rw [zpow_natCast, pow_succ']

/-- (B1) holds for the unit ball, with constant `|k|`. -/
theorem b1_ball : B1F (ball k) := by
  have hS : (Sinf k).Nonempty := Finset.singleton_nonempty _
  have hk1 : (1:ℝ) < Nat.card k := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card k)
  refine ⟨Nat.card k, by linarith, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [(NF_tendsto hS).eventually_ge_atTop 1] with r hr
  rw [NF_infty] at hr ⊢
  have hr0 : r ≠ 0 := by rintro rfl; rw [map_zero] at hr; norm_num at hr
  have hd : 0 ≤ r.intDegree := by
    rw [abv_infty k hr0] at hr
    exact (one_le_zpow_iff_right₀ hk1).1 hr
  rw [ncard_ball k hr0 hd, pow_one]
  field_simp

end DENSQ2
