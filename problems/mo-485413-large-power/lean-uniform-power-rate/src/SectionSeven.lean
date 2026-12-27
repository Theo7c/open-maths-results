/-
Section 7 for the product of projections (steps M9 to M11) and the union over all powers (the
Gaussian half of M12): `section_seven_det`, `gaussian_section_seven`, `gaussian_all_powers`.
-/
import Frame
import MiddleMargin
import SectionSixProb

set_option autoImplicit false

namespace B301

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix.Norms.L2Operator ENNReal

section det
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- The event of section 7: the one of section 5, the upper half of (E2) and (G4). -/
def EventSeven (X : Mat) : Prop :=
  EventPow X ∧
    (∀ k : Fin d, 8 * Real.log d ≤ (k : ℝ) + 1 → (k : ℝ) + 1 ≤ √cAbs / 40 * d →
      gEig ((1 / √d : ℝ) • X) k ≤ CAbs * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2) ∧
    ∀ k : Fin d, (k : ℕ) = 0 → 1 / (4 * Real.exp 8 * (d : ℝ) ^ 8) ≤ gEig ((1 / √d : ℝ) • X) k

/-- What "`d` large" means in section 7. -/
structure LargeD (c : ℝ) (d : ℕ) : Prop where
  one : 1 ≤ d
  log1 : 1 ≤ Real.log d
  logc : 1 / (81 * CAbs) / c ≤ Real.log d
  dV : 20 * Vf ≤ d
  logd : Real.log d ^ 2 ≤ c * d
  T : (d : ℝ) ^ (-(1 / 10) : ℝ) ≤ c * (64 / 12000)
  Gm : 81 * CAbs * Real.log d ^ 2 / (d : ℝ) ^ 2 ≤ 1 / 20
  idx : 8 * Real.log d + 1 ≤ √cAbs / 40 * d
  JT : 128 * 47 ^ 2 * (8 * Real.log d * (d : ℝ) ^ (-(1 / 10) : ℝ)) ≤ 1
  kap : Real.exp 7 * (d : ℝ) ^ (-(1 / 3) : ℝ) ≤ 1 / 1000
  n1 : 2 * ((d : ℝ) ^ 2 * (2 / 3 : ℝ) ^ d) + 4 * (d : ℝ) ^ (-(7 / 30) : ℝ)
    ≤ Real.exp (-(3 * Vf)) / 2
  n2 : 2 * ((d : ℝ) ^ 9 * (2 / 3 : ℝ) ^ d)
      + 2 * ((d : ℝ) ^ 8 * Real.exp (-(1 / (80 * Real.exp 7) * (d : ℝ) ^ (1 / 3 : ℝ))))
    ≤ 1 / (4 * Real.exp 8 * (16 * 47 ^ 2))

lemma log_pow_tendsto (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun d : ℕ => Real.log d ^ k * (d : ℝ) ^ (-a)) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_rpow_atTop (k : ℝ) ha).tendsto_div_nhds_zero).comp
    tendsto_natCast_atTop_atTop
  refine h.congr fun d => ?_
  simp only [Function.comp, Real.rpow_natCast]
  rw [Real.rpow_neg (Nat.cast_nonneg d), div_eq_mul_inv]

lemma rpow_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun d : ℕ => (d : ℝ) ^ (-a)) atTop (𝓝 0) := by
  simpa using log_pow_tendsto 0 ha

lemma pow_geom_tendsto (k : ℕ) :
    Tendsto (fun d : ℕ => (d : ℝ) ^ k * (2 / 3 : ℝ) ^ d) atTop (𝓝 0) :=
  tendsto_pow_const_mul_const_pow_of_abs_lt_one k (by norm_num [abs_of_pos])

lemma eventually_largeD {c : ℝ} (hc : 0 < c) : ∀ᶠ d : ℕ in atTop, LargeD c d := by
  have hC := CAbs_pos
  have hcA := cAbs_pos
  have hlog : Tendsto (fun d : ℕ => Real.log d) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have small : ∀ {f : ℕ → ℝ}, Tendsto f atTop (𝓝 0) → ∀ ε : ℝ, 0 < ε → ∀ᶠ d in atTop, f d ≤ ε :=
    fun h ε hε => h.eventually (ge_mem_nhds hε)
  have e1 := small (log_pow_tendsto 2 one_pos) c hc
  have e2 := small ((log_pow_tendsto 2 two_pos).const_mul (81 * CAbs) |>.trans (by simp))
    (1 / 20) (by norm_num)
  have e3 := small (((log_pow_tendsto 1 one_pos).const_mul 9).trans (by simp))
    (√cAbs / 40) (by positivity)
  have e4 := small (((log_pow_tendsto 1 (by norm_num : (0 : ℝ) < 1 / 10)).const_mul
    (128 * 47 ^ 2 * 8)).trans (by simp)) 1 one_pos
  have e5 := small (((rpow_tendsto (by norm_num : (0 : ℝ) < 1 / 3)).const_mul
    (Real.exp 7)).trans (by simp)) (1 / 1000) (by norm_num)
  have e6 := small ((((pow_geom_tendsto 2).const_mul 2).add
    ((rpow_tendsto (by norm_num : (0 : ℝ) < 7 / 30)).const_mul 4)).trans (by simp))
    (Real.exp (-(3 * Vf)) / 2) (by positivity)
  have hexp : Tendsto (fun d : ℕ => (d : ℝ) ^ 8
      * Real.exp (-(1 / (80 * Real.exp 7) * (d : ℝ) ^ (1 / 3 : ℝ)))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 24 (1 / (80 * Real.exp 7))
      (by positivity)).comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
        tendsto_natCast_atTop_atTop)
    refine h.congr fun d => ?_
    simp only [Function.comp]
    rw [← Real.rpow_mul (Nat.cast_nonneg d), neg_mul]
    norm_num
  have e7 := small ((((pow_geom_tendsto 9).const_mul 2).add (hexp.const_mul 2)).trans (by simp))
    (1 / (4 * Real.exp 8 * (16 * 47 ^ 2))) (by positivity)
  filter_upwards [e1, e2, e3, e4, e5, e6, e7,
    small (rpow_tendsto (by norm_num : (0 : ℝ) < 1 / 10)) (c * (64 / 12000)) (by positivity),
    hlog.eventually (eventually_ge_atTop 1),
    hlog.eventually (eventually_ge_atTop (1 / (81 * CAbs) / c)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (20 * Vf)),
    eventually_ge_atTop 1] with d h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have hd0 : (0 : ℝ) < d := by exact_mod_cast h12
  have r1 : (d : ℝ) ^ (-1 : ℝ) = (d : ℝ)⁻¹ := by rw [Real.rpow_neg_one]
  have r2 : (d : ℝ) ^ (-2 : ℝ) = ((d : ℝ) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hd0.le]; norm_num
  rw [r1, ← div_eq_mul_inv, div_le_iff₀ hd0] at h1
  rw [r2, ← div_eq_mul_inv, ← mul_div_assoc] at h2
  rw [r1, pow_one, ← div_eq_mul_inv, ← mul_div_assoc, div_le_iff₀ hd0] at h3
  exact ⟨h12, h9, h10, h11, h1, h8, h2, by linarith, by rw [pow_one] at h4; linarith, h5, h6, h7⟩

/-- **Section 7 (steps M9, M10, M11), deterministic.** For every `c > 0` and all `d ≥ d₀(c)`: on
`EventSeven` there is no failure at any `s ≥ c d²/(log d)²` with `s g₁ < 10`. -/
theorem section_seven_det {c : ℝ} (hc : 0 < c) : ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ∀ X : Matrix (Fin d) (Fin d) ℝ, EventSeven X → ∀ k₁ : Fin d, (k₁ : ℕ) = 0 → ∀ s : ℕ,
      c * (d : ℝ) ^ 2 / Real.log d ^ 2 ≤ s → s * gEig ((1 / √d : ℝ) • X) k₁ < 10 →
      frobSq (projProduct X ^ s) ≤ (projProduct X ^ s).trace := by
  classical
  have hC := CAbs_pos
  set c₂ : ℝ := 1 / (81 * CAbs) with hc₂
  have hc₂0 : 0 < c₂ := by positivity
  obtain ⟨d₁, h1⟩ := section_five_det hc₂0
  obtain ⟨d₂, h2⟩ := eventually_atTop.1 (eventually_largeD hc)
  refine ⟨max d₁ d₂, fun d hd X hX k₁ hk₁ s hs hs10 => ?_⟩
  have hF := h1 d ((le_max_left _ _).trans hd) X hX.1
  have hL := h2 d ((le_max_right _ _).trans hd)
  obtain ⟨⟨hE1, hE2, -⟩, hup, hg4⟩ := hX
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hL.one
  set l := Real.log d with hl
  have hl0 : 0 < l := by linarith [hL.log1]
  obtain ⟨B, L, e, hA, hB, htr, hfr, hbd⟩ := exists_frame hL.one hE1
  set g : Fin d → ℝ := gEig ((1 / √d : ℝ) • X) with hg
  rw [← htr, ← hfr]
  -- the index `⌊8 log d⌋`
  have hfl := Nat.floor_le (by positivity : 0 ≤ 8 * l)
  have hfl2 := Nat.lt_floor_add_one (8 * l)
  have hcA1 : √cAbs / 40 ≤ 1 := by
    have : √cAbs ≤ 1 := Real.sqrt_le_one.2 cAbs_le_one
    linarith
  have hj₀ : ⌊8 * l⌋₊ < d := by
    have h3 : (⌊8 * l⌋₊ : ℝ) < d := by
      calc _ < 8 * l + 1 := by linarith
        _ ≤ √cAbs / 40 * d := hL.idx
        _ ≤ 1 * d := by gcongr
        _ = d := one_mul _
    exact_mod_cast h3
  set j₀ : Fin d := ⟨⌊8 * l⌋₊, hj₀⟩ with hj
  have hjv : ((j₀ : ℕ) : ℝ) = (⌊8 * l⌋₊ : ℝ) := rfl
  have hlow := hE2 j₀ (by rw [hjv]; exact hfl2.le)
  have hupp := hup j₀ (by rw [hjv]; exact hfl2.le) (by rw [hjv]; linarith [hL.idx])
  rw [hjv] at hlow hupp
  have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  have hsd : (d : ℝ) ≤ s := by
    refine le_trans ?_ hs
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hL.logd hd0.le
    linarith
  have hds : d ≤ s := by exact_mod_cast hsd
  have hgeom : (2 / 3 : ℝ) ^ s ≤ (2 / 3 : ℝ) ^ d :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hds
  set T := (d : ℝ) ^ (-(1 / 10) : ℝ) with hT
  set η := (d : ℝ) ^ (-(1 / 3) : ℝ) with hη
  have hT0 : 0 < T := Real.rpow_pos_of_pos hd0 _
  have hη0 : 0 < η := Real.rpow_pos_of_pos hd0 _
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hL.one
  have hT1 : T ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hd1 (by norm_num)
  have hη1 : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hd1 (by norm_num)
  have hTd : 1 ≤ T * d := by
    have : (d : ℝ) ^ (-1 : ℝ) ≤ T := Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
    rw [Real.rpow_neg_one] at this
    calc (1 : ℝ) = (d : ℝ)⁻¹ * d := by field_simp
      _ ≤ _ := by gcongr
  have hTη : η = T * (d : ℝ) ^ (-(7 / 30) : ℝ) := by
    rw [hT, hη, ← Real.rpow_add hd0]; norm_num
  have hgeo0 : (0 : ℝ) < (2 / 3 : ℝ) ^ d := by positivity
  refine seven_core hA (g := fun i => g (e i)) hB (fun i => (gEig_le_norm _ _).trans hE1.1)
    (N₀ := c₂ * (d : ℝ) ^ 2 / l ^ 3) (J := 8 * l) (T := T)
    (Gm := 81 * CAbs * l ^ 2 / (d : ℝ) ^ 2) (gm := 1 / (4 * Real.exp 8 * (d : ℝ) ^ 8)) hη0
    (fun n hn => hbd n η hη0.le (hF n hn).2.1) ?_ (by linarith [hL.dV])
    (i₀ := e.symm k₁) (j₀ := e.symm j₀) (by simpa using hs10) (by positivity)
    (by simpa using hg4 k₁ hk₁) hT0 hT1 ?_ ?_ ?_ hL.Gm ?_ hL.JT hL.kap ?_ ?_
  · refine le_trans ?_ hs
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : c₂ ≤ c * l := by have := (div_le_iff₀ hc).1 hL.logc; linarith
    calc c₂ * (d : ℝ) ^ 2 * l ^ 2 ≤ c * l * (d : ℝ) ^ 2 * l ^ 2 := by gcongr
      _ = _ := by ring
  · simp only [Equiv.apply_symm_apply]
    calc T ≤ c * (64 / 12000) := hL.T
      _ = c * (d : ℝ) ^ 2 / l ^ 2 * (1 / 12000 * (8 * l) ^ 2 / (d : ℝ) ^ 2) := by
          field_simp; norm_num
      _ ≤ s * (1 / 12000 * ((⌊8 * l⌋₊ : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2) := by
          gcongr
      _ ≤ _ := by gcongr
  · simp only [Equiv.apply_symm_apply]
    refine hupp.trans ?_
    have h3 : (⌊8 * l⌋₊ : ℝ) + 1 ≤ 9 * l := by linarith [hL.log1]
    calc _ ≤ CAbs * (9 * l) ^ 2 / (d : ℝ) ^ 2 := by gcongr
      _ = _ := by ring
  · refine le_trans ?_ hfl
    have h3 := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun i => g (e i) < g (e (e.symm j₀)))
      (t := Finset.range ⌊8 * l⌋₊) (fun i => ((e i : Fin d) : ℕ))
      (fun i hi => by
        have h4 : g (e i) < g (e (e.symm j₀)) := (Finset.mem_filter.1 hi).2
        rw [Equiv.apply_symm_apply] at h4
        have h5 : e i < j₀ := (gEig_mono _).reflect_lt h4
        exact Finset.mem_coe.2 (Finset.mem_range.2 (Fin.lt_def.1 h5)))
      (fun i _ j _ h => e.injective (Fin.ext h))
    rw [Finset.card_range] at h3
    exact_mod_cast h3
  · have : c₂ * (d : ℝ) ^ 2 / l ^ 3 * (81 * CAbs * l ^ 2 / (d : ℝ) ^ 2) = 1 / l := by
      rw [hc₂]; field_simp
    rw [this, div_le_one hl0]; exact hL.log1
  · have h3 : 2 * d * (2 / 3 : ℝ) ^ s ≤ T * (2 * ((d : ℝ) ^ 2 * (2 / 3 : ℝ) ^ d)) := by
      calc _ ≤ 2 * d * (2 / 3 : ℝ) ^ d := by gcongr
        _ = 1 * (2 * d * (2 / 3 : ℝ) ^ d) := (one_mul _).symm
        _ ≤ T * d * (2 * d * (2 / 3 : ℝ) ^ d) := by gcongr
        _ = _ := by ring
    have h4 : η * (3 + η) ≤ T * (4 * (d : ℝ) ^ (-(7 / 30) : ℝ)) := by
      calc _ ≤ η * 4 := by gcongr; linarith
        _ = _ := by rw [hTη]; ring
    have h5 := mul_le_mul_of_nonneg_left hL.n1 hT0.le
    linarith
  · have hd8 : (0 : ℝ) < (d : ℝ) ^ 8 := by positivity
    have e1 : 1 / (80 * (Real.exp 7 * η)) = 1 / (80 * Real.exp 7) * (d : ℝ) ^ (1 / 3 : ℝ) := by
      rw [hη, Real.rpow_neg hd0.le]; field_simp
    rw [e1]
    set Q := Real.exp (-(1 / (80 * Real.exp 7) * (d : ℝ) ^ (1 / 3 : ℝ))) with hQ
    refine le_of_mul_le_mul_left ?_ hd8
    calc (d : ℝ) ^ 8 * (2 * d * (2 / 3 : ℝ) ^ s + 2 * Q)
        ≤ (d : ℝ) ^ 8 * (2 * d * (2 / 3 : ℝ) ^ d + 2 * Q) := by gcongr
      _ = 2 * ((d : ℝ) ^ 9 * (2 / 3 : ℝ) ^ d) + 2 * ((d : ℝ) ^ 8 * Q) := by ring
      _ ≤ _ := hL.n2
      _ = _ := by field_simp

end det

section prob
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma gaussian_eventSeven {d : ℕ} {X : Ω → Matrix (Fin d) (Fin d) ℝ} (hX : IsGaussianMatrix X P)
    (hd : 88000 ≤ d) : P {ω | ¬ EventSeven (X ω)} ≤ ENNReal.ofReal (19 / d) := by
  have hd1 : (88000 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have h1 := gaussian_eventPow hX hd
  have h2 := (gaussian_gk_upper_all hX (8 * Real.log d)).trans
    (ENNReal.ofReal_le_ofReal (show 2 * Real.exp (-(8 * Real.log d)) ≤ 2 / (d : ℝ) ^ 2 by
      have e : Real.exp (-(8 * Real.log d)) = 1 / (d : ℝ) ^ 8 := by
        rw [Real.exp_neg, one_div, show (8 : ℝ) * Real.log d = ((8 : ℕ) : ℝ) * Real.log d by
          norm_num, Real.exp_nat_mul, Real.exp_log hd0]
      rw [e, mul_one_div]
      gcongr
      · linarith
      · norm_num))
  have h3 := gaussian_G4 hX (by omega) (k := ⟨0, by omega⟩) rfl
  have hsub : {ω | ¬ EventSeven (X ω)} ⊆ {ω | ¬ EventPow (X ω)} ∪
      ({ω | ¬ ∀ k : Fin d, 8 * Real.log d ≤ (k : ℝ) + 1 → (k : ℝ) + 1 ≤ √cAbs / 40 * d →
          gEig ((1 / √d : ℝ) • X ω) k ≤ CAbs * ((k : ℝ) + 1) ^ 2 / (d : ℝ) ^ 2} ∪
        {ω | gEig ((1 / √d : ℝ) • X ω) ⟨0, by omega⟩ < 1 / (4 * Real.exp 8 * (d : ℝ) ^ 8)}) := by
    intro ω hω
    by_contra hn
    simp only [Set.mem_union, not_or] at hn
    refine hω ⟨not_not.1 hn.1, not_not.1 hn.2.1, fun k hk => ?_⟩
    have : k = ⟨0, by omega⟩ := Fin.ext hk
    rw [this]; exact not_lt.1 hn.2.2
  have hsq : 1 / (d : ℝ) ^ 2 ≤ 1 / d := by
    gcongr; nlinarith
  have h15 : (d : ℝ) ^ (-(3 / 2) : ℝ) ≤ 1 / d := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  calc _ ≤ ENNReal.ofReal (16 / (d : ℝ) ^ 2) + (ENNReal.ofReal (2 / (d : ℝ) ^ 2)
        + ENNReal.ofReal ((d : ℝ) ^ (-(3 / 2) : ℝ))) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add h1
          ((measure_union_le _ _).trans (add_le_add h2 h3))))
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : 16 / (d : ℝ) ^ 2 = 16 * (1 / (d : ℝ) ^ 2) := by ring
        have e2 : 2 / (d : ℝ) ^ 2 = 2 * (1 / (d : ℝ) ^ 2) := by ring
        have e3 : 19 / (d : ℝ) = 19 * (1 / d) := by ring
        rw [e1, e2, e3]; linarith
end prob

/-- **Section 7 for Gaussian matrices.** For every `c > 0` and all large `d`, outside probability
`19/d`: no failure at any `s ≥ c d²/(log d)²` with `s g₁ < 10`, all such `s` on the same `X`. -/
theorem gaussian_section_seven {c : ℝ} (hc : 0 < c) : ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : Ω → Matrix (Fin d) (Fin d) ℝ}, IsGaussianMatrix X P →
      P {ω | ¬ ∀ k₁ : Fin d, (k₁ : ℕ) = 0 → ∀ s : ℕ, c * (d : ℝ) ^ 2 / Real.log d ^ 2 ≤ s →
          s * gEig ((1 / √d : ℝ) • X ω) k₁ < 10 →
          frobSq (projProduct (X ω) ^ s) ≤ (projProduct (X ω) ^ s).trace}
        ≤ ENNReal.ofReal (19 / d) := by
  obtain ⟨d₀, h⟩ := section_seven_det hc
  refine ⟨max d₀ 88000, fun d hd Ω _ P _ X hX => ?_⟩
  exact (measure_mono (Set.ofPred_subset_ofPred.2 fun ω hω hE =>
    hω (h d ((le_max_left _ _).trans hd) _ hE))).trans
    (gaussian_eventSeven hX ((le_max_right _ _).trans hd))

/-- **The rate, for Gaussian matrices**: one absolute `C` such that for every `d ≥ 1`, the
probability that `tr A^s < ‖A^s‖_F²` for SOME `s ≥ 2` is at most `C/d`. -/
theorem gaussian_all_powers : ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : Ω → Matrix (Fin d) (Fin d) ℝ}, IsGaussianMatrix X P →
      P {ω | ¬ ∀ s : ℕ, 2 ≤ s →
          frobSq (projProduct (X ω) ^ s) ≤ (projProduct (X ω) ^ s).trace}
        ≤ ENNReal.ofReal (C / d) := by
  obtain ⟨c, hc, d₁, h1⟩ := gaussian_first_two_ranges
  obtain ⟨d₂, h2⟩ := gaussian_section_seven hc
  have hcG : 0 < cGap := by unfold cGap; positivity
  refine ⟨37 + 19 + (cGap + 10 ^ 9) + (d₁ + d₂ + 2), by positivity, fun d hd Ω _ P _ X hX => ?_⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  by_cases hsm : d < d₁ + d₂ + 2
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ((one_le_div hd0).2 ?_)
    have : (d : ℝ) ≤ d₁ + d₂ + 2 := by exact_mod_cast hsm.le
    linarith
  have p1 := h1 d (by omega) hX
  have p2 := h2 d (by omega) hX
  have p3 := gaussian_section_six_prob hX (by omega) (k₁ := ⟨0, by omega⟩) rfl
  refine (measure_mono (t := {ω | ¬ ∀ s : ℕ, 2 ≤ s → (s : ℝ) ≤ c * (d : ℝ) ^ 2 / Real.log d ^ 2 →
          frobSq (projProduct (X ω) ^ s) ≤ (projProduct (X ω) ^ s).trace} ∪
      ({ω | ¬ ∀ k₁ : Fin d, (k₁ : ℕ) = 0 → ∀ s : ℕ, c * (d : ℝ) ^ 2 / Real.log d ^ 2 ≤ s →
          s * gEig ((1 / √d : ℝ) • X ω) k₁ < 10 →
          frobSq (projProduct (X ω) ^ s) ≤ (projProduct (X ω) ^ s).trace} ∪
        {ω | ¬ (0 < gEig ((1 / √d : ℝ) • X ω) ⟨0, by omega⟩ ∧
          ∀ s : ℕ, 10 ≤ s * gEig ((1 / √d : ℝ) • X ω) ⟨0, by omega⟩ →
          frobSq (projProduct (X ω) ^ s) < (projProduct (X ω) ^ s).trace)})) ?_).trans
    ((measure_union_le _ _).trans ((add_le_add p1 ((measure_union_le _ _).trans
      (add_le_add p2 p3))).trans ?_))
  · intro ω hω
    by_contra hn
    simp only [Set.mem_union, not_or] at hn
    have q1 := not_not.1 hn.1
    have q2 := not_not.1 hn.2.1
    have q3 := not_not.1 hn.2.2
    refine hω fun s hs => ?_
    rcases le_total (s : ℝ) (c * (d : ℝ) ^ 2 / Real.log d ^ 2) with h | h
    · exact q1 s hs h
    · rcases lt_or_ge (s * gEig ((1 / √d : ℝ) • X ω) ⟨0, by omega⟩) 10 with h' | h'
      · exact q2 _ rfl s h h'
      · exact (q3.2 s h').le
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq : 37 / (d : ℝ) ^ 2 ≤ 37 / d := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      gcongr; nlinarith
    calc _ ≤ 37 / (d : ℝ) + (19 / d + (cGap + 10 ^ 9) / d) := add_le_add hsq le_rfl
      _ = (37 + 19 + (cGap + 10 ^ 9)) / d := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
          (by linarith [Nat.cast_nonneg (α := ℝ) d₁, Nat.cast_nonneg (α := ℝ) d₂]) hd0.le

end B301

#print axioms B301.section_seven_det
#print axioms B301.gaussian_section_seven
#print axioms B301.gaussian_all_powers
