import SketchReal.Err
import SketchReal.Tail
import SketchReal.Expect

/-! Conjecture 7.1(c) fails over `ℝ` and over `ℂ`, for every target rank `q`, at every
`n = r = ℓ + 1` in the source's range `q + α < ℓ`. -/

open Matrix MeasureTheory ProbabilityTheory WithLp Module
open scoped ENNReal ComplexOrder

namespace SketchReal

variable {𝕜 : Type} [RCLike 𝕜] {q m k : ℕ}

/-- The scalar error, averaged over the Gaussian vector, is below `β · tail` by a fixed factor. -/
theorem scalar_expect (h : 3 ≤ m * finrank ℝ 𝕜) {a b : Fin m} (hab : a ≠ b) :
    ∃ c η : ℝ, 0 < η ∧ ∀ l : Fin q ⊕ Fin m → ℝ, Spec l a b →
      ∫⁻ z : Eu 𝕜 q m, ENNReal.ofReal (eN c l (sqv 𝕜 q m z)) ∂(stdGaussian (Eu 𝕜 q m)) ≤
        ENNReal.ofReal ((beta 𝕜 q m - η) * ∑ j, l (.inr j)) := by
  have hm : 0 < m := Fin.pos a
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hqm : (0 : ℝ) < q + m := by positivity
  set κ := kap 𝕜 q a b with hκ
  have k0 : 0 < κ := kap_pos a b
  have k1 : κ ≤ 1 := kap_le a b
  set c := κ / 8 with hc
  have c0 : 0 < c := by positivity
  have c1 : c ≤ 1 / 8 := by linarith
  refine ⟨c, min (c ^ 2 / ((q + m) * m)) (κ / (8 * m)), by positivity, fun l hl => ?_⟩
  set η := min (c ^ 2 / ((q + m) * m)) (κ / (8 * m)) with hη
  set T := ∑ j, l (.inr j) with hT
  have la := hl.pos (.inr a)
  have lb := hl.pos (.inr b)
  have hTm : T ≤ m * l (.inr a) := by
    calc T ≤ ∑ _j : Fin m, l (.inr a) := Finset.sum_le_sum fun j _ => hl.le j
      _ = _ := by simp
  have hmeas : Measurable fun z : Eu 𝕜 q m => eN c l (sqv 𝕜 q m z) := by
    unfold eN sN gN hN; fun_prop
  have hn : ∀ z : Eu 𝕜 q m, 0 ≤ eN c l (sqv 𝕜 q m z) := fun z => abs_nonneg _
  rcases le_total (c * l (.inr a)) (l (.inr b)) with hs | hs
  · have key := expect_le h a b hmeas hn (l := fun j => l (.inr j)) (fun j => (hl.pos _).le)
      (w := 0) (d := 0) (e := c * (l (.inr b) / (q + m))) le_rfl le_rfl (by positivity)
      (fun z hz => by simpa using eN_big hl hab hz c0.le hs)
    refine key.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : η * T ≤ c ^ 2 / ((q + m) * m) * (m * l (.inr a)) :=
      mul_le_mul (min_le_left _ _) hTm (Finset.sum_nonneg fun j _ => (hl.pos _).le) (by positivity)
    have h2 : c ^ 2 / ((q + m) * m) * (m * l (.inr a)) = c * (c * l (.inr a) / (q + m)) := by
      field_simp
    have h3 : c * (c * l (.inr a) / (q + m)) ≤ c * (l (.inr b) / (q + m)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs hqm.le) c0.le
    linarith
  · have key := expect_le h a b hmeas hn (l := fun j => l (.inr j)) (fun j => (hl.pos _).le)
      (w := 1 / 2 * ((1 - c) ^ 2 * l (.inr a))) (d := c * l (.inr a)) (e := 0) (by positivity)
      (by positivity) le_rfl
      (fun z hz => by simpa using eN_small hl hab hz c0.le (by linarith) hs)
    refine key.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : η * T ≤ κ / (8 * m) * (m * l (.inr a)) :=
      mul_le_mul (min_le_right _ _) hTm (Finset.sum_nonneg fun j _ => (hl.pos _).le) (by positivity)
    have h2 : κ / (8 * m) * (m * l (.inr a)) = κ * l (.inr a) / 8 := by field_simp
    have h3 : (49 / 64 : ℝ) ≤ (1 - c) ^ 2 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ κ * l (.inr a))
    have h5 : c * l (.inr a) = κ * l (.inr a) / 8 := by rw [hc]; ring
    have h6 : 0 < κ * l (.inr a) := by positivity
    rw [← hκ]
    linarith

theorem posDef_of_rank {n : ℕ} (H : Matrix (Fin n) (Fin n) 𝕜) (hH : H.PosSemidef)
    (hr : H.rank = n) : H.PosDef := by
  have hdet : H.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.2 h0
    have h1 := H.mulVecLin.finrank_range_add_finrank_ker
    have h2 : finrank 𝕜 H.mulVecLin.range = n := hr
    have h3 : H.mulVecLin.ker = ⊥ := by
      rw [← Submodule.finrank_eq_zero]; simp at h1; omega
    have h4 : v ∈ H.mulVecLin.ker := hv0
    rw [h3] at h4
    exact hv h4
  exact hH.posDef_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hdet.isUnit)

/-- One algorithm beats the constant `β` by a fixed amount, uniformly in `H`. -/
theorem uniform_bound (hk : q + m = k + 1) (hm2 : 2 ≤ m) (h : 3 ≤ m * finrank ℝ 𝕜) :
    ∃ c η : ℝ, 0 < η ∧ ∀ H : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜, H.PosDef →
      ∫⁻ z : EuclideanSpace 𝕜 (Fin (k + 1)),
        ENNReal.ofReal (nuclearNorm (H - alg c (Om z) (H * Om z)))
          ∂(stdGaussian (EuclideanSpace 𝕜 (Fin (k + 1)))) ≤
      ENNReal.ofReal (beta 𝕜 q m - η) * ENNReal.ofReal (tailNuc q H) := by
  have hm : 0 < m := by omega
  have hab : (⟨0, hm⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  obtain ⟨c, η0, hη0, hS⟩ := scalar_expect (𝕜 := 𝕜) (q := q) h hab
  have hb := beta_pos 𝕜 q m hm h
  -- shrink `η` so that `β - η` stays nonnegative
  refine ⟨c, min η0 (beta 𝕜 q m), lt_min hη0 hb, fun H hH => ?_⟩
  set η := min η0 (beta 𝕜 q m) with hη
  have hn : 0 ≤ beta 𝕜 q m - η := sub_nonneg.2 (min_le_right _ _)
  obtain ⟨U, l, hU, hU', hHe, hl⟩ := exists_diag hk hm H hH
  have hUs : Uᴴ * Uᴴᴴ = 1 := by rw [conjTranspose_conjTranspose, hU]
  have hmeas : Measurable fun z : Eu 𝕜 q m => ENNReal.ofReal (eN c l (sqv 𝕜 q m z)) := by
    unfold eN sN gN hN; fun_prop
  calc _ ≤ ∫⁻ z : EuclideanSpace 𝕜 (Fin (k + 1)), ENNReal.ofReal
          (eN c l (sqv 𝕜 q m (app Uᴴ z))) ∂(stdGaussian (EuclideanSpace 𝕜 (Fin (k + 1)))) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_pos (𝕜 := 𝕜) (0 : Fin (k + 1))] with z h0
        have hz : z 0 ≠ 0 := by intro h; simp [h] at h0
        subst hHe
        exact ENNReal.ofReal_le_ofReal (err_le c U hU hU' l hl.pos hH z hz)
    _ = ∫⁻ z : Eu 𝕜 q m, ENNReal.ofReal (eN c l (sqv 𝕜 q m z)) ∂(stdGaussian (Eu 𝕜 q m)) := by
        rw [← std_matrix Uᴴ hUs, lintegral_map hmeas (app Uᴴ).continuous.measurable]
    _ ≤ ENNReal.ofReal ((beta 𝕜 q m - η0) * ∑ j, l (.inr j)) := hS l hl
    _ ≤ ENNReal.ofReal ((beta 𝕜 q m - η) * tailNuc q H) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hT : 0 ≤ ∑ j, l (.inr j) := Finset.sum_nonneg fun j _ => (hl.pos _).le
        have h1 : ∑ j, l (.inr j) ≤ tailNuc q H := by
          rw [hHe]; exact tail_ge hk U hU' hl
        have h2 : beta 𝕜 q m - η0 ≤ beta 𝕜 q m - η := by linarith [min_le_left η0 (beta 𝕜 q m)]
        exact (mul_le_mul_of_nonneg_right h2 hT).trans (mul_le_mul_of_nonneg_left h1 hn)
    _ = _ := ENNReal.ofReal_mul hn

/-- The source's constant at `ℓ = k`, `n = r = k + 1` is `β`. -/
theorem const_eq (hk : q + m = k + 1) (h : q + alpha 𝕜 < k) :
    (((k + 1 : ℕ) - (k : ℕ) : ℝ) / ((k + 1 : ℕ) - q)) * (1 + q / ((k : ℕ) - q - alpha 𝕜)) =
      beta 𝕜 q m := by
  have hm : (m : ℝ) = k + 1 - q := by
    have : ((q + m : ℕ) : ℝ) = (k + 1 : ℕ) := by rw [hk]
    push_cast at this; linarith
  have h' : (q : ℝ) + alpha 𝕜 < k := by exact_mod_cast h
  have e1 : ((k + 1 : ℕ) : ℝ) - (k : ℕ) = 1 := by push_cast; ring
  unfold beta
  rcases dim_cases 𝕜 with d | d
  · have hα : alpha 𝕜 = 1 := by unfold alpha; rw [d]
    rw [hα, Nat.cast_one] at h'
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = k - q - 1 := ⟨_, rfl⟩
    have hm2 : (m : ℝ) = y + 2 := by rw [hm, hy]; ring
    have e2 : ((k + 1 : ℕ) : ℝ) - q = y + 2 := by rw [hy]; push_cast; ring
    have e3 : (y + 2) * 1 - 2 = y := by ring
    rw [hα, d, e1, e2, Nat.cast_one, ← hy, hm2, e3, mul_one]
    ring
  · have hα : alpha 𝕜 = 0 := by unfold alpha; rw [d]
    rw [hα, Nat.cast_zero] at h'
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = k - q := ⟨_, rfl⟩
    have hm2 : (m : ℝ) = x + 1 := by rw [hm, hx]; ring
    have e2 : ((k + 1 : ℕ) : ℝ) - q = x + 1 := by rw [hx]; push_cast; ring
    have e3 : (x + 1) * 2 - 2 = 2 * x := by ring
    have e4 : (q : ℝ) * 2 / (2 * x) = q / x := by
      rw [mul_comm (q : ℝ) 2]; exact mul_div_mul_left _ _ two_ne_zero
    rw [hα, d, e1, e2, Nat.cast_zero, sub_zero, ← hx, hm2, Nat.cast_ofNat, e3, e4]
    ring

/-- Conjecture 7.1(c) fails at `n = r = k + 1`, `ℓ = k`, for every `q` with `q + α < k`,
over the real and over the complex numbers. -/
theorem not_nystromOptimalAt (𝕜 : Type) [RCLike 𝕜] (q k : ℕ) (h : q + alpha 𝕜 < k) :
    ¬ NystromOptimalAt.{0} 𝕜 (k + 1) k (k + 1) q := by
  intro hN
  obtain ⟨m, hk⟩ : ∃ m, q + m = k + 1 := ⟨k + 1 - q, by omega⟩
  have hd : 2 ≤ m ∧ 3 ≤ m * finrank ℝ 𝕜 := by
    unfold alpha at h
    rcases dim_cases 𝕜 with d | d <;> rw [d] at h ⊢ <;> omega
  obtain ⟨c, η, hη, hU⟩ := uniform_bound (𝕜 := 𝕜) hk hd.1 hd.2
  have hm : Measurable fun z : EuclideanSpace 𝕜 (Fin (k + 1)) => Om (k := k) z :=
    Om_meas.comp (by fun_prop)
  have h1 := hN (EuclideanSpace 𝕜 (Fin (k + 1))) (stdGaussian (EuclideanSpace 𝕜 (Fin (k + 1))))
    (fun z => Om z) hm (by
      filter_upwards [ae_pos (𝕜 := 𝕜) (0 : Fin (k + 1))] with z h0
      exact Om_rank z (by intro h; simp [h] at h0)) (alg c) (alg_meas c)
  have hle := h1.trans (iSup_le fun H => iSup_le fun hH => iSup_le fun hr =>
    ENNReal.div_le_of_le_mul (hU H (posDef_of_rank H hH hr)))
  rw [const_eq hk h] at hle
  exact absurd hle (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff (beta_pos 𝕜 q m (by omega) hd.2)).2
    (by linarith)))

/-- Over `ℝ` and over `ℂ`, no target rank `q` satisfies Conjecture 7.1(c). -/
theorem fails_for_every_q (𝕜 : Type) [RCLike 𝕜] (q : ℕ) :
    ∃ n l r : ℕ, q + alpha 𝕜 < l ∧ l ≤ r ∧ r ≤ n ∧ ¬ NystromOptimalAt.{0} 𝕜 n l r q :=
  ⟨_, q + alpha 𝕜 + 1, _, by omega, by omega, le_rfl,
    not_nystromOptimalAt 𝕜 q (q + alpha 𝕜 + 1) (by omega)⟩

/-- Conjecture 7.1(c) is false as stated, over `ℝ` and over `ℂ`. -/
theorem partC : ¬ NystromOptimal.{0} ℝ ∧ ¬ NystromOptimal.{0} ℂ := by
  constructor
  · obtain ⟨n, l, r, h1, h2, h3, h⟩ := fails_for_every_q ℝ 0
    exact fun hN => h (hN n l r 0 h1 h2 h3)
  · obtain ⟨n, l, r, h1, h2, h3, h⟩ := fails_for_every_q ℂ 0
    exact fun hN => h (hN n l r 0 h1 h2 h3)

/-- It is also false if ranks are positive integers (`q ≥ 1`). -/
theorem partC_pos : ¬ NystromOptimalPos.{0} ℝ ∧ ¬ NystromOptimalPos.{0} ℂ := by
  constructor
  · obtain ⟨n, l, r, h1, h2, h3, h⟩ := fails_for_every_q ℝ 1
    exact fun hN => h (hN n l r 1 le_rfl h1 h2 h3)
  · obtain ⟨n, l, r, h1, h2, h3, h⟩ := fails_for_every_q ℂ 1
    exact fun hN => h (hN n l r 1 le_rfl h1 h2 h3)

end SketchReal
