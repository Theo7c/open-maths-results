/-
Copyright 2026 Theo7c. Released under the Apache License 2.0.
Written by an AI model (Claude, Anthropic).
-/
import Hull.Plane

/-!
# From `W` to the hull (Part B), in normalised coordinates
-/

namespace ThreePlanes

/-- Joint convexity of `F` on every plane spanned by one of the three directions and the vertical. -/
def JC (F : E → ℝ → ℝ) : Prop :=
  ∀ d, Dir d → ∀ x : E, ∀ s₁ z₁ s₂ z₂ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    F (x + (a * s₁ + b * s₂) • d) (a * z₁ + b * z₂) ≤
      a * F (x + s₁ • d) z₁ + b * F (x + s₂ • d) z₂

/-- The hull in normalised coordinates. -/
def NH (K : Finset (E × ℝ)) : Set (E × ℝ) :=
  {q | ∀ F, JC F → ∀ m : ℝ, (∀ k ∈ K, F k.1 k.2 ≤ m) → F q.1 q.2 ≤ m}

theorem JC.vert {F : E → ℝ → ℝ} (h : JC F) (p : E) {z₁ z₂ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : F p (a * z₁ + b * z₂) ≤ a * F p z₁ + b * F p z₂ := by
  simpa using h (1, 0) (.inl rfl) p 0 z₁ 0 z₂ a b ha hb hab

theorem dc_lam {u : E → ℝ} (hu : DC Set.univ u) {d : E} (hd : Dir d) (x : E) (s₁ s₂ : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * u (x + s₁ • d) + b * u (x + s₂ • d) ≤ u (x + (a * s₁ + b * s₂) • d) := by
  obtain rfl : a = 1 - b := by linarith
  rcases lt_trichotomy s₁ s₂ with h | rfl | h
  · have := hu d hd x s₁ ((1 - b) * s₁ + b * s₂) s₂ (by nlinarith) (by nlinarith) trivial trivial
    refine le_of_mul_le_mul_left ?_ (sub_pos.2 h)
    linarith
  · rw [show (1 - b) * s₁ + b * s₁ = s₁ by ring]; linarith
  · have := hu d hd x s₂ ((1 - b) * s₁ + b * s₂) s₁ (by nlinarith) (by nlinarith) trivial trivial
    refine le_of_mul_le_mul_left ?_ (sub_pos.2 h)
    linarith

/-- The first inequality defining the hull. -/
theorem jc_sub {u : E → ℝ} (hu : DC Set.univ u) : JC (fun p z => z - u p) := by
  intro d hd x s₁ z₁ s₂ z₂ a b ha hb hab
  have := dc_lam hu hd x s₁ s₂ ha hb hab
  simp only; linarith

theorem jc_refl {F : E → ℝ → ℝ} (h : JC F) : JC (fun p z => F p (-z)) := by
  intro d hd x s₁ z₁ s₂ z₂ a b ha hb hab
  have := h d hd x s₁ (-z₁) s₂ (-z₂) a b ha hb hab
  simp only
  rwa [show -(a * z₁ + b * z₂) = a * -z₁ + b * -z₂ by ring]

/-- The key construction of Lemma 10: a concave function that passes below `(p, z)`. -/
theorem upper {F : E → ℝ → ℝ} (hF : JC F) (h0 : ∀ p z, 0 ≤ F p z) {δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ p, ∃ A, ∀ z, δ / 2 * z ^ 2 - A ≤ F p z) {p : E} {z c : ℝ} (hc : 0 < c)
    (hp : ∀ ζ, z ≤ ζ → c ≤ F p ζ) :
    ∃ u : E → ℝ, DC Set.univ u ∧ (∀ q ζ, F q ζ = 0 → ζ ≤ u q) ∧ u p < z := by
  have amgm : ∀ e ζ : ℝ, 0 < e → ζ ≤ e / 2 * ζ ^ 2 + 1 / (2 * e) := by
    intro e ζ he
    have : e / 2 * ζ ^ 2 + 1 / (2 * e) - ζ = (e * ζ - 1) ^ 2 / (2 * e) := by field_simp; ring
    have : 0 ≤ (e * ζ - 1) ^ 2 / (2 * e) := by positivity
    linarith
  obtain ⟨A, hA⟩ := hg p
  set G := F p (z + 1) with hG
  have hGc : c ≤ G := hp _ (by linarith)
  have hG0 : 0 < G := by linarith
  set X := A + 1 / (2 * δ) - z + 1 with hX
  set l : ℝ := 1 + |X| / c + 1 / G with hl
  have l0 : 0 < l := by positivity
  have bdd : ∀ q, BddAbove (Set.range fun ζ => ζ - l * F q ζ) := by
    intro q
    obtain ⟨A', hA'⟩ := hg q
    refine ⟨l * A' + 1 / (2 * (l * δ)), ?_⟩
    rintro _ ⟨ζ, rfl⟩
    have a := amgm (l * δ) ζ (by positivity)
    have b := mul_le_mul_of_nonneg_left (hA' ζ) l0.le
    simp only; linarith
  refine ⟨fun q => ⨆ ζ, (ζ - l * F q ζ), ?_, ?_, ?_⟩
  · intro d hd x a b c' h1 h2 _ _
    rcases eq_or_lt_of_le h1 with rfl | h1'
    · simp
    rcases eq_or_lt_of_le h2 with rfl | h2'
    · simp
    have cb : 0 < c' - b := by linarith
    have ba : 0 < b - a := by linarith
    have ca : 0 < c' - a := by linarith
    simp only
    have s1 : ∀ ζ₁ ζ₂ : ℝ, (c' - b) * (ζ₁ - l * F (x + a • d) ζ₁) +
        (b - a) * (ζ₂ - l * F (x + c' • d) ζ₂) ≤ (c' - a) * ⨆ ζ, (ζ - l * F (x + b • d) ζ) := by
      intro ζ₁ ζ₂
      have e0 : (c' - b) / (c' - a) + (b - a) / (c' - a) = 1 := by field_simp; ring
      have k := hF d hd x a ζ₁ c' ζ₂ ((c' - b) / (c' - a)) ((b - a) / (c' - a)) (by positivity)
        (by positivity) e0
      have e1 : (c' - b) / (c' - a) * a + (b - a) / (c' - a) * c' = b := by field_simp; ring
      rw [e1] at k
      have k' := le_ciSup (bdd (x + b • d)) ((c' - b) / (c' - a) * ζ₁ + (b - a) / (c' - a) * ζ₂)
      have k2 := mul_le_mul_of_nonneg_left k l0.le
      have k3 := mul_le_mul_of_nonneg_left (show
        (c' - b) / (c' - a) * (ζ₁ - l * F (x + a • d) ζ₁) +
          (b - a) / (c' - a) * (ζ₂ - l * F (x + c' • d) ζ₂) ≤
            ⨆ ζ, (ζ - l * F (x + b • d) ζ) by linear_combination k2 + k') ca.le
      refine le_trans (le_of_eq ?_) k3
      field_simp
    have s2 : ∀ ζ₂ : ℝ, (⨆ ζ, (ζ - l * F (x + a • d) ζ)) ≤
        ((c' - a) * (⨆ ζ, (ζ - l * F (x + b • d) ζ)) -
          (b - a) * (ζ₂ - l * F (x + c' • d) ζ₂)) / (c' - b) := by
      intro ζ₂
      refine ciSup_le fun ζ₁ => ?_
      rw [le_div_iff₀ cb]; linarith [s1 ζ₁ ζ₂]
    have s3 : (⨆ ζ, (ζ - l * F (x + c' • d) ζ)) ≤
        ((c' - a) * (⨆ ζ, (ζ - l * F (x + b • d) ζ)) -
          (c' - b) * (⨆ ζ, (ζ - l * F (x + a • d) ζ))) / (b - a) := by
      refine ciSup_le fun ζ₂ => ?_
      have := s2 ζ₂
      rw [le_div_iff₀ cb] at this
      rw [le_div_iff₀ ba]; linarith
    rw [le_div_iff₀ ba] at s3
    linarith
  · intro q ζ hq
    have := le_ciSup (bdd q) ζ
    simpa [hq] using this
  · have η0 : 0 < c / (2 * G) := by positivity
    refine lt_of_le_of_lt (ciSup_le fun ζ => ?_) (show z - c / (2 * G) < z by linarith)
    have η1 : c / (2 * G) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have g0 := h0 p ζ
    rcases le_total z ζ with hζ | hζ
    · have g1 := hp ζ hζ
      have g2 := hA ζ
      have g3 := amgm δ ζ hδ
      have g4 : X ≤ |X| / c * F p ζ := by
        calc X ≤ |X| / c * c := by rw [div_mul_cancel₀ _ hc.ne']; exact le_abs_self X
          _ ≤ _ := by gcongr
      have g5 : 0 ≤ 1 / G * F p ζ := by positivity
      have : l * F p ζ = F p ζ + |X| / c * F p ζ + 1 / G * F p ζ := by rw [hl]; ring
      rw [this]; linarith
    · by_cases hτ : c / (2 * G) ≤ z - ζ
      · have : 0 ≤ l * F p ζ := by positivity
        linarith
      push Not at hτ
      have h1τ : 0 < 1 + (z - ζ) := by linarith
      have k := hF.vert p (z₁ := ζ) (z₂ := z + 1) (a := 1 / (1 + (z - ζ)))
        (b := (z - ζ) / (1 + (z - ζ))) (by positivity) (div_nonneg (by linarith) h1τ.le)
        (by field_simp)
      rw [show 1 / (1 + (z - ζ)) * ζ + (z - ζ) / (1 + (z - ζ)) * (z + 1) = z by field_simp; ring]
        at k
      have k1 := (hp z le_rfl).trans k
      rw [← hG, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ h1τ] at k1
      have k2 : (z - ζ) * G ≤ c / 2 := by
        have := mul_le_mul_of_nonneg_right hτ.le hG0.le
        rwa [show c / (2 * G) * G = c / 2 by field_simp] at this
      have k3 : c / 2 ≤ F p ζ := by
        have : 0 ≤ c * (z - ζ) := mul_nonneg hc.le (by linarith)
        linarith
      have k4 : c / (2 * G) ≤ 1 / G * F p ζ := by
        calc c / (2 * G) = 1 / G * (c / 2) := by field_simp
          _ ≤ _ := by gcongr
      have k5 : 0 ≤ |X| / c * F p ζ := by positivity
      have : l * F p ζ = F p ζ + |X| / c * F p ζ + 1 / G * F p ζ := by rw [hl]; ring
      rw [this]; linarith

/-- The hull is cut out by the directionally concave functions of `p` alone (Lemmas 9 and 10). -/
theorem NH_iff {K : Finset (E × ℝ)} {p : E} {z : ℝ} : (p, z) ∈ NH K ↔
    (∀ u, DC Set.univ u → (∀ k ∈ K, k.2 ≤ u k.1) → z ≤ u p) ∧
    (∀ u, DC Set.univ u → (∀ k ∈ K, -k.2 ≤ u k.1) → -z ≤ u p) := by
  constructor
  · intro h
    constructor
    · intro u hu hk
      have := h _ (jc_sub hu) 0 (fun k hk' => by have := hk k hk'; linarith)
      simp only at this; linarith
    · intro u hu hk
      have := h _ (jc_refl (jc_sub hu)) 0 (fun k hk' => by have := hk k hk'; linarith)
      simp only at this; linarith
  · rintro ⟨h1, h2⟩ f hf m hm
    simp only
    by_contra hne
    push Not at hne
    obtain ⟨C, hC⟩ := (K.image fun k => k.2 ^ 2).exists_le
    -- a small quadratic term
    obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ 0 < f p z - m + δ * (z ^ 2 - C) := by
      refine ⟨(f p z - m) / (2 * (|C| + 1)), by have := sub_pos.2 hne; positivity, ?_⟩
      have h3 := sub_pos.2 hne
      have : (f p z - m) / (2 * (|C| + 1)) * (|C| + 1) = (f p z - m) / 2 := by field_simp
      have h4 : 0 < (f p z - m) / (2 * (|C| + 1)) := by positivity
      have h5 := mul_le_mul_of_nonneg_left (show -(|C| + 1) ≤ z ^ 2 - C by
        nlinarith [le_abs_self C, sq_nonneg z]) h4.le
      linarith
    set F : E → ℝ → ℝ := fun q ζ => max (f q ζ - m + δ * (ζ ^ 2 - C)) 0 with hF
    have Fjc : JC F := by
      intro d hd x s₁ z₁ s₂ z₂ a b ha hb hab
      have k := hf d hd x s₁ z₁ s₂ z₂ a b ha hb hab
      have k1 : (a * z₁ + b * z₂) ^ 2 ≤ a * z₁ ^ 2 + b * z₂ ^ 2 := by
        obtain rfl : a = 1 - b := by linarith
        nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (z₁ - z₂))]
      have k2 := mul_le_mul_of_nonneg_left k1 hδ.le
      have e1 := mul_le_mul_of_nonneg_left (le_max_left (f (x + s₁ • d) z₁ - m + δ * (z₁ ^ 2 - C)) 0) ha
      have e2 := mul_le_mul_of_nonneg_left (le_max_left (f (x + s₂ • d) z₂ - m + δ * (z₂ ^ 2 - C)) 0) hb
      have e3 := mul_nonneg ha (le_max_right (f (x + s₁ • d) z₁ - m + δ * (z₁ ^ 2 - C)) 0)
      have e4 := mul_nonneg hb (le_max_right (f (x + s₂ • d) z₂ - m + δ * (z₂ ^ 2 - C)) 0)
      refine max_le ?_ (add_nonneg e3 e4)
      refine le_trans ?_ (add_le_add e1 e2)
      have e5 : m = a * m + b * m := by rw [← add_mul, hab, one_mul]
      have e6 : δ * C = a * (δ * C) + b * (δ * C) := by rw [← add_mul, hab, one_mul]
      linarith
    have F0 : ∀ q ζ, 0 ≤ F q ζ := fun q ζ => le_max_right _ _
    have FK : ∀ k ∈ K, F k.1 k.2 = 0 := by
      intro k hk
      have a := hm k hk
      have b := hC _ (Finset.mem_image_of_mem _ hk)
      refine max_eq_right ?_
      have := mul_nonneg hδ.le (sub_nonneg.2 b)
      linarith
    have Fg : ∀ q, ∃ A, ∀ ζ, δ / 2 * ζ ^ 2 - A ≤ F q ζ := by
      intro q
      set a := |f q 0| + |f q 1| + |f q (-1)| with ha
      have a0 : 0 ≤ a := by positivity
      have low : ∀ ζ, -a * (1 + |ζ|) ≤ f q ζ := by
        intro ζ
        have n0 := neg_abs_le (f q 0)
        have n1 := le_abs_self (f q 1)
        have n2 := le_abs_self (f q (-1))
        have p0 := abs_nonneg (f q 0)
        have p1 := abs_nonneg (f q 1)
        have p2 := abs_nonneg (f q (-1))
        rcases le_total 0 ζ with h | h
        · have h' : 0 < 1 + ζ := by linarith
          have k := hf.vert q (z₁ := -1) (z₂ := ζ) (a := ζ / (1 + ζ)) (b := 1 / (1 + ζ))
            (by positivity) (by positivity) (by field_simp; ring)
          rw [show ζ / (1 + ζ) * -1 + 1 / (1 + ζ) * ζ = 0 by field_simp; ring, div_mul_eq_mul_div,
            div_mul_eq_mul_div, ← add_div, le_div_iff₀ h'] at k
          rw [abs_of_nonneg h]
          have := mul_le_mul_of_nonneg_left n2 h
          have := mul_le_mul_of_nonneg_left n0 h'.le
          have := mul_nonneg h p1
          rw [ha]; linarith
        · have h' : 0 < 1 + -ζ := by linarith
          have h'' : 0 ≤ -ζ := by linarith
          have k := hf.vert q (z₁ := 1) (z₂ := ζ) (a := -ζ / (1 + -ζ)) (b := 1 / (1 + -ζ))
            (by positivity) (by positivity) (by field_simp; ring)
          rw [show -ζ / (1 + -ζ) * 1 + 1 / (1 + -ζ) * ζ = 0 by field_simp; ring, div_mul_eq_mul_div,
            div_mul_eq_mul_div, ← add_div, le_div_iff₀ h'] at k
          rw [abs_of_nonpos h]
          have := mul_le_mul_of_nonneg_left n1 h''
          have := mul_le_mul_of_nonneg_left n0 h'.le
          have := mul_nonneg h'' p2
          rw [ha]; linarith
      refine ⟨a + m + δ * C + a ^ 2 / (2 * δ), fun ζ => le_trans ?_ (le_max_left _ _)⟩
      have k1 := low ζ
      have k2 : a * |ζ| ≤ δ / 2 * ζ ^ 2 + a ^ 2 / (2 * δ) := by
        have : δ / 2 * |ζ| ^ 2 + a ^ 2 / (2 * δ) - a * |ζ| = (δ * |ζ| - a) ^ 2 / (2 * δ) := by
          field_simp; ring
        have : 0 ≤ (δ * |ζ| - a) ^ 2 / (2 * δ) := by positivity
        rw [← sq_abs ζ]; linarith
      linarith
    have Fc : 0 < F p z := lt_max_of_lt_left hδ'
    by_cases hr : ∀ ζ, z ≤ ζ → F p z ≤ F p ζ
    · obtain ⟨u, hu, hu1, hu2⟩ := upper Fjc F0 hδ Fg Fc hr
      exact absurd (h1 u hu fun k hk => hu1 _ _ (FK k hk)) (not_le.2 hu2)
    · push Not at hr
      obtain ⟨ζ₁, hz1, hl1⟩ := hr
      have hr' : ∀ ζ, -z ≤ ζ → F p z ≤ F p (-ζ) := by
        intro ζ hζ
        by_contra hlt
        push Not at hlt
        have hz1' : z < ζ₁ := lt_of_le_of_ne hz1 (fun e => by rw [e] at hl1; exact lt_irrefl _ hl1)
        have hpos : 0 < ζ₁ + ζ := by linarith
        have k := Fjc.vert p (z₁ := -ζ) (z₂ := ζ₁) (a := (ζ₁ - z) / (ζ₁ + ζ)) (b := (z + ζ) / (ζ₁ + ζ))
          (div_nonneg (by linarith) hpos.le) (div_nonneg (by linarith) hpos.le) (by field_simp; ring)
        rw [show (ζ₁ - z) / (ζ₁ + ζ) * -ζ + (z + ζ) / (ζ₁ + ζ) * ζ₁ = z by field_simp; ring,
          div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hpos] at k
        have a1 := mul_lt_mul_of_pos_left hlt (sub_pos.2 hz1')
        have a2 := mul_le_mul_of_nonneg_left hl1.le (show 0 ≤ z + ζ by linarith)
        linarith
      obtain ⟨u, hu, hu1, hu2⟩ := upper (F := fun q ζ => F q (-ζ)) (jc_refl Fjc)
        (fun q ζ => F0 q (-ζ)) hδ (fun q => by
          obtain ⟨A, hA⟩ := Fg q
          exact ⟨A, fun ζ => by simpa using hA (-ζ)⟩) Fc hr'
      refine absurd (h2 u hu fun k hk => hu1 _ _ ?_) (not_le.2 hu2)
      simpa using FK k hk

end ThreePlanes
