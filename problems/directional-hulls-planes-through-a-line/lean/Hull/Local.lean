/-
Copyright 2026 Theo7c. Released under the Apache License 2.0.
Written by an AI model (Claude, Anthropic).
-/
import Hull.Limit

/-!
# `W` is a quadratic near every interior point off the lines through the data (Proposition A)
-/

namespace ThreePlanes

open Filter Topology Good

/-- The quadratic function with coefficients `c`. -/
def qd (c : Fin 6 → ℝ) (x : E) : ℝ :=
  c 0 + c 1 * x.1 + c 2 * x.2 + c 3 * x.1 ^ 2 + c 4 * x.2 ^ 2 + c 5 * (x.1 * x.2)

/-- `p` is on none of the lines through the data points in the three directions. -/
def Off (K : Finset (E × ℝ)) (p : E) : Prop :=
  ∀ k ∈ K, p.1 ≠ k.1.1 ∧ p.2 ≠ k.1.2 ∧ p.1 - p.2 ≠ k.1.1 - k.1.2

variable {K : Finset (E × ℝ)} {M B : ℝ}

theorem margin {p : E} (ho : Off K p) {ρ : ℝ} (hρ : 0 < ρ) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ρ ∧ ∀ k ∈ K,
    4 * δ ≤ |p.1 - k.1.1| ∧ 4 * δ ≤ |p.2 - k.1.2| ∧
      4 * δ ≤ |(p.1 - p.2) - (k.1.1 - k.1.2)| := by
  have ev : ∀ r : ℝ, 0 < r → ∀ᶠ δ in 𝓝[>] (0 : ℝ), 4 * δ ≤ r := by
    intro r hr
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < r / 4 by positivity)] with δ h
    linarith [h.2]
  have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k ∈ K,
      4 * δ ≤ |p.1 - k.1.1| ∧ 4 * δ ≤ |p.2 - k.1.2| ∧
        4 * δ ≤ |(p.1 - p.2) - (k.1.1 - k.1.2)| := by
    rw [eventually_all_finset]
    intro k hk
    obtain ⟨a, b, c⟩ := ho k hk
    exact (ev _ (abs_pos.2 (sub_ne_zero.2 a))).and
      ((ev _ (abs_pos.2 (sub_ne_zero.2 b))).and (ev _ (abs_pos.2 (sub_ne_zero.2 c))))
  obtain ⟨δ, h, h1, h2⟩ := (h3.and ((ev ρ hρ).and self_mem_nhdsWithin)).exists
  have h2 : 0 < δ := h2
  exact ⟨δ, h2, by linarith, h⟩

theorem pt_shift (n : ℕ) (c : ℤ × ℤ) (s t : ℤ) :
    (pt n (c + (s, t))).1 = (pt n c).1 + s / n ∧ (pt n (c + (s, t))).2 = (pt n c).2 + t / n := by
  constructor <;> simp [pt, add_div]

/-- For large `n` the lattice solution is a quadratic, with bounded coefficients, on a box of fixed
size around `p`. -/
theorem L_quad (h : Cfg K M B) {p : E} {ρ δ : ℝ} (hδ : 0 < δ) (hδρ : δ ≤ ρ)
    (hbox : ∀ x : E, |x.1 - p.1| ≤ 3 * ρ → |x.2 - p.2| ≤ 3 * ρ → x ∈ Qi)
    (hm : ∀ k ∈ K, 4 * δ ≤ |p.1 - k.1.1| ∧ 4 * δ ≤ |p.2 - k.1.2| ∧
      4 * δ ≤ |(p.1 - p.2) - (k.1.1 - k.1.2)|) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∃ a : Fin 6 → ℝ, (∀ i, |a i| ≤ C) ∧
      ∀ s t : ℤ, |(s : ℝ)| < δ * n - 1 → |(t : ℝ)| < δ * n - 1 →
        L K M n (rd n p + (s, t)) = qd a ((s : ℝ) / n, (t : ℝ) / n) := by
  set Bd := |M| + |B| with hBd
  have Bd0 : 0 ≤ Bd := by positivity
  refine ⟨Bd + 4 * Bd / δ + 64 * Bd / δ ^ 2, ?_⟩
  filter_upwards [ev_pos, ev_large (20 / δ)] with n hn hnδ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hδ] at hnδ
  have inv : 1 / (n : ℝ) ≤ δ / 20 := by rw [div_le_div_iff₀ hn' (by norm_num)]; linarith
  have inv0 : 0 < 1 / (n : ℝ) := by positivity
  set c := rd n p with hc
  obtain ⟨c1, c2⟩ := rd_near hn p
  rw [← hc] at c1 c2
  set m : ℤ := ⌊δ * n⌋ with hmdef
  have m1 : (m : ℝ) ≤ δ * n := Int.floor_le _
  have m2 : δ * n < m + 1 := Int.lt_floor_add_one _
  have hm2 : 2 ≤ m := by
    have : (2 : ℝ) < m + 1 := by linarith
    have : (2 : ℤ) < m + 1 := by exact_mod_cast this
    omega
  have small : ∀ s : ℤ, |s| < m + 2 → |(s : ℝ) / n| ≤ δ + 2 * (1 / n) := by
    intro s hs
    have : |(s : ℝ)| ≤ m + 2 := by exact_mod_cast hs.le
    rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
    have e : (δ + 2 * (1 / (n : ℝ))) * n = δ * n + 2 := by field_simp
    rw [e]; linarith
  have near : ∀ s t : ℤ, |s| < m + 2 → |t| < m + 2 →
      |(pt n (c + (s, t))).1 - p.1| ≤ δ + 3 * (1 / n) ∧
      |(pt n (c + (s, t))).2 - p.2| ≤ δ + 3 * (1 / n) := by
    intro s t hs ht
    have a := small s hs; have b := small t ht
    rw [(pt_shift n c s t).1, (pt_shift n c s t).2]
    rw [abs_le] at a b c1 c2
    exact ⟨abs_le.2 ⟨by linarith [a.1, c1.1], by linarith [a.2, c1.2]⟩,
      abs_le.2 ⟨by linarith [b.1, c2.1], by linarith [b.2, c2.2]⟩⟩
  have free : ∀ s t, |s| < m + 2 → |t| < m + 2 → Free (I n) (Kn K n) S (c + (s, t)) := by
    intro s t hs ht
    obtain ⟨n1, n2⟩ := near s t hs ht
    refine ⟨(mem_I hn).2 (hbox _ (by linarith) (by linarith)), ?_⟩
    rintro d hd j ⟨k, hk, e⟩
    obtain ⟨h1, h2, h3⟩ := hm k hk
    obtain ⟨k1, k2⟩ := rd_near hn k.1
    rw [← e] at k1 k2
    set y := c + (s, t) with hy
    have e1 : (pt n (y + j • d)).1 = (pt n y).1 + j / n * d.1 := by simp [pt]; ring
    have e2 : (pt n (y + j • d)).2 = (pt n y).2 + j / n * d.2 := by simp [pt]; ring
    rw [e1] at k1; rw [e2] at k2
    have far1 : (pt n y).1 + j / n * d.1 = (pt n y).1 → False := by
      intro q; rw [q] at k1
      refine absurd h1 (not_le.2 ?_)
      rw [abs_le] at k1 n1; rw [abs_lt]; constructor <;> linarith [k1.1, k1.2, n1.1, n1.2]
    have far2 : (pt n y).2 + j / n * d.2 = (pt n y).2 → False := by
      intro q; rw [q] at k2
      refine absurd h2 (not_le.2 ?_)
      rw [abs_le] at k2 n2; rw [abs_lt]; constructor <;> linarith [k2.1, k2.2, n2.1, n2.2]
    have far3 : d.1 = d.2 → False := by
      intro q; rw [q] at k1
      refine absurd h3 (not_le.2 ?_)
      rw [abs_le] at k1 k2 n1 n2; rw [abs_lt]
      constructor <;> linarith [k1.1, k1.2, n1.1, n1.2, k2.1, k2.2, n2.1, n2.2]
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact far2 (by simp)
    · exact far1 (by simp)
    · exact far3 rfl
    · exact far2 (by simp)
    · exact far1 (by simp)
    · exact far3 rfl
  obtain ⟨α, β, γ, hq⟩ := free_box_quad (L_good h hn) hm2 free
  set u := L K M n
  set a : Fin 6 → ℝ := ![u c, n * (u (c + (1, 0)) - u c + α / 2), n * (u (c + (0, 1)) - u c + β / 2),
    -(n ^ 2 * α / 2), -(n ^ 2 * β / 2), -(n ^ 2 * (γ - α - β) / 2)] with ha
  have eqa : ∀ s t : ℤ, |s| < m → |t| < m → u (c + (s, t)) = qd a ((s : ℝ) / n, (t : ℝ) / n) := by
    intro s t hs ht
    rw [hq s t hs ht]
    simp only [qd, ha, Matrix.cons_val]
    field_simp
    ring
  have cast : ∀ s : ℤ, |(s : ℝ)| < δ * n - 1 → |s| < m := by
    intro s hs
    have : |(s : ℝ)| < m := by linarith
    exact_mod_cast this
  refine ⟨a, ?_, fun s t hs ht => eqa s t (cast s hs) (cast t ht)⟩
  -- the bound on the coefficients
  have bd : ∀ s t : ℤ, |s| < m → |t| < m → |qd a ((s : ℝ) / n, (t : ℝ) / n)| ≤ Bd := by
    intro s t hs ht
    rw [← eqa s t hs ht]
    exact L_abs h hn (by
      obtain ⟨i1, i2, i3⟩ := (free s t (by omega) (by omega)).1
      exact ⟨i1.le, i2.le, i3.le⟩)
  set j : ℤ := ⌊δ * n / 2⌋ with hj
  have j1 : (j : ℝ) ≤ δ * n / 2 := Int.floor_le _
  have j2 : δ * n / 2 < j + 1 := Int.lt_floor_add_one _
  have jpos : (0 : ℝ) < j := by linarith
  have jm : |j| < m := by
    have : (j : ℝ) < m := by linarith
    have jp : 0 < j := by exact_mod_cast jpos
    rw [abs_of_pos jp]; exact_mod_cast this
  have jm' : |-j| < m := by rwa [abs_neg]
  have zm : |(0 : ℤ)| < m := by rw [abs_zero]; omega
  set X : ℝ := (j : ℝ) / n with hX
  have X1 : δ / 4 ≤ X := by rw [hX, le_div_iff₀ hn']; linarith
  have X0 : 0 < X := by positivity
  have b00 := bd 0 0 zm zm
  have b10 := bd j 0 jm zm
  have b10' := bd (-j) 0 jm' zm
  have b01 := bd 0 j zm jm
  have b01' := bd 0 (-j) zm jm'
  have b11 := bd j j jm jm
  simp only [Int.cast_zero, Int.cast_neg, zero_div, neg_div, ← hX, qd] at b00 b10 b10' b01 b01' b11
  have lin : ∀ v D : ℝ, 0 ≤ D → |v| * X ≤ D → |v| ≤ 4 * D / δ := by
    intro v D hD hv
    rw [le_div_iff₀ hδ]
    have := mul_le_mul_of_nonneg_left X1 (abs_nonneg v)
    linarith
  have sq : ∀ v D : ℝ, 0 ≤ D → |v| * X ^ 2 ≤ D → |v| ≤ 16 * D / δ ^ 2 := by
    intro v D hD hv
    rw [le_div_iff₀ (by positivity)]
    have : (δ / 4) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by positivity) X1 2
    have := mul_le_mul_of_nonneg_left this (abs_nonneg v)
    linarith
  have t1 : 0 ≤ 4 * Bd / δ := by positivity
  have t2 : 0 ≤ 64 * Bd / δ ^ 2 := by positivity
  have t3 : 16 * (2 * Bd) / δ ^ 2 ≤ 64 * Bd / δ ^ 2 := by
    rw [div_le_div_iff_of_pos_right (by positivity)]; linarith
  have t4 : 16 * (4 * Bd) / δ ^ 2 = 64 * Bd / δ ^ 2 := by ring
  rw [abs_le] at b00 b10 b10' b01 b01' b11
  have q0 : |a 0| ≤ Bd := by rw [abs_le]; constructor <;> linarith [b00.1, b00.2]
  have q1 : |a 1| ≤ 4 * Bd / δ := lin _ _ Bd0 (by
    rw [← abs_of_pos X0, ← abs_mul, abs_le]
    constructor <;> linarith [b10.1, b10.2, b10'.1, b10'.2])
  have q2 : |a 2| ≤ 4 * Bd / δ := lin _ _ Bd0 (by
    rw [← abs_of_pos X0, ← abs_mul, abs_le]
    constructor <;> linarith [b01.1, b01.2, b01'.1, b01'.2])
  have X2 : 0 < X ^ 2 := by positivity
  have q3 : |a 3| ≤ 16 * (2 * Bd) / δ ^ 2 := sq _ _ (by positivity) (by
    rw [← abs_of_pos X2, ← abs_mul, abs_le]
    constructor <;> linarith [b00.1, b00.2, b10.1, b10.2, b10'.1, b10'.2])
  have q4 : |a 4| ≤ 16 * (2 * Bd) / δ ^ 2 := sq _ _ (by positivity) (by
    rw [← abs_of_pos X2, ← abs_mul, abs_le]
    constructor <;> linarith [b00.1, b00.2, b01.1, b01.2, b01'.1, b01'.2])
  have q5 : |a 5| ≤ 16 * (4 * Bd) / δ ^ 2 := sq _ _ (by positivity) (by
    rw [← abs_of_pos X2, ← abs_mul, abs_le]
    constructor <;> linarith [b00.1, b00.2, b01.1, b01.2, b10.1, b10.2, b11.1, b11.2])
  intro i
  fin_cases i
  · exact q0.trans (by linarith)
  · exact q1.trans (by linarith)
  · exact q2.trans (by linarith)
  · exact q3.trans (by linarith)
  · exact q4.trans (by linarith)
  · exact q5.trans (by linarith)

/-- Proposition A, local form. -/
theorem W_local (h : Cfg K M B) {p : E} (hp : p ∈ Qi) (ho : Off K p) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ c : Fin 6 → ℝ, ∀ x : E, |x.1 - p.1| ≤ ε → |x.2 - p.2| ≤ ε →
      W K M x = qd c x := by
  obtain ⟨ρ, hρ, hbox⟩ := box hp
  obtain ⟨δ, hδ, hδρ, hm⟩ := margin ho hρ
  obtain ⟨C, hC⟩ := L_quad h hδ hδρ hbox hm
  obtain ⟨a, ha⟩ := skolem.1 hC
  have lim : ∀ i, ∃ l, Tendsto (fun n => a n i) UU (𝓝 l) := fun i =>
    ulim (C := C) (ha.mono fun n hn => hn.1 i)
  choose l hl using lim
  refine ⟨δ / 2, by positivity, ![l 0 - l 1 * p.1 - l 2 * p.2 + l 3 * p.1 ^ 2 + l 4 * p.2 ^ 2 +
      l 5 * (p.1 * p.2), l 1 - 2 * l 3 * p.1 - l 5 * p.2, l 2 - 2 * l 4 * p.2 - l 5 * p.1,
      l 3, l 4, l 5], fun x x1 x2 => ?_⟩
  have hx : x ∈ Qi := hbox x (by linarith) (by linarith)
  have L1 := W_lim h hx ((rd_tend x).mono_left UU_le)
  have L2 : Tendsto (fun n => qd (a n) ((pt n (rd n x)).1 - (pt n (rd n p)).1,
      (pt n (rd n x)).2 - (pt n (rd n p)).2)) UU (𝓝 (qd l (x.1 - p.1, x.2 - p.2))) := by
    have A := (Prod.tendsto_iff _ _).1 ((rd_tend x).mono_left UU_le)
    have B := (Prod.tendsto_iff _ _).1 ((rd_tend p).mono_left UU_le)
    have X := A.1.sub B.1
    have Y := A.2.sub B.2
    simp only [qd]
    exact (((((hl 0).add ((hl 1).mul X)).add ((hl 2).mul Y)).add ((hl 3).mul (X.pow 2))).add
      ((hl 4).mul (Y.pow 2))).add ((hl 5).mul (X.mul Y))
  have L3 : Tendsto (fun n => L K M n (rd n x)) UU (𝓝 (qd l (x.1 - p.1, x.2 - p.2))) := by
    refine L2.congr' ?_
    filter_upwards [evU ha, evU ev_pos, evU (ev_large (20 / δ))] with n hn1 hn hnδ
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hδ] at hnδ
    set s := (rd n x).1 - (rd n p).1 with hs
    set t := (rd n x).2 - (rd n p).2 with ht
    have e : rd n p + (s, t) = rd n x := by ext <;> simp [hs, ht]
    have e1 : (pt n (rd n x)).1 - (pt n (rd n p)).1 = (s : ℝ) / n := by simp [pt, hs]; ring
    have e2 : (pt n (rd n x)).2 - (pt n (rd n p)).2 = (t : ℝ) / n := by simp [pt, ht]; ring
    obtain ⟨u1, u2⟩ := rd_near hn x
    obtain ⟨v1, v2⟩ := rd_near hn p
    have sm : ∀ (s : ℤ) (z : ℝ), |z| ≤ δ / 2 → |(s : ℝ) / n - z| ≤ 2 * (1 / n) →
        |(s : ℝ)| < δ * n - 1 := by
      intro s z hz hs
      have a : |(s : ℝ) / n| ≤ δ / 2 + 2 * (1 / n) := by
        rw [abs_le] at *; constructor <;> linarith [hz.1, hz.2, hs.1, hs.2]
      rw [abs_div, abs_of_pos hn', div_le_iff₀ hn'] at a
      have e : (δ / 2 + 2 * (1 / (n : ℝ))) * n = δ * n / 2 + 2 := by field_simp
      rw [e] at a; linarith
    rw [e1, e2, ← hn1.2 s t (sm s _ x1 ?_) (sm t _ x2 ?_), e]
    · rw [← e1]; rw [abs_le] at *; constructor <;> linarith [u1.1, u1.2, v1.1, v1.2]
    · rw [← e2]; rw [abs_le] at *; constructor <;> linarith [u2.1, u2.2, v2.1, v2.2]
  rw [tendsto_nhds_unique L1 L3]
  simp only [qd, Matrix.cons_val]
  ring

end ThreePlanes
