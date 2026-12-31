/-
Copyright 2026 Theo7c. Released under the Apache License 2.0.
Written by an AI model (Claude, Anthropic).
-/
import Hull.LatProb

/-!
# The lattice solutions converge to `W`

Limits are taken along a fixed non-principal ultrafilter on `ℕ`, which replaces the subsequences
given by the Arzelà-Ascoli theorem.
-/

namespace ThreePlanes

open Filter Topology Good

/-- A fixed non-principal ultrafilter. -/
noncomputable def UU : Ultrafilter ℕ := hyperfilter ℕ

theorem UU_le : (UU : Filter ℕ) ≤ atTop := by
  rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite

theorem evU {p : ℕ → Prop} (h : ∀ᶠ n in atTop, p n) : ∀ᶠ n in (UU : Filter ℕ), p n :=
  h.filter_mono UU_le

theorem ulim {f : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ n in atTop, |f n| ≤ C) : ∃ l, Tendsto f UU (𝓝 l) := by
  have h' : ∀ᶠ n in (UU : Filter ℕ), f n ∈ Set.Icc (-C) C :=
    (evU h).mono fun n hn => abs_le.1 hn
  obtain ⟨l, _, hl⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (UU.map f)
    (by rw [le_principal_iff]; exact h')
  exact ⟨l, hl⟩

theorem ev_pos : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0

theorem ev_large (r : ℝ) : ∀ᶠ n : ℕ in atTop, r ≤ n := tendsto_natCast_atTop_atTop.eventually_ge_atTop r

/-- Rounding moves each coordinate by at most `1 / n`. -/
theorem rd_near {n : ℕ} (hn : 0 < n) (p : E) :
    |(pt n (rd n p)).1 - p.1| ≤ 1 / n ∧ |(pt n (rd n p)).2 - p.2| ≤ 1 / n := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ x : ℝ, |(⌊n * x⌋ : ℝ) / n - x| ≤ 1 / n := by
    intro x
    have h1 := Int.floor_le (n * x)
    have h2 := Int.lt_floor_add_one (n * x)
    rw [show (⌊n * x⌋ : ℝ) / n - x = (⌊n * x⌋ - n * x) / n by field_simp, abs_div, abs_of_pos h]
    refine div_le_div_of_nonneg_right ?_ h.le
    rw [abs_le]; constructor <;> linarith
  exact ⟨key p.1, key p.2⟩

theorem tend_inv (C : ℝ) : Tendsto (fun n : ℕ => C / n) atTop (𝓝 0) :=
  tendsto_const_div_atTop_nhds_zero_nat C

theorem rd_tend (p : E) : Tendsto (fun n => pt n (rd n p)) atTop (𝓝 p) := by
  rw [Prod.tendsto_iff]
  constructor <;> rw [tendsto_iff_dist_tendsto_zero] <;>
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (tend_inv 1) <;>
    filter_upwards [ev_pos] with n hn <;> rw [Real.dist_eq]
  exacts [(rd_near hn p).1, (rd_near hn p).2]

variable {K : Finset (E × ℝ)} {M B : ℝ}

/-- The lattice solutions are uniformly Lipschitz near an interior point. -/
theorem L_lip (h : Cfg K M B) {p : E} (hp : p ∈ Qi) : ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ n : ℕ in atTop, ∀ x y : ℤ × ℤ, |(pt n x).1 - p.1| ≤ ρ → |(pt n x).2 - p.2| ≤ ρ →
      |(pt n y).1 - p.1| ≤ ρ → |(pt n y).2 - p.2| ≤ ρ →
      |L K M n x - L K M n y| ≤
        C * (|(pt n x).1 - (pt n y).1| + |(pt n x).2 - (pt n y).2|) := by
  obtain ⟨ρ, hρ, hbox⟩ := box hp
  have hBM : 0 ≤ B + M := by linarith [h.le]
  refine ⟨ρ, hρ, (B + M) / ρ, by positivity, ?_⟩
  filter_upwards [ev_pos, ev_large (1 / ρ)] with n hn hnρ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hρ] at hnρ
  set R : ℕ := ⌊2 * ρ * n⌋₊ with hR
  have R1 : (R : ℝ) ≤ 2 * ρ * n := Nat.floor_le (by positivity)
  have R2 : ρ * n ≤ R := by have := Nat.lt_floor_add_one (2 * ρ * n); rw [← hR] at this; linarith
  have R0 : (0 : ℝ) < R := lt_of_lt_of_le (by positivity) R2
  have inT : ∀ z : ℤ × ℤ, |(pt n z).1 - p.1| ≤ 3 * ρ → |(pt n z).2 - p.2| ≤ 3 * ρ → z ∈ T n :=
    fun z a b => (mem_T hn).2 (Qi_sub (hbox _ a b))
  -- a move of `m` steps along `d`
  have ax : ∀ d ∈ S, ∀ x : ℤ × ℤ, ∀ m : ℕ, m ≤ R → x ∈ T n → x + R • d ∈ T n →
      R * L K M n x - m * (B + M) ≤ R * L K M n (x + m • d) := by
    intro d hd x m hm h1 h2
    have a := L_long h hn hd hm h1 h2
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have b := mul_le_mul_of_nonneg_left ((L_adm h hn).lb _ h2) m0
    have c := mul_le_mul_of_nonneg_left (L_le_B h hn h1) m0
    linarith
  have ptf : ∀ (z : ℤ × ℤ) (j : ℕ) (d : ℤ × ℤ), (pt n (z + j • d)).1 = (pt n z).1 + j / n * d.1 ∧
      (pt n (z + j • d)).2 = (pt n z).2 + j / n * d.2 := by
    intro z j d; constructor <;> simp [pt] <;> ring
  have Rn : (R : ℝ) / n ≤ 2 * ρ := by rw [div_le_iff₀ hn']; exact R1
  have Rn0 : (0 : ℝ) ≤ (R : ℝ) / n := by positivity
  have hstep : ∀ x : ℤ × ℤ, ∀ s : ℤ, |(pt n x).1 - p.1| ≤ ρ → |(pt n x).2 - p.2| ≤ ρ →
      |(s : ℝ)| ≤ 2 * ρ * n →
      R * L K M n x - |(s : ℝ)| * (B + M) ≤ R * L K M n (x + (s, 0)) ∧
      R * L K M n x - |(s : ℝ)| * (B + M) ≤ R * L K M n (x + (0, s)) := by
    intro x s hx1 hx2 hs
    have hsR : s.natAbs ≤ R := by
      refine Nat.le_floor ?_
      rwa [Nat.cast_natAbs, Int.cast_abs]
    have hcast : ((s.natAbs : ℕ) : ℝ) = |(s : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [abs_le] at hx1 hx2
    have hx : x ∈ T n := inT x (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> linarith)
    have far : ∀ d ∈ S, x + R • d ∈ T n := by
      intro d hd
      have hd' : |(d.1 : ℝ)| ≤ 1 ∧ |(d.2 : ℝ)| ≤ 1 := by
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have g : ∀ v : ℝ, |v| ≤ 1 → -(2 * ρ) ≤ (R : ℝ) / n * v ∧ (R : ℝ) / n * v ≤ 2 * ρ := by
        intro v hv
        rw [← abs_le, abs_mul, abs_of_nonneg Rn0]
        exact (mul_le_of_le_one_right Rn0 hv).trans Rn
      have g1 := g _ hd'.1; have g2 := g _ hd'.2
      refine inT _ ?_ ?_
      · rw [(ptf _ _ _).1, abs_le]; constructor <;> linarith
      · rw [(ptf _ _ _).2, abs_le]; constructor <;> linarith
    rcases le_total 0 s with h0 | h0
    · have e : ((s.natAbs : ℕ) : ℤ) = s := Int.natAbs_of_nonneg h0
      constructor
      · have := ax (1, 0) (.inl rfl) x s.natAbs hsR hx (far _ (.inl rfl))
        rw [hcast] at this
        convert this using 4
        ext <;> simp [e]
      · have := ax (0, 1) (.inr (.inl rfl)) x s.natAbs hsR hx (far _ (.inr (.inl rfl)))
        rw [hcast] at this
        convert this using 4
        ext <;> simp [e]
    · have e : ((s.natAbs : ℕ) : ℤ) = -s := by omega
      constructor
      · have := ax (-(1, 0)) (S_neg (.inl rfl)) x s.natAbs hsR hx (far _ (S_neg (.inl rfl)))
        rw [hcast] at this
        convert this using 4
        ext <;> simp [e]
      · have := ax (-(0, 1)) (S_neg (.inr (.inl rfl))) x s.natAbs hsR hx (far _ (S_neg (.inr (.inl rfl))))
        rw [hcast] at this
        convert this using 4
        ext <;> simp [e]
  have one : ∀ x y : ℤ × ℤ, |(pt n x).1 - p.1| ≤ ρ → |(pt n x).2 - p.2| ≤ ρ →
      |(pt n y).1 - p.1| ≤ ρ → |(pt n y).2 - p.2| ≤ ρ →
      L K M n x - L K M n y ≤
        (B + M) / ρ * (|(pt n x).1 - (pt n y).1| + |(pt n x).2 - (pt n y).2|) := by
    intro x y x1 x2 y1 y2
    have d1 : (pt n x).1 - (pt n y).1 = -(((y.1 - x.1 : ℤ) : ℝ) / n) := by simp [pt]; ring
    have d2 : (pt n x).2 - (pt n y).2 = -(((y.2 - x.2 : ℤ) : ℝ) / n) := by simp [pt]; ring
    have b1 : |((y.1 - x.1 : ℤ) : ℝ)| ≤ 2 * ρ * n := by
      rw [← div_le_iff₀ hn', ← abs_of_pos hn', ← abs_div, ← abs_neg, ← d1]
      rw [abs_le] at *; constructor <;> linarith
    have b2 : |((y.2 - x.2 : ℤ) : ℝ)| ≤ 2 * ρ * n := by
      rw [← div_le_iff₀ hn', ← abs_of_pos hn', ← abs_div, ← abs_neg, ← d2]
      rw [abs_le] at *; constructor <;> linarith
    have k1 := (hstep x (y.1 - x.1) x1 x2 b1).1
    have c1 : (pt n (x + (y.1 - x.1, 0))).1 = (pt n y).1 := by simp [pt]
    have c2 : (pt n (x + (y.1 - x.1, 0))).2 = (pt n x).2 := by simp [pt]
    have k2 := (hstep (x + (y.1 - x.1, 0)) (y.2 - x.2) (by rwa [c1]) (by rwa [c2]) b2).2
    have e : x + (y.1 - x.1, 0) + (0, y.2 - x.2) = y := by ext <;> simp
    rw [e] at k2
    rw [d1, d2, abs_neg, abs_neg, abs_div, abs_div, abs_of_pos hn', ← add_div]
    set D := |((y.1 - x.1 : ℤ) : ℝ)| + |((y.2 - x.2 : ℤ) : ℝ)| with hD
    have D0 : 0 ≤ D := by positivity
    have k3 : R * (L K M n x - L K M n y) ≤ D * (B + M) := by rw [hD]; linarith
    rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
    rcases le_total (L K M n x - L K M n y) 0 with q | q
    · exact (mul_nonpos_of_nonpos_of_nonneg q (by positivity)).trans (by positivity)
    · calc _ ≤ (L K M n x - L K M n y) * R := mul_le_mul_of_nonneg_left R2 q
        _ ≤ (B + M) * D := by linarith
  intro x y x1 x2 y1 y2
  rw [abs_le]
  have a := one x y x1 x2 y1 y2
  have b := one y x y1 y2 x1 x2
  rw [abs_sub_comm (pt n y).1, abs_sub_comm (pt n y).2] at b
  constructor <;> linarith

theorem L_abs (h : Cfg K M B) {n : ℕ} (hn : 0 < n) {x : ℤ × ℤ} (hx : x ∈ T n) :
    |L K M n x| ≤ |M| + |B| := by
  have a := L_le_B h hn hx
  have b := (L_adm h hn).lb x hx
  rw [abs_le]
  constructor <;> linarith [le_abs_self M, le_abs_self B, abs_nonneg M, abs_nonneg B]

theorem ev_T {x : ℕ → ℤ × ℤ} {p : E} (hp : p ∈ Qi)
    (hx : Tendsto (fun n => pt n (x n)) UU (𝓝 p)) :
    ∀ᶠ n in (UU : Filter ℕ), 0 < n ∧ x n ∈ T n := by
  filter_upwards [evU ev_pos, hx (Qi_open.mem_nhds hp)] with n hn hm
  exact ⟨hn, (mem_T hn).2 (Qi_sub hm)⟩

/-- Two lattice sequences with the same limit give the same limit of values. -/
theorem L_same (h : Cfg K M B) {p : E} (hp : p ∈ Qi) {x y : ℕ → ℤ × ℤ}
    (hx : Tendsto (fun n => pt n (x n)) UU (𝓝 p)) (hy : Tendsto (fun n => pt n (y n)) UU (𝓝 p))
    {l : ℝ} (hl : Tendsto (fun n => L K M n (y n)) UU (𝓝 l)) :
    Tendsto (fun n => L K M n (x n)) UU (𝓝 l) := by
  obtain ⟨ρ, hρ, C, hC, hlip⟩ := L_lip h hp
  rw [Prod.tendsto_iff] at hx hy
  have near : ∀ {f : ℕ → ℝ} {a : ℝ}, Tendsto f UU (𝓝 a) → ∀ᶠ n in (UU : Filter ℕ), |f n - a| ≤ ρ := by
    intro f a hf
    have := (tendsto_iff_dist_tendsto_zero.1 hf).eventually_lt_const hρ
    filter_upwards [this] with n hn using by rw [Real.dist_eq] at hn; exact hn.le
  have key : Tendsto (fun n => L K M n (x n) - L K M n (y n)) UU (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hb : Tendsto (fun n => C * (|(pt n (x n)).1 - (pt n (y n)).1| +
        |(pt n (x n)).2 - (pt n (y n)).2|)) UU (𝓝 0) := by
      have := ((hx.1.sub hy.1).abs.add (hx.2.sub hy.2).abs).const_mul C
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hb
    filter_upwards [evU hlip, near hx.1, near hx.2, near hy.1, near hy.2] with n a b c d e
    exact a _ _ b c d e
  have := key.add hl
  simpa using this

/-- Strict interior: an open segment from an interior point to a point of `Q` is interior. -/
theorem mid_Qi {d x : E} (hd : Dir d) {a b c : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) (hac : a < c)
    (ha : x + a • d ∈ Q) (hc : x + c • d ∈ Q)
    (hs : (x + a • d ∈ Qi ∧ b < c) ∨ (x + c • d ∈ Qi ∧ a < b)) : x + b • d ∈ Qi := by
  rw [← ell_pos]
  have k := ell_dc d hd x a b c h1 h2 trivial trivial
  have a0 := ell_nonneg.2 ha
  have c0 := ell_nonneg.2 hc
  have : 0 < (c - a) * ell (x + b • d) := by
    refine lt_of_lt_of_le ?_ k
    rcases hs with ⟨h, h'⟩ | ⟨h, h'⟩
    · have := ell_pos.2 h
      have h3 : 0 < c - b := by linarith
      have h4 : 0 ≤ b - a := by linarith
      positivity
    · have := ell_pos.2 h
      have h3 : 0 < b - a := by linarith
      have h4 : 0 ≤ c - b := by linarith
      positivity
  exact (mul_pos_iff_of_pos_left (by linarith)).1 this

/-- Convergence of the lattice solutions to `W`. -/
theorem W_lim (h : Cfg K M B) {p : E} (hp : p ∈ Qi) {x : ℕ → ℤ × ℤ}
    (hx : Tendsto (fun n => pt n (x n)) UU (𝓝 p)) :
    Tendsto (fun n => L K M n (x n)) UU (𝓝 (W K M p)) := by
  have rdU : ∀ p, Tendsto (fun n => pt n (rd n p)) UU (𝓝 p) := fun p => (rd_tend p).mono_left UU_le
  have ex : ∀ p : E, ∃ l, p ∈ Qi → Tendsto (fun n => L K M n (rd n p)) UU (𝓝 l) := by
    intro p
    by_cases hp : p ∈ Qi
    · obtain ⟨l, hl⟩ := ulim (f := fun n => L K M n (rd n p)) (C := |M| + |B|)
        (by filter_upwards [ev_pos] with n hn using L_abs h hn (rd_mem (Qi_sub hp)))
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun a => absurd a hp⟩
  choose w hw using ex
  have wlim : ∀ p ∈ Qi, ∀ x : ℕ → ℤ × ℤ, Tendsto (fun n => pt n (x n)) UU (𝓝 p) →
      Tendsto (fun n => L K M n (x n)) UU (𝓝 (w p)) :=
    fun p hp x hx => L_same h hp hx (rdU p) (hw p hp)
  have wlo : ∀ p ∈ Qi, -M ≤ w p := fun p hp => ge_of_tendsto (hw p hp) (by
    filter_upwards [evU ev_pos] with n hn using (L_adm h hn).lb _ (rd_mem (Qi_sub hp)))
  have wW : ∀ p ∈ Qi, w p ≤ W K M p := by
    intro p hp
    refine le_of_tendsto_of_tendsto (hw p hp) ((W_cont h hp).tendsto.comp (rdU p)) ?_
    filter_upwards [evU ev_pos] with n hn using L_le_W h hn (rd_mem (Qi_sub hp))
  -- concavity in the open triangle
  have wdc : DC Qi w := by
    intro d hd x a b c h1 h2 ha hc
    rcases eq_or_lt_of_le (h1.trans h2) with e | hac
    · have e1 : c - b = 0 := by linarith
      have e2 : b - a = 0 := by linarith
      have e3 : c - a = 0 := by linarith
      rw [e1, e2, e3]; simp
    have hb : x + b • d ∈ Qi := by
      rcases eq_or_lt_of_le h2 with e | e
      · rwa [e]
      · exact mid_Qi hd h1 h2 hac (Qi_sub ha) (Qi_sub hc) (.inl ⟨ha, e⟩)
    obtain ⟨δ, hδ, hr⟩ : ∃ δ ∈ S, rl δ = d := by
      rcases hd with rfl | rfl | rfl
      · exact ⟨(1, 0), .inl rfl, by simp [rl]⟩
      · exact ⟨(0, 1), .inr (.inl rfl), by simp [rl]⟩
      · exact ⟨-(-1, -1), S_neg (.inr (.inr (.inl rfl))), by simp [rl]⟩
    set z : ℕ → ℤ × ℤ := fun n => rd n (x + a • d) with hz
    have fl : ∀ s : ℝ, 0 ≤ s → Tendsto (fun n : ℕ => (⌊(n : ℝ) * s⌋₊ : ℝ) / n) UU (𝓝 s) := by
      intro s hs
      refine Tendsto.mono_left ?_ UU_le
      have := (tendsto_nat_floor_mul_div_atTop hs).comp (tendsto_natCast_atTop_atTop (R := ℝ))
      refine this.congr fun n => ?_
      simp [mul_comm]
    have mv : ∀ s : ℝ, 0 ≤ s → Tendsto (fun n : ℕ => pt n (z n + ⌊(n : ℝ) * s⌋₊ • δ)) UU
        (𝓝 (x + (a + s) • d)) := by
      intro s hs
      have e : ∀ n : ℕ, pt n (z n + ⌊(n : ℝ) * s⌋₊ • δ) =
          pt n (z n) + ((⌊(n : ℝ) * s⌋₊ : ℝ) / n) • d := by
        intro n
        have := pt_add n (z n) δ (⌊(n : ℝ) * s⌋₊ : ℝ) (⌊(n : ℝ) * s⌋₊ : ℤ) (by simp)
        rwa [natCast_zsmul, hr] at this
      simp only [e]
      rw [add_smul, ← add_assoc]
      exact (rdU _).add ((fl s hs).smul_const d)
    have mc := mv (c - a) (by linarith)
    have mb := mv (b - a) (by linarith)
    rw [show a + (c - a) = c by ring] at mc
    rw [show a + (b - a) = b by ring] at mb
    have la := hw _ ha
    have lb := wlim _ hb _ mb
    have lc := wlim _ hc _ mc
    have fc := fl (c - a) (by linarith)
    have fb := fl (b - a) (by linarith)
    have lhs := ((fc.sub fb).mul la).add (fb.mul lc)
    have rhs := fc.mul lb
    rw [show c - a - (b - a) = c - b by ring] at lhs
    refine le_of_tendsto_of_tendsto lhs rhs ?_
    filter_upwards [ev_T hc mc, evU ev_pos] with n h3 hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have := L_long h hn hδ (x := z n) (R := ⌊(n : ℝ) * (c - a)⌋₊) (m := ⌊(n : ℝ) * (b - a)⌋₊)
      (Nat.floor_le_floor (by gcongr)) (rd_mem (Qi_sub ha)) h3.2
    have := div_le_div_of_nonneg_right this hn'.le
    convert this using 1 <;> ring
  -- extension by `-M`
  classical
  set w' : E → ℝ := fun p => if p ∈ Qi then w p else -M with hw'
  have wi : ∀ p ∈ Qi, w' p = w p := fun p hp => by simp [hw', hp]
  have wo : ∀ p, p ∉ Qi → w' p = -M := fun p hp => by simp [hw', hp]
  have wl : ∀ p, -M ≤ w' p := fun p => by
    by_cases hp : p ∈ Qi
    · rw [wi p hp]; exact wlo p hp
    · rw [wo p hp]
  have adm : Adm K M w' := by
    refine ⟨?_, ?_, fun p _ => wl p⟩
    · intro d hd x a b c h1 h2 ha hc
      rcases eq_or_lt_of_le h1 with rfl | h1'
      · simp
      rcases eq_or_lt_of_le h2 with rfl | h2'
      · simp
      have hac := h1'.trans h2'
      by_cases hai : x + a • d ∈ Qi <;> by_cases hci : x + c • d ∈ Qi
      · have hb := mid_Qi hd h1 h2 hac ha hc (.inl ⟨hai, h2'⟩)
        rw [wi _ hai, wi _ hb, wi _ hci]
        exact wdc d hd x a b c h1 h2 hai hci
      · have hb := mid_Qi hd h1 h2 hac ha hc (.inl ⟨hai, h2'⟩)
        rw [wi _ hai, wi _ hb, wo _ hci]
        have key : ∀ᶠ c' in 𝓝[<] c,
            (c' - b) * w (x + a • d) + (b - a) * (-M) ≤ (c' - a) * w (x + b • d) := by
          filter_upwards [Ioo_mem_nhdsLT h2'] with c' hc'
          have hq : x + c' • d ∈ Qi :=
            mid_Qi hd (by linarith [hc'.1]) hc'.2.le hac ha hc (.inl ⟨hai, hc'.2⟩)
          have := wdc d hd x a b c' h1 hc'.1.le hai hq
          have := mul_le_mul_of_nonneg_left (wlo _ hq) (by linarith : 0 ≤ b - a)
          linarith
        have t1 : Tendsto (fun c' => (c' - b) * w (x + a • d) + (b - a) * (-M)) (𝓝[<] c)
            (𝓝 ((c - b) * w (x + a • d) + (b - a) * (-M))) :=
          (Continuous.tendsto (by fun_prop) c).mono_left nhdsWithin_le_nhds
        have t2 : Tendsto (fun c' => (c' - a) * w (x + b • d)) (𝓝[<] c)
            (𝓝 ((c - a) * w (x + b • d))) :=
          (Continuous.tendsto (by fun_prop) c).mono_left nhdsWithin_le_nhds
        exact le_of_tendsto_of_tendsto t1 t2 key
      · have hb := mid_Qi hd h1 h2 hac ha hc (.inr ⟨hci, h1'⟩)
        rw [wo _ hai, wi _ hb, wi _ hci]
        have key : ∀ᶠ a' in 𝓝[>] a,
            (c - b) * (-M) + (b - a') * w (x + c • d) ≤ (c - a') * w (x + b • d) := by
          filter_upwards [Ioo_mem_nhdsGT h1'] with a' ha'
          have hq : x + a' • d ∈ Qi :=
            mid_Qi hd ha'.1.le (by linarith [ha'.2]) hac ha hc (.inr ⟨hci, ha'.1⟩)
          have := wdc d hd x a' b c ha'.2.le h2 hq hci
          have := mul_le_mul_of_nonneg_left (wlo _ hq) (by linarith : 0 ≤ c - b)
          linarith
        have t1 : Tendsto (fun a' => (c - b) * (-M) + (b - a') * w (x + c • d)) (𝓝[>] a)
            (𝓝 ((c - b) * (-M) + (b - a) * w (x + c • d))) :=
          (Continuous.tendsto (by fun_prop) a).mono_left nhdsWithin_le_nhds
        have t2 : Tendsto (fun a' => (c - a') * w (x + b • d)) (𝓝[>] a)
            (𝓝 ((c - a) * w (x + b • d))) :=
          (Continuous.tendsto (by fun_prop) a).mono_left nhdsWithin_le_nhds
        exact le_of_tendsto_of_tendsto t1 t2 key
      · rw [wo _ hai, wo _ hci]
        have := mul_le_mul_of_nonneg_left (wl (x + b • d)) (by linarith : 0 ≤ c - a)
        linarith
    · intro k hk
      have hk' := h.inn k hk
      rw [wi _ hk']
      refine ((W_adm h).ob k hk).trans ?_
      refine le_of_tendsto_of_tendsto ((W_cont h hk').tendsto.comp (rdU k.1)) (hw _ hk') ?_
      filter_upwards [evU ev_pos] with n hn using (L_adm h hn).ob k hk
  have eq : w p = W K M p := by
    refine le_antisymm (wW p hp) ?_
    rw [← wi p hp]
    exact W_le adm (Qi_sub hp)
  rw [← eq]
  exact wlim p hp x hx

end ThreePlanes
