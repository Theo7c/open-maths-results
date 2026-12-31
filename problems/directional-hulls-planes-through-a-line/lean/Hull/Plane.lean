/-
Copyright 2026 Theo7c. Released under the Apache License 2.0.
Written by an AI model (Claude, Anthropic).
-/
import Mathlib

/-!
# The least directionally concave function `W` on a triangle, and its extension to the plane
-/

namespace ThreePlanes

abbrev E := ℝ × ℝ

/-- The three directions in the normalised plane. -/
def Dir (d : E) : Prop := d = (1, 0) ∨ d = (0, 1) ∨ d = (1, 1)

/-- The closed triangle `0 ≤ y ≤ x ≤ 1`. -/
def Q : Set E := {p | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1}
/-- Its interior. -/
def Qi : Set E := {p | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1}

/-- Directional concavity on `A`, written without division. -/
def DC (A : Set E) (u : E → ℝ) : Prop :=
  ∀ d, Dir d → ∀ x : E, ∀ a b c : ℝ, a ≤ b → b ≤ c → x + a • d ∈ A → x + c • d ∈ A →
    (c - b) * u (x + a • d) + (b - a) * u (x + c • d) ≤ (c - a) * u (x + b • d)

theorem Qi_sub : Qi ⊆ Q := fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩

theorem Q_closed : IsClosed Q :=
  (isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_fst).inter (isClosed_le continuous_fst continuous_const))

theorem Qi_open : IsOpen Qi :=
  (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_snd continuous_fst).inter (isOpen_lt continuous_fst continuous_const))

theorem line_mem {A : Set E} (hA : Convex ℝ A) {x d : E} {a b c : ℝ} (h1 : a ≤ b) (h2 : b ≤ c)
    (ha : x + a • d ∈ A) (hc : x + c • d ∈ A) : x + b • d ∈ A := by
  rcases eq_or_lt_of_le (h1.trans h2) with h | h
  · rwa [show b = a by linarith]
  · have hp : 0 < c - a := by linarith
    have := hA ha hc (a := (c - b) / (c - a)) (b := (b - a) / (c - a))
      (div_nonneg (by linarith) hp.le) (div_nonneg (by linarith) hp.le) (by field_simp; ring)
    convert this using 1
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp <;> ring

theorem Q_convex : Convex ℝ Q := by
  rintro ⟨x1, x2⟩ ⟨h1, h2, h3⟩ ⟨y1, y2⟩ ⟨k1, k2, k3⟩ a b ha hb hab
  simp only at h1 h2 h3 k1 k2 k3
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  · positivity
  · nlinarith
  · nlinarith

/-- Distance-like function: positive in `Qi`, zero on the sides, negative outside. -/
noncomputable def ell (p : E) : ℝ := min p.2 (min (p.1 - p.2) (1 - p.1))

theorem ell_pos {p : E} : 0 < ell p ↔ p ∈ Qi := by
  simp only [ell, lt_min_iff, Qi, Set.mem_ofPred_eq]; constructor <;> rintro ⟨a, b, c⟩ <;>
    exact ⟨a, by linarith, by linarith⟩

theorem ell_nonneg {p : E} : 0 ≤ ell p ↔ p ∈ Q := by
  simp only [ell, le_min_iff, Q, Set.mem_ofPred_eq]; constructor <;> rintro ⟨a, b, c⟩ <;>
    exact ⟨a, by linarith, by linarith⟩

theorem ell_dc : DC Set.univ ell := by
  intro d _ x a b c h1 h2 _ _
  have key : ∀ f : E → ℝ, (∀ p, ell p ≤ f p) →
      ((c - b) * f (x + a • d) + (b - a) * f (x + c • d) = (c - a) * f (x + b • d)) →
      (c - b) * ell (x + a • d) + (b - a) * ell (x + c • d) ≤ (c - a) * f (x + b • d) := by
    intro f hf e
    rw [← e]
    exact add_le_add (mul_le_mul_of_nonneg_left (hf _) (by linarith))
      (mul_le_mul_of_nonneg_left (hf _) (by linarith))
  have k1 := key (fun p => p.2) (fun p => min_le_left _ _) (by simp; ring)
  have k2 := key (fun p => p.1 - p.2) (fun p => (min_le_right _ _).trans (min_le_left _ _))
    (by simp; ring)
  have k3 := key (fun p => 1 - p.1) (fun p => (min_le_right _ _).trans (min_le_right _ _))
    (by simp; ring)
  have h : ell (x + b • d) = (x + b • d).2 ∨ ell (x + b • d) = (x + b • d).1 - (x + b • d).2 ∨
      ell (x + b • d) = 1 - (x + b • d).1 := by
    unfold ell
    rcases min_choice (x + b • d).2 (min ((x + b • d).1 - (x + b • d).2) (1 - (x + b • d).1))
      with h | h
    · exact .inl h
    · rw [h]; exact .inr (min_choice _ _)
  rcases h with h | h | h <;> rw [h] <;> assumption

/-- Admissible functions for the data `K` and the lower bound `-M`. -/
structure Adm (K : Finset (E × ℝ)) (M : ℝ) (u : E → ℝ) : Prop where
  dc : DC Q u
  ob : ∀ k ∈ K, k.2 ≤ u k.1
  lb : ∀ p ∈ Q, -M ≤ u p

/-- The least admissible function. -/
noncomputable def W (K : Finset (E × ℝ)) (M : ℝ) (p : E) : ℝ :=
  sInf ((fun u : E → ℝ => u p) '' {u | Adm K M u})

/-- Standing assumptions: the data lie over the open triangle, with heights in `[-M, B]`. -/
structure Cfg (K : Finset (E × ℝ)) (M B : ℝ) : Prop where
  inn : ∀ k ∈ K, k.1 ∈ Qi
  lo : ∀ k ∈ K, -M ≤ k.2
  hi : ∀ k ∈ K, k.2 ≤ B
  le : -M ≤ B

section
variable {K : Finset (E × ℝ)} {M B : ℝ}

theorem adm_const (h : Cfg K M B) : Adm K M (fun _ => B) :=
  ⟨fun d _ x a b c _ _ _ _ => by linarith, h.hi, fun _ _ => h.le⟩

theorem W_le {u : E → ℝ} (hu : Adm K M u) {p : E} (hp : p ∈ Q) : W K M p ≤ u p :=
  csInf_le ⟨-M, by rintro _ ⟨v, hv, rfl⟩; exact hv.lb p hp⟩ ⟨u, hu, rfl⟩

theorem le_W (h : Cfg K M B) {p : E} {r : ℝ} (hr : ∀ u, Adm K M u → r ≤ u p) : r ≤ W K M p :=
  le_csInf ⟨B, _, adm_const h, rfl⟩ (by rintro _ ⟨v, hv, rfl⟩; exact hr v hv)

theorem W_adm (h : Cfg K M B) : Adm K M (W K M) where
  ob := fun k hk => le_W h fun u hu => hu.ob k hk
  lb := fun p hp => le_W h fun u hu => hu.lb p hp
  dc := by
    intro d hd x a b c h1 h2 ha hc
    rcases eq_or_lt_of_le (h1.trans h2) with e | e
    · have e1 : c - b = 0 := by linarith
      have e2 : b - a = 0 := by linarith
      have e3 : c - a = 0 := by linarith
      rw [e1, e2, e3]; simp
    have hp : 0 < c - a := by linarith
    rw [← div_le_iff₀' hp]
    refine le_W h fun u hu => ?_
    rw [div_le_iff₀' hp]
    refine le_trans ?_ (hu.dc d hd x a b c h1 h2 ha hc)
    exact add_le_add (mul_le_mul_of_nonneg_left (W_le hu ha) (by linarith))
      (mul_le_mul_of_nonneg_left (W_le hu hc) (by linarith))

theorem W_le_B (h : Cfg K M B) {p : E} (hp : p ∈ Q) : W K M p ≤ B := W_le (adm_const h) hp

theorem barrier (h : Cfg K M B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Q, W K M p ≤ -M + C * ell p := by
  obtain ⟨C, hC⟩ := (K.image fun k => (B + M) / ell k.1).exists_le
  refine ⟨max C 0, le_max_right _ _, fun p hp =>
    W_le (u := fun p => -M + max C 0 * ell p) ⟨?_, ?_, ?_⟩ hp⟩
  · intro d hd x a b c h1 h2 _ _
    have := mul_le_mul_of_nonneg_left (ell_dc d hd x a b c h1 h2 trivial trivial)
      (le_max_right C 0)
    simp only; linarith
  · intro k hk
    have a := hC _ (Finset.mem_image_of_mem _ hk)
    have b := ell_pos.2 (h.inn k hk)
    rw [div_le_iff₀ b] at a
    have := mul_le_mul_of_nonneg_right (le_max_left C 0) b.le
    have := h.hi k hk
    linarith
  · intro p hp
    have := mul_nonneg (le_max_right C 0) (ell_nonneg.2 hp)
    linarith

theorem W_bdry (h : Cfg K M B) {p : E} (hp : p ∈ Q) (hi : p ∉ Qi) : W K M p = -M := by
  obtain ⟨C, _, hC⟩ := barrier h
  have e : ell p = 0 := le_antisymm (not_lt.1 fun a => hi (ell_pos.1 a)) (ell_nonneg.2 hp)
  have := hC p hp
  rw [e] at this
  exact le_antisymm (by linarith) ((W_adm h).lb p hp)

/-- `W` extends to a directionally concave function on the whole plane. -/
theorem W_extend (h : Cfg K M B) : ∃ V : E → ℝ, DC Set.univ V ∧ ∀ p ∈ Q, V p = W K M p := by
  classical
  obtain ⟨C, hC0, hC⟩ := barrier h
  set G : E → ℝ := fun p => -M + C * ell p with hG
  have Gdc : DC Set.univ G := by
    intro d hd x a b c h1 h2 _ _
    have := mul_le_mul_of_nonneg_left (ell_dc d hd x a b c h1 h2 trivial trivial) hC0
    simp only [hG]; linarith
  set V : E → ℝ := fun p => if p ∈ Q then W K M p else G p with hV
  have VQ : ∀ p ∈ Q, V p = W K M p := fun p hp => by simp only [hV, ite_eq_left hp]
  have VG : ∀ p, V p ≤ G p := by
    intro p
    by_cases hp : p ∈ Q
    · rw [VQ p hp]; exact hC p hp
    · simp only [hV, ite_eq_right hp]; exact le_rfl
  have Vout : ∀ p, p ∉ Qi → V p = G p := by
    intro p hi
    by_cases hp : p ∈ Q
    · have e : ell p = 0 := le_antisymm (not_lt.1 fun a => hi (ell_pos.1 a)) (ell_nonneg.2 hp)
      rw [VQ p hp, W_bdry h hp hi, hG]; simp [e]
    · simp only [hV, ite_eq_right hp]
  refine ⟨V, ?_, VQ⟩
  intro d hd x a b c h1 h2 _ _
  -- the chord inequality at a parameter outside the open triangle
  have out : ∀ τ, a ≤ τ → τ ≤ c → (x + τ • d ∉ Qi ∨ τ = a ∨ τ = c) →
      (c - τ) * V (x + a • d) + (τ - a) * V (x + c • d) ≤ (c - a) * V (x + τ • d) := by
    intro τ k1 k2 k3
    rcases k3 with k3 | rfl | rfl
    · rw [Vout _ k3]
      refine le_trans ?_ (Gdc d hd x a τ c k1 k2 trivial trivial)
      exact add_le_add (mul_le_mul_of_nonneg_left (VG _) (by linarith))
        (mul_le_mul_of_nonneg_left (VG _) (by linarith))
    · simp
    · simp
  by_cases hb : x + b • d ∈ Qi
  swap
  · exact out b h1 h2 (.inl hb)
  have cont : Continuous fun τ : ℝ => x + τ • d := by fun_prop
  have hcl : IsClosed {τ : ℝ | x + τ • d ∈ Q} := Q_closed.preimage cont
  have hop : IsOpen {τ : ℝ | x + τ • d ∈ Qi} := Qi_open.preimage cont
  obtain ⟨l, ⟨⟨la, lb⟩, lQ⟩, lmin⟩ := (isCompact_Icc.inter_right hcl).exists_isLeast
    (s := Set.Icc a b ∩ {τ : ℝ | x + τ • d ∈ Q}) ⟨b, ⟨h1, le_rfl⟩, Qi_sub hb⟩
  obtain ⟨r, ⟨⟨rb, rc⟩, rQ⟩, rmax⟩ := (isCompact_Icc.inter_right hcl).exists_isGreatest
    (s := Set.Icc b c ∩ {τ : ℝ | x + τ • d ∈ Q}) ⟨b, ⟨le_rfl, h2⟩, Qi_sub hb⟩
  have hl : x + l • d ∉ Qi ∨ l = a ∨ l = c := by
    by_contra hne
    push Not at hne
    obtain ⟨ε, he, hball⟩ := Metric.isOpen_iff.1 hop l hne.1
    have hal := lt_of_le_of_ne la (Ne.symm hne.2.1)
    have hm : max a (l - ε / 2) < l := max_lt hal (by linarith)
    have := lmin (a := max a (l - ε / 2)) ⟨⟨le_max_left _ _, hm.le.trans lb⟩, Qi_sub (hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [le_max_right a (l - ε / 2)]))⟩
    linarith
  have hr : x + r • d ∉ Qi ∨ r = a ∨ r = c := by
    by_contra hne
    push Not at hne
    obtain ⟨ε, he, hball⟩ := Metric.isOpen_iff.1 hop r hne.1
    have hal := lt_of_le_of_ne rc hne.2.2
    have hm : r < min c (r + ε / 2) := lt_min hal (by linarith)
    have := rmax (a := min c (r + ε / 2)) ⟨⟨rb.trans hm.le, min_le_left _ _⟩, Qi_sub (hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [min_le_right c (r + ε / 2)]))⟩
    linarith
  have ol := out l la (lb.trans h2) hl
  have or := out r (h1.trans rb) rc hr
  have mid := (W_adm h).dc d hd x l b r lb rb lQ rQ
  rw [← VQ _ lQ, ← VQ _ rQ, ← VQ _ (Qi_sub hb)] at mid
  rcases eq_or_lt_of_le (lb.trans rb) with e | e
  · rw [show b = l by linarith]; exact ol
  · have hp : 0 < r - l := by linarith
    have hca : 0 ≤ c - a := by linarith
    have m1 := mul_le_mul_of_nonneg_left ol (sub_nonneg.2 rb)
    have m2 := mul_le_mul_of_nonneg_left or (sub_nonneg.2 lb)
    have m3 := mul_le_mul_of_nonneg_left mid hca
    refine le_of_mul_le_mul_left ?_ hp
    linarith

/-- Every interior point has a box inside the interior. -/
theorem box {p : E} (hp : p ∈ Qi) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x : E, |x.1 - p.1| ≤ 3 * ρ → |x.2 - p.2| ≤ 3 * ρ → x ∈ Qi := by
  have h := ell_pos.2 hp
  have h1 : ell p ≤ p.2 := min_le_left _ _
  have h2 : ell p ≤ p.1 - p.2 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : ell p ≤ 1 - p.1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ell p / 7, by positivity, fun x a b => ?_⟩
  rw [abs_le] at a b
  exact ⟨by linarith [b.1], by linarith [a.1, b.2], by linarith [a.2]⟩

/-- A bounded directionally concave function is continuous in the open triangle. -/
theorem W_cont (h : Cfg K M B) {p : E} (hp : p ∈ Qi) : ContinuousAt (W K M) p := by
  obtain ⟨ρ, hρ, hbox⟩ := box hp
  set u := W K M
  have hu := W_adm h
  have hBM : 0 ≤ B + M := by linarith [h.le]
  -- one step along an axis
  have ax : ∀ d, Dir d → ∀ x : E, ∀ s : ℝ, |s| ≤ 2 * ρ → x + (2 * ρ) • d ∈ Q →
      x + (-(2 * ρ)) • d ∈ Q → 2 * ρ * u x - |s| * (B + M) ≤ 2 * ρ * u (x + s • d) := by
    intro d hd x s hs h1 h2
    have hx : x + (0 : ℝ) • d = x := by simp
    have hxQ : x ∈ Q := by
      have := line_mem Q_convex (b := 0) (by linarith) (by linarith) h2 h1
      rwa [hx] at this
    have b0 := W_le_B h hxQ
    rcases le_total 0 s with h0 | h0
    · rw [abs_of_nonneg h0] at hs ⊢
      have := hu.dc d hd x 0 s (2 * ρ) h0 hs (by rwa [hx]) h1
      rw [hx] at this
      have := mul_le_mul_of_nonneg_left (hu.lb _ h1) h0
      have := mul_le_mul_of_nonneg_left b0 h0
      simp only [u] at *; linarith
    · rw [abs_of_nonpos h0] at hs ⊢
      have := hu.dc d hd x (-(2 * ρ)) s 0 (by linarith) h0 h2 (by rwa [hx])
      rw [hx] at this
      have := mul_le_mul_of_nonneg_left (hu.lb _ h2) (neg_nonneg.2 h0)
      have := mul_le_mul_of_nonneg_left b0 (neg_nonneg.2 h0)
      simp only [u] at *; linarith
  have two : ∀ x y : E, |x.1 - p.1| ≤ ρ → |x.2 - p.2| ≤ ρ → |y.1 - p.1| ≤ ρ → |y.2 - p.2| ≤ ρ →
      2 * ρ * u x - (|y.1 - x.1| + |y.2 - x.2|) * (B + M) ≤ 2 * ρ * u y := by
    intro x y x1 x2 y1 y2
    rw [abs_le] at x1 x2 y1 y2
    have k1 := ax (1, 0) (.inl rfl) x (y.1 - x.1) (by rw [abs_le]; constructor <;> linarith)
      (Qi_sub (hbox _ (by simp [abs_le]; constructor <;> linarith)
        (by simp [abs_le]; constructor <;> linarith)))
      (Qi_sub (hbox _ (by simp [abs_le]; constructor <;> linarith)
        (by simp [abs_le]; constructor <;> linarith)))
    have k2 := ax (0, 1) (.inr (.inl rfl)) (x + (y.1 - x.1) • ((1 : ℝ), (0 : ℝ))) (y.2 - x.2)
      (by rw [abs_le]; constructor <;> linarith)
      (Qi_sub (hbox _ (by simp [abs_le]; constructor <;> linarith)
        (by simp [abs_le]; constructor <;> linarith)))
      (Qi_sub (hbox _ (by simp [abs_le]; constructor <;> linarith)
        (by simp [abs_le]; constructor <;> linarith)))
    have e : x + (y.1 - x.1) • ((1 : ℝ), (0 : ℝ)) + (y.2 - x.2) • ((0 : ℝ), (1 : ℝ)) = y := by
      ext <;> simp
    rw [e] at k2
    linarith
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hlim : Filter.Tendsto (fun x : E => (|x.1 - p.1| + |x.2 - p.2|) * (B + M) / (2 * ρ))
      (nhds p) (nhds 0) := by
    have : Continuous fun x : E => (|x.1 - p.1| + |x.2 - p.2|) * (B + M) / (2 * ρ) := by fun_prop
    simpa using this.tendsto p
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  have n1 : ∀ᶠ x : E in nhds p, |x.1 - p.1| < ρ :=
    (by fun_prop : Continuous fun x : E => |x.1 - p.1|).tendsto p |>.eventually_lt_const (by simpa)
  have n2 : ∀ᶠ x : E in nhds p, |x.2 - p.2| < ρ :=
    (by fun_prop : Continuous fun x : E => |x.2 - p.2|).tendsto p |>.eventually_lt_const (by simpa)
  filter_upwards [n1, n2] with x a b
  have z : |(0 : ℝ)| ≤ ρ := by simpa using hρ.le
  have c1 := two x p a.le b.le (by simpa using hρ.le) (by simpa using hρ.le)
  have c2 := two p x (by simpa using hρ.le) (by simpa using hρ.le) a.le b.le
  rw [abs_sub_comm p.1, abs_sub_comm p.2] at c1
  rw [Real.dist_eq, le_div_iff₀ (by positivity)]
  rcases abs_cases (W K M x - W K M p) with q | q <;> rw [q.1] <;> simp only [u] at * <;> linarith

end
end ThreePlanes
