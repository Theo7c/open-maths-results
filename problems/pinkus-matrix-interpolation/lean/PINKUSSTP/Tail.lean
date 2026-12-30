import PINKUSSTP.Signs
import PINKUSSTP.Minors

/-!
Two rows (`m = 2`), `n = r + 4`, `k = r + 3`.

The vectors `x` fill the hyperplane `x₂ = 2x₀ + x₁ - 2x₃`. The first four coordinates carry
the known example for `(n, k) = (4, 3)` (Galashin's, in Pinkus's wording); each further free
coordinate `4 + i` is sent to the column `(1, 3 + i)`.
-/

namespace PINKUSSTP

open Matrix

variable (r : ℕ)

theorem two_mod : 2 % (r + 3) = 2 := Nat.mod_eq_of_lt (Nat.lt_add_left r (by norm_num : 2 < 3))

/-- The position of the `i`-th further coordinate among the parameters. -/
def tc (i : Fin r) : Fin (r + 3) := ⟨i.val + 3, by omega⟩

/-- The position of the `i`-th further coordinate in `x`. -/
def tx (i : Fin r) : Fin (r + 4) := ⟨i.val + 4, by omega⟩

/-- The first four positions of `x`. -/
def p0 : Fin (r + 4) := ⟨0, by omega⟩
def p1 : Fin (r + 4) := ⟨1, by omega⟩
def p2 : Fin (r + 4) := ⟨2, by omega⟩
def p3 : Fin (r + 4) := ⟨3, by omega⟩

def Xfun (c : Fin (r + 3) → ℝ) (j : Fin (r + 4)) : ℝ :=
  if h : j.val < 4 then ![c 0, c 1, 2 * c 0 + c 1 - 2 * c 2, c 2] ⟨j.val, h⟩
  else c ⟨j.val - 1, by omega⟩

def Xmap : (Fin (r + 3) → ℝ) →ₗ[ℝ] (Fin (r + 4) → ℝ) where
  toFun := Xfun r
  map_add' a b := by
    ext j
    simp only [Xfun, Pi.add_apply]
    split
    · rename_i h
      obtain ⟨v, hv⟩ := j
      rcases v with _ | _ | _ | _ | v
      all_goals first
        | (exfalso; simp at h; done)
        | (simp <;> ring)
        | simp
    · rfl
  map_smul' t a := by
    ext j
    simp only [Xfun, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split
    · rename_i h
      obtain ⟨v, hv⟩ := j
      rcases v with _ | _ | _ | _ | v
      all_goals first
        | (exfalso; simp at h; done)
        | (simp <;> ring)
        | simp
    · rfl

def Ymap : (Fin (r + 3) → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun c := ![3 * c 0 + 2 * c 1 - 2 * c 2 + ∑ i : Fin r, c (tc r i),
    2 * c 0 + 2 * c 1 - c 2 + ∑ i : Fin r, (3 + (i : ℝ)) * c (tc r i)]
  map_add' a b := by
    ext j
    fin_cases j <;> simp [Finset.sum_add_distrib, mul_add] <;> ring
  map_smul' t a := by
    ext j
    fin_cases j <;> simp [← Finset.mul_sum, mul_left_comm _ t] <;> ring

def X3 (j : Fin (r + 3)) : Fin (r + 4) → ℝ := Xmap r (Pi.single j 1)

def Y3 (j : Fin (r + 3)) : Fin 2 → ℝ := Ymap r (Pi.single j 1)

theorem sum_single (c : Fin (r + 3) → ℝ) : ∑ j, c j • (Pi.single j 1 : Fin (r + 3) → ℝ) = c := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

theorem sumX3 (c : Fin (r + 3) → ℝ) : ∑ j, c j • X3 r j = Xmap r c := by
  simp only [X3, ← map_smul, ← map_sum, sum_single]

theorem sumY3 (c : Fin (r + 3) → ℝ) : ∑ j, c j • Y3 r j = Ymap r c := by
  simp only [Y3, ← map_smul, ← map_sum, sum_single]

theorem x_val (c : Fin (r + 3) → ℝ) :
    Xmap r c (p0 r) = c 0 ∧ Xmap r c (p1 r) = c 1 ∧
    Xmap r c (p2 r) = 2 * c 0 + c 1 - 2 * c 2 ∧ Xmap r c (p3 r) = c 2 ∧
    ∀ i : Fin r, Xmap r c (tx r i) = c (tc r i) := by
  refine ⟨?_, ?_, ?_, ?_, fun i => ?_⟩
  · simp [Xmap, Xfun, p0]
  · simp [Xmap, Xfun, p1]
  · simp [Xmap, Xfun, p2]
  · simp [Xmap, Xfun, p3]
  · show Xfun r c (tx r i) = _
    rw [Xfun, dif_neg (by simp [tx])]
    rfl

/-- The parameters vanish when the three free ones and the tail do. -/
theorem param_zero {c : Fin (r + 3) → ℝ} (e0 : c 0 = 0) (e1 : c 1 = 0) (e2 : c 2 = 0)
    (et : ∀ i : Fin r, c (tc r i) = 0) : c = 0 := by
  funext ⟨v, hv⟩
  rcases v with _ | _ | _ | v
  · exact e0
  · exact e1
  · have : (⟨2, hv⟩ : Fin (r + 3)) = 2 := by ext; simp [Fin.ext_iff, two_mod]
    rw [this]; exact e2
  · exact et ⟨v, by omega⟩

theorem Xmap_eq_zero {c : Fin (r + 3) → ℝ} (h : Xmap r c = 0) : c = 0 := by
  obtain ⟨v0, v1, v2, v3, vt⟩ := x_val r c
  rw [h] at v0 v1 v3
  refine param_zero r v0.symm v1.symm v3.symm fun i => ?_
  have := vt i
  rw [h] at this
  exact this.symm

theorem indep3 : LinearIndependent ℝ (X3 r) := by
  rw [Fintype.linearIndependent_iff]
  intro c h
  rw [sumX3] at h
  exact congrFun (Xmap_eq_zero r h)

/-- A nonzero nonnegative `x` has a strictly positive image. -/
theorem image_pos (c : Fin (r + 3) → ℝ) (hc : c ≠ 0) (hx : ∀ j, 0 ≤ Xmap r c j) :
    ∀ a, 0 < Ymap r c a := by
  obtain ⟨v0, v1, v2, v3, vt⟩ := x_val r c
  have a0 : 0 ≤ c 0 := v0 ▸ hx (p0 r)
  have a1 : 0 ≤ c 1 := v1 ▸ hx (p1 r)
  have a2 : 0 ≤ 2 * c 0 + c 1 - 2 * c 2 := v2 ▸ hx (p2 r)
  have a3 : 0 ≤ c 2 := v3 ▸ hx (p3 r)
  have at' : ∀ i : Fin r, 0 ≤ c (tc r i) := fun i => vt i ▸ hx (tx r i)
  have T : 0 ≤ ∑ i : Fin r, c (tc r i) := Finset.sum_nonneg fun i _ => at' i
  have U : 0 ≤ ∑ i : Fin r, (3 + (i : ℝ)) * c (tc r i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (at' i)
  have key : ¬ (c 0 = 0 ∧ c 1 = 0 ∧ ∑ i : Fin r, c (tc r i) = 0) := by
    rintro ⟨e0, e1, e⟩
    have e2 : c 2 = 0 := by linarith
    have et := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => at' i).mp e
    exact hc (param_zero r e0 e1 e2 fun i => et i (Finset.mem_univ _))
  intro a
  fin_cases a
  · change 0 < 3 * c 0 + 2 * c 1 - 2 * c 2 + ∑ i : Fin r, c (tc r i)
    by_contra h
    exact key ⟨by linarith, by linarith, by linarith⟩
  · change 0 < 2 * c 0 + 2 * c 1 - c 2 + ∑ i : Fin r, (3 + (i : ℝ)) * c (tc r i)
    by_contra h
    have e0 : c 0 = 0 := by linarith
    have e1 : c 1 = 0 := by linarith
    have e : ∑ i : Fin r, (3 + (i : ℝ)) * c (tc r i) = 0 := by linarith
    have et := (Finset.sum_eq_zero_iff_of_nonneg
      fun i _ => mul_nonneg (by positivity) (at' i)).mp e
    refine key ⟨e0, e1, Finset.sum_eq_zero fun i hi => ?_⟩
    exact (mul_eq_zero.mp (et i hi)).resolve_left (by positivity)

/-- If `x ≠ 0` changes from nonnegative to nonpositive once, the image is not `(≤ 0, ≥ 0)`. -/
theorem image_one_change (c : Fin (r + 3) → ℝ) (hc : c ≠ 0) (q : ℕ)
    (hlo : ∀ j : Fin (r + 4), j.val < q → 0 ≤ Xmap r c j)
    (hhi : ∀ j : Fin (r + 4), q ≤ j.val → Xmap r c j ≤ 0) :
    ¬ (Ymap r c 0 ≤ 0 ∧ 0 ≤ Ymap r c 1) := by
  rintro ⟨hy0, hy1⟩
  change 3 * c 0 + 2 * c 1 - 2 * c 2 + ∑ i : Fin r, c (tc r i) ≤ 0 at hy0
  change 0 ≤ 2 * c 0 + 2 * c 1 - c 2 + ∑ i : Fin r, (3 + (i : ℝ)) * c (tc r i) at hy1
  obtain ⟨v0, v1, v2, v3, vt⟩ := x_val r c
  -- it is enough to show that the three free coordinates and the tail vanish
  suffices h : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ ∀ i : Fin r, c (tc r i) = 0 by
    obtain ⟨e0, e1, e2, et⟩ := h
    exact hc (param_zero r e0 e1 e2 et)
  have l0 : 0 < q → 0 ≤ c 0 := fun h => v0 ▸ hlo (p0 r) h
  have l1 : 1 < q → 0 ≤ c 1 := fun h => v1 ▸ hlo (p1 r) h
  have l2 : 2 < q → 0 ≤ 2 * c 0 + c 1 - 2 * c 2 := fun h => v2 ▸ hlo (p2 r) h
  have l3 : 3 < q → 0 ≤ c 2 := fun h => v3 ▸ hlo (p3 r) h
  have h0 : q ≤ 0 → c 0 ≤ 0 := fun h => v0 ▸ hhi (p0 r) h
  have h1 : q ≤ 1 → c 1 ≤ 0 := fun h => v1 ▸ hhi (p1 r) h
  have h2 : q ≤ 2 → 2 * c 0 + c 1 - 2 * c 2 ≤ 0 := fun h => v2 ▸ hhi (p2 r) h
  have h3 : q ≤ 3 → c 2 ≤ 0 := fun h => v3 ▸ hhi (p3 r) h
  rcases lt_or_ge q 4 with hq | hq
  · -- the change is among the first four coordinates: the tail is nonpositive
    have tn : ∀ i : Fin r, c (tc r i) ≤ 0 := fun i =>
      vt i ▸ hhi (tx r i) (by simp only [tx]; omega)
    have T : ∑ i : Fin r, c (tc r i) ≤ 0 := Finset.sum_nonpos fun i _ => tn i
    have U : ∑ i : Fin r, (3 + (i : ℝ)) * c (tc r i)
        ≤ 3 * ∑ i : Fin r, c (tc r i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonpos_right ?_ (tn i)
      have : (0 : ℝ) ≤ i := by positivity
      linarith
    have main : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ ∑ i : Fin r, c (tc r i) = 0 := by
      have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · have p0 := h0 (by omega)
        have p1 := h1 (by omega)
        have p2 := h2 (by omega)
        have p3 := h3 (by omega)
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      · have p0 := l0 (by omega)
        have p1 := h1 (by omega)
        have p2 := h2 (by omega)
        have p3 := h3 (by omega)
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      · have p0 := l0 (by omega)
        have p1 := l1 (by omega)
        have p2 := h2 (by omega)
        have p3 := h3 (by omega)
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      · have p0 := l0 (by omega)
        have p1 := l1 (by omega)
        have p2 := l2 (by omega)
        have p3 := h3 (by omega)
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    obtain ⟨e0, e1, e2, e⟩ := main
    refine ⟨e0, e1, e2, fun i => ?_⟩
    have := (Finset.sum_eq_zero_iff_of_nonpos fun i _ => tn i).mp e
    exact this i (Finset.mem_univ _)
  · -- the change is in the tail: compare the two rows with the slope `q - 3/2`
    have p0 := l0 (by omega)
    have p1 := l1 (by omega)
    have p2 := l2 (by omega)
    have p3 := l3 (by omega)
    set M : ℝ := (q : ℝ) - 3 / 2 with hM
    have hM' : 5 / 2 ≤ M := by
      have : (4 : ℝ) ≤ q := by exact_mod_cast hq
      linarith
    have term : ∀ i : Fin r, (3 + (i : ℝ) - M) * c (tc r i) ≤ 0 ∧ (3 + (i : ℝ) - M) ≠ 0 := by
      intro i
      rcases lt_or_ge (i.val + 4) q with hi | hi
      · have a : 0 ≤ c (tc r i) := vt i ▸ hlo (tx r i) (by simp only [tx]; omega)
        have b : (i : ℝ) + 5 ≤ q := by exact_mod_cast hi
        have d : 3 + (i : ℝ) - M < 0 := by rw [hM]; linarith
        exact ⟨mul_nonpos_of_nonpos_of_nonneg d.le a, d.ne⟩
      · have a : c (tc r i) ≤ 0 := vt i ▸ hhi (tx r i) (by simp only [tx]; omega)
        have b : (q : ℝ) ≤ (i : ℝ) + 4 := by exact_mod_cast hi
        have d : 0 < 3 + (i : ℝ) - M := by rw [hM]; linarith
        exact ⟨mul_nonpos_of_nonneg_of_nonpos d.le a, d.ne'⟩
    have S : ∑ i : Fin r, (3 + (i : ℝ) - M) * c (tc r i)
        = (∑ i : Fin r, (3 + (i : ℝ)) * c (tc r i))
          - M * ∑ i : Fin r, c (tc r i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have S0 : ∑ i : Fin r, (3 + (i : ℝ) - M) * c (tc r i) ≤ 0 :=
      Finset.sum_nonpos fun i _ => (term i).1
    have o1 : c 0 + c 1 ≤ 3 * c 0 + 2 * c 1 - 2 * c 2 := by linarith
    have o2 : 2 * c 0 + 2 * c 1 - c 2 ≤ 2 * (3 * c 0 + 2 * c 1 - 2 * c 2) := by linarith
    have o3 : 5 / 2 * (3 * c 0 + 2 * c 1 - 2 * c 2) ≤ M * (3 * c 0 + 2 * c 1 - 2 * c 2) :=
      mul_le_mul_of_nonneg_right hM' (by linarith)
    have g : 0 ≤ (2 * c 0 + 2 * c 1 - c 2 + ∑ i : Fin r, (3 + (i : ℝ)) * c (tc r i))
        - M * (3 * c 0 + 2 * c 1 - 2 * c 2 + ∑ i : Fin r, c (tc r i)) := by
      have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ M by linarith) hy0
      linarith
    have o0 : 3 * c 0 + 2 * c 1 - 2 * c 2 = 0 := by
      have : M * (3 * c 0 + 2 * c 1 - 2 * c 2 + ∑ i : Fin r, c (tc r i))
          = M * (3 * c 0 + 2 * c 1 - 2 * c 2) + M * ∑ i : Fin r, c (tc r i) := by ring
      linarith
    have S1 : ∑ i : Fin r, (3 + (i : ℝ) - M) * c (tc r i) = 0 := by
      have : M * (3 * c 0 + 2 * c 1 - 2 * c 2 + ∑ i : Fin r, c (tc r i))
          = M * (3 * c 0 + 2 * c 1 - 2 * c 2) + M * ∑ i : Fin r, c (tc r i) := by ring
      have : M * (3 * c 0 + 2 * c 1 - 2 * c 2) = 0 := by rw [o0, mul_zero]
      linarith
    have et : ∀ i : Fin r, c (tc r i) = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonpos fun i _ => (term i).1).mp S1 i (Finset.mem_univ _)
      exact (mul_eq_zero.mp this).resolve_left (term i).2
    exact ⟨by linarith, by linarith, by linarith, et⟩

theorem filling_sign {m : ℕ} {w s : Fin m → ℝ} (hs : IsFilling w s) {a : Fin m} {σ v : ℝ}
    (hw : 0 < σ * w a) (hv : 0 < σ * v) : 0 < s a * v := by
  have h2 := hs.2 a (fun h => by rw [h, mul_zero] at hw; exact lt_irrefl _ hw)
  have h3 := mul_pos (mul_pos hv h2) hw
  have e : σ * v * (s a * w a) * (σ * w a) = (s a * v) * (σ * w a) ^ 2 := by ring
  rw [e] at h3
  exact pos_of_mul_pos_left h3 (sq_nonneg _)

theorem Splus_two_le (w : Fin 2 → ℝ) : Splus w ≤ 2 ∧ (w ≠ 0 → Splus w ≤ 1) := by
  classical
  have h : w ≠ 0 → Splus w ≤ 1 := by
    intro hw
    rw [Splus, if_neg hw]
    refine csSup_le' ?_
    rintro p ⟨s, _, rfl⟩
    exact Sminus_le_pred s
  refine ⟨?_, h⟩
  by_cases hw : w = 0
  · simp [Splus, hw]
  · exact (h hw).trans (by norm_num)

theorem condition3 : Condition (X3 r) (Y3 r) := by
  intro c hc
  rw [sumX3, sumY3]
  set u := Xmap r c with hu
  set w := Ymap r c with hw
  have hu0 : u ≠ 0 := fun h => hc (Xmap_eq_zero r h)
  rcases le_or_gt (Sminus u) 1 with hp | hp
  swap
  · -- at least two sign changes in `x`
    rcases lt_or_ge (Sminus u) 3 with hp3 | hp3
    · have h2 : Sminus u = 2 := by omega
      by_cases hw0 : w = 0
      · refine ⟨by have := (Splus_two_le w).1; omega, fun _ h => absurd hw0 h⟩
      · have := (Splus_two_le w).2 hw0
        exact ⟨by omega, fun _ _ => by omega⟩
    · have := (Splus_two_le w).1
      exact ⟨by omega, fun _ _ => by omega⟩
  obtain ⟨σ, q, i₀, hσ, hfirst, hpos, hlo, hhi⟩ := split_of_Sminus_le_one hu0 hp
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hcσ : σ • c ≠ 0 := smul_ne_zero hσ0 hc
  have hX : ∀ j, Xmap r (σ • c) j = σ * u j := by
    intro j; rw [map_smul]; rfl
  have hY : ∀ a, Ymap r (σ • c) a = σ * w a := by
    intro a; rw [map_smul]; rfl
  by_cases hall : ∀ j, 0 ≤ σ * u j
  · -- no sign change
    have hwpos : ∀ a, 0 < σ * w a := fun a =>
      hY a ▸ image_pos r _ hcσ (fun j => by rw [hX]; exact hall j) a
    have hS : Splus w = 0 := Splus_eq_zero hwpos
    refine ⟨by omega, fun _ _ s hs _ => ?_⟩
    have key : ∀ (a : Fin 2) i, u i ≠ 0 → 0 < s a * u i := fun a i hi =>
      filling_sign hs (hwpos a) (lt_of_le_of_ne (hall i) (mul_ne_zero hσ0 hi).symm)
    exact ⟨fun a i _ hi => key a i hi.1, fun a i _ hi => key a i hi.1⟩
  · -- exactly one sign change
    push Not at hall
    obtain ⟨j, hj⟩ := hall
    have hij : i₀ < j := by
      rcases lt_trichotomy i₀ j with h | h | h
      · exact h
      · rw [h] at hpos; linarith
      · have := hfirst.2 j h
        rw [this, mul_zero] at hj; exact absurd hj (lt_irrefl _)
    have hp1 : Sminus u = 1 := by
      have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have : u i₀ * u j < 0 := by
        have := mul_neg_of_pos_of_neg hpos hj
        calc u i₀ * u j = (σ * u i₀) * (σ * u j) := by linear_combination (-(u i₀ * u j)) * hσ2
          _ < 0 := this
      have := (alternates_one hij this).le_Sminus
      omega
    have hno : ¬ (σ * w 0 ≤ 0 ∧ 0 ≤ σ * w 1) := by
      rw [← hY, ← hY]
      exact image_one_change r _ hcσ q (fun j h => by rw [hX]; exact hlo j h)
        (fun j h => by rw [hX]; exact hhi j h)
    have hw0 : w ≠ 0 := fun h => hno (by simp [h])
    have hS := (Splus_two_le w).2 hw0
    refine ⟨by omega, fun he _ s hs hsm => ?_⟩
    have h1 : Alternates s 1 := by
      have hs1 : Sminus s = 1 := by omega
      by_contra h
      have : Sminus s ≤ 0 := Sminus_le fun p hp => by
        have := hp.lt
        rcases p with _ | _ | _ | p
        · exact le_rfl
        · exact absurd hp h
        · obtain ⟨f, hf, _⟩ := hp
          have := Fintype.card_le_of_injective f hf.injective
          simp at this
        · omega
      omega
    have h01 : s 0 * s 1 < 0 := by
      obtain ⟨f, hf, ha⟩ := h1
      have hlt : f 0 < f 1 := hf (by decide)
      have e0 : f 0 = 0 := by
        have := Fin.lt_def.mp hlt
        have := (f 1).isLt
        exact Fin.ext (by simp; omega)
      have e1 : f 1 = 1 := by
        have := Fin.lt_def.mp hlt
        have := (f 1).isLt
        exact Fin.ext (by simp; omega)
      have := ha 0
      simpa [e0, e1] using this
    have sign : ∀ a, w a ≠ 0 → 0 < s a * w a := hs.2
    have hs0 : 0 < σ * s 0 := by
      refine lt_of_le_of_ne ?_ (mul_ne_zero hσ0 (hs.1 0)).symm
      by_contra h
      push Not at h
      have hs1 : 0 < σ * s 1 := by
        have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
        have e : (σ * s 0) * (σ * s 1) = s 0 * s 1 := by linear_combination (s 0 * s 1) * hσ2
        exact pos_of_mul_neg_right (e ▸ h01) h.le |> fun x => by
          by_contra hc'
          have := mul_nonneg_of_nonpos_of_nonpos h.le (not_lt.mp hc')
          linarith
      apply hno
      constructor
      · by_contra h'
        push Not at h'
        have := filling_sign hs (a := 0) h' h'
        have key := filling_sign hs (a := 0) (σ := σ) (v := σ) h' (by
          rcases hσ with rfl | rfl <;> norm_num)
        rw [mul_comm] at key
        linarith
      · by_contra h'
        push Not at h'
        have key := filling_sign hs (a := 1) (σ := -σ) (v := -σ) (by linarith) (by
          rcases hσ with rfl | rfl <;> norm_num)
        have : s 1 * -σ = -(σ * s 1) := by ring
        linarith
    have hs1 : σ * s 1 < 0 := by
      have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have e : (σ * s 0) * (σ * s 1) = s 0 * s 1 := by linear_combination (s 0 * s 1) * hσ2
      by_contra h
      have := mul_nonneg hs0.le (not_lt.mp h)
      linarith
    refine ⟨fun a i ha hi => ?_, fun a i ha hi => ?_⟩
    · have a0 : a = 0 := le_antisymm (ha 0) (Fin.zero_le _)
      have ii : i = i₀ := by
        rcases lt_trichotomy i i₀ with h | h | h
        · exact absurd (hfirst.2 i h) hi.1
        · exact h
        · exact absurd (hi.2 i₀ h) hfirst.1
      rw [a0, ii]
      have := mul_pos hs0 hpos
      have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have e : (σ * s 0) * (σ * u i₀) = s 0 * u i₀ := by linear_combination (s 0 * u i₀) * hσ2
      linarith
    · have a1 : a = 1 := le_antisymm (Fin.le_last a) (ha 1)
      have hji : j ≤ i := by
        by_contra h
        have := hi.2 j (not_le.mp h)
        rw [this, mul_zero] at hj; exact lt_irrefl _ hj
      have hq : q ≤ j.val := by
        by_contra h
        have := hlo j (by omega)
        linarith
      have hineg : σ * u i < 0 :=
        lt_of_le_of_ne (hhi i (le_trans hq hji)) (mul_ne_zero hσ0 hi.1)
      rw [a1]
      have := mul_pos_of_neg_of_neg hs1 hineg
      have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have e : (σ * s 1) * (σ * u i) = s 1 * u i := by linear_combination (s 1 * u i) * hσ2
      linarith

theorem sum_split (f : Fin (r + 4) → ℝ) :
    ∑ j, f j = f (p0 r) + f (p1 r) + f (p2 r) + f (p3 r) + ∑ i : Fin r, f (tx r i) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have e0 : (0 : Fin (r + 4)) = p0 r := rfl
  have e1 : Fin.succ (0 : Fin (r + 3)) = p1 r := rfl
  have e2 : Fin.succ (Fin.succ (0 : Fin (r + 2))) = p2 r := rfl
  have e3 : Fin.succ (Fin.succ (Fin.succ (0 : Fin (r + 1)))) = p3 r := rfl
  have et : ∀ i : Fin r, i.succ.succ.succ.succ = tx r i := fun _ => rfl
  simp only [e0, e1, e2, e3, et]
  ring

theorem no_interpolant3 : ¬ HasSTPInterpolant (X3 r) (Y3 r) := by
  rintro ⟨A, hA, h⟩
  have col : ∀ (j : Fin (r + 3)) (a : Fin 2),
      A a (p0 r) * X3 r j (p0 r) + A a (p1 r) * X3 r j (p1 r) + A a (p2 r) * X3 r j (p2 r)
        + A a (p3 r) * X3 r j (p3 r) + ∑ i : Fin r, A a (tx r i) * X3 r j (tx r i)
      = Y3 r j a := by
    intro j a
    have := congrFun (h j) a
    simp only [mulVec, dotProduct] at this
    rwa [sum_split] at this
  have ne : ∀ i : Fin r, tc r i ≠ 0 ∧ tc r i ≠ 1 ∧ tc r i ≠ 2 := by
    intro i
    refine ⟨?_, ?_, ?_⟩ <;>
    · intro h
      have := congrArg Fin.val h
      simp [tc, Fin.ext_iff, two_mod] at this
  have n10 : (1 : Fin (r + 3)) ≠ 0 := by simp [Fin.ext_iff]
  have n20 : (2 : Fin (r + 3)) ≠ 0 := by simp [Fin.ext_iff, two_mod]
  have n21 : (2 : Fin (r + 3)) ≠ 1 := by simp [Fin.ext_iff, two_mod]
  have tail : ∀ (j : Fin (r + 3)) (a : Fin 2), (∀ i : Fin r, tc r i ≠ j) →
      ∑ i : Fin r, A a (tx r i) * X3 r j (tx r i) = 0 := by
    intro j a hj
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [X3, (x_val r _).2.2.2.2, Pi.single_eq_of_ne (hj i), mul_zero]
  have yv : ∀ j : Fin (r + 3), (∀ i : Fin r, tc r i ≠ j) → Y3 r j =
      ![3 * (Pi.single j 1 : Fin (r + 3) → ℝ) 0 + 2 * (Pi.single j 1 : Fin (r + 3) → ℝ) 1
          - 2 * (Pi.single j 1 : Fin (r + 3) → ℝ) 2,
        2 * (Pi.single j 1 : Fin (r + 3) → ℝ) 0 + 2 * (Pi.single j 1 : Fin (r + 3) → ℝ) 1
          - (Pi.single j 1 : Fin (r + 3) → ℝ) 2] := by
    intro j hj
    have z : ∀ i : Fin r, (Pi.single j 1 : Fin (r + 3) → ℝ) (tc r i) = 0 :=
      fun i => Pi.single_eq_of_ne (hj i) _
    ext a
    fin_cases a <;> simp [Y3, Ymap, z]
  have c0 : ∀ a, A a (p0 r) + 2 * A a (p2 r) = ![3, 2] a := by
    intro a
    have := col 0 a
    obtain ⟨v0, v1, v2, v3, _⟩ := x_val r (Pi.single 0 1)
    rw [tail 0 a fun i => (ne i).1, yv 0 fun i => (ne i).1] at this
    simp only [X3, v0, v1, v2, v3] at this
    fin_cases a <;> simp [n10, n20] at this ⊢ <;> linarith
  have c1 : ∀ a, A a (p1 r) + A a (p2 r) = 2 := by
    intro a
    have := col 1 a
    obtain ⟨v0, v1, v2, v3, _⟩ := x_val r (Pi.single 1 1)
    rw [tail 1 a fun i => (ne i).2.1, yv 1 fun i => (ne i).2.1] at this
    simp only [X3, v0, v1, v2, v3] at this
    fin_cases a <;> simp [n10.symm, n21] at this ⊢ <;> linarith
  have c2 : ∀ a, A a (p3 r) - 2 * A a (p2 r) = ![-2, -1] a := by
    intro a
    have := col 2 a
    obtain ⟨v0, v1, v2, v3, _⟩ := x_val r (Pi.single 2 1)
    rw [tail 2 a fun i => (ne i).2.2, yv 2 fun i => (ne i).2.2] at this
    simp only [X3, v0, v1, v2, v3] at this
    fin_cases a <;> simp [n20.symm, n21.symm] at this ⊢ <;> linarith
  have p := c0 0
  have q := c0 1
  have s := c1 0
  have t := c1 1
  have v := c2 0
  have w := c2 1
  simp at p q v w
  have h01 : (0 : Fin 2) < 1 := by decide
  have hm := hA.two h01 (show p1 r < p2 r by simp [p1, p2, Fin.lt_def])
  have u1 : 1 < A 0 (p2 r) := by linarith [hA.entry 0 (p3 r)]
  have U1 : A 1 (p2 r) < 1 := by linarith [hA.entry 1 (p0 r)]
  have a1 : A 0 (p1 r) = 2 - A 0 (p2 r) := by linarith
  have a2 : A 1 (p1 r) = 2 - A 1 (p2 r) := by linarith
  rw [a1, a2] at hm
  nlinarith

theorem fails_tail : SufficiencyFails 2 (r + 4) (r + 3) :=
  ⟨X3 r, Y3 r, indep3 r, condition3 r, no_interpolant3 r⟩

end PINKUSSTP
