import Mathlib

/-! Scalar inequalities. `l` are the eigenvalues, `p` the squared coordinates of the Gaussian
vector in the eigenbasis. The index type is `Fin q ⊕ Fin m`: the top `q` eigenvalues, then the tail. -/

namespace SketchReal

section pair
variable {J : Type} [Fintype J] {p l : J → ℝ}

/-- Cauchy–Schwarz with a remainder from one pair of indices. -/
theorem cauchy_gap (hp : ∀ i, 0 < p i) (hl : ∀ i, 0 < l i) (a b : J) :
    (∑ i, p i) ^ 2 + 1 / 2 * (p a * p b * (l a - l b) ^ 2 / (l a * l b)) ≤
      (∑ i, p i * l i) * ∑ i, p i / l i := by
  have e1 : (∑ i, p i * l i) * ∑ i, p i / l i = ∑ i, ∑ j, p i * p j * (l i / l j) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have := (hl j).ne'
    field_simp
  have e2 : (∑ i, p i * l i) * ∑ i, p i / l i = ∑ i, ∑ j, p i * p j * (l j / l i) := by
    rw [e1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have e3 : (∑ i, p i) ^ 2 = ∑ i, ∑ j, p i * p j := by rw [sq, Finset.sum_mul_sum]
  have key : ∑ i, ∑ j, p i * p j * (l i - l j) ^ 2 / (l i * l j) =
      2 * ((∑ i, p i * l i) * ∑ i, p i / l i) - 2 * (∑ i, p i) ^ 2 := by
    rw [two_mul]
    nth_rw 1 [e1]
    rw [e2, e3, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (hl i).ne'
    have := (hl j).ne'
    field_simp
    ring
  have hn : ∀ i j, 0 ≤ p i * p j * (l i - l j) ^ 2 / (l i * l j) := fun i j => by
    have := hp i; have := hp j; have := hl i; have := hl j; positivity
  have h1 := Finset.single_le_sum (f := fun j => p a * p j * (l a - l j) ^ 2 / (l a * l j))
    (fun j _ => hn a j) (Finset.mem_univ b)
  have h2 := Finset.single_le_sum (f := fun i => ∑ j, p i * p j * (l i - l j) ^ 2 / (l i * l j))
    (fun i _ => Finset.sum_nonneg fun j _ => hn i j) (Finset.mem_univ a)
  linarith
end pair

variable {q m : ℕ} {p l : Fin q ⊕ Fin m → ℝ}

/-- `z* H⁻¹ z`. -/
noncomputable def hN (l p : Fin q ⊕ Fin m → ℝ) : ℝ := ∑ i, p i / l i

/-- Size of the part of `H` that Nyström misses. -/
noncomputable def sN (l p : Fin q ⊕ Fin m → ℝ) : ℝ := (∑ i, p i) / hN l p

/-- The correction, computable from the data. -/
noncomputable def gN (l p : Fin q ⊕ Fin m → ℝ) : ℝ :=
  (∑ i, 1 / l i - (hN l p)⁻¹ * ∑ i, p i / l i ^ 2)⁻¹

/-- Error of the corrected algorithm. -/
noncomputable def eN (c : ℝ) (l p : Fin q ⊕ Fin m → ℝ) : ℝ := |sN l p - c * gN l p|

/-- Weights in the upper bound; their means are the conjectured constant. -/
noncomputable def aN (p : Fin q ⊕ Fin m → ℝ) (j : Fin m) : ℝ :=
  (∑ i, p i) * p (.inr j) / (∑ i : Fin m, p (.inr i)) ^ 2

/-- Weight of the strictness term. -/
noncomputable def wN (a b : Fin m) (p : Fin q ⊕ Fin m → ℝ) : ℝ :=
  p (.inr a) * p (.inr b) / (∑ i : Fin m, p (.inr i)) ^ 2

/-- `a` and `b` are the places of the largest and smallest tail eigenvalue. -/
structure Spec (l : Fin q ⊕ Fin m → ℝ) (a b : Fin m) : Prop where
  pos : ∀ i, 0 < l i
  top : ∀ i, l (.inr a) ≤ l (.inl i)
  le : ∀ j, l (.inr j) ≤ l (.inr a)
  ge : ∀ j, l (.inr b) ≤ l (.inr j)

variable {a b : Fin m}

theorem Spec.min (h : Spec l a b) : ∀ i, l (.inr b) ≤ l i
  | .inl i => (h.le b).trans (h.top i)
  | .inr j => h.ge j

theorem hN_pos (h : Spec l a b) (hp : ∀ i, 0 < p i) : 0 < hN l p :=
  Finset.sum_pos (fun i _ => div_pos (hp i) (h.pos i)) ⟨.inr a, Finset.mem_univ _⟩

theorem sN_lower (h : Spec l a b) (hp : ∀ i, 0 < p i) : l (.inr b) ≤ sN l p := by
  rw [sN, le_div_iff₀ (hN_pos h hp), hN, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_div_assoc, div_le_iff₀ (h.pos i), mul_comm]
  exact mul_le_mul_of_nonneg_left (h.min i) (hp i).le

theorem sN_upper (h : Spec l a b) (hp : ∀ i, 0 < p i) :
    sN l p + 1 / 2 * ((l (.inr a) - l (.inr b)) ^ 2 / l (.inr a)) * wN a b p ≤
      ∑ j, l (.inr j) * aN p j := by
  have la := h.pos (.inr a)
  have lb := h.pos (.inr b)
  have pa := hp (.inr a)
  have pb := hp (.inr b)
  set P := ∑ i : Fin m, p (.inr i) with hP
  set S := ∑ i, p i with hS
  set t := ∑ j : Fin m, p (.inr j) / l (.inr j) with ht
  set A := ∑ j : Fin m, p (.inr j) * l (.inr j) with hA
  have hP0 : 0 < P := Finset.sum_pos (fun i _ => hp _) ⟨a, Finset.mem_univ _⟩
  have ht0 : 0 < t := Finset.sum_pos (fun i _ => div_pos (hp _) (h.pos _)) ⟨a, Finset.mem_univ _⟩
  have hSP : P ≤ S := by
    rw [hS, Fintype.sum_sum_type]
    have : 0 ≤ ∑ i : Fin q, p (.inl i) := Finset.sum_nonneg fun i _ => (hp _).le
    linarith
  have hS0 : 0 < S := hP0.trans_le hSP
  have hth : t ≤ hN l p := by
    rw [hN, Fintype.sum_sum_type]
    have : 0 ≤ ∑ i : Fin q, p (.inl i) / l (.inl i) :=
      Finset.sum_nonneg fun i _ => (div_pos (hp _) (h.pos _)).le
    linarith
  have htP : t * l (.inr b) ≤ P := by
    rw [ht, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (h.pos _)]
    exact mul_le_mul_of_nonneg_left (h.ge j) (hp _).le
  have h1 : sN l p ≤ S / t :=
    div_le_div_of_nonneg_left (hP0.le.trans hSP) ht0 hth
  have hg := cauchy_gap (p := fun j : Fin m => p (.inr j)) (l := fun j => l (.inr j))
    (fun j => hp _) (fun j => h.pos _) a b
  simp only [← hP, ← ht, ← hA] at hg
  have e : ∑ j, l (.inr j) * aN p j = S * A / P ^ 2 := by
    rw [hA, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [aN, ← hP, ← hS]; ring
  rw [e]
  set G := p (.inr a) * p (.inr b) * (l (.inr a) - l (.inr b)) ^ 2 with hG
  have hG0 : 0 ≤ G := by positivity
  have e2 : 1 / 2 * ((l (.inr a) - l (.inr b)) ^ 2 / l (.inr a)) * wN a b p =
      1 / 2 * G / (l (.inr a) * P ^ 2) := by
    rw [wN, ← hP, hG]; field_simp
  rw [e2]
  have h2 : 1 / 2 * G / (l (.inr a) * P ^ 2) ≤
      S * (1 / 2 * (G / (l (.inr a) * l (.inr b)))) / (P ^ 2 * t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e3 : S * (1 / 2 * (G / (l (.inr a) * l (.inr b)))) * (l (.inr a) * P ^ 2) =
        1 / 2 * G * P ^ 2 * (S / l (.inr b)) := by field_simp
    have h3 : t ≤ S / l (.inr b) := by rw [le_div_iff₀ lb]; linarith
    rw [e3]
    have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1 / 2 * G * P ^ 2)
    linarith
  have h4 : S / t + S * (1 / 2 * (G / (l (.inr a) * l (.inr b)))) / (P ^ 2 * t) =
      S * (P ^ 2 + 1 / 2 * (G / (l (.inr a) * l (.inr b)))) / (P ^ 2 * t) := by
    field_simp
  have h5 : S * (P ^ 2 + 1 / 2 * (G / (l (.inr a) * l (.inr b)))) / (P ^ 2 * t) ≤
      S * A / P ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ S * P ^ 2)
    nlinarith
  linarith

theorem gN_bounds (h : Spec l a b) (hab : a ≠ b) (hp : ∀ i, 0 < p i) :
    l (.inr b) / (q + m) ≤ gN l p ∧ gN l p ≤ l (.inr a) := by
  have la := h.pos (.inr a)
  have lb := h.pos (.inr b)
  have hh := hN_pos h hp
  have hm : (0 : ℝ) < q + m := by
    have : 0 < m := Fin.pos a
    positivity
  have h1 : (hN l p)⁻¹ * ∑ i, p i / l i ^ 2 ≤ 1 / l (.inr b) := by
    rw [inv_mul_le_iff₀ hh, hN, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have := h.pos i
    rw [sq, ← div_div, div_eq_mul_one_div (p i / l i)]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le lb (h.min i))
      (div_pos (hp i) this).le
  have h2 : 0 ≤ (hN l p)⁻¹ * ∑ i, p i / l i ^ 2 :=
    mul_nonneg (inv_pos.2 hh).le (Finset.sum_nonneg fun i _ =>
      (div_pos (hp i) (pow_pos (h.pos i) 2)).le)
  have h3 : ∑ i, 1 / l i ≤ (q + m) * (1 / l (.inr b)) := by
    calc _ ≤ ∑ _i : Fin q ⊕ Fin m, 1 / l (.inr b) :=
          Finset.sum_le_sum fun i _ => one_div_le_one_div_of_le lb (h.min i)
      _ = _ := by simp
  have h4 : 1 / l (.inr a) + 1 / l (.inr b) ≤ ∑ i, 1 / l i := by
    have hne : (Sum.inr a : Fin q ⊕ Fin m) ≠ .inr b := fun h => hab (Sum.inr_injective h)
    rw [← Finset.sum_pair (f := fun i => 1 / l i) hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ => (one_div_pos.2 (h.pos i)).le
  have h5 : 1 / l (.inr a) ≤ ∑ i, 1 / l i - (hN l p)⁻¹ * ∑ i, p i / l i ^ 2 := by linarith
  have h6 : 0 < 1 / l (.inr a) := one_div_pos.2 la
  rw [gN]
  constructor
  · rw [le_inv_comm₀ (by positivity) (h6.trans_le h5), inv_div]
    calc _ ≤ (q + m) * (1 / l (.inr b)) := by linarith
      _ = _ := by ring
  · rw [inv_le_comm₀ (h6.trans_le h5) la, ← one_div]; exact h5

/-- Smallest eigenvalue not small: the correction never overshoots. -/
theorem eN_big (h : Spec l a b) (hab : a ≠ b) (hp : ∀ i, 0 < p i) {c : ℝ} (hc : 0 ≤ c)
    (hs : c * l (.inr a) ≤ l (.inr b)) :
    eN c l p + c * (l (.inr b) / (q + m)) ≤ ∑ j, l (.inr j) * aN p j := by
  have h1 := sN_lower h hp
  have h2 := sN_upper h hp
  obtain ⟨g1, g2⟩ := gN_bounds h hab hp
  have la := h.pos (.inr a)
  have : 0 ≤ 1 / 2 * ((l (.inr a) - l (.inr b)) ^ 2 / l (.inr a)) * wN a b p := by
    have := hp (.inr a); have := hp (.inr b); unfold wN; positivity
  have := mul_le_mul_of_nonneg_left g1 hc
  have := mul_le_mul_of_nonneg_left g2 hc
  rw [eN, abs_of_nonneg (by linarith)]
  linarith

/-- Smallest eigenvalue small: Nyström alone is already better. -/
theorem eN_small (h : Spec l a b) (hab : a ≠ b) (hp : ∀ i, 0 < p i) {c : ℝ} (hc : 0 ≤ c)
    (hc1 : c ≤ 1) (hs : l (.inr b) ≤ c * l (.inr a)) :
    eN c l p + 1 / 2 * ((1 - c) ^ 2 * l (.inr a)) * wN a b p ≤
      ∑ j, l (.inr j) * aN p j + c * l (.inr a) := by
  have h1 := sN_lower h hp
  have h2 := sN_upper h hp
  obtain ⟨g1, g2⟩ := gN_bounds h hab hp
  have la := h.pos (.inr a)
  have lb := h.pos (.inr b)
  have g3 := mul_le_mul_of_nonneg_left g2 hc
  have hm : (0 : ℝ) ≤ q + m := by positivity
  have g4 : 0 ≤ c * gN l p := mul_nonneg hc ((div_nonneg lb.le hm).trans g1)
  have e : eN c l p ≤ sN l p + c * l (.inr a) := by
    rw [eN, abs_le]; constructor <;> linarith
  have k : (1 - c) ^ 2 * l (.inr a) ≤ (l (.inr a) - l (.inr b)) ^ 2 / l (.inr a) := by
    rw [le_div_iff₀ la]
    have : ((1 - c) * l (.inr a)) ^ 2 ≤ (l (.inr a) - l (.inr b)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) la.le) (by linarith) 2
    nlinarith
  have hw : 0 ≤ wN a b p := by
    have := hp (.inr a); have := hp (.inr b); unfold wN; positivity
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k (by norm_num : (0:ℝ) ≤ 1/2)) hw
  linarith

end SketchReal
