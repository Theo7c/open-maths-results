import TORNIL.Lengths
import TORNIL.Killing

/-! The three kinds of blocks of paper section 3, inside the model. -/

namespace TORNIL
open Module Polynomial Finset

variable {F : Type*} [Field F] {r : ℕ} {k : ℕ → ℕ} {y : ℕ → W F r k}

lemma smul_o (c : F) (w : W F r k) : o y (c • w) = (C c : F[X]) • o y w := (C_o c w).symm

lemma sub_kill {q : F[X]} {c : F} {x : AEval' (opT y)} (h : q • x = (C c : F[X]) • x) :
    (q - C c) • x = 0 := by rw [sub_smul, h, sub_self]

/-- Killing passes along `x_l ↦ x_{l+1}`. -/
lemma kill_ones {q : F[X]} {l1 : ℕ} (hk : ∀ l, l < r → 1 ≤ k l)
    (h0 : q • o y (v F l1 0) = 0) (hy : ∀ l, l1 ≤ l → l < r → q • o y (y l) = 0) (i : ℕ)
    (hi : l1 + i ≤ r) : q • o y (v F (l1 + i) 0) = 0 := by
  induction i with
  | zero => exact h0
  | succ i ih =>
    have h1 := step_x (y := y) (show l1 + i < r by omega) (hk _ (by omega))
    have h2 := congrArg (q • ·) h1
    simp only [smul_add] at h2
    rw [smul_comm, ih (by omega), hy _ (by omega) (by omega), smul_zero, add_zero] at h2
    exact h2.symm

/-- A run of chains with `y = 0`. -/
lemma run {l1 : ℕ} (hk : ∀ l, l < r → 1 ≤ k l) (i : ℕ) (hi : l1 + i < r)
    (hy : ∀ l, l1 ≤ l → l < l1 + i → y l = 0) :
    (X ^ i : F[X]) • o y (v F l1 0) = o y (v F (l1 + i) 0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_smul, ih (by omega) fun l h1 h2 => hy l h1 (by omega),
      step_x (by omega) (hk _ (by omega)), hy _ (by omega) (by omega), map_zero, add_zero]
    rfl

lemma o_out : o y (v F r 0) = 0 := by rw [v_of_le (by omega), map_zero]

/-- What a block starting at chain `l0` has to deliver. -/
def Tail (F : Type*) [Field F] (r : ℕ) (k : ℕ → ℕ) (l0 E : ℕ) (c : F) : Prop :=
  ∃ yB : ℕ → W F r k, (∀ l, yB l ∈ Lev F r k 1) ∧
    ∀ y : ℕ → W F r k, (∀ l, l0 ≤ l → l < r → y l = yB l) →
      ∀ l j, l0 ≤ l → l < r → j < k l → ((X ^ E - C c : F[X])) • o y (v F l j) = 0

/-- Block B. -/
theorem tailB (c : F) (hk : ∀ l, l < r → 1 ≤ k l) {l0 m : ℕ} (hl0 : l0 < r) (hm : k l0 = m + 2)
    (h1 : ∀ l, l0 < l → l < r → k l = 1) : Tail F r k l0 (m + 2 + (r - 1 - l0)) c := by
  refine ⟨fun l => if l + 1 = r then c • v F l0 1 else 0, fun l => ?_, fun y hy => ?_⟩
  · dsimp only; split_ifs
    · exact Submodule.smul_mem _ _ (v_mem_Lev le_rfl)
    · exact zero_mem _
  beta_reduce at hy
  have hu : (X ^ (m + 2 + (r - 1 - l0)) : F[X]) • o y (v F l0 1) = (C c : F[X]) • o y (v F l0 1) := by
    have e1 : m + 2 + (r - 1 - l0) = 1 + (r - 1 - l0) + (m + 1) := by omega
    have e2 : l0 + (r - 1 - l0) = r - 1 := by omega
    have e3 : r - 1 + 1 = r := by omega
    rw [e1, pow_add, mul_smul, chain_x hl0 hm, pow_add, mul_smul,
      run hk _ (by omega) (fun l h2 h3 => by rw [hy l h2 (by omega), ite_eq_right (by omega)]),
      pow_one, e2, step_x (by omega) (hk _ (by omega)), e3, o_out, hy _ (by omega) (by omega),
      ite_eq_left e3, zero_add, smul_o]
  have ku := sub_kill hu
  have kc := kill_chain hl0 (by omega) ku
  intro l j h2 h3 h4
  rcases h2.eq_or_lt with rfl | h2
  · exact kc j h4
  · obtain rfl : j = 0 := by have := h1 l h2 h3; omega
    obtain ⟨i, rfl⟩ : ∃ i, l = l0 + i := ⟨l - l0, by omega⟩
    refine kill_ones hk (kc 0 (by omega)) (fun l h5 h6 => ?_) i h3.le
    rw [hy l h5 h6]; split_ifs
    · rw [smul_o, smul_comm, ku, smul_zero]
    · rw [map_zero, smul_zero]

/-- Common end of the three versions of block B'. -/
lemma tail_finish {c : F} (hk : ∀ l, l < r → 1 ≤ k l) {l0 E : ℕ} (hl0 : l0 + 1 < r)
    (hm : 2 ≤ k l0) (hm' : 2 ≤ k (l0 + 1)) (h1 : ∀ l, l0 + 1 < l → l < r → k l = 1)
    (hu : (X ^ E : F[X]) • o y (v F l0 1) = (C c : F[X]) • o y (v F l0 1))
    (hu' : (X ^ E : F[X]) • o y (v F (l0 + 1) 1) = (C c : F[X]) • o y (v F (l0 + 1) 1))
    (hy : ∀ l, l0 + 1 ≤ l → l < r → y l ∈ Submodule.span F
      {w | ∃ j, w = v F l0 j ∨ w = v F (l0 + 1) j}) :
    ∀ l j, l0 ≤ l → l < r → j < k l → ((X ^ E - C c : F[X])) • o y (v F l j) = 0 := by
  have k1 := kill_chain (by omega) hm (sub_kill hu)
  have k2 := kill_chain hl0 hm' (sub_kill hu')
  set q : F[X] := X ^ E - C c
  have kspan : ∀ w ∈ Submodule.span F {w : W F r k | ∃ j, w = v F l0 j ∨ w = v F (l0 + 1) j},
      q • o y w = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x h =>
      obtain ⟨j, rfl | rfl⟩ := h
      · by_cases hj : j < k l0
        · exact k1 j hj
        · rw [v_of_le (by omega), map_zero, smul_zero]
      · by_cases hj : j < k (l0 + 1)
        · exact k2 j hj
        · rw [v_of_le (by omega), map_zero, smul_zero]
    | zero => rw [map_zero, smul_zero]
    | add x z _ _ hx hz => rw [map_add, smul_add, hx, hz, add_zero]
    | smul a x _ hx => rw [smul_o, smul_comm, hx, smul_zero]
  intro l j h2 h3 h4
  rcases h2.eq_or_lt with rfl | h2
  · exact k1 j h4
  rcases (show l0 + 1 ≤ l from h2).eq_or_lt with rfl | h2
  · exact k2 j h4
  · obtain rfl : j = 0 := by have := h1 l h2 h3; omega
    obtain ⟨i, rfl⟩ : ∃ i, l = l0 + 1 + i := ⟨l - (l0 + 1), by omega⟩
    exact kill_ones hk (k2 0 (by omega)) (fun l h5 h6 => kspan _ (hy l h5 h6)) i h3.le

/-- Block B', `b = b' + 1 ≥ 3`, `K = b' + d`. -/
theorem tailB1 (c : F) (hk : ∀ l, l < r → 1 ≤ k l) {l0 d b' : ℕ} (hl0 : l0 + 1 < r)
    (hd : 1 ≤ d) (hb : 2 ≤ b') (hm : k l0 = b' + d) (hm' : k (l0 + 1) = b' + 1)
    (h1 : ∀ l, l0 + 1 < l → l < r → k l = 1) :
    Tail F r k l0 (b' + d + (r - 1 - l0 + b')) c := by
  let w : W F r k := c • v F l0 (d + 1) - c • v F (l0 + 1) 1
  refine ⟨fun l => if l = l0 then v F l0 1 else
    (if l = l0 + 1 then - v F l0 2 else 0) + (if l + 1 = r then w else 0), fun l => ?_, fun y hy => ?_⟩
  · have h3 : w ∈ Lev F r k 1 := sub_mem (Submodule.smul_mem _ _ (v_mem_Lev (by omega)))
      (Submodule.smul_mem _ _ (v_mem_Lev (by omega)))
    dsimp only; split_ifs <;> first
      | exact v_mem_Lev le_rfl
      | exact add_mem (neg_mem (v_mem_Lev (by omega))) h3
      | exact add_mem (neg_mem (v_mem_Lev (by omega))) (zero_mem _)
      | exact add_mem (zero_mem _) h3
      | exact add_mem (zero_mem _) (zero_mem _)
  beta_reduce at hy
  have hy1 : ∀ l, l0 + 1 ≤ l → l < r →
      y l = (if l = l0 + 1 then - v F l0 2 else 0) + (if l + 1 = r then w else 0) := by
    intro l h2 h3; rw [hy l (by omega) h3, ite_eq_right (by omega)]
  have hy0 : y l0 = v F l0 1 := by rw [hy l0 le_rfl (by omega), ite_eq_left rfl]
  obtain ⟨a, rfl⟩ : ∃ a, b' = a + 1 := ⟨b' - 1, by omega⟩
  have cx' : (X ^ (a + 1) : F[X]) • o y (v F (l0 + 1) 1) = o y (v F (l0 + 1) 0) :=
    chain_x hl0 (by omega)
  have r1 : (X ^ (a + 1 + d) : F[X]) • o y (v F l0 1) =
      (X ^ (a + 1) : F[X]) • o y (v F (l0 + 1) 1) + o y (v F l0 1) := by
    have e1 : a + 1 + d = (a + d - 1 + 1) + 1 := by omega
    rw [e1, pow_succ', mul_smul, chain_x (by omega) (by omega), step_x (by omega) (by omega),
      hy0, cx']
  have cu : (X : F[X]) • o y (v F l0 1) = o y (v F l0 2) := by
    simpa using chain_w (y := y) (show l0 < r by omega) 1 (by omega)
  have cd : (X ^ d : F[X]) • o y (v F l0 1) = o y (v F l0 (d + 1)) :=
    chain_w (by omega) d (by omega)
  have key : ∀ i, l0 + 1 + i < r →
      (X ^ (i + 1) : F[X]) • (o y (v F (l0 + 1) 0) + o y (v F l0 1)) =
        o y (v F (l0 + 1 + i + 1) 0) + if l0 + 1 + i + 1 = r then o y w else 0 := by
    intro i
    induction i with
    | zero =>
      intro hi
      rw [zero_add, pow_one, smul_add, step_x hl0 (by omega), hy1 _ le_rfl hl0, ite_eq_left rfl, cu,
        map_add, map_neg]
      simp only [add_zero]
      split_ifs
      · abel
      · rw [map_zero]; abel
    | succ i ih =>
      intro hi
      rw [pow_succ', mul_smul, ih (by omega), ite_eq_right (by omega), add_zero,
        step_x (by omega) (hk _ (by omega)), hy1 _ (by omega) (by omega), ite_eq_right (by omega), zero_add]
      have : l0 + 1 + i + 1 = l0 + 1 + (i + 1) := by omega
      rw [this]
      split_ifs
      · rfl
      · rw [map_zero]
  have r2 : (X ^ (r - 1 - l0 + (a + 1)) : F[X]) • o y (v F (l0 + 1) 1) +
      (X ^ (r - 1 - l0) : F[X]) • o y (v F l0 1) =
      -((C c : F[X]) • o y (v F (l0 + 1) 1)) + ((C c * X ^ d : F[X])) • o y (v F l0 1) := by
    have h := key (r - 2 - l0) (by omega)
    have e1 : r - 2 - l0 + 1 = r - 1 - l0 := by omega
    have e2 : l0 + 1 + (r - 2 - l0) + 1 = r := by omega
    rw [e1, e2, o_out, ite_eq_left rfl, zero_add, smul_add] at h
    rw [pow_add, mul_smul, cx', h, mul_smul, cd, map_sub, smul_o, smul_o]; abel
  obtain ⟨hu, hu'⟩ := blockB1 _ _ _ _ _ _ _ r1 r2
  refine tail_finish hk hl0 (by omega) (by omega) h1 hu hu' fun l h2 h3 => ?_
  rw [hy1 l h2 h3]
  refine add_mem ?_ ?_
  · split_ifs
    · exact neg_mem (Submodule.subset_span ⟨2, .inl rfl⟩)
    · exact zero_mem _
  · split_ifs
    · exact sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, .inl rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, .inr rfl⟩))
    · exact zero_mem _

/-- Block B', `b = 2`, exactly two chains, `K = m + 3`. -/
theorem tailB2 (c : F) (hk : ∀ l, l < r → 1 ≤ k l) {l0 m : ℕ} (hl0 : l0 + 2 = r)
    (hm : k l0 = m + 3) (hm' : k (l0 + 1) = 2) : Tail F r k l0 (m + 3 + 2) c := by
  refine ⟨fun l => if l = l0 then c • v F l0 1 - v F (l0 + 1) 1 else
    -(c • v F l0 2) - c • v F l0 1, fun l => ?_, fun y hy => ?_⟩
  · dsimp only; split_ifs
    · exact sub_mem (Submodule.smul_mem _ _ (v_mem_Lev le_rfl)) (v_mem_Lev le_rfl)
    · exact sub_mem (neg_mem (Submodule.smul_mem _ _ (v_mem_Lev (by omega))))
        (Submodule.smul_mem _ _ (v_mem_Lev le_rfl))
  beta_reduce at hy
  have hy0 := hy l0 le_rfl (by omega)
  have hy1 := hy (l0 + 1) (by omega) (by omega)
  rw [ite_eq_left rfl] at hy0
  rw [ite_eq_right (by omega)] at hy1
  have cx' : (X : F[X]) • o y (v F (l0 + 1) 1) = o y (v F (l0 + 1) 0) := by
    simpa using chain_x (y := y) (show l0 + 1 < r by omega) (m := 0) (by omega)
  have cu : (X : F[X]) • o y (v F l0 1) = o y (v F l0 2) := by
    simpa using chain_w (y := y) (show l0 < r by omega) 1 (by omega)
  have r1 : (X ^ (m + 3) : F[X]) • o y (v F l0 1) = (X : F[X]) • o y (v F (l0 + 1) 1) -
      o y (v F (l0 + 1) 1) + (C c : F[X]) • o y (v F l0 1) := by
    rw [pow_succ', mul_smul, chain_x (m := m + 1) (by omega) hm, step_x (by omega) (by omega), hy0,
      cx', map_sub, smul_o]; abel
  have r2 : (X ^ 2 : F[X]) • o y (v F (l0 + 1) 1) =
      -((C c * X : F[X]) • o y (v F l0 1)) - (C c : F[X]) • o y (v F l0 1) := by
    rw [pow_two, mul_smul, cx', step_x (by omega) (by omega), hy1, show l0 + 1 + 1 = r from hl0,
      o_out, zero_add, map_sub, map_neg, smul_o, smul_o, mul_smul, cu]
  obtain ⟨hu, hu'⟩ := blockB2 _ _ _ _ _ r1 r2
  refine tail_finish hk (by omega) (by omega) (by omega) (fun l _ _ => by omega) hu hu'
    fun l h2 h3 => ?_
  obtain rfl : l = l0 + 1 := by omega
  rw [hy1]
  exact sub_mem (neg_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, .inl rfl⟩)))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, .inl rfl⟩))

/-- Block B', `b = 2`, at least three chains, `K = m + 2`, any `K ≥ 2`. -/
theorem tailB3 (c : F) (hk : ∀ l, l < r → 1 ≤ k l) {l0 m : ℕ} (hl0 : l0 + 2 < r)
    (hm : k l0 = m + 2) (hm' : k (l0 + 1) = 2) (h1 : ∀ l, l0 + 1 < l → l < r → k l = 1) :
    Tail F r k l0 (m + 2 + (r - l0)) c := by
  let w : W F r k := c • v F (l0 + 1) 1 - c • ∑ i ∈ range (m + 1), v F l0 (i + 1)
  let yB : ℕ → W F r k := fun l => if l = l0 then - v F (l0 + 1) 1 else
    if l + 2 = r then -(c • v F l0 (m + 1)) else if l + 1 = r then w else 0
  refine ⟨yB, fun l => ?_, fun y hy => ?_⟩
  · have h3 : w ∈ Lev F r k 1 := sub_mem (Submodule.smul_mem _ _ (v_mem_Lev (by omega)))
      (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => v_mem_Lev (by omega)))
    simp only [yB]; split_ifs
    · exact neg_mem (v_mem_Lev le_rfl)
    · exact neg_mem (Submodule.smul_mem _ _ (v_mem_Lev (by omega)))
    · exact h3
    · exact zero_mem _
  have hy0 : y l0 = - v F (l0 + 1) 1 := by rw [hy l0 le_rfl (by omega)]; simp [yB]
  have hy2 : y (r - 2) = -(c • v F l0 (m + 1)) := by
    rw [hy _ (by omega) (by omega)]
    simp [yB, show r - 2 ≠ l0 by omega, show r - 2 + 2 = r by omega]
  have hy3 : y (r - 1) = w := by
    rw [hy _ (by omega) (by omega)]
    simp [yB, show r - 1 ≠ l0 by omega, show r - 1 + 2 ≠ r by omega, show r - 1 + 1 = r by omega]
  have hyz : ∀ l, l0 + 1 ≤ l → l < r - 2 → y l = 0 := by
    intro l h2 h3
    rw [hy _ (by omega) (by omega)]
    simp [yB, show l ≠ l0 by omega, show l + 2 ≠ r by omega, show l + 1 ≠ r by omega]
  have cx' : (X : F[X]) • o y (v F (l0 + 1) 1) = o y (v F (l0 + 1) 0) := by
    simpa using chain_x (y := y) (show l0 + 1 < r by omega) (m := 0) (by omega)
  have cw : ∀ i, i < m + 1 → (X ^ i : F[X]) • o y (v F l0 1) = o y (v F l0 (i + 1)) :=
    fun i hi => chain_w (by omega) i (by omega)
  have r1 : (X ^ (m + 2) : F[X]) • o y (v F l0 1) = (X : F[X]) • o y (v F (l0 + 1) 1) -
      o y (v F (l0 + 1) 1) := by
    rw [pow_succ', mul_smul, chain_x (by omega) hm, step_x (by omega) (by omega), hy0,
      cx', map_neg]; abel
  have r2 : (X ^ (r - l0) : F[X]) • o y (v F (l0 + 1) 1) = (C c : F[X]) • o y (v F (l0 + 1) 1) -
      (C c * ∑ i ∈ range (m + 2), X ^ i : F[X]) • o y (v F l0 1) := by
    have e1 : r - l0 = (r - 3 - l0) + 3 := by omega
    have e5 : (X ^ (r - 3 - l0 + 3) : F[X]) = X * (X * (X ^ (r - 3 - l0) * X)) := by ring
    have e2 : l0 + 1 + (r - 3 - l0) = r - 2 := by omega
    have e3 : r - 2 + 1 = r - 1 := by omega
    have e4 : r - 1 + 1 = r := by omega
    have hw : o y w = (C c : F[X]) • o y (v F (l0 + 1) 1) -
        (C c : F[X]) • ∑ i ∈ range (m + 1), (X ^ i : F[X]) • o y (v F l0 1) := by
      rw [sum_congr rfl fun i hi => cw i (mem_range.1 hi)]
      simp only [w]
      rw [map_sub, smul_o, smul_o, map_sum]
    rw [e1, e5, mul_smul, mul_smul, mul_smul, cx',
      run hk _ (by omega) (fun l h2 h3 => hyz l h2 (by omega)), e2,
      step_x (by omega) (hk _ (by omega)), hy2, e3, smul_add, step_x (by omega) (hk _ (by omega)),
      hy3, e4, o_out, zero_add, map_neg, smul_o, ← cw m (by omega), hw, sum_range_succ _ (m + 1),
      mul_add, add_smul, mul_smul (C c) (∑ i ∈ range (m + 1), X ^ i), sum_smul]
    module
  obtain ⟨hu, hu'⟩ := blockB3 _ _ _ _ _ _ r1 r2
  refine tail_finish hk (by omega) (by omega) (by omega) h1 hu hu' fun l h2 h3 => ?_
  rw [hy l (by omega) h3]
  simp only [yB]
  rw [ite_eq_right (by omega)]
  split_ifs
  · exact neg_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, .inl rfl⟩))
  · exact sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, .inr rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨_, .inl rfl⟩))
  · exact zero_mem _

/-- The `y` of block S. -/
noncomputable def yS (F : Type*) [Field F] (r : ℕ) (k : ℕ → ℕ) (e : ℕ) (ε : F) (l : ℕ) : W F r k :=
  sw F e l • v F (l - 1) 1 + if l = 0 then gam F e ε • v F (2 * e) 1 else 0

lemma yS_mem (e : ℕ) (ε : F) (l : ℕ) : yS F r k e ε l ∈ Lev F r k 1 := by
  unfold yS
  refine add_mem (Submodule.smul_mem _ _ (v_mem_Lev le_rfl)) ?_
  split_ifs
  · exact Submodule.smul_mem _ _ (v_mem_Lev le_rfl)
  · exact zero_mem _

/-- Block S on the first `2e+1` chains, all of length `m + 2`; `q` kills what follows. -/
theorem headS [CharZero F] {e m : ℕ} {ε : F} (hε : ε ≠ 0) (he : 2 * e + 1 ≤ r)
    (hm : ∀ l, l < 2 * e + 1 → k l = m + 2) (hy : ∀ l, l < 2 * e + 1 → y l = yS F r k e ε l)
    {q : F[X]} (hq : q • o y (v F (2 * e + 1) 0) = 0) :
    ∀ l j, l < 2 * e + 1 → j < k l →
      ((X ^ ((m + 2) * (2 * e + 1)) - C ε) * q : F[X]) • o y (v F l j) = 0 := by
  let u : ℕ → AEval' (opT y) := fun i => if i < 2 * e + 1 then q • o y (v F i 1) else 0
  have hu : ∀ i, i < 2 * e + 1 → u i = q • o y (v F i 1) := fun i hi => ite_eq_left hi
  have hz : ∀ i, 2 * e < i → u i = 0 := fun i hi => ite_eq_right (by omega)
  have step : ∀ i, i < 2 * e + 1 →
      (X ^ (m + 2) : F[X]) • u i = (X ^ (m + 1) : F[X]) • u (i + 1) + q • o y (y i) := by
    intro i hi
    have h1 : q • o y (v F (i + 1) 0) = (X ^ (m + 1) : F[X]) • u (i + 1) := by
      by_cases h : i + 1 < 2 * e + 1
      · rw [hu _ h, smul_comm, chain_x (by omega) (hm _ h)]
      · obtain rfl : i = 2 * e := by omega
        rw [hq, hz _ (by omega), smul_zero]
    rw [hu i hi, smul_comm, pow_succ', mul_smul, chain_x (by omega) (hm _ hi),
      step_x (by omega) (by have := hm i hi; omega), smul_add, h1]
  have key := blockS (F := F) (R := F[X]) e ε hε (X ^ (m + 2)) (X ^ (m + 1)) u hz
    (by
      rw [step 0 (by omega), hy 0 (by omega), yS, sw_zero, ite_eq_left rfl, zero_smul, zero_add, zero_add,
        smul_o, hu (2 * e) (by omega), smul_comm q]; rfl)
    (fun i h1 h2 => by
      rw [step i (by omega), hy i (by omega), yS, ite_eq_right (by omega), add_zero, smul_o,
        hu (i - 1) (by omega), smul_comm q]; rfl)
  intro l j hl hj
  refine kill_chain (by omega) (by have := hm l hl; omega) ?_ j hj
  have := key l
  rw [hu l hl, ← pow_mul] at this
  rw [mul_smul]
  exact sub_kill this
end TORNIL
