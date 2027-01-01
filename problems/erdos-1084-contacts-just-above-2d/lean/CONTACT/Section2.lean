/-
Section 2 of `contact-theorem.md` (SHA-256 a63888920f3b87c2656ae877f6bc3b4cf0a03e124a45f9c2b928a21f547e2218):
"A bound after deleting high-degree vertices", and its combination with Sections 1, 3 and 4.
The end of Claim 1 is a little simpler than in the draft (no continuity argument, no `4 a^2 - 3 a^4 ≤ 4/3`).
PARTIAL: Theorem B also needs Section 5; Theorem A also needs Sections 6 and 7. Erdos problem 1084 is not answered here.
-/
import CONTACT.Section3

set_option autoImplicit false

open Finset ContactSection4

namespace ContactSection2

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `A = U diag(l) Uᵀ` with `U` orthogonal, written out in entries. -/
structure Spec (A U : Matrix n n ℝ) (l : n → ℝ) : Prop where
  left : ∀ i j, ∑ x, U x i * U x j = if i = j then 1 else 0
  right : ∀ x y, ∑ i, U x i * U y i = if x = y then 1 else 0
  eq : ∀ x y, A x y = ∑ i, l i * U x i * U y i

theorem exists_spec (M : Matrix n n ℝ) (hM : M.IsHermitian) : ∃ U l, Spec M U l := by
  have h1 : star (hM.eigenvectorUnitary : Matrix n n ℝ) * (hM.eigenvectorUnitary : Matrix n n ℝ) = 1 :=
    Unitary.coe_star_mul_self _
  have h2 : (hM.eigenvectorUnitary : Matrix n n ℝ) * star (hM.eigenvectorUnitary : Matrix n n ℝ) = 1 :=
    Unitary.coe_mul_star_self _
  have h3 : M = (hM.eigenvectorUnitary : Matrix n n ℝ) * Matrix.diagonal hM.eigenvalues *
      star (hM.eigenvectorUnitary : Matrix n n ℝ) := by
    have h := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  refine ⟨(hM.eigenvectorUnitary : Matrix n n ℝ), hM.eigenvalues, ?_, ?_, ?_⟩
  · intro i j
    have h := congrFun (congrFun h1 i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simpa only [Matrix.star_apply, star_trivial] using h
  · intro x y
    have h := congrFun (congrFun h2 x) y
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simpa only [Matrix.star_apply, star_trivial] using h
  · intro x y
    have h := congrFun (congrFun h3 x) y
    rw [Matrix.mul_apply] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal, Matrix.star_apply, star_trivial]
    ring

namespace Spec

variable {A U : Matrix n n ℝ} {l : n → ℝ}

lemma act (h : Spec A U l) (x i : n) : ∑ y, A x y * U y i = l i * U x i := by
  have e : ∀ y, A x y * U y i = ∑ j, l j * U x j * (U y j * U y i) := fun y => by
    rw [h.eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl fun y _ => e y, Finset.sum_comm]
  simp only [← Finset.mul_sum, h.left]
  simp

lemma conv (h : Spec A U l) (c : n → ℝ) (x z : n) :
    ∑ y, A x y * (∑ i, c i * U y i * U z i) = ∑ i, l i * c i * U x i * U z i := by
  have e : ∀ y, A x y * (∑ i, c i * U y i * U z i) = ∑ i, c i * U z i * (A x y * U y i) :=
    fun y => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl fun y _ => e y, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, h.act]
  ring

lemma symm (h : Spec A U l) (x y : n) : A x y = A y x := by
  rw [h.eq, h.eq]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma tr (h : Spec A U l) (c : n → ℝ) : ∑ x, ∑ i, c i * U x i * U x i = ∑ i, c i := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := h.left i i
  rw [if_pos rfl] at this
  calc ∑ x, c i * U x i * U x i = c i * ∑ x, U x i * U x i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    _ = c i := by rw [this, mul_one]

lemma frob (h : Spec A U l) : ∑ x, ∑ y, A x y ^ 2 = ∑ i, l i ^ 2 := by
  rw [← h.tr fun i => l i ^ 2]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : ∑ y, A x y ^ 2 = ∑ y, A x y * (∑ i, l i * U y i * U x i) :=
    Finset.sum_congr rfl fun y _ => by rw [← h.eq, h.symm y x, pow_two]
  rw [e, h.conv]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma quad (h : Spec A U l) (w : n → ℝ) :
    ∑ x, ∑ y, w x * w y * A x y = ∑ i, l i * (∑ x, w x * U x i) ^ 2 := by
  have e : ∀ x y, w x * w y * A x y = ∑ i, l i * ((w x * U x i) * (w y * U y i)) := fun x y => by
    rw [h.eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e]
  have e2 : ∀ x, ∑ y, ∑ i, l i * ((w x * U x i) * (w y * U y i)) =
      ∑ i, l i * ((w x * U x i) * ∑ y, w y * U y i) := fun x => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun x _ => e2 x, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul, pow_two]

lemma parseval (h : Spec A U l) (w : n → ℝ) : ∑ i, (∑ x, w x * U x i) ^ 2 = ∑ x, w x ^ 2 := by
  have h1 : Spec (1 : Matrix n n ℝ) U fun _ => 1 :=
    ⟨h.left, h.right, fun x y => by rw [Matrix.one_apply, ← h.right]; simp⟩
  have h2 := h1.quad w
  simp only [one_mul] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Matrix.one_apply, pow_two]

end Spec

/-- The quadratic form is at most the identity on vectors of sum zero. -/
def Below (A : Matrix n n ℝ) : Prop :=
  ∀ w : n → ℝ, ∑ x, w x = 0 → ∑ x, ∑ y, w x * w y * A x y ≤ ∑ x, w x ^ 2

lemma at_most_one {A U : Matrix n n ℝ} {l : n → ℝ} (h : Spec A U l) (hq : Below A) {i j : n}
    (hij : i ≠ j) (hi : 1 < l i) : l j ≤ 1 := by
  by_contra hj
  have hj := not_le.1 hj
  have li := h.left i i
  have lj := h.left j j
  have lij := h.left i j
  rw [if_pos rfl] at li lj
  rw [if_neg hij] at lij
  have s1 : ∀ α β : ℝ, ∑ x, ∑ y, (α * U x i + β * U x j) * (α * U y i + β * U y j) * A x y =
      α ^ 2 * l i + β ^ 2 * l j := by
    intro α β
    have e : ∀ x, ∑ y, (α * U x i + β * U x j) * (α * U y i + β * U y j) * A x y =
        α ^ 2 * l i * (U x i * U x i) + β ^ 2 * l j * (U x j * U x j) +
          α * β * (l i + l j) * (U x i * U x j) := by
      intro x
      have e1 : ∑ y, (α * U x i + β * U x j) * (α * U y i + β * U y j) * A x y =
          (α * U x i + β * U x j) * (α * ∑ y, A x y * U y i + β * ∑ y, A x y * U y j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [e1, h.act, h.act]
      ring
    rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, li, lj, lij]
    ring
  have s2 : ∀ α β : ℝ, ∑ x, (α * U x i + β * U x j) ^ 2 = α ^ 2 + β ^ 2 := by
    intro α β
    have e : ∀ x, (α * U x i + β * U x j) ^ 2 = α ^ 2 * (U x i * U x i) +
        β ^ 2 * (U x j * U x j) + 2 * α * β * (U x i * U x j) := fun x => by ring
    rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, li, lj, lij]
    ring
  have s3 : ∀ α β : ℝ, ∑ x, (α * U x i + β * U x j) = α * ∑ x, U x i + β * ∑ x, U x j := by
    intro α β
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  obtain ⟨a, ha⟩ : ∃ a, a = ∑ x, U x i := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ∑ x, U x j := ⟨_, rfl⟩
  have k1 := hq (fun x => b * U x i + (-a) * U x j) (by rw [s3, ← ha, ← hb]; ring)
  rw [s1, s2] at k1
  have hb2 := mul_nonneg (sq_nonneg b) (sub_nonneg.2 hi.le)
  have ha2 := mul_nonneg (sq_nonneg a) (sub_nonneg.2 hj.le)
  have hz : a ^ 2 * (l j - 1) = 0 := by nlinarith
  have ha0 : a = 0 := by
    rcases mul_eq_zero.1 hz with h0 | h0
    · exact pow_eq_zero_iff two_ne_zero |>.1 h0
    · linarith
  have k2 := hq (fun x => 1 * U x i + 0 * U x j) (by rw [s3, ← ha, ha0]; ring)
  rw [s1, s2] at k2
  linarith

/-- Core of Claim 1: the top eigenvalue cannot equal `2 q`. -/
lemma claim1_core {A U : Matrix n n ℝ} {l : n → ℝ} (h : Spec A U l) (hdiag : ∀ x, A x x = 0)
    (hnn : ∀ x y, 0 ≤ A x y) (hq : Below A) {q d : ℝ} (hq0 : 0 < q) (hq5 : 5 ≤ q ^ 2) (hd : 0 < d)
    (hp : 1.99 * d ≤ (Fintype.card n : ℝ)) (k : n → ℝ) (hk0 : ∀ x, 0 ≤ k x)
    (hk : ∀ x, (∑ y, A x y) ^ 2 ≤ k x * ∑ y, A x y ^ 2) (hkT : ∀ x, k x ≤ d / (8 * q))
    (hksum : ∑ x, k x ≤ 2 * q ^ 2 * d) (i0 : n) (hi0 : l i0 = 2 * q)
    (hother : ∀ i, i ≠ i0 → l i ≤ 1) : False := by
  have hq2 : 2.236 ≤ q := by nlinarith
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = (2 * q - 1) * (2 * q + 1) ^ 2 := ⟨_, rfl⟩
  have hγ0 : 0 ≤ γ := by
    rw [hγ]; exact mul_nonneg (by linarith) (sq_nonneg _)
  have hγ1 : γ ≤ 10 * q ^ 3 := by
    rw [hγ]; nlinarith [mul_nonneg (sq_nonneg q) (sub_nonneg.2 hq2)]
  have hv1 : ∑ x, U x i0 * U x i0 = 1 := by rw [h.left, if_pos rfl]
  -- diagonal of `(A - I)(A + I)^2 ≼ γ v vᵀ`
  have hdg : ∀ x, ∑ y, A x y ^ 2 ≤ 1 + γ * (U x i0 * U x i0) := by
    intro x
    have t0 : ∑ i, U x i * U x i = 1 := by rw [h.right, if_pos rfl]
    have t1 : ∑ i, l i * U x i * U x i = 0 := by rw [← h.eq, hdiag]
    have t2 : ∑ y, A x y ^ 2 = ∑ i, l i * l i * U x i * U x i := by
      rw [← h.conv]
      exact Finset.sum_congr rfl fun y _ => by rw [← h.eq, h.symm y x, pow_two]
    have t3 : 0 ≤ ∑ i, l i * (l i * l i) * U x i * U x i := by
      rw [← h.conv]
      refine Finset.sum_nonneg fun y _ => mul_nonneg (hnn _ _) ?_
      rw [← h.conv]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (hnn _ _) (by rw [← h.eq]; exact hnn _ _)
    have t4 : ∑ i, (l i - 1) * (l i + 1) ^ 2 * (U x i * U x i) ≤
        ∑ i, if i = i0 then γ * (U x i * U x i) else 0 := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i = i0
      · rw [if_pos hi, hi, hi0, hγ]
      · rw [if_neg hi]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith [hother i hi]) (sq_nonneg _))
          (mul_self_nonneg _)
    rw [Finset.sum_ite_eq' Finset.univ i0, if_pos (Finset.mem_univ _)] at t4
    have t5 : ∑ i, (l i - 1) * (l i + 1) ^ 2 * (U x i * U x i) =
        ∑ i, l i * (l i * l i) * U x i * U x i + ∑ i, l i * l i * U x i * U x i -
          ∑ i, l i * U x i * U x i - ∑ i, U x i * U x i := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [t2]
    linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : n → ℝ, ∀ x, ρ x = ∑ y, A x y := ⟨_, fun _ => rfl⟩
  have hR : ∑ x, ρ x ^ 2 ≤ 3.25 * q ^ 2 * d := by
    have r1 : ∑ x, ρ x ^ 2 ≤ ∑ x, (k x + d / (8 * q) * γ * (U x i0 * U x i0)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [hρ]
      refine (hk x).trans ((mul_le_mul_of_nonneg_left (hdg x) (hk0 x)).trans ?_)
      have := mul_le_mul_of_nonneg_right (hkT x) (mul_nonneg hγ0 (mul_self_nonneg (U x i0)))
      linarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hv1, mul_one] at r1
    have r2 : d / (8 * q) * γ ≤ d / (8 * q) * (10 * q ^ 3) :=
      mul_le_mul_of_nonneg_left hγ1 (by positivity)
    have r3 : d / (8 * q) * (10 * q ^ 3) = 1.25 * q ^ 2 * d := by field_simp; ring
    linarith
  obtain ⟨a, ha⟩ : ∃ a, a = ∑ x, U x i0 := ⟨_, rfl⟩
  have hρv : ∑ x, ρ x * U x i0 = 2 * q * a := by
    have e : ∀ x, ρ x * U x i0 = ∑ y, A y x * U x i0 := fun x => by
      rw [hρ, Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ => by rw [h.symm x y]
    rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_comm]
    simp only [h.act, hi0]
    rw [← Finset.mul_sum, ha]
  have hcs : (2 * q * a) ^ 2 ≤ 3.25 * q ^ 2 * d := by
    have c1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ ρ (fun x => U x i0)
    have c2 : ∑ x, U x i0 ^ 2 = 1 := by rw [← hv1]; exact Finset.sum_congr rfl fun x _ => pow_two _
    rw [hρv, c2, mul_one] at c1
    exact c1.trans hR
  have ha2 : a ^ 2 ≤ 0.8125 * d := by
    have hq2pos : 0 < q ^ 2 := by positivity
    by_contra hc
    have := mul_lt_mul_of_pos_left (not_le.1 hc) hq2pos
    nlinarith
  have hp0 : 0 < (Fintype.card n : ℝ) := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = a / (Fintype.card n : ℝ) := ⟨_, rfl⟩
  have hcp : c * (Fintype.card n : ℝ) = a := by rw [hc]; exact div_mul_cancel₀ _ hp0.ne'
  have hca : c * a ≤ 0.41 := by
    have e : c * a = a ^ 2 / (Fintype.card n : ℝ) := by rw [hc]; ring
    rw [e, div_le_iff₀ hp0]
    linarith
  have hcard : ∑ _x : n, (1 : ℝ) = (Fintype.card n : ℝ) := by simp
  have hz0 : ∑ x, (U x i0 - c) = 0 := by
    have : ∑ x, (U x i0 - c) = ∑ x, U x i0 - c * ∑ _x : n, (1 : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [this, hcard, hcp, ← ha, sub_self]
  have hz1 : ∑ x, (U x i0 - c) ^ 2 = 1 - c * a := by
    have : ∑ x, (U x i0 - c) ^ 2 = ∑ x, U x i0 * U x i0 - 2 * c * ∑ x, U x i0 +
        c ^ 2 * ∑ _x : n, (1 : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [this, hv1, hcard, ← ha]
    linear_combination c * hcp
  have hz2 : ∑ x, ∑ y, (U x i0 - c) * (U y i0 - c) * A x y =
      2 * q - 4 * q * (c * a) + c ^ 2 * ∑ x, ρ x := by
    have e : ∀ x, ∑ y, (U x i0 - c) * (U y i0 - c) * A x y =
        2 * q * (U x i0 * U x i0) - 2 * q * c * U x i0 - c * (ρ x * U x i0) + c ^ 2 * ρ x := by
      intro x
      have e1 : ∑ y, (U x i0 - c) * (U y i0 - c) * A x y =
          (U x i0 - c) * (∑ y, A x y * U y i0 - c * ∑ y, A x y) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [e1, h.act, hi0, ← hρ]
      ring
    rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hv1, hρv, ← ha]
    ring
  have hfin := hq (fun x => U x i0 - c) hz0
  rw [hz1, hz2] at hfin
  have hρ0 : 0 ≤ c ^ 2 * ∑ x, ρ x :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ => by
      rw [hρ]; exact Finset.sum_nonneg fun y _ => hnn _ _)
  nlinarith [mul_nonneg (sub_nonneg.2 hq2) (show (0 : ℝ) ≤ 1 - 2 * (c * a) by linarith)]

/-- **Claim 1.** Every eigenvalue is below `2 q`. -/
theorem claim1 {N U : Matrix n n ℝ} {l : n → ℝ} (h : Spec N U l) (hdiag : ∀ x, N x x = 0)
    (hnn : ∀ x y, 0 ≤ N x y) (hq : Below N) {q d : ℝ} (hq0 : 0 < q) (hq5 : 5 ≤ q ^ 2) (hd : 0 < d)
    (hp : 1.99 * d ≤ (Fintype.card n : ℝ)) (k : n → ℝ) (hk0 : ∀ x, 0 ≤ k x)
    (hk : ∀ x, (∑ y, N x y) ^ 2 ≤ k x * ∑ y, N x y ^ 2) (hkT : ∀ x, k x ≤ d / (8 * q))
    (hksum : ∑ x, k x ≤ 2 * q ^ 2 * d) (i : n) : l i < 2 * q := by
  by_contra hc
  have hc := not_lt.1 hc
  have hq2 : 2.236 ≤ q := by nlinarith
  have hl : 0 < l i := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 * q / l i := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : t ≤ 1 := by rw [ht]; exact (div_le_one hl).2 hc
  have hs : Spec (fun x y => t * N x y : Matrix n n ℝ) U fun j => t * l j :=
    ⟨h.left, h.right, fun x y => by
      show t * N x y = _
      rw [h.eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring⟩
  refine claim1_core hs (fun x => by show t * N x x = 0; rw [hdiag, mul_zero])
    (fun x y => mul_nonneg ht0.le (hnn x y)) ?_ hq0 hq5 hd hp k hk0 ?_ hkT hksum i ?_ ?_
  · intro w hw
    have h1 := hq w hw
    have e : ∑ x, ∑ y, w x * w y * (t * N x y) = t * ∑ x, ∑ y, w x * w y * N x y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    show ∑ x, ∑ y, w x * w y * (t * N x y) ≤ _
    rw [e]
    have h2 : 0 ≤ ∑ x, w x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
    calc t * ∑ x, ∑ y, w x * w y * N x y ≤ t * ∑ x, w x ^ 2 := mul_le_mul_of_nonneg_left h1 ht0.le
      _ ≤ 1 * ∑ x, w x ^ 2 := mul_le_mul_of_nonneg_right ht1 h2
      _ = _ := one_mul _
  · intro x
    have e1 : ∑ y, t * N x y = t * ∑ y, N x y := (Finset.mul_sum _ _ _).symm
    have e2 : ∑ y, (t * N x y) ^ 2 = t ^ 2 * ∑ y, N x y ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    show (∑ y, t * N x y) ^ 2 ≤ k x * ∑ y, (t * N x y) ^ 2
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_left (hk x) (sq_nonneg t)
    linarith
  · show t * l i = 2 * q
    rw [ht]; exact div_mul_cancel₀ _ hl.ne'
  · intro j hj
    have h1 := at_most_one h hq (Ne.symm hj) (by linarith)
    show t * l j ≤ 1
    calc t * l j ≤ t * 1 := mul_le_mul_of_nonneg_left h1 ht0.le
      _ ≤ 1 := by linarith

/-- Nonnegative entries: eigenvalues are at least minus any upper bound of the spectrum. -/
lemma lower_bound {N U : Matrix n n ℝ} {l : n → ℝ} (h : Spec N U l) (hnn : ∀ x y, 0 ≤ N x y)
    {B : ℝ} (hB : ∀ i, l i ≤ B) (i : n) : -B ≤ l i := by
  have h1 : ∑ x, U x i * U x i = 1 := by rw [h.left, if_pos rfl]
  have e : ∑ x, ∑ y, U x i * U y i * N x y = l i := by
    have : ∀ x, ∑ y, U x i * U y i * N x y = l i * (U x i * U x i) := fun x => by
      calc ∑ y, U x i * U y i * N x y = U x i * ∑ y, N x y * U y i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
        _ = _ := by rw [h.act]; ring
    rw [Finset.sum_congr rfl fun x _ => this x, ← Finset.mul_sum, h1, mul_one]
  have h2 : ∑ x, ∑ y, |U x i| * |U y i| * N x y ≤ B := by
    rw [h.quad fun x => |U x i|]
    have h3 := h.parseval fun x => |U x i|
    have h4 : ∑ x, |U x i| ^ 2 = 1 := by
      rw [← h1]; exact Finset.sum_congr rfl fun x _ => by rw [sq_abs, pow_two]
    calc ∑ j, l j * (∑ x, |U x i| * U x j) ^ 2 ≤ ∑ j, B * (∑ x, |U x i| * U x j) ^ 2 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hB j) (sq_nonneg _)
      _ = B := by rw [← Finset.mul_sum, h3, h4, mul_one]
  have h5 : ∑ x, ∑ y, -(|U x i| * |U y i| * N x y) ≤ ∑ x, ∑ y, U x i * U y i * N x y := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    have := mul_le_mul_of_nonneg_right (neg_abs_le (U x i * U y i)) (hnn x y)
    rw [abs_mul] at this
    linarith
  simp only [Finset.sum_neg_distrib] at h5
  linarith

/-- **Claim 2**, in matrix form. -/
theorem claim2 {N U : Matrix n n ℝ} {l : n → ℝ} (h : Spec N U l) (hdiag : ∀ x, N x x = 0)
    (hnn : ∀ x y, 0 ≤ N x y) (hq : Below N) {q d : ℝ} (hq0 : 0 < q) (hq5 : 5 ≤ q ^ 2) (hd : 0 < d)
    (hl : ∀ i, l i < 2 * q) (hrank : ((1 - N).rank : ℝ) ≤ d + 2)
    (hp : 2 * d + 4 - 16 * q ^ 3 ≤ (Fintype.card n : ℝ)) :
    ∑ x, ∑ z, ((∑ y, N x y * N y z) - if x = z then 1 else 0) ^ 2 ≤ 120 * q ^ 4 := by
  classical
  have hq2 : 2.236 ≤ q := by nlinarith
  have s2 : Spec (fun x z => (∑ y, N x y * N y z) - if x = z then 1 else 0 : Matrix n n ℝ) U
      fun i => l i ^ 2 - 1 := ⟨h.left, h.right, fun x z => by
    have e1 : ∑ y, N x y * N y z = ∑ i, l i * l i * U x i * U z i := by
      rw [← h.conv]; exact Finset.sum_congr rfl fun y _ => by rw [← h.eq]
    show (∑ y, N x y * N y z) - (if x = z then 1 else 0) = _
    rw [e1, ← h.right, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring⟩
  have hF := s2.frob
  have hF' : ∑ x, ∑ z, ((∑ y, N x y * N y z) - if x = z then 1 else 0) ^ 2 =
    ∑ i, (l i ^ 2 - 1) ^ 2 := hF
  rw [hF']
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Finset.univ_eq_empty, Finset.sum_empty]; positivity
  have hcard : ∑ _i : n, (1 : ℝ) = (Fintype.card n : ℝ) := by simp
  have tr1 : ∑ i, l i = 0 := by
    rw [← h.tr l]
    exact Finset.sum_eq_zero fun x _ => by rw [← h.eq, hdiag]
  have tr3 : 0 ≤ ∑ i, l i ^ 3 := by
    have e : ∑ i, l i ^ 3 = ∑ i, l i * (l i * l i) := Finset.sum_congr rfl fun i _ => by ring
    rw [e, ← h.tr]
    refine Finset.sum_nonneg fun x _ => ?_
    rw [← h.conv]
    refine Finset.sum_nonneg fun y _ => mul_nonneg (hnn _ _) ?_
    rw [← h.conv]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (hnn _ _) (by rw [← h.eq]; exact hnn _ _)
  obtain ⟨p, hpdef⟩ : ∃ p : ℝ, p = (Fintype.card n : ℝ) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ∑ i, l i ^ 2 := ⟨_, rfl⟩
  -- the rank inequality applied to `I - N`
  have hrk : p ^ 2 ≤ (d + 2) * (p + E) := by
    have s1 : Spec (1 - N) U fun i => 1 - l i := ⟨h.left, h.right, fun x y => by
      rw [Matrix.sub_apply, Matrix.one_apply, ← h.right, h.eq, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring⟩
    have hherm : (1 - N).IsHermitian := Matrix.IsHermitian.ext fun x y => by
      rw [star_trivial]; exact s1.symm y x
    have h1 := trace_sq_le_rank_mul (1 - N) hherm
    have h2 : (1 - N).trace = p := by
      rw [hpdef, ← hcard]
      show ∑ x, (1 - N) x x = _
      exact Finset.sum_congr rfl fun x _ => by
        rw [Matrix.sub_apply, Matrix.one_apply_eq, hdiag, sub_zero]
    have h3 : ∑ x, ∑ y, (1 - N) x y ^ 2 = p + E := by
      rw [s1.frob, hpdef, ← hcard, hE]
      have e : ∑ i, (1 - l i) ^ 2 = ∑ _i : n, (1 : ℝ) + ∑ i, l i ^ 2 - 2 * ∑ i, l i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e, tr1]; ring
    rw [h2, h3] at h1
    have h4 : 0 ≤ p + E := by
      rw [← h3]; exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
    exact h1.trans (mul_le_mul_of_nonneg_right hrank h4)
  rw [← hpdef] at hp
  have hp0 : 0 ≤ p := by rw [hpdef]; exact Nat.cast_nonneg _
  have hq3 : 0 < q ^ 3 := by positivity
  have hD : p - E ≤ 32 * q ^ 3 := by
    have hD1 : (d + 2) * (p - E) ≤ p * (2 * (d + 2) - p) := by linarith
    by_contra hc
    have hc := mul_lt_mul_of_pos_left (not_le.1 hc) (show 0 < d + 2 by linarith)
    rcases le_total (2 * (d + 2)) p with h1 | h1
    · have := mul_nonneg hp0 (sub_nonneg.2 h1)
      have := mul_pos (show 0 < d + 2 by linarith) hq3
      linarith
    · have a1 : 2 * (d + 2) - p ≤ 16 * q ^ 3 := by linarith
      have a2 := mul_le_mul_of_nonneg_left a1 hp0
      have a3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 16 * q ^ 3 by positivity)
      linarith
  have hg : ∑ i, (1 - l i) * (1 + l i) ^ 2 ≤ 32 * q ^ 3 := by
    have e : ∑ i, (1 - l i) * (1 + l i) ^ 2 =
        ∑ _i : n, (1 : ℝ) + ∑ i, l i - ∑ i, l i ^ 2 - ∑ i, l i ^ 3 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, hcard, ← hpdef, tr1, ← hE]
    linarith
  obtain ⟨i0, hi0⟩ : ∃ i0, ∀ i, i ≠ i0 → l i ≤ 1 := by
    by_cases hx : ∃ i, 1 < l i
    · obtain ⟨i, hi⟩ := hx
      exact ⟨i, fun j hj => at_most_one h hq (Ne.symm hj) hi⟩
    · exact ⟨Classical.arbitrary n, fun i _ => not_lt.1 fun hi => hx ⟨i, hi⟩⟩
  have hlow := lower_bound h hnn (fun i => (hl i).le)
  have hsmall : ∀ i, l i ≤ 1 → (l i ^ 2 - 1) ^ 2 ≤ (1 + 2 * q) * ((1 - l i) * (1 + l i) ^ 2) := by
    intro i hi
    have e : (l i ^ 2 - 1) ^ 2 = (1 - l i) * ((1 - l i) * (1 + l i) ^ 2) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith [hlow i])
      (mul_nonneg (by linarith) (sq_nonneg _))
  have hq4 : 0 < q ^ 4 := by positivity
  have hterm : ∀ i, (l i ^ 2 - 1) ^ 2 ≤ (1 + 2 * q) * ((1 - l i) * (1 + l i) ^ 2) +
      if i = i0 then 40 * q ^ 4 else 0 := by
    intro i
    by_cases h1 : l i ≤ 1
    · have := hsmall i h1
      split_ifs <;> linarith
    · have hi : i = i0 := by
        by_contra hne
        exact h1 (hi0 i hne)
      rw [if_pos hi]
      have h1 := not_le.1 h1
      have h2 := hl i
      have g1 : (l i - 1) * (l i + 1) ^ 2 ≤ 10 * q ^ 3 := by
        have g2 : (l i - 1) * (l i + 1) ^ 2 ≤ (2 * q - 1) * (2 * q + 1) ^ 2 :=
          mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) (by linarith) 2)
            (sq_nonneg _) (by linarith)
        have g3 : (2 * q - 1) * (2 * q + 1) ^ 2 ≤ 10 * q ^ 3 := by
          nlinarith [mul_nonneg (sq_nonneg q) (sub_nonneg.2 hq2)]
        exact g2.trans g3
      have g4 : (l i + 2 * q) * ((l i - 1) * (l i + 1) ^ 2) ≤ 4 * q * (10 * q ^ 3) :=
        mul_le_mul (by linarith) g1 (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith)
      have e : (l i ^ 2 - 1) ^ 2 = (1 + 2 * q) * ((1 - l i) * (1 + l i) ^ 2) +
          (l i + 2 * q) * ((l i - 1) * (l i + 1) ^ 2) := by ring
      rw [e]
      have e2 : 4 * q * (10 * q ^ 3) = 40 * q ^ 4 := by ring
      linarith
  calc ∑ i, (l i ^ 2 - 1) ^ 2 ≤ ∑ i, ((1 + 2 * q) * ((1 - l i) * (1 + l i) ^ 2) +
        if i = i0 then 40 * q ^ 4 else 0) := Finset.sum_le_sum fun i _ => hterm i
    _ = (1 + 2 * q) * ∑ i, (1 - l i) * (1 + l i) ^ 2 + 40 * q ^ 4 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ i0,
          if_pos (Finset.mem_univ _)]
    _ ≤ (1 + 2 * q) * (32 * q ^ 3) + 40 * q ^ 4 := by
        have := mul_le_mul_of_nonneg_left hg (show 0 ≤ 1 + 2 * q by linarith)
        linarith
    _ ≤ 120 * q ^ 4 := by nlinarith [mul_nonneg hq3.le (sub_nonneg.2 hq2)]

/-! ### Points -/

variable {P : Type*} [Fintype P] [DecidableEq P] {d : ℕ}

/-- `N ≼ I` on vectors of sum zero. -/
lemma below_points (X : n → EuclideanSpace ℝ (Fin d)) : Below (noncontact X) := by
  intro w hw
  have e : ∀ x y, w x * w y * noncontact X x y =
      w x * w y * (1 : Matrix n n ℝ) x y + (w x * ‖X x‖ ^ 2) * w y + w x * (w y * ‖X y‖ ^ 2) -
        2 * (w x * w y * inner ℝ (X x) (X y)) - w x * w y := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      rw [real_inner_self_eq_norm_sq, Matrix.one_apply_eq]
      simp only [noncontact, if_true]
      ring
    · rw [Matrix.one_apply_ne hxy]
      simp only [noncontact, if_neg hxy]
      rw [norm_sub_sq_real]
      ring
  have hin : ∑ x, ∑ y, w x * w y * inner ℝ (X x) (X y) = ‖∑ x, w x • X x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have h1 : ∑ x, ∑ y, w x * w y * (1 : Matrix n n ℝ) x y = ∑ x, w x ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Matrix.one_apply, pow_two]
  have h2 : ∑ x, ∑ y, (w x * ‖X x‖ ^ 2) * w y = 0 := by
    rw [← Finset.sum_mul_sum, hw, mul_zero]
  have h3 : ∑ x, ∑ y, w x * (w y * ‖X y‖ ^ 2) = 0 := by
    rw [← Finset.sum_mul_sum, hw, zero_mul]
  have h4 : ∑ x, ∑ y, w x * w y = 0 := by rw [← Finset.sum_mul_sum, hw, zero_mul]
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at *
  rw [h1, hin]
  have h5 := sq_nonneg ‖∑ x, w x • X x‖
  linarith

/-- **Section 2.** With `q = √s`, the vertices of degree at most `d / (8 q)` number at least `1.99 d`, and
`‖N^2 - I‖_F^2 ≤ 120 s^2` on them. `htot`: at most `s d` noncontact pairs. -/
theorem section2 {s : ℕ} (X : P → EuclideanSpace ℝ (Fin d))
    (hsep : ∀ x y, x ≠ y → 1 ≤ ‖X x - X y‖) (hcard : 2 * d + 4 ≤ Fintype.card P)
    (hs : 5 ≤ s) (hd : 4096 * s ^ 2 ≤ d)
    (htot : ∑ x, deg (noncontact X) x ≤ 2 * (s * d)) :
    ∃ R : Finset P, (1.99 : ℝ) * d ≤ R.card ∧
      ContactSection3.frob (noncontact X) R ≤ 120 * (s : ℝ) ^ 2 := by
  classical
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = Real.sqrt s := ⟨_, rfl⟩
  have hs5 : (5 : ℝ) ≤ s := by exact_mod_cast hs
  have hqs : q ^ 2 = s := by rw [hqdef]; exact Real.sq_sqrt (Nat.cast_nonneg s)
  have hq0 : 0 < q := by rw [hqdef]; exact Real.sqrt_pos.2 (by linarith)
  have hq5 : 5 ≤ q ^ 2 := by rw [hqs]; exact hs5
  have hq2 : 2.236 ≤ q := by nlinarith
  have hd' : 4096 * q ^ 4 ≤ (d : ℝ) := by
    have h1 : 4096 * (s : ℝ) ^ 2 ≤ d := by exact_mod_cast hd
    have h2 : q ^ 4 = (s : ℝ) ^ 2 := by rw [← hqs]; ring
    rw [h2]; exact h1
  have hq3 : 0 < q ^ 3 := by positivity
  have hd0 : 0 < (d : ℝ) := lt_of_lt_of_le (by positivity) hd'
  have hdq : 4096 * 2.236 * q ^ 3 ≤ (d : ℝ) := by
    nlinarith [mul_nonneg hq3.le (sub_nonneg.2 hq2)]
  have htot' : ∑ x, (deg (noncontact X) x : ℝ) ≤ 2 * q ^ 2 * d := by
    have h1 : ∑ x, (deg (noncontact X) x : ℝ) ≤ 2 * (s * d) := by exact_mod_cast htot
    rw [hqs]; linarith
  obtain ⟨R, hR⟩ : ∃ R : Finset P, R = univ.filter fun x =>
    (deg (noncontact X) x : ℝ) ≤ (d : ℝ) / (8 * q) := ⟨_, rfl⟩
  have mR : ∀ x, x ∈ R ↔ (deg (noncontact X) x : ℝ) ≤ (d : ℝ) / (8 * q) := fun x => by
    rw [hR, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ x)
  -- few vertices are discarded
  have hRc : ((Rᶜ).card : ℝ) ≤ 16 * q ^ 3 := by
    have h1 := Finset.card_nsmul_le_sum Rᶜ (fun x => (deg (noncontact X) x : ℝ))
      ((d : ℝ) / (8 * q)) fun x hx => (not_le.1 fun hh => (Finset.mem_compl.1 hx) ((mR x).2 hh)).le
    rw [nsmul_eq_mul] at h1
    have h2 : ∑ x ∈ Rᶜ, (deg (noncontact X) x : ℝ) ≤ ∑ x, (deg (noncontact X) x : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => Nat.cast_nonneg _
    have h3 : ((Rᶜ).card : ℝ) * ((d : ℝ) / (8 * q)) ≤ 16 * q ^ 3 * ((d : ℝ) / (8 * q)) := by
      have e : 16 * q ^ 3 * ((d : ℝ) / (8 * q)) = 2 * q ^ 2 * d := by field_simp; ring
      rw [e]; linarith
    exact le_of_mul_le_mul_right h3 (by positivity)
  have hRcard : 2 * (d : ℝ) + 4 - 16 * q ^ 3 ≤ (R.card : ℝ) := by
    have h1 := Finset.card_add_card_compl R
    have h2 : (R.card : ℝ) + ((Rᶜ).card : ℝ) = (Fintype.card P : ℝ) := by exact_mod_cast h1
    have h3 : 2 * (d : ℝ) + 4 ≤ (Fintype.card P : ℝ) := by exact_mod_cast hcard
    linarith
  have hR199 : (1.99 : ℝ) * d ≤ (R.card : ℝ) := by linarith
  refine ⟨R, hR199, ?_⟩
  -- pass to the principal submatrix on `R`
  obtain ⟨Y, hY⟩ : ∃ Y : R → EuclideanSpace ℝ (Fin d), ∀ x : R, Y x = X x := ⟨_, fun _ => rfl⟩
  have hN : ∀ x y : R, noncontact Y x y = noncontact X x y := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; simp [noncontact]
    · have : (x : P) ≠ y := fun H => hxy (Subtype.ext H)
      simp only [noncontact, if_neg hxy, if_neg this, hY]
  have hdiag : ∀ x, noncontact Y x x = 0 := fun x => if_pos rfl
  have hnn : ∀ x y, 0 ≤ noncontact Y x y := by
    intro x y
    by_cases hxy : x = y
    · rw [hxy, hdiag]
    · simp only [noncontact, if_neg hxy, hY]
      have := one_le_pow₀ (hsep x y fun H => hxy (Subtype.ext H)) (n := 2)
      linarith
  have hherm : (noncontact Y).IsHermitian := Matrix.IsHermitian.ext fun x y => by
    rw [star_trivial]
    by_cases hxy : x = y
    · rw [hxy]
    · simp only [noncontact, if_neg hxy, if_neg (Ne.symm hxy), norm_sub_rev (Y x) (Y y)]
  obtain ⟨U, l, hU⟩ := exists_spec (noncontact Y) hherm
  have hcR : (Fintype.card R : ℝ) = (R.card : ℝ) := by rw [Fintype.card_coe]
  have hbelow := below_points Y
  have hl := claim1 hU hdiag hnn hbelow hq0 hq5 hd0 (by rw [hcR]; exact hR199)
    (fun x : R => (deg (noncontact X) x : ℝ)) (fun x => Nat.cast_nonneg _)
    (fun x => by
      have c1 := sq_sum_le_card_mul_sum_sq (s := univ.filter fun y : R => noncontact Y x y ≠ 0)
        (f := fun y => noncontact Y x y)
      rw [Finset.sum_filter_ne_zero] at c1
      have c2 : ∑ y ∈ univ.filter (fun y : R => noncontact Y x y ≠ 0), noncontact Y x y ^ 2 ≤
          ∑ y, noncontact Y x y ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
      have c3 : (univ.filter fun y : R => noncontact Y x y ≠ 0).card ≤ deg (noncontact X) x := by
        unfold deg
        refine Finset.card_le_card_of_injOn (fun y : R => (y : P)) ?_
          fun a _ b _ hab => Subtype.ext hab
        intro y hy
        have hy := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
        rw [hN] at hy
        exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩)
      refine c1.trans (mul_le_mul (by exact_mod_cast c3) c2
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)))
    (fun x => (mR x).1 x.2)
    (by
      have c1 : ∑ x : R, (deg (noncontact X) x : ℝ) = ∑ x ∈ R, (deg (noncontact X) x : ℝ) :=
        Finset.sum_coe_sort R fun x => (deg (noncontact X) x : ℝ)
      rw [c1]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun x _ _ => Nat.cast_nonneg _).trans htot')
  have hrank : ((1 - noncontact Y).rank : ℝ) ≤ (d : ℝ) + 2 := by
    exact_mod_cast rank_one_sub_noncontact_le Y
  have hF := claim2 hU hdiag hnn hbelow hq0 hq5 hd0 hl hrank (by rw [hcR]; exact hRcard)
  have hq4 : q ^ 4 = (s : ℝ) ^ 2 := by rw [← hqs]; ring
  rw [hq4] at hF
  refine le_trans (le_of_eq ?_) hF
  unfold ContactSection3.frob
  rw [← Finset.sum_coe_sort R]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_coe_sort R]
  refine Finset.sum_congr rfl fun z _ => ?_
  have e1 : ∑ y ∈ R, noncontact X x y * noncontact X y z = ∑ y, noncontact Y x y * noncontact Y y z := by
    rw [← Finset.sum_coe_sort R]
    exact Finset.sum_congr rfl fun y _ => by rw [hN, hN]
  have e2 : (if (x : P) = z then (1 : ℝ) else 0) = if x = z then 1 else 0 := by
    by_cases hxz : x = z
    · rw [if_pos hxz, if_pos (congrArg Subtype.val hxz)]
    · rw [if_neg hxz, if_neg fun H => hxz (Subtype.ext H)]
  rw [e1, e2]

/-- **Sections 1 to 4 combined**, under the hypotheses of Theorem B (`htot`: at most `s d` noncontact pairs):
some two points of low degree are at squared distance exactly two. Nothing from the draft is assumed. -/
theorem exists_exact_pair {s j : ℕ} (hj : 4 ≤ j) (hsj : j + 1 ≤ s) (hd : 4096 * s ^ 2 ≤ d)
    (X : P → EuclideanSpace ℝ (Fin d)) (hsep : ∀ x y, x ≠ y → 1 ≤ ‖X x - X y‖)
    (hcard : Fintype.card P = 2 * d + j)
    (htot : ∑ x, deg (noncontact X) x ≤ 2 * (s * d)) :
    ∃ x y, x ≠ y ∧ (deg (noncontact X) x : ℝ) + 1 ≤ Real.sqrt d / 2 ∧
      (deg (noncontact X) y : ℝ) + 1 ≤ Real.sqrt d / 2 ∧ ‖X x - X y‖ ^ 2 = 2 := by
  obtain ⟨R, hR, hF⟩ := section2 X hsep (by omega) (by omega) hd htot
  exact ContactSection3.exact_pair_of_section2 X hsep (by omega) (by omega) hd htot R hR hF

end ContactSection2

#print axioms ContactSection2.claim1
#print axioms ContactSection2.claim2
#print axioms ContactSection2.section2
#print axioms ContactSection2.exists_exact_pair
