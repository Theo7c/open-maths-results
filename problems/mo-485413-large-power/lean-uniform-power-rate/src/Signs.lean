/-
Random signs: a fixed subspace of dimension `κ` captures at least `κ/2` of `|v|² = n` for at
least one twelfth of all sign vectors `v ∈ {±1}^n` (Paley-Zygmund, by finite sums).
-/
import Mathlib
import GaussianTools

set_option autoImplicit false

namespace B301

open scoped RealInnerProductSpace

/-- The sign vector coded by `s`. -/
def sgn {n : ℕ} (s : Fin n → Bool) (i : Fin n) : ℝ := if s i then 1 else -1

lemma sgn_sq {n : ℕ} (s : Fin n → Bool) (i : Fin n) : sgn s i ^ 2 = 1 := by
  unfold sgn; split_ifs <;> norm_num

lemma sum_cons {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
    ∑ s, F s = ∑ s : Fin n → Bool, (F (Fin.cons true s) + F (Fin.cons false s)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    ← Finset.sum_add_distrib]
  rfl

lemma sgn_moments : ∀ (n : ℕ) (b : Fin n → ℝ),
    ∑ s : Fin n → Bool, (∑ i, b i * sgn s i) ^ 2 = 2 ^ n * ∑ i, b i ^ 2 ∧
      ∑ s : Fin n → Bool, (∑ i, b i * sgn s i) ^ 4 ≤ 3 * 2 ^ n * (∑ i, b i ^ 2) ^ 2
  | 0, b => by simp
  | n + 1, b => by
    obtain ⟨h2, h4⟩ := sgn_moments n fun i => b i.succ
    set a := b 0
    set S := ∑ i : Fin n, b i.succ ^ 2
    let Y : (Fin n → Bool) → ℝ := fun s => ∑ i, b i.succ * sgn s i
    have ht : ∀ s : Fin n → Bool, ∑ i, b i * sgn (Fin.cons true s : Fin (n + 1) → Bool) i
        = a + Y s := by
      intro s; simp [Fin.sum_univ_succ, sgn, a, Y]
    have hf : ∀ s : Fin n → Bool, ∑ i, b i * sgn (Fin.cons false s : Fin (n + 1) → Bool) i
        = -a + Y s := by
      intro s; simp [Fin.sum_univ_succ, sgn, a, Y]
    have hS : ∑ i, b i ^ 2 = a ^ 2 + S := Fin.sum_univ_succ _
    have hc : ∑ _s : Fin n → Bool, (1 : ℝ) = 2 ^ n := by simp
    constructor
    · rw [sum_cons, hS]
      simp only [ht, hf]
      have : ∀ s, (a + Y s) ^ 2 + (-a + Y s) ^ 2 = 2 * a ^ 2 * 1 + 2 * Y s ^ 2 := fun s => by ring
      simp only [this]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hc, h2]
      ring
    · rw [sum_cons, hS]
      simp only [ht, hf]
      have : ∀ s, (a + Y s) ^ 4 + (-a + Y s) ^ 4
          = 2 * a ^ 4 * 1 + (12 * a ^ 2 * Y s ^ 2 + 2 * Y s ^ 4) := fun s => by ring
      simp only [this]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, hc, h2]
      have hp : (0 : ℝ) < 2 ^ n := by positivity
      have e : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := pow_succ' _ _
      have h4' : ∑ s, Y s ^ 4 ≤ 3 * 2 ^ n * S ^ 2 := h4
      have h5 : 0 ≤ 2 ^ n * a ^ 4 := by positivity
      rw [e]
      linarith

variable {n : ℕ}

/-- The sign vector in `ℝ^n`. -/
noncomputable def sv (s : Fin n → Bool) : Eu n := WithLp.toLp 2 (sgn s)

lemma sv_norm (s : Fin n → Bool) : ‖sv s‖ ^ 2 = n := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp [sv, sgn_sq]

lemma inner_sv (b : Eu n) (s : Fin n → Bool) : ⟪b, sv s⟫ = ∑ i, b i * sgn s i := by
  simp [PiLp.inner_apply, sv, mul_comm]

open Classical in
/-- **Paley-Zygmund for subspaces.** -/
theorem many_good_signs (E : Submodule ℝ (Eu n)) (hE : 0 < Module.finrank ℝ E) :
    (2 : ℝ) ^ n ≤ 12 * (Finset.univ.filter fun s : Fin n → Bool =>
      ∃ u ∈ E, ⟪u, sv s⟫ = ‖u‖ ^ 2 ∧ (Module.finrank ℝ E : ℝ) / 2 ≤ ‖u‖ ^ 2).card := by
  let b := stdOrthonormalBasis ℝ E
  set κ : ℝ := ((Module.finrank ℝ E : ℕ) : ℝ)
  have hκ : 0 < κ := Nat.cast_pos.2 hE
  let Y : Fin (Module.finrank ℝ E) → (Fin n → Bool) → ℝ := fun a s => ⟪(b a : Eu n), sv s⟫
  let Z : (Fin n → Bool) → ℝ := fun s => ∑ a, Y a s ^ 2
  have hb : ∀ a, ∑ i, (b a : Eu n) i ^ 2 = 1 := fun a => by
    rw [← EuclideanSpace.real_norm_sq_eq, Submodule.norm_coe, b.orthonormal.1 a, one_pow]
  have h2 : ∀ a, ∑ s, Y a s ^ 2 = 2 ^ n := fun a => by
    simp only [Y, inner_sv]
    rw [(sgn_moments n _).1, hb, mul_one]
  have h4 : ∀ a, ∑ s, Y a s ^ 4 ≤ 3 * 2 ^ n := fun a => by
    simp only [Y, inner_sv]
    refine (sgn_moments n _).2.trans ?_
    rw [hb]; norm_num
  have hZ1 : ∑ s, Z s = 2 ^ n * κ := by
    simp only [Z]
    rw [Finset.sum_comm]
    simp [h2, κ, mul_comm]
  have hZ2 : ∑ s, Z s ^ 2 ≤ 3 * 2 ^ n * κ ^ 2 := by
    calc ∑ s, Z s ^ 2 = ∑ s, ∑ a, ∑ c, Y a s ^ 2 * Y c s ^ 2 := by
          simp only [Z, sq (∑ a, _), Finset.sum_mul_sum]
      _ ≤ ∑ s, ∑ a, ∑ c, (Y a s ^ 4 + Y c s ^ 4) / 2 := by
          gcongr with s _ a _ c _
          nlinarith [sq_nonneg (Y a s ^ 2 - Y c s ^ 2)]
      _ = ∑ a, ∑ c, ∑ s, (Y a s ^ 4 + Y c s ^ 4) / 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ ≤ ∑ _a : Fin (Module.finrank ℝ E), ∑ _c : Fin (Module.finrank ℝ E), (3 * 2 ^ n : ℝ) := by
          gcongr with a _ c _
          rw [← Finset.sum_div, Finset.sum_add_distrib]
          linarith [h4 a, h4 c]
      _ = _ := by simp [κ]; ring
  set G := Finset.univ.filter fun s : Fin n → Bool => κ / 2 ≤ Z s
  have hG : (2 : ℝ) ^ n ≤ 12 * G.card := by
    have h5 : 2 ^ n * κ / 2 ≤ ∑ s ∈ G, Z s := by
      have e := Finset.sum_filter_add_sum_filter_not Finset.univ (fun s => κ / 2 ≤ Z s) Z
      have h6 : ∑ s ∈ Finset.univ.filter (fun s => ¬ κ / 2 ≤ Z s), Z s ≤ 2 ^ n * (κ / 2) := by
        calc _ ≤ ∑ s ∈ Finset.univ.filter (fun s => ¬ κ / 2 ≤ Z s), κ / 2 :=
              Finset.sum_le_sum fun s hs => (not_le.1 (Finset.mem_filter.1 hs).2).le
          _ ≤ ∑ _s : Fin n → Bool, κ / 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ => by positivity
          _ = _ := by simp
      rw [hZ1] at e
      change ∑ s ∈ G, Z s + _ = _ at e
      linarith
    have h7 : (∑ s ∈ G, Z s) ^ 2 ≤ G.card * ∑ s ∈ G, Z s ^ 2 := sq_sum_le_card_mul_sum_sq
    have h8 : ∑ s ∈ G, Z s ^ 2 ≤ ∑ s, Z s ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    have h9 : (2 ^ n * κ / 2) ^ 2 ≤ G.card * (3 * 2 ^ n * κ ^ 2) :=
      (pow_le_pow_left₀ (by positivity) h5 2).trans
        (h7.trans (mul_le_mul_of_nonneg_left (h8.trans hZ2) (Nat.cast_nonneg _)))
    have h10 : (2 ^ n * κ ^ 2) * 2 ^ n ≤ (2 ^ n * κ ^ 2) * (12 * G.card) := by nlinarith
    exact le_of_mul_le_mul_left h10 (by positivity)
  refine hG.trans ?_
  gcongr
  intro s hs
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  let u : E := ∑ a, Y a s • b a
  have hu1 : ‖(u : Eu n)‖ ^ 2 = Z s := by
    rw [Submodule.norm_coe, ← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
    simp [Z, sq]
  refine ⟨u, u.2, ?_, ?_⟩
  · rw [hu1]
    simp only [u, Submodule.coe_sum, Submodule.coe_smul, sum_inner, inner_smul_left, Z, sq]
    rfl
  · rw [hu1]; exact (Finset.mem_filter.1 hs).2

end B301

#print axioms B301.many_good_signs
