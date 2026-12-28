import TORNIL.Model

/-! Chain lengths (paper, section 4) and powers of `T` along a chain. -/

namespace TORNIL
open Module Polynomial Finset

/-- `r1` chains of length `K`, one of length `b`, the rest of length `1`. -/
def len (K r1 b l : ℕ) : ℕ := if l < r1 then K else if l = r1 then b else 1

lemma len_lt {K r1 b l : ℕ} (h : l < r1) : len K r1 b l = K := by simp [len, h]
lemma len_eq (K r1 b : ℕ) : len K r1 b r1 = b := by simp [len]
lemma len_gt {K r1 b l : ℕ} (h : r1 < l) : len K r1 b l = 1 := by
  simp [len, show ¬ l < r1 by omega, show l ≠ r1 by omega]

lemma sum_len (K r1 b r : ℕ) (h : r1 < r) :
    ∑ l : Fin r, len K r1 b l = K * r1 + b + (r - r1 - 1) := by
  rw [Fin.sum_univ_eq_sum_range (len K r1 b)]
  obtain ⟨m, rfl⟩ : ∃ m, r = r1 + 1 + m := ⟨r - r1 - 1, by omega⟩
  rw [sum_range_add, sum_range_succ, len_eq, sum_congr rfl fun l hl => len_lt (mem_range.1 hl),
    sum_congr rfl fun l _ => len_gt (K := K) (b := b) (show r1 < r1 + 1 + l by omega)]
  simp only [sum_const, card_range, smul_eq_mul, mul_one]
  rw [mul_comm]; omega

section
variable {F : Type*} [Field F] {r : ℕ} {k : ℕ → ℕ} {y : ℕ → W F r k}

/-- The model as a module over `F[X]`, with `X` acting as `T`. -/
noncomputable def o (y : ℕ → W F r k) : W F r k →ₗ[F] AEval' (opT y) :=
  (AEval'.of (opT y)).toLinearMap

lemma X_o (w : W F r k) : (X : F[X]) • o y w = o y (opT y w) := AEval'.X_smul_of _ _

lemma C_o (c : F) (w : W F r k) : (C c : F[X]) • o y w = o y (c • w) := by
  rw [AEval.C_smul, map_smul]

/-- `w_{l,j} = T ^ (j-1) w_{l,1}`. -/
lemma chain_w {l : ℕ} (hl : l < r) (j : ℕ) (hj : j + 1 < k l) :
    (X ^ j : F[X]) • o y (v F l 1) = o y (v F l (j + 1)) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_smul, ih (by omega), X_o, T_w hl (by omega) (by omega)]

/-- `x_l = T ^ (k_l - 1) w_{l,1}`. -/
lemma chain_x {l m : ℕ} (hl : l < r) (hm : k l = m + 2) :
    (X ^ (m + 1) : F[X]) • o y (v F l 1) = o y (v F l 0) := by
  rw [pow_succ', mul_smul, chain_w hl m (by omega), X_o, T_last hl (by omega) (by omega)]

lemma step_x {l : ℕ} (hl : l < r) (h : 0 < k l) :
    (X : F[X]) • o y (v F l 0) = o y (v F (l + 1) 0) + o y (y l) := by
  rw [X_o, T_x hl h, map_add]

/-- The whole chain `l` is killed if its first `w` is. -/
lemma kill_chain {l : ℕ} (hl : l < r) (h2 : 2 ≤ k l) {q : F[X]} (h : q • o y (v F l 1) = 0) :
    ∀ j, j < k l → q • o y (v F l j) = 0 := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · obtain ⟨m, hm⟩ : ∃ m, k l = m + 2 := ⟨k l - 2, by omega⟩
    rw [← chain_x hl hm, smul_comm, h, smul_zero]
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [← chain_w hl i hj, smul_comm, h, smul_zero]

/-- If a divisor of `X ^ s - 1` kills every basis vector, then `T ^ s = 1`. -/
lemma pow_eq_one {q : F[X]} {s : ℕ} (hq : q ∣ X ^ s - 1)
    (h : ∀ l j, l < r → j < k l → q • o y (v F l j) = 0) : opT y ^ s = 1 := by
  obtain ⟨p, hp⟩ := hq
  refine ext_v fun l j hl hj => ?_
  have h1 : (X ^ s - 1 : F[X]) • o y (v F l j) = 0 := by
    rw [hp, mul_comm, mul_smul, h l j hl hj, smul_zero]
  change (X ^ s - 1 : F[X]) • AEval'.of (opT y) (v F l j) = 0 at h1
  rw [sub_smul, one_smul, sub_eq_zero, AEval'.X_pow_smul_of] at h1
  simpa using (AEval'.of (opT y)).injective h1
end
end TORNIL
