import Mathlib
/-! Many small numbers packed into one: slot `m` of `P` holds the base-`2^w` digit `m`.
One multiplication of packed numbers multiplies polynomials. -/
open Finset
namespace TCHSH

/-- slot `m` of the packed number `P` -/
def dig (w P m : ℕ) : ℕ := P / 2 ^ (w * m) % 2 ^ w

theorem dig_lt (w P m : ℕ) : dig w P m < 2 ^ w := Nat.mod_lt _ (by positivity)

theorem dig_testBit (w P m i : ℕ) : (dig w P m).testBit i = (decide (i < w) && P.testBit (w * m + i)) := by
  simp [dig, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, add_comm]

theorem dig_land (w P M m : ℕ) : dig w (P &&& M) m = dig w P m &&& dig w M m := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [dig_testBit, Nat.testBit_land]
  cases decide (i < w) <;> simp

/-- shifting down by `F` bits and masking divides every kept slot by `2^F` -/
theorem dig_shift_mask {w P M m F : ℕ} (hF : F ≤ w) (hM : dig w M m = 2 ^ (w - F) - 1) :
    dig w ((P >>> F) &&& M) m = dig w P m / 2 ^ F := by
  rw [dig_land, hM, Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_mod_two_pow, dig_testBit, Nat.testBit_shiftRight, Nat.testBit_div_two_pow]
  by_cases h : i < w - F
  · have h1 : i < w := by omega
    have h2 : i + F < w := by omega
    simp [h, h1, h2]; congr 1; omega
  · have h2 : ¬ i + F < w := by omega
    simp [h, h2]

theorem dig_mask_zero {w P M m : ℕ} (hM : dig w M m = 0) : dig w (P &&& M) m = 0 := by
  rw [dig_land, hM, Nat.and_zero]

theorem pack_lt (w : ℕ) (c : ℕ → ℕ) (N : ℕ) (hc : ∀ m < N, c m < 2 ^ w) :
    ∑ m ∈ range N, c m * 2 ^ (w * m) < 2 ^ (w * N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    have h1 := ih fun m hm => hc m (by omega)
    have h2 : c N + 1 ≤ 2 ^ w := hc N (by omega)
    calc _ < 2 ^ (w * N) + c N * 2 ^ (w * N) := by omega
      _ = (c N + 1) * 2 ^ (w * N) := by ring
      _ ≤ 2 ^ w * 2 ^ (w * N) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (w * (N + 1)) := by rw [← pow_add]; congr 1; ring

theorem dig_pack (w : ℕ) (c : ℕ → ℕ) (N : ℕ) (hc : ∀ m < N, c m < 2 ^ w) {k : ℕ} (hk : k < N) :
    dig w (∑ m ∈ range N, c m * 2 ^ (w * m)) k = c k := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [sum_range_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
    · rw [← ih (fun m hm => hc m (by omega)) h]
      obtain ⟨d, rfl⟩ : ∃ d, N = k + 1 + d := ⟨N - (k + 1), by omega⟩
      have e : c (k + 1 + d) * 2 ^ (w * (k + 1 + d)) = 2 ^ (w * k) * (2 ^ w * (c (k + 1 + d) * 2 ^ (w * d))) := by
        have : 2 ^ (w * (k + 1 + d)) = 2 ^ (w * k) * 2 ^ w * 2 ^ (w * d) := by rw [← pow_add, ← pow_add]; congr 1; ring
        rw [this]; ring
      unfold dig
      rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
    · subst h
      unfold dig
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (pack_lt w c k fun m hm => hc m (by omega)), zero_add,
        Nat.mod_eq_of_lt (hc k hk)]

theorem pack_dig (w N P : ℕ) (hP : P < 2 ^ (w * N)) : ∑ m ∈ range N, dig w P m * 2 ^ (w * m) = P := by
  induction N generalizing P with
  | zero => simp at hP; simp [hP]
  | succ N ih =>
    have h1 : P % 2 ^ (w * N) < 2 ^ (w * N) := Nat.mod_lt _ (by positivity)
    have h2 : ∀ m ∈ range N, dig w P m * 2 ^ (w * m) = dig w (P % 2 ^ (w * N)) m * 2 ^ (w * m) := by
      intro m hm; congr 1
      have hm := mem_range.mp hm
      apply Nat.eq_of_testBit_eq; intro i
      simp only [dig_testBit, Nat.testBit_mod_two_pow]
      by_cases h : i < w
      · have : w * m + i < w * N := by nlinarith
        simp [h, this]
      · simp [h]
    have h3 : P / 2 ^ (w * N) < 2 ^ w := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; convert hP using 2; ring
    rw [sum_range_succ, sum_congr rfl h2, ih _ h1, dig, Nat.mod_eq_of_lt h3]
    exact Nat.mod_add_div' P _

/-- the sum of all slots -/
def tot (w N P : ℕ) : ℕ := ∑ m ∈ range N, dig w P m

/-- one remainder adds up all the slots -/
theorem mod_eq_tot {w N P : ℕ} (hP : P < 2 ^ (w * N)) (h : tot w N P < 2 ^ w - 1) : P % (2 ^ w - 1) = tot w N P := by
  have key : P ≡ tot w N P [MOD 2 ^ w - 1] := by
    conv_lhs => rw [← pack_dig w N P hP]
    apply Nat.ModEq.sum; intro m _
    have h1 : 2 ^ w ≡ 1 [MOD 2 ^ w - 1] := by
      have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
      exact ((Nat.modEq_iff_dvd' this).mpr dvd_rfl).symm
    have h2 := (h1.pow m).mul_left (dig w P m)
    simpa [← pow_mul] using h2
  rw [key, Nat.mod_eq_of_lt h]

/-- the polynomial stored in `P`, at the point where monomial `m` has value `z m` -/
noncomputable def val (w N : ℕ) (z : ℕ → ℝ) (P : ℕ) : ℝ := ∑ m ∈ range N, (dig w P m : ℝ) * z m

theorem dig_add {w N P Q : ℕ} (hP : P < 2 ^ (w * N)) (hQ : Q < 2 ^ (w * N))
    (h : ∀ m < N, dig w P m + dig w Q m < 2 ^ w) {m : ℕ} (hm : m < N) : dig w (P + Q) m = dig w P m + dig w Q m := by
  have e : P + Q = ∑ m ∈ range N, (dig w P m + dig w Q m) * 2 ^ (w * m) := by
    simp only [add_mul, sum_add_distrib, pack_dig w N P hP, pack_dig w N Q hQ]
  rw [e, dig_pack w _ N h hm]

theorem val_add {w N P Q : ℕ} (z : ℕ → ℝ) (hP : P < 2 ^ (w * N)) (hQ : Q < 2 ^ (w * N))
    (h : ∀ m < N, dig w P m + dig w Q m < 2 ^ w) : val w N z (P + Q) = val w N z P + val w N z Q := by
  unfold val; rw [← sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  rw [dig_add hP hQ h (mem_range.mp hm)]; push_cast; ring

/-- coefficient `m` of the product -/
def conv (w N P Q m : ℕ) : ℕ := ∑ x ∈ (range N ×ˢ range N).filter (fun x => x.1 + x.2 = m), dig w P x.1 * dig w Q x.2

theorem conv_le (w N P Q m : ℕ) : conv w N P Q m ≤ tot w N P * tot w N Q := by
  unfold conv tot; rw [sum_mul_sum, ← sum_product']
  exact sum_le_sum_of_subset (filter_subset _ _)

theorem fiber {A : Type*} [AddCommMonoid A] (N : ℕ) (f : ℕ × ℕ → A) :
    ∑ m ∈ range (2 * N), ∑ x ∈ (range N ×ˢ range N).filter (fun x => x.1 + x.2 = m), f x = ∑ x ∈ range N ×ˢ range N, f x :=
  sum_fiberwise_of_maps_to (fun x hx => by simp only [mem_product, mem_range] at hx ⊢; omega) f

theorem mul_pack {w N P Q : ℕ} (hP : P < 2 ^ (w * N)) (hQ : Q < 2 ^ (w * N)) :
    P * Q = ∑ m ∈ range (2 * N), conv w N P Q m * 2 ^ (w * m) := by
  conv_lhs => rw [← pack_dig w N P hP, ← pack_dig w N Q hQ, sum_mul_sum, ← sum_product', ← fiber]
  refine sum_congr rfl fun m _ => ?_
  rw [conv, sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [← (mem_filter.mp hx).2, mul_add, pow_add]; ring

theorem dig_mul {w N P Q : ℕ} (hP : P < 2 ^ (w * N)) (hQ : Q < 2 ^ (w * N)) (h : tot w N P * tot w N Q < 2 ^ w)
    {m : ℕ} (hm : m < 2 * N) : dig w (P * Q) m = conv w N P Q m := by
  rw [mul_pack hP hQ, dig_pack w _ _ (fun m _ => (conv_le w N P Q m).trans_lt h) hm]

/-- **one packed multiplication multiplies the polynomials** -/
theorem val_mul {w N P Q : ℕ} (z : ℕ → ℝ) (hP : P < 2 ^ (w * N)) (hQ : Q < 2 ^ (w * N))
    (h : tot w N P * tot w N Q < 2 ^ w)
    (hz : ∀ i < N, ∀ j < N, dig w P i ≠ 0 → dig w Q j ≠ 0 → z (i + j) = z i * z j) :
    val w (2 * N) z (P * Q) = val w N z P * val w N z Q := by
  unfold val
  rw [sum_mul_sum, ← sum_product', ← fiber]
  refine sum_congr rfl fun m hm => ?_
  rw [dig_mul hP hQ h (mem_range.mp hm), conv, Nat.cast_sum, sum_mul]
  refine sum_congr rfl fun x hx0 => ?_
  obtain ⟨hx1, hs⟩ := mem_filter.mp hx0
  have hx : x.1 < N ∧ x.2 < N := by simpa using hx1
  subst hs
  by_cases h1 : dig w P x.1 = 0
  · simp [h1]
  by_cases h2 : dig w Q x.2 = 0
  · simp [h2]
  rw [hz _ hx.1 _ hx.2 h1 h2]; push_cast; ring

theorem abs_val_le {w N P : ℕ} {z : ℕ → ℝ} (hz : ∀ m < N, |z m| ≤ 1) : |val w N z P| ≤ tot w N P := by
  unfold val tot; push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
  rw [abs_mul, Nat.abs_cast]
  exact mul_le_of_le_one_right (by positivity) (hz m (mem_range.mp hm))

theorem lt_div_succ (a F : ℕ) : a < (a / 2 ^ F + 1) * 2 ^ F := by
  have := Nat.lt_div_mul_add (a := a) (b := 2 ^ F) (by positivity)
  linarith

/-- **truncation and rounding**: keep the slots marked in `S`, divide them by `2^F`, and add up what is dropped -/
theorem val_round {w N F P M C : ℕ} {z : ℕ → ℝ} (S : Finset ℕ) (hF : F ≤ w) (hz : ∀ m < N, |z m| ≤ 1)
    (hM : ∀ m < N, dig w M m = if m ∈ S then 2 ^ (w - F) - 1 else 0)
    (hC : ∀ m < N, dig w C m = if m ∈ S then 0 else 2 ^ w - 1) :
    |val w N z P / 2 ^ F - val w N z ((P >>> F) &&& M)| ≤ tot w N (P &&& C) / 2 ^ F + ((range N).filter (· ∈ S)).card := by
  have hp : (0 : ℝ) < 2 ^ F := by positivity
  rw [card_filter]; unfold val tot; push_cast
  rw [sum_div, ← sum_sub_distrib, sum_div, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
  have hm := mem_range.mp hm
  by_cases h : m ∈ S
  · have h1 : dig w ((P >>> F) &&& M) m = dig w P m / 2 ^ F := dig_shift_mask hF (by simp [hM m hm, h])
    have h2 : dig w (P &&& C) m = 0 := dig_mask_zero (by simp [hC m hm, h])
    rw [h1, h2]; simp only [h, ite_true, Nat.cast_zero, zero_div, zero_add]
    have e : (dig w P m : ℝ) * z m / 2 ^ F - ((dig w P m / 2 ^ F : ℕ) : ℝ) * z m
        = ((dig w P m : ℝ) / 2 ^ F - ((dig w P m / 2 ^ F : ℕ) : ℝ)) * z m := by ring
    have h3 : ((dig w P m / 2 ^ F : ℕ) : ℝ) ≤ (dig w P m : ℝ) / 2 ^ F := by
      have := @Nat.cast_div_le ℝ _ _ _ (dig w P m) (2 ^ F); simpa using this
    have h4 : (dig w P m : ℝ) / 2 ^ F < ((dig w P m / 2 ^ F : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hp]; exact_mod_cast lt_div_succ (dig w P m) F
    rw [e, abs_mul]
    calc _ ≤ 1 * 1 := mul_le_mul (by rw [abs_le]; constructor <;> linarith) (hz m hm) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · have h1 : dig w ((P >>> F) &&& M) m = 0 := dig_mask_zero (by simp [hM m hm, h])
    have h2 : dig w (P &&& C) m = dig w P m := by
      rw [dig_land]; simp only [hC m hm, h, ite_false]
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (dig_lt w P m)]
    rw [h1, h2]; simp only [h, ite_false, Nat.cast_zero, zero_mul, sub_zero, add_zero]
    rw [abs_div, abs_mul, Nat.abs_cast, abs_of_pos hp]
    gcongr; exact mul_le_of_le_one_right (by positivity) (hz m hm)
end TCHSH
#print axioms TCHSH.val_mul
#print axioms TCHSH.val_round
