import TCHSH.Rep
/-! The slots, masks and offsets used by the checker. -/
open Finset
namespace TCHSH
open Eval

/-- slots of degree at most 6 -/
def K6 : Finset ℕ := slots.toFinset
/-- slots that a product can use -/
def slotOf (p : ℕ × ℕ × ℕ) : ℕ := (p.1 * 14 + p.2.1) * 14 + p.2.2
def K12 : Finset ℕ := (range 13 ×ˢ range 13 ×ˢ range 13).image slotOf

theorem slots_nodup : slots.Nodup := by decide +kernel
theorem mem_K12 {m : ℕ} (h1 : m / 196 < 13) (h2 : m / 14 % 14 < 13) (h3 : m % 14 < 13) : m ∈ K12 := by
  refine mem_image.mpr ⟨(m / 196, m / 14 % 14, m % 14), by simp [h1, h2, h3], ?_⟩
  simp only [slotOf]; omega
theorem slots_small : ∀ m ∈ slots, m / 196 ≤ 6 ∧ m / 14 % 14 ≤ 6 ∧ m % 14 ≤ 6 := by decide +kernel
theorem K6_sub : K6 ⊆ K12 := by
  intro m hm; simp only [K6, List.mem_toFinset] at hm
  have := slots_small m hm; exact mem_K12 (by omega) (by omega) (by omega)
theorem slot_add : ∀ i ∈ slots, ∀ j ∈ slots, i + j ∈ K12 ∧ (i + j) / 196 = i / 196 + j / 196 ∧
    (i + j) / 14 % 14 = i / 14 % 14 + j / 14 % 14 ∧ (i + j) % 14 = i % 14 + j % 14 := by
  intro i hi j hj
  have h1 := slots_small i hi; have h2 := slots_small j hj
  exact ⟨mem_K12 (by omega) (by omega) (by omega), by omega, by omega, by omega⟩
theorem K_add : ∀ i ∈ K6, ∀ j ∈ K6, i + j ∈ K12 := by
  intro i hi j hj; simp only [K6, List.mem_toFinset] at hi hj; exact (slot_add i hi j hj).1
theorem zero_mem : 0 ∈ K6 := by decide +kernel
theorem card_K6 : K6.card = 84 := by rw [K6, List.toFinset_card_of_nodup slots_nodup]; decide +kernel

/-- value of monomial `m` at the point `(x,y,t)` of the scaled box -/
noncomputable def mono (x y t : ℝ) (m : ℕ) : ℝ := x ^ (m / 196) * y ^ (m / 14 % 14) * t ^ (m % 14)

theorem mono_add (x y t : ℝ) : ∀ i ∈ K6, ∀ j ∈ K6, mono x y t (i + j) = mono x y t i * mono x y t j := by
  intro i hi j hj; simp only [K6, List.mem_toFinset] at hi hj
  obtain ⟨-, h1, h2, h3⟩ := slot_add i hi j hj
  unfold mono; rw [h1, h2, h3, pow_add, pow_add, pow_add]; ring

theorem mono_le {x y t : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (ht : |t| ≤ 1) (m : ℕ) : |mono x y t m| ≤ 1 := by
  unfold mono; rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
  have h1 := pow_le_one₀ (n := m / 196) (abs_nonneg x) hx
  have h2 := pow_le_one₀ (n := m / 14 % 14) (abs_nonneg y) hy
  have h3 := pow_le_one₀ (n := m % 14) (abs_nonneg t) ht
  calc _ ≤ (1 : ℝ) * 1 * 1 := by gcongr
    _ = 1 := by norm_num

/-- the masks and offsets for the slot sets `A ⊆ B` -/
structure CstFor (A B : Finset ℕ) (c : Cst) : Prop where
  be : c.be = off A
  be2 : c.be2 = off A * off A + off B
  M : c.M = pk A fun _ => 2 ^ 100 - 1
  kap : c.kap = pk A fun _ => 2 ^ 159 - 2 ^ 99
  C : c.C = pk (B \ A) fun _ => 2 ^ 160 - 1
  bd : c.bd = off (B \ A)
/-- the masks and offsets are the intended ones -/
abbrev CstOK (c : Cst) : Prop := CstFor K6 K12 c

theorem force_eq {A : Type} (n : ℕ) (k : ℕ → A) : force n k = k n := by cases n <;> rfl
theorem S_eq : S = 2 ^ 160 - 1 := by decide
theorem H_eq : Eval.H = 2 ^ 159 := by decide
theorem O_eq : O = 2 ^ 60 := by decide

theorem pk_const (A : Finset ℕ) (a : ℕ) : (pk A fun _ => a) = (pk A fun _ => 1) * a := by
  unfold pk; rw [sum_mul]; exact sum_congr rfl fun m _ => by ring
theorem pk_list {l : List ℕ} (h : l.Nodup) : (pk l.toFinset fun _ => 1) = (l.map fun m => 2 ^ (160 * m)).sum := by
  unfold pk; rw [List.sum_toFinset _ h]; simp

set_option exponentiation.threshold 1000000 in
theorem kr_eq : slots.foldl (fun r m => Nat.add r (Nat.pow 2 (160 * m))) 0 = pk K6 fun _ => 1 := by
  rw [K6, pk_list slots_nodup]; decide +kernel
set_option exponentiation.threshold 1000000 in
theorem ar_eq : Nat.mul (Nat.mul (Nat.div (Nat.sub (Nat.pow 2 2080) 1) S)
    (Nat.div (Nat.sub (Nat.pow 2 29120) 1) (Nat.sub (Nat.pow 2 2240) 1)))
    (Nat.div (Nat.sub (Nat.pow 2 407680) 1) (Nat.sub (Nat.pow 2 31360) 1)) = pk K12 fun _ => 1 := by
  have e : (pk K12 fun _ => 1) = (∑ i ∈ range 13, 2 ^ (31360 * i)) * ((∑ j ∈ range 13, 2 ^ (2240 * j)) * ∑ k ∈ range 13, 2 ^ (160 * k)) := by
    have inj : ∀ p ∈ range 13 ×ˢ range 13 ×ˢ range 13, ∀ q ∈ range 13 ×ˢ range 13 ×ˢ range 13, slotOf p = slotOf q → p = q := by
      rintro ⟨a, b, c⟩ h ⟨a', b', c'⟩ h' e
      simp only [mem_product, mem_range, slotOf] at *
      ext <;> simp only <;> omega
    unfold pk K12; rw [sum_image inj, sum_product, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_product, sum_mul, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [slotOf, one_mul, ← pow_add, ← pow_add]; congr 1; ring
  rw [e]; decide +kernel

theorem withCst_eq {R : Type} (k : Cst → R) (kr ar : ℕ)
    (h1 : slots.foldl (fun r m => Nat.add r (Nat.pow 2 (160 * m))) 0 = kr)
    (h2 : Nat.mul (Nat.mul (Nat.div (Nat.sub (Nat.pow 2 2080) 1) S)
      (Nat.div (Nat.sub (Nat.pow 2 29120) 1) (Nat.sub (Nat.pow 2 2240) 1)))
      (Nat.div (Nat.sub (Nat.pow 2 407680) 1) (Nat.sub (Nat.pow 2 31360) 1)) = ar) :
    withCst k = k ⟨kr * Eval.H, kr * Eval.H * (kr * Eval.H) + ar * Eval.H, kr * (2 ^ 100 - 1), kr * (Eval.H - 2 ^ 99),
      (ar - kr) * S, (ar - kr) * Eval.H⟩ := by
  unfold withCst; simp only [force_eq]; rw [h1, h2]; rfl

/-- the constants, for any slot sets and any values of the literals -/
theorem cst_ok {A B : Finset ℕ} (hAB : A ⊆ B) {kr ar h t n9 n0 : ℕ} (h1 : kr = pk A fun _ => 1) (h2 : ar = pk B fun _ => 1)
    (h3 : h = 2 ^ 159) (h4 : t = 2 ^ 160 - 1) (h5 : n9 = 2 ^ 159 - 2 ^ 99) (h6 : n0 = 2 ^ 100 - 1) :
    CstFor A B ⟨kr * h, kr * h * (kr * h) + ar * h, kr * n0, kr * n9, (ar - kr) * t, (ar - kr) * h⟩ := by
  have hd : ar - kr = pk (B \ A) fun _ => 1 := by
    rw [h1, h2]; apply Nat.sub_eq_of_eq_add; unfold pk; exact (sum_sdiff hAB).symm
  have ho : ∀ A : Finset ℕ, off A = (pk A fun _ => 1) * h := fun A => by rw [h3, ← pk_const]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · rw [ho, h1]
  · rw [ho, ho, h1, h2]
  · rw [pk_const, h1, h6]
  · rw [pk_const, h1, h5]
  · rw [pk_const, hd, h4]
  · rw [ho, hd]

theorem withCst_ok {R : Type} (k : Cst → R) : ∃ c, CstOK c ∧ withCst k = k c :=
  ⟨_, cst_ok K6_sub rfl rfl H_eq S_eq (congrArg (· - 2 ^ 99) H_eq) rfl, withCst_eq k _ _ kr_eq ar_eq⟩
end TCHSH
#print axioms TCHSH.withCst_ok
