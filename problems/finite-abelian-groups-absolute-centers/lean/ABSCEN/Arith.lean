import Mathlib

/-! Choice of the auxiliary primes and the sign arithmetic round the cycle. -/

namespace ABSCEN

theorem crt {m : ℕ} (Q : ℕ) (hQ : 0 < Q) (s : Fin m → ℕ) (hs : ∀ j, (s j).Prime)
    (hinj : Function.Injective s) (hQs : ∀ j, Q.Coprime (s j)) (a : ZMod Q)
    (b : ∀ j, ZMod (s j)) : ∃ x : ℕ, (x : ZMod Q) = a ∧ ∀ j, (x : ZMod (s j)) = b j := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have : ∀ j, NeZero (s j) := fun j => ⟨(hs j).ne_zero⟩
  let M : Option (Fin m) → ℕ := fun o => o.elim Q s
  let v : Option (Fin m) → ℕ := fun o => match o with
    | none => a.val
    | some j => (b j).val
  obtain ⟨x, hx⟩ := Nat.chineseRemainderOfFinset v M Finset.univ (by
      rintro (_ | j) -
      · exact hQ.ne'
      · exact (hs j).ne_zero) (by
      rintro (_ | i) - (_ | j) - hij
      · exact absurd rfl hij
      · exact hQs j
      · exact (hQs i).symm
      · exact (Nat.coprime_primes (hs i) (hs j)).mpr fun h => hij (by rw [hinj h]))
  refine ⟨x, ?_, fun j => ?_⟩
  · have h := hx none (Finset.mem_univ _)
    have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    exact h2.trans (ZMod.natCast_zmod_val a)
  · have h := hx (some j) (Finset.mem_univ _)
    have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    exact h2.trans (ZMod.natCast_zmod_val (b j))

/-- The auxiliary primes. `s j` links the fields `j` and `j + 1` (cyclically). -/
structure Primes (n Q : ℕ) where
  s : Fin (n + 2) → ℕ
  p : Fin (n + 2) → ℕ
  g : ∀ j, ZMod (s j)
  hs : ∀ j, (s j).Prime
  hsinj : Function.Injective s
  hQs : ∀ j, Q.Coprime (s j)
  hg : ∀ j, g j ^ 2 = -1
  hs2 : ∀ j, s j ≠ 2
  hp : ∀ i, (p i).Prime
  hpinj : Function.Injective p
  hp2 : ∀ i, p i ≠ 2
  hQp : ∀ i, Q.Coprime (p i)
  hsp : ∀ i j, (s j).Coprime (p i)
  hpQ : ∀ i, (p i : ZMod Q) = -1
  hps : ∀ i j, (p i : ZMod (s j)) = if j = Fin.last (n + 1) ∧ i = 0 then -g j else g j

theorem exists_primes (n Q : ℕ) (hQ : 0 < Q) : Nonempty (Primes n Q) := by
  classical
  have hinf : ({r | r.Prime ∧ r ≡ 1 [MOD 4]} \ Set.Iic (Q + 2)).Infinite :=
    (Nat.infinite_setOfPred_prime_modEq_one (k := 4) (by norm_num)).sdiff (Set.finite_Iic _)
  let em := hinf.natEmbedding
  let s : Fin (n + 2) → ℕ := fun j => (em j : ℕ)
  have hsprop : ∀ j, (s j).Prime ∧ s j ≡ 1 [MOD 4] ∧ Q + 2 < s j := by
    intro j
    have h := (em j).2
    exact ⟨h.1.1, h.1.2, not_le.mp h.2⟩
  have hsinj : Function.Injective s := fun i j h =>
    Fin.ext (em.injective (Subtype.ext h))
  have hQs : ∀ j, Q.Coprime (s j) := fun j =>
    (Nat.coprime_of_lt_prime hQ.ne' (by have := (hsprop j).2.2; omega) (hsprop j).1).symm
  have hgex : ∀ j, ∃ x : ZMod (s j), x ^ 2 = -1 := by
    intro j
    have : Fact (s j).Prime := ⟨(hsprop j).1⟩
    have h := (hsprop j).2.1
    obtain ⟨y, hy⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (show s j % 4 ≠ 3 by
      unfold Nat.ModEq at h; omega)
    exact ⟨y, by rw [sq, ← hy]⟩
  choose g hg using hgex
  let R := Q * ∏ j, s j
  have hR : 0 < R := Nat.mul_pos hQ (Finset.prod_pos fun j _ => (hsprop j).1.pos)
  have hres : ∀ i : Fin (n + 2), ∃ x : ℕ, x.Coprime R ∧ (x : ZMod Q) = -1 ∧
      ∀ j, (x : ZMod (s j)) = if j = Fin.last (n + 1) ∧ i = 0 then -g j else g j := by
    intro i
    obtain ⟨x, hx1, hx2⟩ := crt Q hQ s (fun j => (hsprop j).1) hsinj hQs (-1)
      (fun j => if j = Fin.last (n + 1) ∧ i = 0 then -g j else g j)
    refine ⟨x, Nat.Coprime.mul_right ?_ (Nat.Coprime.prod_right fun j _ => ?_), hx1, hx2⟩
    · rw [← ZMod.isUnit_iff_coprime, hx1]; exact isUnit_one.neg
    · rw [← ZMod.isUnit_iff_coprime, hx2]
      have hu : IsUnit (g j) := IsUnit.of_mul_eq_one (-g j) (by rw [mul_neg, ← sq, hg, neg_neg])
      split_ifs
      · exact hu.neg
      · exact hu
  choose x hx1 hx2 hx3 using hres
  have hdir : ∀ (k N : ℕ), ∃ r, N < r ∧ r.Prime ∧ r ≡ x (Fin.ofNat (n + 2) k) [MOD R] := by
    intro k N
    obtain ⟨r, h1, h2, h3⟩ := Nat.forall_exists_prime_gt_and_modEq N hR.ne'
      (hx1 (Fin.ofNat (n + 2) k))
    exact ⟨r, h1, h2, h3⟩
  choose c hc1 hc2 hc3 using hdir
  let f : ℕ → ℕ := fun k => Nat.rec (c 0 (R + 2)) (fun k r => c (k + 1) r) k
  have hf : StrictMono f := strictMono_nat_of_lt_succ fun k => hc1 (k + 1) (f k)
  have hf1 : ∀ k, (f k).Prime ∧ f k ≡ x (Fin.ofNat (n + 2) k) [MOD R] := by
    intro k
    cases k with
    | zero => exact ⟨hc2 _ _, hc3 _ _⟩
    | succ k => exact ⟨hc2 _ _, hc3 _ _⟩
  have hf2 : ∀ k, R + 2 < f k := fun k =>
    lt_of_lt_of_le (hc1 0 (R + 2)) (hf.monotone (Nat.zero_le k))
  have hf3 : ∀ i : Fin (n + 2), f i ≡ x i [MOD R] := by
    intro i
    have h := (hf1 i).2
    have h2 : Fin.ofNat (n + 2) (i : ℕ) = i := Fin.ext (Nat.mod_eq_of_lt i.2)
    rwa [h2] at h
  have hsR : ∀ j, s j ∣ R := fun j => Dvd.dvd.mul_left (Finset.dvd_prod_of_mem s (Finset.mem_univ j)) Q
  exact ⟨{
    s := s
    p := fun i => f i
    g := g
    hs := fun j => (hsprop j).1
    hsinj := hsinj
    hQs := hQs
    hg := hg
    hs2 := fun j => by have := (hsprop j).2.2; omega
    hp := fun i => (hf1 i).1
    hpinj := fun i j h => Fin.ext (hf.injective h)
    hp2 := fun i => by have := hf2 i; omega
    hQp := fun i => Nat.Coprime.symm <| Nat.coprime_of_lt_prime hQ.ne' (by
      have := hf2 i
      have := Nat.le_of_dvd hR (Dvd.intro _ rfl : Q ∣ R)
      omega) (hf1 i).1
    hsp := fun i j => Nat.Coprime.symm <| Nat.coprime_of_lt_prime (hsprop j).1.ne_zero (by
      have := hf2 i
      have := Nat.le_of_dvd hR (hsR j)
      omega) (hf1 i).1
    hpQ := fun i => by
      rw [← hx2 i]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((hf3 i).of_dvd (Dvd.intro _ rfl))
    hps := fun i j => by
      rw [← hx3 i]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((hf3 i).of_dvd (hsR j)) }⟩

namespace Primes

variable {n Q : ℕ} (P : Primes n Q)

theorem last_ne_zero : Fin.last (n + 1) ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp at this

theorem orderOf_g (j : Fin (n + 2)) : orderOf (P.g j) = 4 := by
  have : Fact (P.s j).Prime := ⟨P.hs j⟩
  have h1 : (1 : ZMod (P.s j)) ≠ -1 := by
    have : Fact (2 < P.s j) := ⟨lt_of_le_of_ne (P.hs j).two_le (P.hs2 j).symm⟩
    exact (ZMod.neg_one_ne_one).symm
  have h := orderOf_eq_prime_pow (x := P.g j) (p := 2) (n := 1)
    (by rw [pow_one, P.hg]; exact h1.symm)
    (by rw [show 2 ^ (1 + 1) = 2 * 2 from rfl, pow_mul, P.hg]; ring)
  simpa using h

/-- Going round the cycle forces even exponents. -/
theorem even_of_cycle (t : Fin (n + 2) → ℕ)
    (h : ∀ j, (P.p j : ZMod (P.s j)) ^ t j = (P.p (j + 1) : ZMod (P.s j)) ^ t (j + 1)) :
    ∀ i, Even (t i) := by
  have hstep : ∀ i : Fin (n + 1), t i.castSucc ≡ t i.succ [MOD 4] := by
    intro i
    have h1 := h i.castSucc
    have hne : i.castSucc ≠ Fin.last (n + 1) := (Fin.castSucc_lt_last i).ne
    rw [P.hps, P.hps, ite_eq_right (fun h => hne h.1), ite_eq_right (fun h => hne h.1),
      Fin.coeSucc_eq_succ] at h1
    have hu : IsUnit (P.g i.castSucc) :=
      IsUnit.of_mul_eq_one (-P.g i.castSucc) (by rw [mul_neg, ← sq, P.hg, neg_neg])
    obtain ⟨u, hu⟩ := hu
    have h2 : u ^ t i.castSucc = u ^ t i.succ := by
      apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hu]; exact h1
    rw [pow_eq_pow_iff_modEq, ← orderOf_units, hu, P.orderOf_g] at h2
    exact h2
  have hall : ∀ i, t i ≡ t 0 [MOD 4] := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (hstep i).symm.trans ih
  have hl := h (Fin.last (n + 1))
  rw [Fin.last_add_one, P.hps, P.hps, ite_eq_right (fun h => last_ne_zero h.2), ite_eq_left ⟨rfl, rfl⟩] at hl
  have h4 : P.g (Fin.last (n + 1)) ^ (t (Fin.last (n + 1)) + t 0) = 1 := by
    rw [pow_add, hl, ← mul_pow, neg_mul, ← sq, P.hg, neg_neg, one_pow]
  have h5 := orderOf_dvd_of_pow_eq_one h4
  rw [P.orderOf_g] at h5
  have h6 := hall (Fin.last (n + 1))
  intro i
  have h7 := hall i
  unfold Nat.ModEq at h6 h7
  rw [Nat.even_iff]
  omega

/-- With one field missing the cycle is open and all exponents can be odd. -/
theorem flex (hQ : 0 < Q) (i0 : Fin (n + 2)) : ∃ (w : ℕ) (t : Fin (n + 2) → ℕ),
    (w : ZMod Q) = -1 ∧ (∀ i, Odd (t i)) ∧ (∀ j, (w : ZMod (P.s j)) ^ 2 = -1) ∧
    (∀ i, i ≠ i0 → (P.p i : ZMod (P.s i)) ^ t i = w) ∧
    (∀ j, j + 1 ≠ i0 → (P.p (j + 1) : ZMod (P.s j)) ^ t (j + 1) = w) := by
  obtain ⟨w, hw1, hw2⟩ := crt Q hQ P.s P.hs P.hsinj P.hQs (-1)
    (fun j => if j < i0 then P.g j else -P.g j)
  have h3 : ∀ j, P.g j ^ 3 = -P.g j := fun j => by rw [pow_succ, P.hg, neg_one_mul]
  refine ⟨w, fun i => if i ≤ i0 then 1 else 3, hw1, ?_, ?_, ?_, ?_⟩
  · intro i; dsimp only; split_ifs <;> decide
  · intro j; rw [hw2]; split_ifs
    · exact P.hg j
    · rw [neg_sq]; exact P.hg j
  · intro i hi
    have h1 : ¬(i = Fin.last (n + 1) ∧ i = 0) := fun h => last_ne_zero (h.1.symm.trans h.2)
    rw [P.hps, ite_eq_right h1, hw2]
    rcases lt_or_gt_of_ne hi with h | h
    · simp [h, h.le]
    · simp [not_lt.mpr h.le, not_le.mpr h, h3]
  · intro j hj
    rw [P.hps, hw2]
    by_cases hl : j = Fin.last (n + 1)
    · subst hl
      rw [Fin.last_add_one] at hj ⊢
      simp [not_lt.mpr (Fin.le_last i0)]
    · have hv : ((j + 1 : Fin (n + 2)) : ℕ) = j + 1 :=
        Fin.val_add_one_of_lt (lt_of_le_of_ne (Fin.le_last j) hl)
      have hne : ((j + 1 : Fin (n + 2)) : ℕ) ≠ i0 := fun h => hj (Fin.ext h)
      rw [ite_eq_right (fun h => hl h.1)]
      by_cases h : j < i0
      · have h5 : j + 1 ≤ i0 := by rw [Fin.le_def, hv]; exact h
        simp [h, h5]
      · have h5 : ¬ j + 1 ≤ i0 := by rw [Fin.le_def, hv]; rw [Fin.lt_def] at h; omega
        simp [h, h5, h3]

end Primes

end ABSCEN
