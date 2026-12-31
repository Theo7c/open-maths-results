/-
Copyright 2026 Theo7c. Released under the Apache License 2.0.
Written by an AI model (Claude, Anthropic).
-/
import Hull.Lattice

/-!
# The lattice triangle, and Lemma 6: constant second differences give a quadratic
-/

namespace ThreePlanes

open Good

/-- A function on `ℤ` with zero second differences on a box is affine there. -/
theorem intaff {f : ℤ → ℝ} {m : ℤ} (h : ∀ t, |t| < m → f (t + 1) + f (t - 1) = 2 * f t) :
    ∀ t, |t| ≤ m → f t = f 0 + t * (f 1 - f 0) := by
  have pos : ∀ f : ℤ → ℝ, (∀ t, |t| < m → f (t + 1) + f (t - 1) = 2 * f t) →
      ∀ n : ℕ, (n : ℤ) + 1 ≤ m → f n = f 0 + n * (f 1 - f 0) ∧
        f (n + 1) = f 0 + (n + 1) * (f 1 - f 0) := by
    intro f h n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      push_cast at hn ⊢
      have a := ih (by omega)
      have b := h (n + 1) (by rw [abs_of_nonneg (by omega)]; omega)
      rw [show (n : ℤ) + 1 - 1 = n by ring] at b
      exact ⟨a.2, by linarith [a.1, a.2]⟩
  have pos' : ∀ f : ℤ → ℝ, (∀ t, |t| < m → f (t + 1) + f (t - 1) = 2 * f t) →
      ∀ n : ℕ, (n : ℤ) ≤ m → f n = f 0 + n * (f 1 - f 0) := by
    intro f h n hn
    rcases n with _ | n
    · simp
    · push_cast at hn ⊢; exact (pos f h n hn).2
  intro t ht
  rcases le_total 0 t with h0 | h0
  · lift t to ℕ using h0
    rw [abs_of_nonneg (by omega)] at ht
    exact_mod_cast pos' f h t ht
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = -n := ⟨t.natAbs, by omega⟩
    rw [abs_neg, abs_of_nonneg (by omega)] at ht
    have a := pos' (fun t => f (-t)) (fun t ht => by
      have := h (-t) (by rwa [abs_neg])
      rw [show -(t + 1) = -t - 1 by ring, show -(t - 1) = -t + 1 by ring]; linarith) n ht
    simp only [neg_zero] at a
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have b := h 0 (by rw [abs_zero]; omega)
    simp only [zero_add, zero_sub] at b
    push_cast
    rw [a]; linear_combination (n : ℝ) * b

/-- Lemma 6 on a box: if the three second differences are constant, `u` is a quadratic. -/
theorem box_quad {u : ℤ × ℤ → ℝ} {c : ℤ × ℤ} {m : ℤ} {α β γ : ℝ} (hm : 2 ≤ m)
    (h1 : ∀ s t, |s| < m → |t| < m → sd u (1, 0) (c + (s, t)) = α)
    (h2 : ∀ s t, |s| < m → |t| < m → sd u (0, 1) (c + (s, t)) = β)
    (h3 : ∀ s t, |s| < m → |t| < m → sd u (1, 1) (c + (s, t)) = γ) :
    ∀ s t : ℤ, |s| < m → |t| < m → u (c + (s, t)) = u c
      + s * (u (c + (1, 0)) - u c + α / 2) + t * (u (c + (0, 1)) - u c + β / 2)
      - (α * s ^ 2 + β * t ^ 2 + (γ - α - β) * (s * t)) / 2 := by
  set q : ℤ → ℤ → ℝ := fun s t => u c
      + s * (u (c + (1, 0)) - u c + α / 2) + t * (u (c + (0, 1)) - u c + β / 2)
      - (α * s ^ 2 + β * t ^ 2 + (γ - α - β) * (s * t)) / 2 with hq
  set v : ℤ → ℤ → ℝ := fun s t => u (c + (s, t)) - q s t with hv
  have w1 : ∀ s t, |s| < m → |t| < m → v (s + 1) t + v (s - 1) t = 2 * v s t := by
    intro s t hs ht
    have := h1 s t hs ht
    simp only [sd, add_assoc, add_sub_assoc, Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero]
      at this
    simp only [hv, hq]; push_cast; linear_combination -this
  have w2 : ∀ s t, |s| < m → |t| < m → v s (t + 1) + v s (t - 1) = 2 * v s t := by
    intro s t hs ht
    have := h2 s t hs ht
    simp only [sd, add_assoc, add_sub_assoc, Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero]
      at this
    simp only [hv, hq]; push_cast; linear_combination -this
  have w3 : ∀ s t, |s| < m → |t| < m → v (s + 1) (t + 1) + v (s - 1) (t - 1) = 2 * v s t := by
    intro s t hs ht
    have := h3 s t hs ht
    simp only [sd, add_assoc, add_sub_assoc, Prod.mk_add_mk, Prod.mk_sub_mk] at this
    simp only [hv, hq]; push_cast; linear_combination -this
  have z0 : v 0 0 = 0 := by
    have : c + ((0 : ℤ), (0 : ℤ)) = c := add_zero c
    simp [hv, hq, this]
  have z1 : v 1 0 = 0 := by simp [hv, hq]; ring
  have z2 : v 0 1 = 0 := by simp [hv, hq]; ring
  have row : ∀ s t, |s| < m → |t| < m → v s t = v 0 t + s * (v 1 t - v 0 t) :=
    fun s t hs ht => intaff (f := fun s => v s t) (fun s hs => w1 s t hs ht) s hs.le
  have col : ∀ s t, |s| < m → |t| < m → v s t = v s 0 + t * (v s 1 - v s 0) :=
    fun s t hs ht => intaff (f := fun t => v s t) (fun t ht => w2 s t hs ht) t ht.le
  have one : |(1 : ℤ)| < m := by rw [abs_one]; omega
  have zer : |(0 : ℤ)| < m := by rw [abs_zero]; omega
  have mone : |(-1 : ℤ)| < m := by rw [abs_neg, abs_one]; omega
  have prod : ∀ s t, |s| < m → |t| < m → v s t = s * t * v 1 1 := by
    intro s t hs ht
    rw [row s t hs ht, col 0 t zer ht, col 1 t one ht, z0, z1, z2]; ring
  have d := w3 0 0 zer zer
  simp only [zero_add, zero_sub] at d
  rw [prod (-1) (-1) mone mone, z0] at d
  have : v 1 1 = 0 := by push_cast at d; linarith
  intro s t hs ht
  have := prod s t hs ht
  rw [‹v 1 1 = 0›, mul_zero] at this
  exact sub_eq_zero.1 this

/-- The closed lattice triangle `0 ≤ j ≤ i ≤ N`. -/
def T (N : ℕ) : Set (ℤ × ℤ) := {p | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ N}
/-- Its interior. -/
def I (N : ℕ) : Set (ℤ × ℤ) := {p | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < N}
/-- The six lattice directions. -/
def S : Set (ℤ × ℤ) :=
  {d | d = (1, 0) ∨ d = (0, 1) ∨ d = (-1, -1) ∨ d = -(1, 0) ∨ d = -(0, 1) ∨ d = -(-1, -1)}

theorem add_pair (c : ℤ × ℤ) (a b d e : ℤ) : c + (a, b) + (d, e) = c + (a + d, b + e) := by
  ext <;> simp [add_assoc]

theorem S_neg {d : ℤ × ℤ} (h : d ∈ S) : -d ∈ S := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [S]

/-- The lattice problem gives a `Good` configuration. -/
theorem good_of {N : ℕ} {K : Set (ℤ × ℤ)} {u : ℤ × ℤ → ℝ} {M : ℝ}
    (conc : ∀ d ∈ S, ∀ p ∈ T N, p + d ∈ T N → p - d ∈ T N → 0 ≤ sd u d p)
    (act : ∀ p ∈ I N, p ∉ K → ∃ d ∈ S, sd u d p = 0)
    (bd : ∀ p ∈ T N, p ∉ I N → u p = -M) :
    Good (T N) (I N) K S u (1, 0) (0, 1) (-1, -1) where
  sum := by decide
  hS := fun d => Iff.rfl
  sub := fun p hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  nb := by
    rintro ⟨i, j⟩ ⟨h1, h2, h3⟩ d hd
    simp only at h1 h2 h3
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [T, Set.mem_ofPred_eq, Prod.mk_add_mk, Prod.neg_mk] <;> omega
  conc := conc
  act := act
  bdry := by
    rintro ⟨i, j⟩ ⟨h1, h2, h3⟩ hI d hd hdI
    simp only at h1 h2 h3
    have hI' : ¬ (0 < j ∧ j < i ∧ i < N) := hI
    have fin : ∀ d' : ℤ × ℤ, d' ∈ S → d' ≠ d → d' ≠ -d → (i, j) + d' ∈ T N → (i, j) + d' ∉ I N →
        (i, j) - d' ∈ T N → (i, j) - d' ∉ I N → ∃ d' ∈ S, d' ≠ d ∧ d' ≠ -d ∧ (i, j) + d' ∈ T N ∧
          (i, j) - d' ∈ T N ∧ sd u d' (i, j) = 0 := by
      intro d' a b c h4 h5 h6 h7
      refine ⟨d', a, b, c, h4, h6, ?_⟩
      rw [sd, bd _ ⟨h1, h2, h3⟩ hI, bd _ h4 h5, bd _ h6 h7]; ring
    have side : j = 0 ∨ i = N ∨ i = j := by omega
    rcases side with hs | hs | hs
    · refine fin (1, 0) (.inl rfl) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [T, I, Set.mem_ofPred_eq, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.neg_mk, ne_eq,
          Prod.mk.injEq] at hdI ⊢ <;> omega
    · refine fin (0, 1) (.inr (.inl rfl)) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [T, I, Set.mem_ofPred_eq, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.neg_mk, ne_eq,
          Prod.mk.injEq] at hdI ⊢ <;> omega
    · refine fin (-1, -1) (.inr (.inr (.inl rfl))) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [T, I, Set.mem_ofPred_eq, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.neg_mk, ne_eq,
          Prod.mk.injEq] at hdI ⊢ <;> omega
  fin := by
    rintro ⟨i, j⟩ - d hd
    refine ⟨(i.natAbs + j.natAbs + N + 1), ?_⟩
    rintro ⟨h1, h2, h3⟩
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Prod.smul_mk, Prod.neg_mk, Prod.mk_add_mk, nsmul_eq_mul, mul_zero, mul_one,
        mul_neg, neg_zero, neg_neg] at h1 h2 h3 <;> omega

/-- Lemmas 5 and 6 together: if every lattice point of a box is free, `u` is a quadratic on a
smaller box. -/
theorem free_box_quad {N : ℕ} {K : Set (ℤ × ℤ)} {u : ℤ × ℤ → ℝ}
    (h : Good (T N) (I N) K S u (1, 0) (0, 1) (-1, -1)) {c : ℤ × ℤ} {m : ℤ} (hm : 2 ≤ m)
    (hf : ∀ s t, |s| < m + 2 → |t| < m + 2 → Free (I N) K S (c + (s, t))) :
    ∃ α β γ : ℝ, ∀ s t : ℤ, |s| < m → |t| < m → u (c + (s, t)) = u c
      + s * (u (c + (1, 0)) - u c + α / 2) + t * (u (c + (0, 1)) - u c + β / 2)
      - (α * s ^ 2 + β * t ^ 2 + (γ - α - β) * (s * t)) / 2 := by
  have hS1 : ∀ d ∈ S, |d.1| ≤ 1 ∧ |d.2| ≤ 1 := by
    intro d hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have nbr : ∀ s t, |s| < m → |t| < m → ∀ d ∈ S, Free (I N) K S (c + (s, t) + d) := by
    rintro s t hs ht ⟨d1, d2⟩ hd
    have := hS1 _ hd; simp only at this
    rw [add_pair]
    exact hf _ _ (by have := abs_add_le s d1; omega) (by have := abs_add_le t d2; omega)
  have nbr2 : ∀ s t, |s| < m → |t| < m → ∀ d ∈ S, ∀ d' ∈ S,
      Free (I N) K S (c + (s, t) + d + d') := by
    rintro s t hs ht ⟨d1, d2⟩ hd ⟨d1', d2'⟩ hd'
    have a := hS1 _ hd; have b := hS1 _ hd'; simp only at a b
    rw [add_pair, add_pair]
    exact hf _ _ (by have := abs_add_le s (d1 + d1'); have := abs_add_le d1 d1'; omega)
      (by have := abs_add_le t (d2 + d2'); have := abs_add_le d2 d2'; omega)
  let D : ℤ → ℤ → ℝ × ℝ × ℝ := fun s t =>
    (sd u (1, 0) (c + (s, t)), sd u (0, 1) (c + (s, t)), sd u (-1, -1) (c + (s, t)))
  have ds : ∀ s t, |s| < m → |t| < m → D (s + 1) t = D s t := by
    intro s t hs ht
    have := h.five (hf s t (by omega) (by omega)) (nbr s t hs ht) (nbr2 s t hs ht)
    rw [add_pair, add_zero] at this
    exact Prod.ext this.1 (Prod.ext this.2.1 this.2.2)
  have dt : ∀ s t, |s| < m → |t| < m → D s (t + 1) = D s t := by
    intro s t hs ht
    have := h.rot.five (hf s t (by omega) (by omega)) (nbr s t hs ht) (nbr2 s t hs ht)
    rw [add_pair, add_zero] at this
    exact Prod.ext this.2.2 (Prod.ext this.1 this.2.1)
  have cst : ∀ f : ℤ → ℝ × ℝ × ℝ, (∀ s, |s| < m → f (s + 1) = f s) → ∀ s, |s| < m → f s = f 0 := by
    intro f hf s hs
    have p : ∀ n : ℕ, (n : ℤ) < m → f n = f 0 ∧ f (-n) = f 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro hn
        push_cast at hn ⊢
        have a := ih (by omega)
        have b := hf n (by rw [abs_of_nonneg (by omega)]; omega)
        have e := hf (-(n + 1)) (by rw [abs_neg, abs_of_nonneg (by omega)]; omega)
        rw [show -((n : ℤ) + 1) + 1 = -n by ring] at e
        exact ⟨b.trans a.1, e.symm.trans a.2⟩
    rcases le_total 0 s with h0 | h0
    · rw [abs_of_nonneg h0] at hs
      have := (p s.natAbs (by omega)).1
      rwa [Int.natAbs_of_nonneg h0] at this
    · rw [abs_of_nonpos h0] at hs
      have := (p s.natAbs (by omega)).2
      rwa [show -(s.natAbs : ℤ) = s by omega] at this
  have all : ∀ s t, |s| < m → |t| < m → D s t = D 0 0 := by
    intro s t hs ht
    rw [cst (fun s => D s t) (fun s hs => ds s t hs ht) s hs,
      cst (fun t => D 0 t) (fun t ht => dt 0 t (by rw [abs_zero]; omega) ht) t ht]
  refine ⟨(D 0 0).1, (D 0 0).2.1, (D 0 0).2.2, box_quad hm ?_ ?_ ?_⟩
  · intro s t hs ht; rw [← all s t hs ht]
  · intro s t hs ht; rw [← all s t hs ht]
  · intro s t hs ht; rw [← all s t hs ht, ← sd_neg]; rfl

end ThreePlanes
