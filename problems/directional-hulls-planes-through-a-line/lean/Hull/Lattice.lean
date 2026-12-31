/-
Copyright 2026 Theo7c. Released under the Apache License 2.0.
Written by an AI model (Claude, Anthropic).
-/
import Mathlib

/-!
# The lattice lemmas (Lemmas 3, 4 and 5 of three-planes.md)
-/

namespace ThreePlanes

/-- Discrete concavity: the value at `m` is above the chord from `0` to `N`. -/
theorem dconc {f : ℕ → ℝ} {N : ℕ} (h : ∀ t, t + 2 ≤ N → f t + f (t + 2) ≤ 2 * f (t + 1))
    {m : ℕ} (hm : m ≤ N) : ((N : ℝ) - m) * f 0 + m * f N ≤ N * f m := by
  rcases hm.eq_or_lt with rfl | hm
  · simp
  have h1 : ∀ m, m < N → (m : ℝ) * (f (m + 1) - f m) ≤ f m - f 0 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have a := ih (by omega)
      have b := h m (by omega)
      push_cast
      have c : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith [mul_nonneg c (sub_nonneg.2 b)]
  have h2 : ∀ j, m + j + 1 ≤ N → f (m + j + 1) - f (m + j) ≤ f (m + 1) - f m := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have a := ih (by omega)
      have b := h (m + j) (by omega)
      have e1 : m + (j + 1) + 1 = m + j + 2 := by ring
      have e2 : m + (j + 1) = m + j + 1 := by ring
      rw [e1, e2]; linarith
  have h3 : ∀ j, m + j ≤ N → f (m + j) - f m ≤ j * (f (m + 1) - f m) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have a := ih (by omega)
      have b := h2 j (by omega)
      push_cast
      rw [← add_assoc]; linarith
  have a := h1 m hm
  have b := h3 (N - m) (by omega)
  rw [Nat.add_sub_cancel' hm.le, Nat.cast_sub hm.le] at b
  have c : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have d : (0 : ℝ) ≤ (N : ℝ) - m := sub_nonneg.2 (Nat.cast_le.2 hm.le)
  nlinarith [mul_le_mul_of_nonneg_left a d, mul_le_mul_of_nonneg_left b c]

/-- Zero second differences: `f` is affine. -/
theorem daff {f : ℕ → ℝ} {N : ℕ} (h : ∀ t, t + 2 ≤ N → f t + f (t + 2) = 2 * f (t + 1)) :
    ∀ m, m + 1 ≤ N → f (m + 1) - f m = f 1 - f 0 := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih => intro hm; have := ih (by omega); have := h m (by omega); linarith

variable {G : Type*} [AddCommGroup G]

/-- Minus the second difference of `u` at `p` along `d`. -/
def sd (u : G → ℝ) (d p : G) : ℝ := 2 * u p - u (p + d) - u (p - d)

theorem sd_neg (u : G → ℝ) (d p : G) : sd u (-d) p = sd u d p := by
  simp only [sd, sub_neg_eq_add, ← sub_eq_add_neg]; ring

/-- The configuration of the lattice problem: `T` is the closed lattice triangle, `I` its interior,
`K` the obstacle points, `S = {±e, ±f, ±g}` with `e + f + g = 0`. -/
structure Good (T I K S : Set G) (u : G → ℝ) (e f g : G) : Prop where
  sum : e + f + g = 0
  hS : ∀ d, d ∈ S ↔ d = e ∨ d = f ∨ d = g ∨ d = -e ∨ d = -f ∨ d = -g
  sub : I ⊆ T
  nb : ∀ p ∈ I, ∀ d ∈ S, p + d ∈ T
  conc : ∀ d ∈ S, ∀ p ∈ T, p + d ∈ T → p - d ∈ T → 0 ≤ sd u d p
  act : ∀ p ∈ I, p ∉ K → ∃ d ∈ S, sd u d p = 0
  bdry : ∀ p ∈ T, p ∉ I → ∀ d ∈ S, p + d ∈ I →
    ∃ d' ∈ S, d' ≠ d ∧ d' ≠ -d ∧ p + d' ∈ T ∧ p - d' ∈ T ∧ sd u d' p = 0
  fin : ∀ p ∈ I, ∀ d ∈ S, ∃ n : ℕ, p + n • d ∉ I

namespace Good
variable {T I K S : Set G} {u : G → ℝ} {e f g : G}

theorem swap (h : Good T I K S u e f g) : Good T I K S u e g f :=
  { h with
    sum := by rw [← h.sum]; abel
    hS := fun d => by rw [h.hS]; tauto }

theorem rot (h : Good T I K S u e f g) : Good T I K S u f g e :=
  { h with
    sum := by rw [← h.sum]; abel
    hS := fun d => by rw [h.hS]; tauto }

theorem neg (h : Good T I K S u e f g) : Good T I K S u (-e) (-f) (-g) :=
  { h with
    sum := by rw [← neg_zero, ← h.sum]; abel
    hS := fun d => by rw [h.hS]; simp only [neg_neg]; tauto }

theorem memS (h : Good T I K S u e f g) : e ∈ S ∧ -e ∈ S := by
  constructor <;> rw [h.hS] <;> tauto

theorem sd_nonneg (h : Good T I K S u e f g) {p : G} (hp : p ∈ I) : 0 ≤ sd u e p :=
  h.conc e h.memS.1 p (h.sub hp) (h.nb p hp _ h.memS.1)
    (by rw [sub_eq_add_neg]; exact h.nb p hp _ h.memS.2)

/-- `d`-neighbours of `p` are in `T` and the second difference vanishes. -/
def Z (T : Set G) (u : G → ℝ) (d p : G) : Prop := p + d ∈ T ∧ p - d ∈ T ∧ sd u d p = 0

theorem Z_neg {d p : G} (h : Z T u (-d) p) : Z T u d p :=
  ⟨by simpa using h.2.1, by simpa [sub_eq_add_neg] using h.1, by rw [← sd_neg]; exact h.2.2⟩

theorem third (h : Good T I K S u e f g) : g = -e - f := by
  have := h.sum
  rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, ← this]; abel

/-- An open segment in direction `e` on which `u` is affine. -/
structure Seg (T I : Set G) (u : G → ℝ) (e x : G) (N : ℕ) : Prop where
  two : 2 ≤ N
  inn : ∀ t, 0 < t → t < N → x + t • e ∈ I ∧ sd u e (x + t • e) = 0

/-- Case 1 of Lemma 3. -/
theorem case1 (h : Good T I K S u e f g) {x : G} {N : ℕ} (s : Seg T I u e x N)
    (h0 : Z T u f x) (h1 : Z T u f (x + N • e)) :
    ∃ σ, (∀ t, 0 < t → t < N → sd u f (x + t • e) = 0 ∧ sd u g (x + t • e) = σ) ∧
      (x + N • e ∈ I → σ ≤ sd u g (x + N • e)) := by
  have hN := s.two
  have hf := h.rot.memS
  have hAT : ∀ t, t ≤ N → x + t • e + f ∈ T ∧ x + t • e - f ∈ T := by
    intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | h0t
    · simpa using ⟨h0.1, h0.2.1⟩
    rcases ht.eq_or_lt with rfl | ht
    · exact ⟨h1.1, h1.2.1⟩
    · refine ⟨h.nb _ (s.inn t h0t ht).1 _ hf.1, ?_⟩
      rw [sub_eq_add_neg]; exact h.nb _ (s.inn t h0t ht).1 _ hf.2
  set U : ℕ → ℝ := fun t => u (x + t • e) with hU
  set A : ℕ → ℝ := fun t => u (x + t • e + f) with hA
  set B : ℕ → ℝ := fun t => u (x + t • e - f) with hB
  have hUU : ∀ t, t + 2 ≤ N → U t + U (t + 2) = 2 * U (t + 1) := by
    intro t ht
    have := (s.inn (t + 1) (by omega) (by omega)).2
    simp only [sd] at this
    have e1 : x + (t + 1) • e + e = x + (t + 2) • e := by simp only [add_smul, one_smul, two_smul]; abel
    have e2 : x + (t + 1) • e - e = x + t • e := by simp only [add_smul, one_smul]; abel
    rw [e1, e2] at this
    simp only [hU]; linarith
  have hAA : ∀ t, t + 2 ≤ N → A t + A (t + 2) ≤ 2 * A (t + 1) := by
    intro t ht
    have e1 : x + (t + 1) • e + f + e = x + (t + 2) • e + f := by
      simp only [add_smul, one_smul, two_smul]; abel
    have e2 : x + (t + 1) • e + f - e = x + t • e + f := by simp only [add_smul, one_smul]; abel
    have := h.conc e h.memS.1 (x + (t + 1) • e + f) (hAT _ (by omega)).1
      (by rw [e1]; exact (hAT _ ht).1) (by rw [e2]; exact (hAT _ (by omega)).1)
    simp only [sd] at this
    rw [e1, e2] at this
    simp only [hA]; linarith
  have hBB : ∀ t, t + 2 ≤ N → B t + B (t + 2) ≤ 2 * B (t + 1) := by
    intro t ht
    have e1 : x + (t + 1) • e - f + e = x + (t + 2) • e - f := by
      simp only [add_smul, one_smul, two_smul]; abel
    have e2 : x + (t + 1) • e - f - e = x + t • e - f := by simp only [add_smul, one_smul]; abel
    have := h.conc e h.memS.1 (x + (t + 1) • e - f) (hAT _ (by omega)).2
      (by rw [e1]; exact (hAT _ ht).2) (by rw [e2]; exact (hAT _ (by omega)).2)
    simp only [sd] at this
    rw [e1, e2] at this
    simp only [hB]; linarith
  have hD : ∀ t, sd u f (x + t • e) = 2 * U t - A t - B t := fun t => rfl
  have hDnn : ∀ t, 0 < t → t < N → 0 ≤ 2 * U t - A t - B t := fun t a b => by
    rw [← hD]; exact h.rot.sd_nonneg (s.inn t a b).1
  have hD0 : 2 * U 0 - A 0 - B 0 = 0 := by rw [← hD]; simpa using h0.2.2
  have hDN : 2 * U N - A N - B N = 0 := by rw [← hD]; exact h1.2.2
  have hDz : ∀ t, t ≤ N → 2 * U t - A t - B t = 0 := by
    intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | h0t
    · exact hD0
    rcases ht.eq_or_lt with rfl | ht
    · exact hDN
    have := dconc (f := fun t => -(2 * U t - A t - B t)) (N := N)
      (fun t ht => by have := hUU t ht; have := hAA t ht; have := hBB t ht; linarith) ht.le
    simp only [hD0, hDN] at this
    have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have h3 := hDnn t h0t ht
    nlinarith
  have hA' := daff (f := A) (N := N) (fun t ht => by
    have := hUU t ht; have := hAA t ht; have := hBB t ht
    have := hDz t (by omega); have := hDz (t + 1) (by omega); have := hDz (t + 2) (by omega)
    linarith)
  have hB' := daff (f := B) (N := N) (fun t ht => by
    have := hUU t ht; have := hAA t ht; have := hBB t ht
    have := hDz t (by omega); have := hDz (t + 1) (by omega); have := hDz (t + 2) (by omega)
    linarith)
  have hg : ∀ t, sd u g (x + (t + 1) • e) = 2 * U (t + 1) - A (t + 2) - B t := by
    intro t
    have e1 : x + (t + 1) • e + g = x + t • e - f := by
      rw [h.third]; simp only [add_smul, one_smul]; abel
    have e2 : x + (t + 1) • e - g = x + (t + 2) • e + f := by
      rw [h.third]; simp only [add_smul, one_smul, two_smul]; abel
    simp only [sd, e1, e2, hU, hA, hB]; ring
  refine ⟨(B 1 - B 0) - (A 1 - A 0), ?_, ?_⟩
  · intro t h0t ht
    refine ⟨by rw [hD]; exact hDz t ht.le, ?_⟩
    obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [hg]
    have a := hA' (t + 1) (by omega); have b := hB' t (by omega); have c := hDz (t + 1) ht.le
    have : A (t + 1 + 1) = A (t + 2) := rfl
    linarith
  · intro hI
    obtain ⟨n, rfl⟩ : ∃ s, N = s + 1 := ⟨N - 1, by omega⟩
    rw [hg]
    have b := hB' n le_rfl; have c := hDz (n + 1) le_rfl
    have a := hA' n le_rfl
    have e1 : x + (n + 1) • e + f + e = x + (n + 2) • e + f := by
      simp only [add_smul, one_smul, two_smul]; abel
    have e2 : x + (n + 1) • e + f - e = x + n • e + f := by simp only [add_smul, one_smul]; abel
    have e3 : x + (n + 2) • e + f = x + (n + 1) • e + -g := by
      rw [h.third]; simp only [add_smul, one_smul, two_smul]; abel
    have := h.conc e h.memS.1 (x + (n + 1) • e + f) (hAT _ (by omega)).1
      (by rw [e1, e3]; exact h.nb _ hI _ h.rot.rot.memS.2)
      (by rw [e2]; exact (hAT _ (by omega)).1)
    simp only [sd] at this
    rw [e1, e2] at this
    simp only [hA] at a c ⊢
    linarith

/-- Case 2 of Lemma 3. -/
theorem case2 (h : Good T I K S u e f g) {x : G} {N : ℕ} (s : Seg T I u e x N)
    (h0 : Z T u f x) (h1 : Z T u g (x + N • e)) :
    ∀ t, 0 < t → t < N → sd u f (x + t • e) = 0 ∧ sd u g (x + t • e) = 0 := by
  have hN := s.two
  have hf := h.rot.memS
  obtain ⟨n, rfl⟩ : ∃ s, N = s + 2 := ⟨N - 2, by omega⟩
  have eN1 : x + (n + 2) • e + g = x + (n + 1) • e - f := by
    rw [h.third]; simp only [add_smul, one_smul, two_smul]; abel
  have eN2 : x + (n + 2) • e - g = x + (n + 3) • e + f := by
    rw [h.third, show n + 3 = n + 2 + 1 from rfl]; simp only [add_smul, one_smul, two_smul]; abel
  have hAT : ∀ t, t ≤ n + 1 → x + t • e + f ∈ T ∧ x + t • e - f ∈ T := by
    intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | h0t
    · simpa using ⟨h0.1, h0.2.1⟩
    · refine ⟨h.nb _ (s.inn t h0t (by omega)).1 _ hf.1, ?_⟩
      rw [sub_eq_add_neg]; exact h.nb _ (s.inn t h0t (by omega)).1 _ hf.2
  have hA2 : x + (n + 2) • e + f ∈ T := by
    have : x + (n + 2) • e + f = x + (n + 1) • e + -g := by
      rw [h.third]; simp only [add_smul, one_smul, two_smul]; abel
    rw [this]; exact h.nb _ (s.inn (n + 1) (by omega) (by omega)).1 _ h.rot.rot.memS.2
  have hA3 : x + (n + 3) • e + f ∈ T := by rw [← eN2]; exact h1.2.1
  have hAT' : ∀ t, t ≤ n + 3 → x + t • e + f ∈ T := by
    intro t ht
    rcases (by omega : t ≤ n + 1 ∨ t = n + 2 ∨ t = n + 3) with h | rfl | rfl
    exacts [(hAT t h).1, hA2, hA3]
  set U : ℕ → ℝ := fun t => u (x + t • e) with hU
  set A : ℕ → ℝ := fun t => u (x + t • e + f) with hA
  set B : ℕ → ℝ := fun t => u (x + t • e - f) with hB
  have hUU : ∀ t, t + 2 ≤ n + 2 → U t + U (t + 2) = 2 * U (t + 1) := by
    intro t ht
    have := (s.inn (t + 1) (by omega) (by omega)).2
    simp only [sd] at this
    have e1 : x + (t + 1) • e + e = x + (t + 2) • e := by simp only [add_smul, one_smul, two_smul]; abel
    have e2 : x + (t + 1) • e - e = x + t • e := by simp only [add_smul, one_smul]; abel
    rw [e1, e2] at this
    simp only [hU]; linarith
  have hAA : ∀ t, t + 2 ≤ n + 3 → A t + A (t + 2) ≤ 2 * A (t + 1) := by
    intro t ht
    have e1 : x + (t + 1) • e + f + e = x + (t + 2) • e + f := by
      simp only [add_smul, one_smul, two_smul]; abel
    have e2 : x + (t + 1) • e + f - e = x + t • e + f := by simp only [add_smul, one_smul]; abel
    have := h.conc e h.memS.1 (x + (t + 1) • e + f) (hAT' _ (by omega))
      (by rw [e1]; exact (hAT' _ ht)) (by rw [e2]; exact (hAT' _ (by omega)))
    simp only [sd] at this
    rw [e1, e2] at this
    simp only [hA]; linarith
  have hBB : ∀ t, t + 2 ≤ n + 1 → B t + B (t + 2) ≤ 2 * B (t + 1) := by
    intro t ht
    have e1 : x + (t + 1) • e - f + e = x + (t + 2) • e - f := by
      simp only [add_smul, one_smul, two_smul]; abel
    have e2 : x + (t + 1) • e - f - e = x + t • e - f := by simp only [add_smul, one_smul]; abel
    have := h.conc e h.memS.1 (x + (t + 1) • e - f) (hAT _ (by omega)).2
      (by rw [e1]; exact (hAT _ ht).2) (by rw [e2]; exact (hAT _ (by omega)).2)
    simp only [sd] at this
    rw [e1, e2] at this
    simp only [hB]; linarith
  have hD : ∀ t, sd u f (x + t • e) = 2 * U t - A t - B t := fun t => rfl
  have hg : ∀ t, sd u g (x + (t + 1) • e) = 2 * U (t + 1) - A (t + 2) - B t := by
    intro t
    have e1 : x + (t + 1) • e + g = x + t • e - f := by
      rw [h.third]; simp only [add_smul, one_smul]; abel
    have e2 : x + (t + 1) • e - g = x + (t + 2) • e + f := by
      rw [h.third]; simp only [add_smul, one_smul, two_smul]; abel
    simp only [sd, e1, e2, hU, hA, hB]; ring
  have hU' := daff hUU
  -- increments of `A` and `B` decrease
  have iA : ∀ t, t ≤ n + 2 → A (t + 1) - A t ≤ A 1 - A 0 ∧ A (n + 3) - A (n + 2) ≤ A (t + 1) - A t := by
    have mono : ∀ j t, t + j ≤ n + 2 → A (t + j + 1) - A (t + j) ≤ A (t + 1) - A t := by
      intro j t
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj; have a := ih (by omega); have b := hAA (t + j) (by omega)
        have e1 : t + (j + 1) + 1 = t + j + 2 := by ring
        rw [e1, ← add_assoc]; linarith
    intro t ht
    refine ⟨by simpa using mono t 0 (by omega), ?_⟩
    have := mono (n + 2 - t) t (by omega)
    rwa [show t + (n + 2 - t) = n + 2 by omega] at this
  have iB : ∀ t, t ≤ n → B (t + 1) - B t ≤ B 1 - B 0 ∧ B (n + 1) - B n ≤ B (t + 1) - B t := by
    have mono : ∀ j t, t + j ≤ n → B (t + j + 1) - B (t + j) ≤ B (t + 1) - B t := by
      intro j t
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj; have a := ih (by omega); have b := hBB (t + j) (by omega)
        have e1 : t + (j + 1) + 1 = t + j + 2 := by ring
        rw [e1, ← add_assoc]; linarith
    intro t ht
    refine ⟨by simpa using mono t 0 (by omega), ?_⟩
    have := mono (n - t) t (by omega)
    rwa [show t + (n - t) = n by omega] at this
  have z0 : 2 * U 0 - A 0 - B 0 = 0 := by rw [← hD]; simpa using h0.2.2
  have p1 : 0 ≤ 2 * U 1 - A 1 - B 1 := by
    rw [← hD]; exact h.rot.sd_nonneg (s.inn 1 (by omega) (by omega)).1
  have zN : 2 * U (n + 2) - A (n + 3) - B (n + 1) = 0 := by rw [← hg (n + 1)]; exact h1.2.2
  have pN : 0 ≤ 2 * U (n + 1) - A (n + 2) - B n := by
    rw [← hg n]; exact h.rot.rot.sd_nonneg (s.inn (n + 1) (by omega) (by omega)).1
  have q1 := iA 0 (by omega); have q2 := iB 0 (by omega)
  have uN := hU' (n + 1) (by omega)
  have uN' : U (n + 2) - U (n + 1) = U 1 - U 0 := uN
  simp only [zero_add] at q1 q2
  have eqA : A (n + 3) - A (n + 2) = A 1 - A 0 := by linarith [q1.2, q2.2]
  have eqB : B (n + 1) - B n = B 1 - B 0 := by linarith [q1.2, q2.2]
  have sAB : (A 1 - A 0) + (B 1 - B 0) = 2 * (U 1 - U 0) := by linarith [q1.2, q2.2]
  have all : ∀ t, t ≤ n + 1 → 2 * U t - A t - B t = 0 := by
    intro t
    induction t with
    | zero => intro _; exact z0
    | succ t ih =>
      intro ht
      have := ih (by omega); have a := iA t (by omega); have b := iB t (by omega)
      have := hU' t (by omega)
      linarith [a.1, a.2, b.1, b.2]
  intro t h0t ht
  refine ⟨by rw [hD]; exact all t (by omega), ?_⟩
  obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [hg]
  have a := iA (t + 1) (by omega); have b := iB t (by omega); have c := all (t + 1) (by omega)
  have : A (t + 1 + 1) = A (t + 2) := rfl
  have d := all (n + 1) le_rfl
  have a' := iA (n + 1) (by omega)
  have : A (n + 1 + 1) = A (n + 2) := rfl
  linarith [a.1, a.2, b.1, b.2, a'.1, a'.2]

/-- `p` is an interior point such that no line through it in a direction of `S` meets `K`. -/
def Free (I K S : Set G) (p : G) : Prop := p ∈ I ∧ ∀ d ∈ S, ∀ n : ℕ, p + n • d ∉ K

/-- One end of the maximal segment through a free point. -/
theorem ray (h : Good T I K S u e f g) {p : G} (hp : Free I K S p) (h0 : sd u e p = 0) :
    ∃ n : ℕ, 0 < n ∧ (∀ j, j < n → p + j • e ∈ I ∧ sd u e (p + j • e) = 0) ∧
      ¬ (p + n • e ∈ I ∧ sd u e (p + n • e) = 0) ∧
      (Z T u f (p + n • e) ∨ Z T u g (p + n • e)) := by
  classical
  have ex : ∃ n : ℕ, ¬ (p + n • e ∈ I ∧ sd u e (p + n • e) = 0) := by
    obtain ⟨n, hn⟩ := h.fin p hp.1 e h.memS.1
    exact ⟨n, fun a => hn a.1⟩
  have hn := Nat.find_spec ex
  have hlt : ∀ j, j < Nat.find ex → p + j • e ∈ I ∧ sd u e (p + j • e) = 0 :=
    fun j hj => not_not.1 (Nat.find_min ex hj)
  set n := Nat.find ex
  have hpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h' | h'
    · rw [h'] at hn; exact absurd ⟨by simpa using hp.1, by simpa using h0⟩ hn
    · exact h'
  refine ⟨n, hpos, hlt, hn, ?_⟩
  obtain ⟨m, hm⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
  have hprev := (hlt m (by omega)).1
  have hstep : p + n • e = p + m • e + e := by rw [hm]; simp only [add_smul, one_smul]; abel
  have hT : p + n • e ∈ T := by rw [hstep]; exact h.nb _ hprev _ h.memS.1
  by_cases hI : p + n • e ∈ I
  · obtain ⟨d, hd, hz⟩ := h.act _ hI (hp.2 e h.memS.1 n)
    have key : ∀ d ∈ S, sd u d (p + n • e) = 0 → Z T u d (p + n • e) := fun d hd hz =>
      ⟨h.nb _ hI _ hd, by
        rw [sub_eq_add_neg]; refine h.nb _ hI _ ?_
        rw [h.hS] at hd ⊢
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | tauto | (rw [neg_neg]; tauto), hz⟩
    have := key d hd hz
    rcases (h.hS d).1 hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd ⟨hI, hz⟩ hn
    · exact .inl this
    · exact .inr this
    · rw [sd_neg] at hz; exact absurd ⟨hI, hz⟩ hn
    · exact .inl (Z_neg this)
    · exact .inr (Z_neg this)
  · obtain ⟨d, hd, h1, h2, hz⟩ := h.bdry _ hT hI (-e) h.memS.2
      (by rw [hstep, add_neg_cancel_right]; exact hprev)
    rw [neg_neg] at h2
    rcases (h.hS d).1 hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl h2
    · exact .inl hz
    · exact .inr hz
    · exact absurd rfl h1
    · exact .inl (Z_neg hz)
    · exact .inr (Z_neg hz)

/-- Lemmas 3 and 4, in the form used below. -/
theorem step (h : Good T I K S u e f g) {p : G} (hp : Free I K S p) (h0 : sd u e p = 0) :
    (sd u f p = 0 ∨ sd u g p = 0) ∧ (p + e ∈ I →
      sd u f p ≤ sd u f (p + e) ∧ sd u g p ≤ sd u g (p + e) ∧
      (sd u e (p + e) = 0 → sd u f (p + e) = sd u f p ∧ sd u g (p + e) = sd u g p)) := by
  obtain ⟨n, hn, hin, hne, hZ⟩ := h.ray hp h0
  obtain ⟨m, hm, him, -, hZ'⟩ := h.neg.ray hp (by rw [sd_neg]; exact h0)
  set x := p + m • (-e) with hx
  have px : ∀ j, j ≤ m → x + j • e = p + (m - j) • (-e) := by
    intro j hj
    have : (m - j) • e + j • e = m • e := by rw [← add_smul, Nat.sub_add_cancel hj]
    rw [hx, smul_neg, smul_neg, ← this]; abel
  have px' : ∀ j, x + (m + j) • e = p + j • e := by
    intro j; rw [hx, smul_neg, add_smul]; abel
  have s : Seg T I u e x (m + n) := by
    refine ⟨by omega, fun t h0t ht => ?_⟩
    rcases le_total t m with htm | htm
    · rw [px t htm]
      have := him (m - t) (by omega)
      rwa [sd_neg] at this
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le htm
      rw [px']; exact hin j (by omega)
  have hx0 : Z T u f x ∨ Z T u g x := hZ'.imp Z_neg Z_neg
  have hxN : Z T u f (x + (m + n) • e) ∨ Z T u g (x + (m + n) • e) := by rwa [px']
  have hpm : x + m • e = p := by simpa using px' 0
  have hpm1 : x + (m + 1) • e = p + e := by simpa using px' 1
  have main : ∃ ρ σ, (∀ t, 0 < t → t < m + n → sd u f (x + t • e) = ρ ∧ sd u g (x + t • e) = σ) ∧
      (ρ = 0 ∨ σ = 0) ∧ (x + (m + n) • e ∈ I →
        ρ ≤ sd u f (x + (m + n) • e) ∧ σ ≤ sd u g (x + (m + n) • e)) := by
    rcases hx0 with a | a <;> rcases hxN with b | b
    · obtain ⟨σ, h1, h2⟩ := h.case1 s a b
      exact ⟨0, σ, h1, .inl rfl, fun hI => ⟨h.rot.sd_nonneg hI, h2 hI⟩⟩
    · exact ⟨0, 0, h.case2 s a b, .inl rfl,
        fun hI => ⟨h.rot.sd_nonneg hI, h.rot.rot.sd_nonneg hI⟩⟩
    · exact ⟨0, 0, fun t h1 h2 => (h.swap.case2 s a b t h1 h2).symm, .inl rfl,
        fun hI => ⟨h.rot.sd_nonneg hI, h.rot.rot.sd_nonneg hI⟩⟩
    · obtain ⟨σ, h1, h2⟩ := h.swap.case1 s a b
      exact ⟨σ, 0, fun t a b => (h1 t a b).symm, .inr rfl,
        fun hI => ⟨h2 hI, h.rot.rot.sd_nonneg hI⟩⟩
  obtain ⟨ρ, σ, h1, h2, h3⟩ := main
  have hpv := h1 m hm (by omega)
  rw [hpm] at hpv
  refine ⟨by rw [hpv.1, hpv.2]; exact h2, fun hI => ?_⟩
  rcases (by omega : n = 1 ∨ 1 < n) with rfl | hn1
  · rw [hpm1] at h3
    refine ⟨hpv.1 ▸ (h3 hI).1, hpv.2 ▸ (h3 hI).2, fun hz => absurd ⟨by simpa using hI, ?_⟩ hne⟩
    simpa using hz
  · have := h1 (m + 1) (by omega) (by omega)
    rw [hpm1] at this
    rw [this.1, this.2, hpv.1, hpv.2]
    exact ⟨le_rfl, le_rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- Lemma 4: at a free point two of the three second differences vanish. -/
theorem two_zero (h : Good T I K S u e f g) {p : G} (hp : Free I K S p) :
    (sd u e p = 0 ∧ sd u f p = 0) ∨ (sd u e p = 0 ∧ sd u g p = 0) ∨
      (sd u f p = 0 ∧ sd u g p = 0) := by
  obtain ⟨d, hd, hz⟩ := h.act p hp.1 (by simpa using hp.2 e h.memS.1 0)
  have he := fun z => (h.step hp z).1
  have hf := fun z => (h.rot.step hp z).1
  have hg := fun z => (h.rot.rot.step hp z).1
  have : sd u e p = 0 ∨ sd u f p = 0 ∨ sd u g p = 0 := by
    rcases (h.hS d).1 hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | tauto | (rw [sd_neg] at hz; tauto)
  tauto

/-- Lemma 5, step (i). -/
theorem five_i (h : Good T I K S u e f g) {p : G} (hp : Free I K S p) (hr : Free I K S (p + e))
    (hq : Free I K S (p + e + f)) (h0 : sd u e p = 0) :
    sd u e (p + e) = sd u e p ∧ sd u f (p + e) = sd u f p ∧ sd u g (p + e) = sd u g p := by
  have a := (h.step hp h0).2 hr.1
  by_cases hz : sd u e (p + e) = 0
  · exact ⟨hz.trans h0.symm, a.2.2 hz⟩
  exfalso
  have hpos := lt_of_le_of_ne (h.sd_nonneg hr.1) (Ne.symm hz)
  have hfr : sd u f (p + e) = 0 := by rcases h.two_zero hr with b | b | b <;> tauto
  have b := (h.rot.step hr hfr).2 hq.1
  have hpos' : 0 < sd u e (p + e + f) := hpos.trans_le b.2.1
  have hgq : sd u g (p + e + f) = 0 := by
    rcases h.two_zero hq with c | c | c
    · exact absurd c.1 hpos'.ne'
    · exact c.2
    · exact c.2
  have hpq : p + e + f + g = p := by rw [add_assoc, add_assoc, ← add_assoc e, h.sum, add_zero]
  have c := (h.rot.rot.step hq hgq).2 (by rw [hpq]; exact hp.1)
  rw [hpq] at c
  linarith [c.1]

/-- Lemma 5: the second differences agree at neighbouring free points. -/
theorem five (h : Good T I K S u e f g) {p : G} (hp : Free I K S p)
    (h1 : ∀ d ∈ S, Free I K S (p + d)) (h2 : ∀ d ∈ S, ∀ d' ∈ S, Free I K S (p + d + d')) :
    sd u e (p + e) = sd u e p ∧ sd u f (p + e) = sd u f p ∧ sd u g (p + e) = sd u g p := by
  have me := h.memS; have mf := h.rot.memS; have mg := h.rot.rot.memS
  by_cases hz : sd u e p = 0
  · exact h.five_i hp (h1 e me.1) (h2 e me.1 f mf.1) hz
  by_cases hz' : sd u e (p + e) = 0
  · have := h.neg.five_i (p := p + e) (h1 e me.1) (by simpa using hp)
      (by simpa using h1 _ mf.2) (by rw [sd_neg]; exact hz')
    simp only [sd_neg, add_neg_cancel_right] at this
    exact ⟨this.1.symm, this.2.1.symm, this.2.2.symm⟩
  have hfg : sd u f p = 0 ∧ sd u g p = 0 := by rcases h.two_zero hp with b | b | b <;> tauto
  have a := h.neg.rot.five_i hp (h1 _ mf.2) (h2 _ mf.2 _ mg.2) (by rw [sd_neg]; exact hfg.1)
  simp only [sd_neg] at a
  have e1 : p + -f + -g = p + e := by
    have : -f + -g = e := by rw [h.third]; abel
    rw [add_assoc, this]
  have e2 : p + -f + -g + -f = p + e + -f := by rw [e1]
  have b := h.neg.rot.rot.swap.five_i (h1 _ mf.2) (h2 _ mf.2 _ mg.2)
    (by rw [e2]; exact h2 _ me.1 _ mf.2) (by rw [sd_neg, a.2.1]; exact hfg.2)
  simp only [sd_neg, e1] at b
  exact ⟨b.2.2.trans a.2.2, b.2.1.trans a.1, b.1.trans a.2.1⟩

end Good
end ThreePlanes
