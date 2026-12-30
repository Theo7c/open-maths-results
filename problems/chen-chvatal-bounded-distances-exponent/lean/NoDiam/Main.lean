import CCExt.NonVacuous
import NoDiam.Statement
import NoDiam.Core

/-! # The theorem and its consequences -/

open Finset

namespace NoDiam

open CCExt

universe u

/-- The theorem before taking roots: `n^6 ≤ 10^10 k 3^(6k) v^11` whenever `v ≥ k` and `v^2`
bounds the number of lines. -/
lemma key_bound {k : ℕ} (hk : 1 ≤ k) (V : Type u) [MetricSpace V] [Fintype V]
    (hn : 2 * k * 3 ^ k ≤ Fintype.card V) (hdist : (distances V).ncard ≤ k) {v : ℝ}
    (hv : (k : ℝ) ≤ v) (hm : ((lines V).ncard : ℝ) ≤ v ^ 2) :
    (Fintype.card V : ℝ) ^ 6 ≤ 10 ^ 10 * k * (3 ^ k) ^ 6 * v ^ 11 := by
  classical
  have hfin : (distances V).Finite := by
    refine (Set.finite_range fun e : V × V => dist e.1 e.2).subset ?_
    rintro d ⟨a, b, _, rfl⟩; exact ⟨(a, b), rfl⟩
  set D := hfin.toFinset with hDdef
  have hDk : D.card ≤ k := by rwa [hDdef, ← Set.ncard_eq_toFinset_card _ hfin]
  have hD : ∀ a b : V, a ≠ b → dist a b ∈ D := fun a b hab =>
    hfin.mem_toFinset.2 ⟨a, b, hab, rfl⟩
  have hDpos : ∀ e ∈ D, 0 < e := by
    intro e he
    obtain ⟨a, b, hab, rfl⟩ := hfin.mem_toFinset.1 he
    exact dist_pos.2 hab
  have h3 : 0 < 3 ^ k := by positivity
  have hn1 : 0 < Fintype.card V := lt_of_lt_of_le (by positivity) hn
  have hne : (univ : Finset V).Nonempty := card_pos.1 (by rwa [card_univ])
  -- a radius above all distances
  set d : ℝ := ∑ e ∈ D, e + 1 with hd
  have hsum0 : 0 ≤ ∑ e ∈ D, e := sum_nonneg fun e he => (hDpos e he).le
  have hlt : ∀ e ∈ D, e < d := by
    intro e he
    have := single_le_sum (f := fun e : ℝ => e) (fun e he => (hDpos e he).le) he
    linarith
  obtain ⟨X, e, he, hX, hhalf, hXc⟩ := descent hDpos hD _ univ d hne (by linarith)
    (by
      intro a _ b _
      by_cases hab : a = b
      · subst hab; rw [dist_self]; linarith
      · have := hlt _ (hD a b hab); linarith) rfl
  have hcore := core hD hk hDk hv hm he hX hhalf
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hr : (D.filter (· < d)).card ≤ j + 1 := (card_filter_le _ _).trans hDk
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hn' : 2 * ((j + 1 : ℕ) : ℝ) * 3 ^ (j + 1) ≤ n := by rw [hndef]; exact_mod_cast hn
  have hXn : n / 3 ^ (j + 1) ≤ X.card := by
    refine le_trans ?_ hXc
    rw [card_univ, ← hndef]
    have h1 : n / h (j + 1) ≤ n / h (D.filter (· < d)).card :=
      div_le_div_of_nonneg_left hn0 (h_pos _) (h_mono_succ j hr)
    have h2 : (((D.filter (· < d)).card : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hr
    have h4 : n / h (j + 1) = 3 / 2 * (n / 3 ^ (j + 1)) := by
      simp only [h]; rw [pow_succ]; field_simp
    have h5 : 2 * ((j + 1 : ℕ) : ℝ) ≤ n / 3 ^ (j + 1) := by
      rw [le_div_iff₀ (by positivity)]; exact hn'
    linarith
  have hnX : n ≤ 3 ^ (j + 1) * X.card := by
    rw [div_le_iff₀ (by positivity)] at hXn; linarith
  calc n ^ 6 ≤ (3 ^ (j + 1) * (X.card : ℝ)) ^ 6 := pow_le_pow_left₀ hn0 hnX 6
    _ = (3 ^ (j + 1)) ^ 6 * (X.card : ℝ) ^ 6 := by ring
    _ ≤ (3 ^ (j + 1)) ^ 6 * (10 ^ 10 * ((j + 1 : ℕ) : ℝ) * v ^ 11) := by gcongr
    _ = _ := by ring

/-- CC-NODIAM, exactly as stated in `Statement.lean`. -/
theorem main : MainStatement.{u} := by
  intro k hk V _ _ hn hdist
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  set M : ℝ := max ((lines V).ncard : ℝ) ((k : ℝ) ^ 2) with hM
  have hM0 : 0 ≤ M := (sq_nonneg _).trans (le_max_right _ _)
  have hsq : (Real.sqrt M) ^ 2 = M := Real.sq_sqrt hM0
  have hv0 : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
  have hkey := key_bound hk V hn hdist (v := Real.sqrt M)
    (Real.le_sqrt_of_sq_le (le_max_right _ _)) (by rw [hsq]; exact le_max_left _ _)
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  rw [div_le_iff₀ (by positivity)]
  have e1 : n ^ (12 / 11 : ℝ) = (n ^ 6) ^ (2 / 11 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
  have e2 : (Real.sqrt M ^ 11) ^ (2 / 11 : ℝ) = M := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv0]
    norm_num
    exact hsq
  have e3 : (((3 : ℝ) ^ k) ^ 6) ^ (2 / 11 : ℝ) = (3 : ℝ) ^ (12 * (k : ℝ) / 11) := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  have e4 : ((10 : ℝ) ^ 10) ^ (2 / 11 : ℝ) ≤ 67 := by
    have h1 : ((10 : ℝ) ^ 10) ^ (2 / 11 : ℝ) = ((10 : ℝ) ^ 20) ^ (1 / 11 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have h2 : (67 : ℝ) = ((67 : ℝ) ^ 11) ^ (1 / 11 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h1, h2]
    exact Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
  calc n ^ (12 / 11 : ℝ) = (n ^ 6) ^ (2 / 11 : ℝ) := e1
    _ ≤ (10 ^ 10 * k * (3 ^ k) ^ 6 * Real.sqrt M ^ 11) ^ (2 / 11 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hkey (by norm_num)
    _ = ((10 : ℝ) ^ 10) ^ (2 / 11 : ℝ) * (k : ℝ) ^ (2 / 11 : ℝ) *
          (3 : ℝ) ^ (12 * (k : ℝ) / 11) * M := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
          (by positivity), Real.mul_rpow (by positivity) (by positivity), e2, e3]
    _ ≤ 67 * (k : ℝ) ^ (2 / 11 : ℝ) * (3 : ℝ) ^ (12 * (k : ℝ) / 11) * M := by gcongr
    _ = _ := by ring

/-- Consequence (a). -/
theorem consequence_a : ConsequenceA.{u} := by
  intro k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hc : 0 < c k := by unfold c; positivity
  refine ⟨hc, max (2 * k * 3 ^ k) (⌈(k : ℝ) ^ 2 / c k⌉₊ + 1), ?_⟩
  intro V _ _ hn hdist
  have h1 := main.{u} k hk V ((le_max_left _ _).trans hn) hdist
  have h2 : (⌈(k : ℝ) ^ 2 / c k⌉₊ : ℝ) + 1 ≤ Fintype.card V := by
    exact_mod_cast (le_max_right _ _).trans hn
  have h3 : (k : ℝ) ^ 2 / c k < Fintype.card V :=
    lt_of_le_of_lt (Nat.le_ceil _) (by linarith)
  rw [div_lt_iff₀ hc] at h3
  have hn1 : (1 : ℝ) ≤ Fintype.card V := by
    have : (0 : ℝ) ≤ (⌈(k : ℝ) ^ 2 / c k⌉₊ : ℝ) := Nat.cast_nonneg _
    linarith
  have h4 : (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) ^ (12 / 11 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 : ℝ) ≤ 12 / 11)
  have h5 : c k * (Fintype.card V : ℝ) ^ (12 / 11 : ℝ) ≤
      max ((lines V).ncard : ℝ) ((k : ℝ) ^ 2) := by
    refine le_of_eq_of_le ?_ h1
    unfold c; ring
  rcases le_max_iff.1 h5 with h | h
  · exact h
  · have := mul_le_mul_of_nonneg_left h4 hc.le
    linarith

/-- Consequence (b). -/
theorem consequence_b : ConsequenceB.{u} := by
  intro k hk V _ _ hn hdist
  by_contra hcon
  push Not at hcon
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h3k : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have hn2 : 2 * k * 3 ^ k ≤ Fintype.card V := by
    refine le_trans ?_ hn
    have a1 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
    have a2 : 3 ^ k ≤ 3 ^ (12 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) a1) a2
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  have hn' : 67 ^ 11 * (k : ℝ) ^ 2 * 3 ^ (12 * k) ≤ n := by rw [hndef]; exact_mod_cast hn
  have hL : (1 : ℝ) ≤ 3 ^ (12 * k) := one_le_pow₀ (by norm_num)
  have hkn : (k : ℝ) ^ 2 ≤ n := by
    refine le_trans ?_ hn'
    have : (k : ℝ) ^ 2 * 1 ≤ (k : ℝ) ^ 2 * (67 ^ 11 * 3 ^ (12 * k)) := by
      gcongr; linarith
    linarith
  have hnpos : 0 < n := lt_of_lt_of_le (by positivity) hkn
  have hsq : (Real.sqrt n) ^ 2 = n := Real.sq_sqrt hnpos.le
  have hv0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have hkey := key_bound hk V hn2 hdist (v := Real.sqrt n) (Real.le_sqrt_of_sq_le hkn)
    (by rw [hsq, hndef]; exact_mod_cast hcon)
  rw [← hndef] at hkey
  set v := Real.sqrt n with hv
  have h1 : v ^ 11 * v ≤ v ^ 11 * (10 ^ 10 * k * (3 ^ k) ^ 6) := by
    calc v ^ 11 * v = (v ^ 2) ^ 6 := by ring
      _ = n ^ 6 := by rw [hsq]
      _ ≤ _ := hkey
      _ = _ := by ring
  have h2 := le_of_mul_le_mul_left h1 (by positivity)
  have h3 : n ≤ 10 ^ 20 * (k : ℝ) ^ 2 * 3 ^ (12 * k) := by
    calc n = v ^ 2 := hsq.symm
      _ ≤ (10 ^ 10 * k * (3 ^ k) ^ 6) ^ 2 := pow_le_pow_left₀ hv0.le h2 2
      _ = 10 ^ 20 * (k : ℝ) ^ 2 * (3 ^ k) ^ 12 := by ring
      _ = _ := by rw [← pow_mul, mul_comm k 12]
  have h4 : 0 < (k : ℝ) ^ 2 * 3 ^ (12 * k) := by positivity
  have h5 : (10 : ℝ) ^ 20 < 67 ^ 11 := by norm_num
  nlinarith

/-- The hypotheses can be met at every size. -/
theorem nonvacuity : NonVacuity := by
  intro k N hk
  have h3 : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have h4 : k * 1 ≤ k * 3 ^ k := Nat.mul_le_mul_left _ h3
  obtain ⟨V, i1, i2, h1, h2⟩ := nonvacuous k (N + 2 * k * 3 ^ k) hk (by nlinarith)
  exact ⟨V, i1, i2, by omega, by omega, h2⟩

end NoDiam
