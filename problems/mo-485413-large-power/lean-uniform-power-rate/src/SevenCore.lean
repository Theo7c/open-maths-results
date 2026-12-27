/-
Section 7 of `uniform-power-rate.md` for one power `s`, in coordinates where `B Bᵀ` is diagonal, with
every "for large `d`" kept as an explicit numerical hypothesis. Step M9 is the case split
(`some s g_j` of constant size, or a slow set and a fast set); the slow/fast case is `slow_fast_margin`.
-/
import SlowFast

set_option autoImplicit false

namespace B301

open Matrix
open scoped Matrix.Norms.L2Operator

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- The size of `s g_j` from which on `j` counts as fast. -/
noncomputable def Vf : ℝ := 38454272

lemma cayS_ge_exp {g : ℝ} (h0 : 0 ≤ g) (h : g ≤ 1 / 20) : Real.exp (-(3 * g)) ≤ cayS g := by
  rw [cayS_def, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (div_pos (by linarith) (by linarith)),
    inv_div, div_le_iff₀ (by linarith)]
  nlinarith [Real.add_one_le_exp (3 * g)]

lemma cayS_le_exp {g : ℝ} (h0 : 0 ≤ g) (h : g ≤ 1 / 20) : cayS g ≤ Real.exp (-g) :=
  (cayS_le h0 (by linarith)).trans (by linarith [Real.add_one_le_exp (-g)])

/-- **M9, the case of an eigenvalue of size about `1/s`.** -/
lemma mid_case {A : Mat} {g : Fin d → ℝ} (h0 : ∀ i, 0 ≤ g i) (h5 : ∀ i, g i ≤ 5) {s : ℕ}
    {η T V : ℝ} (hη : 0 ≤ η) (hA : TrBd (A ^ s - diagonal fun i => cayS (g i) ^ s) η)
    (hT : 0 < T) (hT1 : T ≤ 1) {j : Fin d} (hj : g j ≤ 1 / 20) (h1 : T ≤ s * g j)
    (h2 : s * g j ≤ V)
    (hN : 2 * d * (2 / 3 : ℝ) ^ s + η * (3 + η) ≤ Real.exp (-(3 * V)) * (T / 2)) :
    frobSq (A ^ s) ≤ (A ^ s).trace := by
  have hab : ∀ i, |cayS (g i)| ≤ 1 := fun i => by
    rw [cayS_def, abs_le]
    have : 0 < 1 + g i := by linarith [h0 i]
    constructor
    · rw [le_div_iff₀ this]; linarith
    · rw [div_le_iff₀ this]; linarith [h0 i]
  have hm := perturbed_diag_margin (w := fun i => cayS (g i) ^ s) zero_le_one hη
    (fun i => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hab i)) hA
  rw [add_sub_cancel] at hm
  have hs := sum_margin_ge (w := fun i => cayS (g i) ^ s) (S := ∅) h0 h5 (s := s)
    (fun i => by simp) (Finset.notMem_empty j)
  set b := cayS (g j) ^ s with hb
  have hp := cayS_pos (h0 j) hj
  have b1 : Real.exp (-(3 * V)) ≤ b := by
    calc _ ≤ Real.exp (-(3 * g j)) ^ s := by
          rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := by rw [hb]; gcongr; exact cayS_ge_exp (h0 j) hj
  have b2 : b ≤ 1 - T / 2 := by
    calc b ≤ Real.exp (-g j) ^ s := by rw [hb]; gcongr; exact cayS_le_exp (h0 j) hj
      _ = Real.exp (-(s * g j)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-T) := Real.exp_le_exp.2 (by linarith)
      _ ≤ (1 + T)⁻¹ := by
          rw [Real.exp_neg]
          exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp T])
      _ ≤ _ := by
          rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
  have b3 : Real.exp (-(3 * V)) * (T / 2) ≤ b * (1 - b) :=
    mul_le_mul b1 (by linarith) (by linarith) ((Real.exp_pos _).le.trans b1)
  have e : b - b ^ 2 = b * (1 - b) := by ring
  rw [e] at hs
  linarith

lemma exp_big {u : ℝ} (h : 12.5 ≤ u) : (1 / 20 : ℝ)⁻¹ ≤ Real.exp u := by
  have h2 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ u by linarith)
  norm_num
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **Section 7, one power, numerical hypotheses explicit.** -/
theorem seven_core {B L : Mat} (h : Adm B L 47) {g : Fin d → ℝ} (hB : B * Bᵀ = diagonal g)
    (h5 : ∀ i, g i ≤ 5) {s : ℕ} {η N₀ J T Gm gm : ℝ} (hη : 0 < η)
    (hT : ∀ n : ℕ, N₀ ≤ n → TrBd (cay B L ^ n - diagonal fun i => cayS (g i) ^ n) η)
    (hs : N₀ ≤ s) (hsV : Vf ≤ s / 20) {i₀ j₀ : Fin d} (hi : s * g i₀ < 10) (hgm : 0 < gm)
    (hi' : gm ≤ g i₀) (hT0 : 0 < T) (hT1 : T ≤ 1) (hj : T ≤ s * g j₀) (hj' : g j₀ ≤ Gm)
    (hcard : ((Finset.univ.filter fun i => g i < g j₀).card : ℝ) ≤ J) (hGm : Gm ≤ 1 / 20)
    (hNG : N₀ * Gm ≤ 1) (hJT : 128 * 47 ^ 2 * (J * T) ≤ 1)
    (hκ : Real.exp 7 * η ≤ 1 / 1000)
    (hN1 : 2 * d * (2 / 3 : ℝ) ^ s + η * (3 + η) ≤ Real.exp (-(3 * Vf)) * (T / 2))
    (hN2 : 2 * d * (2 / 3 : ℝ) ^ s + 2 * Real.exp (-(1 / (80 * (Real.exp 7 * η))))
      ≤ gm / (16 * 47 ^ 2)) :
    frobSq (cay B L ^ s) ≤ (cay B L ^ s).trace := by
  classical
  have hg := g_nonneg hB
  have hV0 : (0 : ℝ) < Vf := by unfold Vf; norm_num
  have hs0 : (0 : ℝ) < s := by linarith
  have hs1 : (1 : ℝ) ≤ s := by unfold Vf at hsV; linarith
  by_cases hmid : ∃ j, T ≤ s * g j ∧ s * g j ≤ Vf
  · obtain ⟨j, h1, h2⟩ := hmid
    refine mid_case hg h5 hη.le (hT s hs) hT0 hT1 (j := j) ?_ h1 h2 hN1
    have : s * g j ≤ s * (1 / 20) := by linarith
    exact le_of_mul_le_mul_left this hs0
  push Not at hmid
  set S : Finset (Fin d) := Finset.univ.filter fun i => s * g i < T with hS
  have memS : ∀ i, i ∈ S ↔ s * g i < T := fun i => by simp [hS]
  have hi0 : i₀ ∈ S := by
    rw [memS]
    by_contra hc
    have := hmid i₀ (not_lt.1 hc)
    unfold Vf at this; linarith
  have hj0 : j₀ ∉ S := by rw [memS]; exact not_lt.2 hj
  obtain ⟨i₁, hi₁, hmin⟩ := Finset.exists_min_image Sᶜ g ⟨j₀, Finset.mem_compl.2 hj0⟩
  rw [Finset.mem_compl] at hi₁
  set G := g i₁ with hG
  have hGj : G ≤ g j₀ := hmin j₀ (Finset.mem_compl.2 hj0)
  have hG20 : G ≤ 1 / 20 := hGj.trans (hj'.trans hGm)
  have hv : Vf < s * G := hmid i₁ (by rw [memS] at hi₁; exact not_lt.1 hi₁)
  have hG0 : 0 < G := by
    by_contra hc
    have : s * G ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0.le (not_lt.1 hc)
    linarith
  -- block length
  set n : ℕ := ⌈1 / G⌉₊ with hn
  have n1 : 1 / G ≤ n := Nat.le_ceil _
  have n2 : (n : ℝ) < 1 / G + 1 := Nat.ceil_lt_add_one (by positivity)
  have hnG : 1 ≤ n * G := by rwa [div_le_iff₀ hG0] at n1
  have hnG2 : n * G ≤ 21 / 20 := by
    have : n * G ≤ (1 / G + 1) * G := by gcongr
    have e : (1 / G + 1) * G = 1 + G := by field_simp
    linarith
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h] at hnG; norm_num at hnG
    · exact h
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  set q := s / n with hq
  have q1 : q * n + s % n = s := by rw [hq, mul_comm]; exact Nat.div_add_mod s n
  have q2 : s % n < n := Nat.mod_lt _ hn0
  have q3 : (s : ℝ) < (q + 1) * n := by
    have : s < (q + 1) * n := by rw [add_mul, one_mul]; omega
    exact_mod_cast this
  have hqv : s * G ≤ (q + 1) * (21 / 20) := by
    calc s * G ≤ ((q + 1) * n) * G := by gcongr
      _ = (q + 1) * (n * G) := by ring
      _ ≤ _ := by gcongr
  have hq4 : 8704 * 47 ^ 2 + 1 ≤ (q : ℝ) := by unfold Vf at hv; linarith
  have hq5 : 1 ≤ q := by exact_mod_cast (by linarith : (1 : ℝ) ≤ q)
  obtain ⟨k, hk⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  have hkq : (q : ℝ) = k + 1 := by rw [hk]; push_cast; ring
  have hkv : ((k + 1 : ℕ) : ℝ) ≤ s * G := by
    rw [← hk]
    have a1 : (q : ℝ) * n ≤ s := by exact_mod_cast (by omega : q * n ≤ s)
    calc (q : ℝ) = q * 1 := (mul_one _).symm
      _ ≤ q * (n * G) := by gcongr
      _ = q * n * G := by ring
      _ ≤ _ := by gcongr
  set n' := n + s % n with hn'
  have hsn : s = n' + k * n := by
    have : q * n = k * n + n := by rw [hk]; ring
    omega
  have hN0 : N₀ ≤ n := by
    refine le_trans ?_ n1
    rw [le_div_iff₀ hG0]
    rcases le_total 0 N₀ with h' | h'
    · exact (mul_le_mul_of_nonneg_left (hGj.trans hj') h').trans hNG
    · exact (mul_nonpos_of_nonpos_of_nonneg h' hG0.le).trans zero_le_one
  have hN0' : N₀ ≤ (n' : ℝ) := hN0.trans (by exact_mod_cast Nat.le_add_right _ _)
  set κ := Real.exp 7 * η with hκd
  have hκ0 : 0 < κ := by positivity
  -- the slow set
  have hsub : S ⊆ Finset.univ.filter fun i => g i < g j₀ := fun i hi => by
    rw [memS] at hi
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    by_contra hc
    have : s * g j₀ ≤ s * g i := mul_le_mul_of_nonneg_left (not_lt.1 hc) hs0.le
    linarith
  have hsσ : s * ∑ i ∈ S, g i ≤ J * T := by
    calc _ = ∑ i ∈ S, s * g i := Finset.mul_sum _ _ _
      _ ≤ ∑ _i ∈ S, T := Finset.sum_le_sum fun i hi => ((memS i).1 hi).le
      _ = S.card * T := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ J * T := by
          gcongr
          exact le_trans (by exact_mod_cast Finset.card_le_card hsub) hcard
  have hσg : gm ≤ s * ∑ i ∈ S, g i := by
    have h1 : g i₀ ≤ ∑ i ∈ S, g i := Finset.single_le_sum (fun j _ => hg j) hi0
    have h2 : 0 ≤ ∑ i ∈ S, g i := Finset.sum_nonneg fun j _ => hg j
    calc gm ≤ 1 * ∑ i ∈ S, g i := by linarith
      _ ≤ _ := by gcongr
  have haG := cayS_pos (hg i₁) hG20
  have hηκ : η ≤ κ * cayS G ^ n' := by
    have h1 : Real.exp (-7) ≤ cayS G ^ n' := by
      calc Real.exp (-7) ≤ Real.exp (-(3 * G)) ^ n' := by
            rw [← Real.exp_nat_mul]
            refine Real.exp_le_exp.2 ?_
            have h2 : (n' : ℝ) ≤ 2 * n := by exact_mod_cast (by omega : n' ≤ 2 * n)
            have h3 : (n' : ℝ) * G ≤ 2 * n * G := by gcongr
            linarith
        _ ≤ _ := by gcongr; exact cayS_ge_exp (hg i₁) hG20
    calc η = κ * Real.exp (-7) := by
          rw [hκd, mul_right_comm, ← Real.exp_add]; norm_num
      _ ≤ _ := by gcongr
  have he7 : 1 ≤ Real.exp 7 := Real.one_le_exp (by norm_num)
  have hηκ' : η ≤ κ := le_mul_of_one_le_left hη.le he7
  set ψ := Real.exp (-(1 / (80 * κ))) with hψ
  have hψ1 : ψ ≤ 1 / 20 := by
    have h1 : (12.5 : ℝ) ≤ 1 / (80 * κ) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    rw [hψ, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    exact exp_big h1
  have hpow : (1 + κ) ^ (k + 1) ≤ Real.exp (κ * (s * G)) := by
    calc _ ≤ Real.exp κ ^ (k + 1) := by gcongr; linarith [Real.add_one_le_exp κ]
      _ = Real.exp ((k + 1 : ℕ) * κ) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by rw [mul_comm κ]; gcongr)
  have hcase : (1 + κ) ^ (k + 1) - 1 ≤ 1 / 20 ∨ ((1 + κ) ^ (k + 1) - 1) * cayS G ^ s ≤ ψ := by
    rcases le_total (κ * (s * G)) (1 / 40) with hc | hc
    · left
      have h1 : Real.exp (κ * (s * G)) ≤ 21 / 20 := by
        have h2 := Real.add_one_le_exp (-(κ * (s * G)))
        have h3 : Real.exp (κ * (s * G)) * Real.exp (-(κ * (s * G))) = 1 := by
          rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos (κ * (s * G))]
      linarith
    · right
      have h1 : cayS G ^ s ≤ Real.exp (-(s * G)) := by
        calc _ ≤ Real.exp (-G) ^ s := by gcongr; exact cayS_le_exp (hg i₁) hG20
          _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
      calc _ ≤ Real.exp (κ * (s * G)) * Real.exp (-(s * G)) := by
            refine mul_le_mul (by linarith) h1 (by positivity) (Real.exp_pos _).le
        _ = Real.exp (κ * (s * G) - s * G) := by rw [← Real.exp_add]; congr 1
        _ ≤ ψ := by
            refine Real.exp_le_exp.2 ?_
            have h2 : 1 / (80 * κ) ≤ s * G / 2 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            have h3 : κ * (s * G) ≤ 1 / 1000 * (s * G) := by gcongr
            have : 0 ≤ s * G := by positivity
            linarith
  have hfin := slow_fast_margin h (by norm_num) hB h5 hi₁
    (fun i hi => hmin i (Finset.mem_compl.2 hi)) hG20 hsn (Nat.le_add_right _ _) (by omega) hnG
    (le_trans (by gcongr) hJT) (by linarith) hη.le (by linarith) hκ0.le hηκ
    (hT n hN0) (hT n' hN0') (Real.exp_pos _).le hψ1 hcase
  have h9 : gm / (16 * 47 ^ 2) ≤ s * (∑ i ∈ S, g i) / (16 * 47 ^ 2) := by gcongr
  linarith

end B301

#print axioms B301.seven_core
