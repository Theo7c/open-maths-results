/- Proof of step 15 of the k = 3 algebraic core. -/
import RitzK3.Core

namespace OMA.S_g_knyazev_argentati_sine.K3

open Matrix
open scoped ComplexOrder

/-- Only the first two ordered Ritz values coincide. -/
def CorePair01 (d : Fin 3 → ℝ) : Prop := d 0 = d 1 ∧ d 2 < d 1

/-- Only the last two ordered Ritz values coincide. -/
def CorePair12 (d : Fin 3 → ℝ) : Prop := d 1 = d 2 ∧ d 1 < d 0

/-- All three ordered Ritz values coincide. -/
def CoreTriple (d : Fin 3 → ℝ) : Prop := ∀ i, d i = d 0

def CoreHPair01 : Prop := ∀ D : CoreData,
  CorePair01 D.h → ¬ CoreUntied D.h D.e → CoreUntied D.kap D.e → False

def CoreHPair12 : Prop := ∀ D : CoreData,
  CorePair12 D.h → ¬ CoreUntied D.h D.e → CoreUntied D.kap D.e → False

def CoreHTriple : Prop := ∀ D : CoreData,
  CoreTriple D.h → ¬ CoreUntied D.h D.e → CoreUntied D.kap D.e → False

def CoreKPair01 : Prop := ∀ D : CoreData,
  CorePair01 D.kap → ¬ CoreUntied D.kap D.e → CoreUntied D.h D.e → False

def CoreKPair12 : Prop := ∀ D : CoreData,
  CorePair12 D.kap → ¬ CoreUntied D.kap D.e → CoreUntied D.h D.e → False

def CoreKTriple : Prop := ∀ D : CoreData,
  CoreTriple D.kap → ¬ CoreUntied D.kap D.e → CoreUntied D.h D.e → False

private theorem core_oneTie_shape (d e : Fin 3 → ℝ) (hd : Antitone d)
    (ht : ¬ CoreUntied d e) : CorePair01 d ∨ CorePair12 d ∨ CoreTriple d := by
  have h01 : d 1 ≤ d 0 := hd (by decide : (0 : Fin 3) ≤ 1)
  have h12 : d 2 ≤ d 1 := hd (by decide : (1 : Fin 3) ≤ 2)
  rcases h01.eq_or_lt with h01 | h01 <;> rcases h12.eq_or_lt with h12 | h12
  · refine Or.inr (Or.inr ?_)
    intro i
    fin_cases i
    · rfl
    · exact h01
    · exact h12.trans h01
  · exact Or.inl ⟨h01.symm, h12⟩
  · exact Or.inr (Or.inl ⟨h12.symm, h01⟩)
  · exfalso
    apply ht
    have h02 := h12.trans h01
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact (h01.ne hij).elim
      | exact (h01.ne hij.symm).elim
      | exact (h12.ne hij).elim
      | exact (h12.ne hij.symm).elim
      | exact (h02.ne hij).elim
      | exact (h02.ne hij.symm).elim

theorem core_exactlyOneTied_of_shapes
    (h01 : CoreHPair01) (h12 : CoreHPair12) (h3 : CoreHTriple)
    (k01 : CoreKPair01) (k12 : CoreKPair12) (k3 : CoreKTriple) :
    CoreExactlyOneTied := by
  intro D h
  rcases h with ⟨hu, kt⟩ | ⟨ht, ku⟩
  · rcases core_oneTie_shape D.kap D.e D.kap_antitone kt with h | h | h
    · exact k01 D h kt hu
    · exact k12 D h kt hu
    · exact k3 D h kt hu
  · rcases core_oneTie_shape D.h D.e D.h_antitone ht with h | h | h
    · exact h01 D h ht ku
    · exact h12 D h ht ku
    · exact h3 D h ht ku

private abbrev OneMat := Matrix (Fin 3) (Fin 3) ℂ
private abbrev oneDiag (d : Fin 3 → ℝ) : OneMat := diagonal fun i => (d i : ℂ)

private theorem core_oneTie_herm_entry {A : OneMat} (hA : A.IsHermitian) (i j : Fin 3) :
    (starRingEnd ℂ) (A i j) = A j i :=
  congrArg (fun B : OneMat => B j i) hA.eq

private theorem core_oneTie_H_herm (D : CoreData) : D.H.IsHermitian := by
  rw [D.H_eq]
  have hd : (oneDiag D.h)ᴴ = oneDiag D.h := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [oneDiag, Matrix.conjTranspose_apply, Complex.star_def]
    · simp [oneDiag, Matrix.conjTranspose_apply, Complex.star_def, h, Ne.symm h]
  change (D.U * oneDiag D.h * D.Uᴴ)ᴴ = _
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hd, Matrix.mul_assoc]

private theorem core_oneTie_reflection_trace (H M : OneMat) (a : Fin 3 → ℂ) (r : ℝ)
    (ha : (∑ i, (starRingEnd ℂ) (a i) * a i) = 1)
    (hM : ∀ i j, M i j = (if i = j then (1 : ℂ) else 0) - 2 * a i * (starRingEnd ℂ) (a j))
    (hHa : ∀ i, ∑ j, H i j * a j = -(r : ℂ) * a i) :
    (H * M).trace = H.trace + 2 * (r : ℂ) := by
  have hd (i : Fin 3) :
      (H * M) i i = H i i + 2 * (r : ℂ) * ((starRingEnd ℂ) (a i) * a i) := by
    rw [Matrix.mul_apply]
    calc
      _ = (∑ j, H i j * (if j = i then (1 : ℂ) else 0)) -
          (∑ j, H i j * a j) * (2 * (starRingEnd ℂ) (a i)) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [hM]; ring
      _ = _ := by
        have hdelta : (∑ j : Fin 3, H i j * (if j = i then (1 : ℂ) else 0)) = H i i := by
          simp [mul_ite]
        rw [hdelta, hHa i]
        ring
  simp only [Matrix.trace, Matrix.diag_apply, hd, Finset.sum_add_distrib, ← Finset.mul_sum,
    ha, mul_one]

private theorem core_oneTie_triple_trace (D : CoreData) (hK : CoreTriple D.kap) :
    D.N.trace = ∑ i, (D.e i : ℂ) := by
  have h := D.N_trace (D.kap 0)
  have hI : diagonal (fun i => if D.kap i = D.kap 0 then (1 : ℂ) else 0) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [hK i]
    · simp [Matrix.one_apply, hij]
  have hK' (i : Fin 3) : (if D.kap i = D.kap 0 then (D.e i : ℂ) else 0) = (D.e i : ℂ) :=
    if_pos (hK i)
  simpa only [hI, hK', mul_one, D.V_unitary, mul_eq_one_comm.mp D.V_unitary] using h

/-- Step 15B in the shifted normalization. The reflection vector and the trace of the
other multiplier are the normalization data from the paper. -/
theorem core_oneTie_15B_normalized (D : CoreData) (a : Fin 3 → ℂ) (r : ℝ)
    (hK : D.K = 0) (hc0 : 0 < D.c 0) (ha0 : ∀ i, a i ≠ 0)
    (ha : (∑ k, (starRingEnd ℂ) (a k) * a k) = 1)
    (hM : ∀ i j, D.M i j =
      (if i = j then (1 : ℂ) else 0) - 2 * a i * (starRingEnd ℂ) (a j))
    (hMM : D.M * D.M = 1)
    (hHa : ∀ i, ∑ j, D.H i j * a j = -(r : ℂ) * a i)
    (hNtr : D.N.trace = 1) : False := by
  let C := oneDiag D.c
  let G := oneDiag D.g
  let B := D.H - G * D.M
  let A : Fin 3 → ℝ := fun i => Complex.normSq (a i)
  let F : Fin 3 → ℝ := fun i => D.g i * D.c i ^ 2
  let S := D.g 0 + D.g 1
  let u := A 0 + A 1
  have hAn (i : Fin 3) : a i * (starRingEnd ℂ) (a i) = (A i : ℂ) :=
    Complex.mul_conj (a i)
  have hAu : (u : ℂ) + (A 2 : ℂ) = 1 := by
    have hs (i : Fin 3) : (starRingEnd ℂ) (a i) * a i = (A i : ℂ) :=
      (mul_comm _ _).trans (hAn i)
    simpa only [u, Complex.ofReal_add, Fin.sum_univ_three, hs] using ha
  have hu : u ≠ 0 := by
    intro h0
    have hp : A 0 = 0 := by
      have h₀ := Complex.normSq_nonneg (a 0)
      have h₁ := Complex.normSq_nonneg (a 1)
      change A 0 + A 1 = 0 at h0
      change 0 ≤ A 0 at h₀
      change 0 ≤ A 1 at h₁
      linarith only [h0, h₀, h₁]
    exact ha0 0 (Complex.normSq_eq_zero.mp hp)
  have hg0 : 0 < D.g 0 := D.g_1.trans D.g_01
  have hc1 := hc0.trans D.c_01
  have hc2 := hc1.trans D.c_12
  have hg0c : (D.g 0 : ℂ) ≠ 0 := by exact_mod_cast hg0.ne'
  have hg1c : (D.g 1 : ℂ) ≠ 0 := by exact_mod_cast D.g_1.ne'
  have hc0c : (D.c 0 : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  have hc1c : (D.c 1 : ℂ) ≠ 0 := by exact_mod_cast hc1.ne'
  have hc2c : (D.c 2 : ℂ) ≠ 0 := by exact_mod_cast hc2.ne'
  have hF2 : F 2 = 0 := by simp [F, D.g_2]
  have hf (i j : Fin 3) (hij : i ≠ j) :
      D.H i j * (↑(F j - F i) : ℂ) +
        2 * a i * (starRingEnd ℂ) (a j) * (↑(D.g j * F j - D.g i * F i) : ℂ) = 0 := by
    have hs := core_15B_symmetry D a hK hMM
      (fun k l hkl => by rw [hM, if_neg hkl]; ring) i j hij
    simpa only [F, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow] using hs
  have hd : F 1 - F 0 ≠ 0 := by
    apply sub_ne_zero.mpr
    have hh := hf 0 1 (by decide)
    have hs : a 0 * (starRingEnd ℂ) (a 1) ≠ 0 :=
      mul_ne_zero (ha0 0) ((map_ne_zero (starRingEnd ℂ)).mpr (ha0 1))
    apply core_15B_weights_ne (D.g 0) (D.g 1) (D.c 0) (D.c 1) _ (D.H 0 1)
      D.g_01 D.g_1 hc0 hs
    dsimp only [F] at hh
    linear_combination hh
  let rho : ℝ := (D.g 1 * F 1 - D.g 0 * F 0) / (F 1 - F 0)
  have hrho : rho * (F 1 - F 0) = D.g 1 * F 1 - D.g 0 * F 0 :=
    div_mul_cancel₀ _ hd
  have h01 : D.H 0 1 = -2 * a 0 * (starRingEnd ℂ) (a 1) * (rho : ℂ) := by
    have hdc : (↑(F 1 - F 0) : ℂ) ≠ 0 := by exact_mod_cast hd
    have hrc : (rho : ℂ) * (↑(F 1 - F 0) : ℂ) =
        (↑(D.g 1 * F 1 - D.g 0 * F 0) : ℂ) := by exact_mod_cast hrho
    apply mul_right_cancel₀ hdc
    linear_combination hf 0 1 (by decide) + 2 * a 0 * (starRingEnd ℂ) (a 1) * hrc
  have hi2 (i : Fin 3) (hi : i ≠ 2) (hg : 0 < D.g i) (hc : 0 < D.c i) :
      D.H i 2 = -2 * a i * (starRingEnd ℂ) (a 2) * (D.g i : ℂ) := by
    have hpos : 0 < F i := mul_pos hg (pow_pos hc 2)
    have hne : (F i : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hs := hf i 2 hi
    simp only [hF2, D.g_2, zero_mul, zero_sub, Complex.ofReal_neg, Complex.ofReal_mul] at hs
    apply mul_right_cancel₀ hne
    linear_combination -hs
  have h02 := hi2 0 (by decide) hg0 hc0
  have h12 := hi2 1 (by decide) D.g_1 hc1
  have Hherm := core_oneTie_H_herm D
  have h10 : D.H 1 0 = -2 * a 1 * (starRingEnd ℂ) (a 0) * (rho : ℂ) := by
    rw [← core_oneTie_herm_entry Hherm 0 1, h01]
    simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_conj]
    ring
  have h20 : D.H 2 0 = -2 * a 2 * (starRingEnd ℂ) (a 0) * (D.g 0 : ℂ) := by
    rw [← core_oneTie_herm_entry Hherm 0 2, h02]
    simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_conj]
    ring
  have h21 : D.H 2 1 = -2 * a 2 * (starRingEnd ℂ) (a 1) * (D.g 1 : ℂ) := by
    rw [← core_oneTie_herm_entry Hherm 1 2, h12]
    simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_conj]
    ring
  have h00 : D.H 0 0 = -(r : ℂ) + 2 * (rho : ℂ) * (A 1 : ℂ) +
      2 * (D.g 0 : ℂ) * (A 2 : ℂ) := by
    apply mul_right_cancel₀ (ha0 0)
    have hh := hHa 0
    simp only [Fin.sum_univ_three, h01, h02] at hh
    linear_combination hh + 2 * a 0 * (rho : ℂ) * hAn 1 + 2 * a 0 * (D.g 0 : ℂ) * hAn 2
  have h11 : D.H 1 1 = -(r : ℂ) + 2 * (rho : ℂ) * (A 0 : ℂ) +
      2 * (D.g 1 : ℂ) * (A 2 : ℂ) := by
    apply mul_right_cancel₀ (ha0 1)
    have hh := hHa 1
    simp only [Fin.sum_univ_three, h10, h12] at hh
    linear_combination hh + 2 * a 1 * (rho : ℂ) * hAn 0 + 2 * a 1 * (D.g 1 : ℂ) * hAn 2
  have h22 : D.H 2 2 = -(r : ℂ) + 2 * ((D.g 0 : ℂ) * (A 0 : ℂ) +
      (D.g 1 : ℂ) * (A 1 : ℂ)) := by
    apply mul_right_cancel₀ (ha0 2)
    have hh := hHa 2
    simp only [Fin.sum_univ_three, h20, h21] at hh
    linear_combination hh + 2 * a 2 * (D.g 0 : ℂ) * hAn 0 + 2 * a 2 * (D.g 1 : ℂ) * hAn 1
  have htr := D.value
  rw [hK, zero_mul, Matrix.trace_zero, sub_zero,
    core_oneTie_reflection_trace D.H D.M a r ha hM hHa] at htr
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_ofNat] at htr
  have hlast : D.H 2 2 = 2 * (u : ℂ) * ((S : ℂ) - (rho : ℂ)) := by
    simp only [u, S, Complex.ofReal_add] at hAu ⊢
    linear_combination htr - h00 - h11 - 2 * ((D.g 0 : ℂ) + (D.g 1 : ℂ)) * hAu
  by_cases hz : D.H 2 2 = 0
  · have htc : (rho : ℂ) * (u : ℂ) + (1 - (u : ℂ)) * (S : ℂ) = (S : ℂ) := by
      linear_combination (hlast - hz) / 2
    have ht : rho * u + (1 - u) * S = S := by exact_mod_cast htc
    have hcs : D.c 1 ^ 2 ≠ D.c 0 ^ 2 := by
      intro he
      have hprod : (D.c 1 - D.c 0) * (D.c 1 + D.c 0) = 0 := by linear_combination he
      exact (mul_ne_zero (sub_ne_zero.mpr D.c_01.ne') (add_pos hc1 hc0).ne') hprod
    exact core_15B_zero_last (D.g 0) (D.g 1) (D.c 0 ^ 2) (D.c 1 ^ 2) rho u
      hg0.ne' D.g_1.ne' hcs hu ht hrho
  have hr : -(r : ℂ) = 2 * (A 0 : ℂ) * ((D.g 1 : ℂ) - (rho : ℂ)) +
      2 * (A 1 : ℂ) * ((D.g 0 : ℂ) - (rho : ℂ)) := by
    simp only [S, u, Complex.ofReal_add] at hlast
    linear_combination hlast - h22
  have hB (i j : Fin 3) : B i j = D.H i j - (D.g i : ℂ) * D.M i j := by
    simp only [B, G, oneDiag, Matrix.sub_apply, Matrix.diagonal_mul]
  have b02 : B 0 2 = 0 := by rw [hB, h02, hM, if_neg (by decide : (0 : Fin 3) ≠ 2)]; ring
  have b12 : B 1 2 = 0 := by rw [hB, h12, hM, if_neg (by decide : (1 : Fin 3) ≠ 2)]; ring
  have b22 : B 2 2 = D.H 2 2 := by simp [hB, D.g_2]
  have hT : D.T = C * B := calc
    _ = (D.T * D.M) * D.M := by rw [Matrix.mul_assoc, hMM, mul_one]
    _ = _ := by
      rw [D.eqX]
      change (C * (D.H * D.M - G)) * D.M = _
      rw [Matrix.mul_assoc, sub_mul, Matrix.mul_assoc D.H, hMM, mul_one]
  have hNT : D.N * (C * B) = G * C := by
    rw [← hT, D.eqY, hK, mul_zero, zero_add]
  have hent (i j : Fin 3) :
      (∑ k, D.N i k * ((D.c k : ℂ) * B k j)) = (G * C) i j := by
    have hh : (D.N * (C * B)) i j = (G * C) i j := by rw [hNT]
    rw [← hh, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by
      simp only [C, oneDiag, Matrix.diagonal_mul]
  have hN2 (i : Fin 3) : D.N i 2 = 0 := by
    have hh := hent i 2
    rw [Matrix.mul_diagonal] at hh
    change _ = G i 2 * (D.c 2 : ℂ) at hh
    have hg : G i 2 = 0 := by
      by_cases hi : i = 2
      · subst i; simp [G, oneDiag, D.g_2]
      · simp [G, oneDiag, hi]
    simp only [hg, Fin.sum_univ_three, b02, b12, b22, mul_zero, zero_mul, zero_add] at hh
    exact (mul_eq_zero.mp hh).resolve_right (mul_ne_zero hc2c hz)
  have htrN : D.N 0 0 + D.N 1 1 = 1 := by
    simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, hN2 2, add_zero] using hNtr
  have b00 : B 0 0 = (D.g 0 : ℂ) + 2 * (A 0 : ℂ) * ((D.g 1 : ℂ) - (rho : ℂ)) := by
    rw [hB, hM, if_pos rfl]
    simp only [u, Complex.ofReal_add] at hAu
    linear_combination h00 + hr + 2 * (D.g 0 : ℂ) * hAu + 2 * (D.g 0 : ℂ) * hAn 0
  have b11 : B 1 1 = (D.g 1 : ℂ) + 2 * (A 1 : ℂ) * ((D.g 0 : ℂ) - (rho : ℂ)) := by
    rw [hB, hM, if_pos rfl]
    simp only [u, Complex.ofReal_add] at hAu
    linear_combination h11 + hr + 2 * (D.g 1 : ℂ) * hAu + 2 * (D.g 1 : ℂ) * hAn 1
  have b01 : B 0 1 = 2 * a 0 * (starRingEnd ℂ) (a 1) * ((D.g 0 : ℂ) - (rho : ℂ)) := by
    rw [hB, hM, if_neg (by decide : (0 : Fin 3) ≠ 1), h01]
    ring
  have b10 : B 1 0 = 2 * a 1 * (starRingEnd ℂ) (a 0) * ((D.g 1 : ℂ) - (rho : ℂ)) := by
    rw [hB, hM, if_neg (by decide : (1 : Fin 3) ≠ 0), h10]
    ring
  have bprod : B 0 1 * B 1 0 = 4 * ((D.g 0 : ℂ) - (rho : ℂ)) *
      ((D.g 1 : ℂ) - (rho : ℂ)) * ((A 0 : ℂ) * (A 1 : ℂ)) := by
    rw [b01, b10]
    calc
      _ = 4 * ((D.g 0 : ℂ) - (rho : ℂ)) * ((D.g 1 : ℂ) - (rho : ℂ)) *
          ((a 0 * (starRingEnd ℂ) (a 0)) * (a 1 * (starRingEnd ℂ) (a 1))) := by ring
      _ = _ := by rw [hAn 0, hAn 1]
  have hdet : B 0 0 * B 1 1 - B 0 1 * B 1 0 =
      (D.g 0 : ℂ) * B 1 1 + (D.g 1 : ℂ) * B 0 0 - (D.g 0 : ℂ) * (D.g 1 : ℂ) := by
    rw [b00, b11, bprod]
    ring
  have eq0 (i j : Fin 3) :
      D.N i 0 * ((D.c 0 : ℂ) * B 0 j) + D.N i 1 * ((D.c 1 : ℂ) * B 1 j) =
        (G * C) i j := by
    simpa only [Fin.sum_univ_three, hN2 i, zero_mul, add_zero] using hent i j
  have q00 := eq0 0 0
  have q01 := eq0 0 1
  have q10 := eq0 1 0
  have q11 := eq0 1 1
  simp [G, C, oneDiag, Matrix.mul_diagonal] at q00 q01 q10 q11
  apply core_15B_det_contradiction (D.c 0) (D.c 1) (D.g 0) (D.g 1)
    (B 0 0) (B 0 1) (B 1 0) (B 1 1) (D.N 0 0) (D.N 0 1) (D.N 1 0) (D.N 1 1)
    hc0c hc1c hg0c hg1c _ _ _ _ htrN hdet
  · linear_combination q00
  · linear_combination q01
  · linear_combination q10
  · linear_combination q11

private theorem core_oneTie_adjoint_eigenvector (A : OneMat) (x : Fin 3 → ℂ) (hA : A.IsHermitian)
    (hx : ∀ i, ∑ j, A i j * x j = x i) (i : Fin 3) :
    (∑ j, (starRingEnd ℂ) (x j) * A j i) = (starRingEnd ℂ) (x i) := by
  have h := congrArg (starRingEnd ℂ) (hx i)
  simp only [map_sum, map_mul, core_oneTie_herm_entry hA i] at h
  calc
    _ = ∑ j, A j i * (starRingEnd ℂ) (x j) := Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ = _ := h

/-- Step 15C with a reflection supported at just one coordinate and a normalized
rank-one tied compression. Here b is a unit vector fixed by N. -/
theorem core_oneTie_15C_single_support (D : CoreData) (a b : Fin 3 → ℂ)
    (r q : ℝ) (p : Fin 3) (hc : D.c p ≠ 0) (hqr : q + r ≠ 0)
    (ha : ∑ i, (starRingEnd ℂ) (a i) * a i = 1)
    (hap : a p ≠ 0) (has : ∀ i, i ≠ p → a i = 0)
    (hb : ∑ i, (starRingEnd ℂ) (b i) * b i = 1)
    (hM : ∀ i j, D.M i j =
      (if i = j then (1 : ℂ) else 0) - 2 * a i * (starRingEnd ℂ) (a j))
    (hMM : D.M * D.M = 1)
    (hHa : ∀ i, ∑ j, D.H i j * a j = -(r : ℂ) * a i)
    (hK : ∀ i j, D.K i j = (q : ℂ) * b i * (starRingEnd ℂ) (b j))
    (hNb : ∀ i, ∑ j, D.N i j * b j = b i) : False := by
  let C := oneDiag D.c
  let G := oneDiag D.g
  have hone (f : Fin 3 → ℂ) : ∑ j, f j * a j = f p * a p :=
    Finset.sum_eq_single p (fun j _ hj => by rw [has j hj, mul_zero])
      (fun hp => (hp (Finset.mem_univ p)).elim)
  have hHp (i : Fin 3) : D.H i p * a p = -(r : ℂ) * a i := by
    rw [← hone]
    exact hHa i
  have hHpp : D.H p p = -(r : ℂ) := mul_right_cancel₀ hap (hHp p)
  have hHz (i : Fin 3) (hi : i ≠ p) : D.H i p = 0 := by
    have h := hHp i
    rw [has i hi, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hap
  have hHz' (i : Fin 3) (hi : i ≠ p) : D.H p i = 0 := by
    rw [← core_oneTie_herm_entry (core_oneTie_H_herm D) i p, hHz i hi, map_zero]
  have hnorm : a p * (starRingEnd ℂ) (a p) = 1 := by
    rw [mul_comm]
    exact (hone (fun i => (starRingEnd ℂ) (a i))).symm.trans ha
  have hMpp : D.M p p = -1 := by
    rw [hM, if_pos rfl]
    linear_combination -2 * hnorm
  have hMz (i : Fin 3) (hi : i ≠ p) : D.M i p = 0 := by
    simp [hM, hi, has i hi]
  have hMz' (i : Fin 3) (hi : i ≠ p) : D.M p i = 0 := by
    simp [hM, hi.symm, has i hi]
  have hT : D.T = C * (D.H - G * D.M) := calc
    _ = (D.T * D.M) * D.M := by rw [Matrix.mul_assoc, hMM, mul_one]
    _ = _ := by
      rw [D.eqX]
      change (C * (D.H * D.M - G)) * D.M = _
      rw [Matrix.mul_assoc, sub_mul, Matrix.mul_assoc D.H, hMM, mul_one]
  have ht (i j : Fin 3) :
      D.T i j = (D.c i : ℂ) * (D.H i j - (D.g i : ℂ) * D.M i j) := by
    have he := congrArg (fun B : OneMat => B i j) hT
    simpa only [C, G, oneDiag, Matrix.diagonal_mul, Matrix.sub_apply] using he
  have ht_diag : D.T p p = (D.c p : ℂ) * (-(r : ℂ) + (D.g p : ℂ)) := by
    rw [ht, hHpp, hMpp]
    ring
  have ht_col (i : Fin 3) (hi : i ≠ p) : D.T i p = 0 := by
    rw [ht, hHz i hi, hMz i hi]
    ring
  have mt (i : Fin 3) : (D.N * D.T) i p = D.N i p * D.T p p := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_single p (fun j _ hj => by rw [ht_col j hj, mul_zero])
      (fun hp => (hp (Finset.mem_univ p)).elim)
  have hNK : D.N * D.K = D.K := by
    ext i j
    rw [Matrix.mul_apply]
    calc
      _ = (∑ k, D.N i k * b k) * ((q : ℂ) * (starRingEnd ℂ) (b j)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by rw [hK]; ring
      _ = _ := by rw [hNb, hK]; ring
  have hNT : D.N * D.T = (D.K + G) * C := by
    rw [D.eqY, hNK]
  have hcol (i : Fin 3) :
      D.N i p * D.T p p = ((q : ℂ) * b i * (starRingEnd ℂ) (b p) + G i p) * (D.c p : ℂ) := by
    have h := congrArg (fun B : OneMat => B i p) hNT
    simpa only [mt, C, oneDiag, Matrix.mul_diagonal, Matrix.add_apply, hK] using h
  have hsum := Finset.sum_congr rfl
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) =>
      congrArg (fun z : ℂ => (starRingEnd ℂ) (b i) * z) (hcol i))
  have hG (i : Fin 3) : G i p = if i = p then (D.g p : ℂ) else 0 := by
    by_cases hi : i = p
    · subst i
      simp [G, oneDiag]
    · simp [G, oneDiag, hi]
  have hsumG : ∑ i, (starRingEnd ℂ) (b i) * G i p =
      (starRingEnd ℂ) (b p) * (D.g p : ℂ) := by
    simp [hG, mul_ite]
  have hlhs :
      (∑ i, (starRingEnd ℂ) (b i) * (D.N i p * D.T p p)) =
        (starRingEnd ℂ) (b p) * D.T p p := by
    rw [← core_oneTie_adjoint_eigenvector D.N b D.N_herm hNb p, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hrhs :
      (∑ i, (starRingEnd ℂ) (b i) *
        (((q : ℂ) * b i * (starRingEnd ℂ) (b p) + G i p) * (D.c p : ℂ))) =
        ((q : ℂ) + (D.g p : ℂ)) * (starRingEnd ℂ) (b p) * (D.c p : ℂ) := calc
    _ = ((∑ i, (starRingEnd ℂ) (b i) * b i) * ((q : ℂ) * (starRingEnd ℂ) (b p)) +
        ∑ i, (starRingEnd ℂ) (b i) * G i p) * (D.c p : ℂ) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [hb, hsumG]; ring
  rw [hlhs, hrhs, ht_diag] at hsum
  have hz : ((q : ℂ) + (r : ℂ)) * (D.c p : ℂ) * (starRingEnd ℂ) (b p) = 0 := by
    linear_combination -hsum
  have hqr' : (q : ℂ) + (r : ℂ) ≠ 0 := by exact_mod_cast hqr
  have hc' : (D.c p : ℂ) ≠ 0 := by exact_mod_cast hc
  have hbzero : (starRingEnd ℂ) (b p) = 0 := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hqr' hc')
  have hbp : b p = 0 := (not_not.mp fun h => (map_ne_zero (starRingEnd ℂ)).mpr h hbzero)
  apply D.no_decoupling
  refine ⟨p, fun i hi => ⟨hHz' i hi, ?_, ?_, ht_col i hi⟩⟩
  · rw [hK, hbp, mul_zero, zero_mul]
  · rw [ht, hHz' i hi, hMz' i hi]
    ring

/-- Shift both Ritz spectra by t. Equal traces of the two multipliers preserve the value
equation. In step 15 the common trace comes from the mixed sign pattern. -/
noncomputable def core_oneTie_shift (D : CoreData) (t : ℝ) (htrace : D.M.trace = D.N.trace) :
    CoreData := by
  let S : OneMat := diagonal fun _ => (t : ℂ)
  let C := oneDiag D.c
  let G := oneDiag D.g
  have hcentral (A : OneMat) : A * S = S * A := by
    ext i j
    simp only [S, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  have hdiag (d : Fin 3 → ℝ) : oneDiag (fun i => d i - t) = oneDiag d - S := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [oneDiag, S]
    · simp [oneDiag, S, h]
  have hS (Q : OneMat) (hQ : Qᴴ * Q = 1) : Q * S * Qᴴ = S := by
    rw [hcentral Q, Matrix.mul_assoc, mul_eq_one_comm.mp hQ, mul_one]
  have htr (A : OneMat) : (S * A).trace = (t : ℂ) * A.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, S, Matrix.diagonal_mul, Finset.mul_sum]
  have hNS : D.N * (C * S) = (D.N * S) * C := by
    rw [hcentral C, Matrix.mul_assoc]
  refine {
    D with
    h := fun i => D.h i - t
    kap := fun i => D.kap i - t
    H := D.H - S
    K := D.K - S
    T := D.T - C * S
    h_antitone := fun _ _ hij => sub_le_sub_right (D.h_antitone hij) t
    kap_antitone := fun _ _ hij => sub_le_sub_right (D.kap_antitone hij) t
    H_eq := ?_
    K_eq := ?_
    delta_ne := ?_
    e_eq := ?_
    M_comm := ?_
    N_comm := ?_
    M_trace := ?_
    N_trace := ?_
    eqX := ?_
    eqY := ?_
    value := ?_
    no_decoupling := ?_ }
  · change D.H - S = D.U * oneDiag (fun i => D.h i - t) * D.Uᴴ
    rw [hdiag, mul_sub, sub_mul, hS D.U D.U_unitary, ← D.H_eq]
  · change D.K - S = D.V * oneDiag (fun i => D.kap i - t) * D.Vᴴ
    rw [hdiag, mul_sub, sub_mul, hS D.V D.V_unitary, ← D.K_eq]
  · intro i hi
    exact D.delta_ne i (by linarith only [hi])
  · intro i
    simpa only [sub_lt_sub_iff_right] using D.e_eq i
  · rw [mul_sub, sub_mul, D.M_comm, hcentral D.M]
  · rw [mul_sub, sub_mul, D.N_comm, hcentral D.N]
  · intro u
    simpa only [sub_eq_iff_eq_add] using D.M_trace (u + t)
  · intro u
    simpa only [sub_eq_iff_eq_add] using D.N_trace (u + t)
  · change (D.T - C * S) * D.M = C * ((D.H - S) * D.M - G)
    rw [sub_mul, D.eqX, Matrix.mul_assoc C S, sub_mul]
    change C * (D.H * D.M - G) - C * (S * D.M) = _
    simp only [mul_sub]
    abel
  · change D.N * (D.T - C * S) = (D.N * (D.K - S) + G) * C
    rw [mul_sub, D.eqY, hNS]
    change (D.N * D.K + G) * C - (D.N * S) * C = _
    simp only [mul_sub, add_mul, sub_mul]
    abel
  · change ((D.H - S) * D.M).trace - ((D.K - S) * D.N).trace = _
    simp only [sub_mul, Matrix.trace_sub, htr, htrace]
    linear_combination D.value
  · intro h
    apply D.no_decoupling
    obtain ⟨i, hi⟩ := h
    refine ⟨i, fun j hj => ?_⟩
    have h' := hi j hj
    change (D.H - S) i j = 0 ∧ (D.K - S) i j = 0 ∧
      (D.T - C * S) i j = 0 ∧ (D.T - C * S) j i = 0 at h'
    simpa [S, C, oneDiag, Matrix.diagonal_mul, hj, hj.symm] using h'

/-- Shifting a triple-tied K spectrum by its constant value gives the zero compression. -/
theorem core_oneTie_shift_triple_K (D : CoreData) (ht : CoreTriple D.kap)
    (htrace : D.M.trace = D.N.trace) :
    (core_oneTie_shift D (D.kap 0) htrace).K = 0 := by
  change D.K - Matrix.diagonal (fun _ => (D.kap 0 : ℂ)) = 0
  have hv : D.V * D.Vᴴ = 1 := mul_eq_one_comm.mp D.V_unitary
  let S : OneMat := diagonal fun _ => (D.kap 0 : ℂ)
  have hc : D.V * S = S * D.V := by
    ext i j
    simp only [S, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  have hk : oneDiag D.kap = S :=
    congrArg Matrix.diagonal (funext fun i => by rw [ht i])
  change D.K - S = 0
  rw [D.K_eq]
  change D.V * oneDiag D.kap * D.Vᴴ - S = 0
  rw [hk, hc, Matrix.mul_assoc, hv, mul_one, sub_self]

private theorem core_oneTie_reflection_sq (M : OneMat) (a : Fin 3 → ℂ)
    (hHerm : M.IsHermitian)
    (ha : ∑ i, (starRingEnd ℂ) (a i) * a i = 1)
    (hM : ∀ i j, M i j =
      (if i = j then (1 : ℂ) else 0) - 2 * a i * (starRingEnd ℂ) (a j)) :
    M * M = 1 := by
  have hMa (i : Fin 3) : ∑ j, M i j * a j = -a i := by
    simp only [hM, reflection_apply, ha]
    ring
  have hcol (j : Fin 3) : ∑ k, (starRingEnd ℂ) (a k) * M k j = -(starRingEnd ℂ) (a j) := by
    have h := congrArg (starRingEnd ℂ) (hMa j)
    simp only [map_sum, map_mul, map_neg, core_oneTie_herm_entry hHerm j] at h
    calc
      _ = ∑ k, M k j * (starRingEnd ℂ) (a k) := Finset.sum_congr rfl fun k _ => mul_comm _ _
      _ = _ := h
  ext i j
  rw [Matrix.mul_apply]
  calc
    _ = M i j - 2 * a i * ∑ k, (starRingEnd ℂ) (a k) * M k j := by
      simpa only [hM i] using reflection_apply a (fun k => M k j) i
    _ = _ := by rw [hcol j, hM, Matrix.one_apply]; ring

/-- Step 15B before the scalar shift, once the simple-side multiplier is written as a
reflection with positive majority sign. No sign condition on the shifted eigenvalue is used. -/
theorem core_oneTie_15B_of_reflection (D : CoreData) (a : Fin 3 → ℂ) (l : ℝ)
    (hK : CoreTriple D.kap) (hc0 : 0 < D.c 0) (ha0 : ∀ i, a i ≠ 0)
    (ha : ∑ i, (starRingEnd ℂ) (a i) * a i = 1)
    (hM : ∀ i j, D.M i j =
      (if i = j then (1 : ℂ) else 0) - 2 * a i * (starRingEnd ℂ) (a j))
    (hHa : ∀ i, ∑ j, D.H i j * a j = (l : ℂ) * a i)
    (he : ∑ i, (D.e i : ℂ) = 1) : False := by
  have hNtr := (core_oneTie_triple_trace D hK).trans he
  have hMtr : D.M.trace = 1 := by
    have hs : ∑ i, a i * (starRingEnd ℂ) (a i) = 1 := by
      calc
        _ = ∑ i, (starRingEnd ℂ) (a i) * a i := Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = _ := ha
    calc
      _ = (∑ _i : Fin 3, (1 : ℂ)) - 2 * (∑ i, a i * (starRingEnd ℂ) (a i)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        simp only [Matrix.trace, Matrix.diag_apply]
        exact Finset.sum_congr rfl fun i _ => by rw [hM, if_pos rfl]; ring
      _ = _ := by rw [hs]; norm_num [Fin.sum_univ_three]
  let t := D.kap 0
  let r := t - l
  have htr := hMtr.trans hNtr.symm
  let E := core_oneTie_shift D t htr
  have hEK : E.K = 0 := core_oneTie_shift_triple_K D hK htr
  have hMM := core_oneTie_reflection_sq D.M a D.M_herm ha hM
  have hEa (i : Fin 3) : ∑ j, E.H i j * a j = -(r : ℂ) * a i := by
    let S : OneMat := diagonal fun _ => (t : ℂ)
    change ∑ j, (D.H - S) i j * a j = _
    have hS : (∑ j, S i j * a j) = (t : ℂ) * a i := by
      simp [S, Matrix.diagonal_apply, ite_mul]
    simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, hS, hHa,
      r, Complex.ofReal_sub]
    ring
  exact core_oneTie_15B_normalized E a r hEK hc0 ha0 ha hM hMM hEa hNtr

/-- Step 15B from the spectral form of the untied multiplier with two positive signs.
The odd Ritz vector is the p-th column of U. -/
theorem core_oneTie_15B_of_ritz_form (D : CoreData) (p : Fin 3)
    (hK : CoreTriple D.kap) (hc0 : 0 < D.c 0) (ha0 : ∀ i, D.U i p ≠ 0)
    (he : ∀ i, D.e i = if i = p then -1 else 1)
    (hM : D.M = D.U * Matrix.diagonal (fun i => (D.e i : ℂ)) * D.Uᴴ) : False := by
  let a : Fin 3 → ℂ := fun i => D.U i p
  have hU := D.U_unitary
  have hUU : D.U * D.Uᴴ = 1 := mul_eq_one_comm.mp hU
  have ha : ∑ i, (starRingEnd ℂ) (a i) * a i = 1 := by
    have h := congrArg (fun X : OneMat => X p p) hU
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
    exact h
  have href (i j : Fin 3) : D.M i j =
    (if i = j then (1 : ℂ) else 0) - 2 * a i * (starRingEnd ℂ) (a j) := by
    have huu : (∑ k, D.U i k * (starRingEnd ℂ) (D.U j k)) =
        if i = j then (1 : ℂ) else 0 := by
      have h := congrArg (fun X : OneMat => X i j) hUU
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
      exact h
    calc
      _ = ∑ k, (D.U i k * (D.e k : ℂ)) * (starRingEnd ℂ) (D.U j k) := by
        rw [hM, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun k _ => by
          simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
          rfl
      _ = ∑ k, (D.U i k * (starRingEnd ℂ) (D.U j k) -
          if k = p then 2 * a i * (starRingEnd ℂ) (a j) else 0) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : k = p
        · subst k
          simp only [he, if_true, Complex.ofReal_neg, Complex.ofReal_one, a]
          ring
        · simp only [he, if_neg hk, Complex.ofReal_one, mul_one, sub_zero]
      _ = _ := by simp [Finset.sum_sub_distrib, huu]
  have hHU : D.H * D.U = D.U * oneDiag D.h := by
    rw [D.H_eq]
    change (D.U * oneDiag D.h * D.Uᴴ) * D.U = _
    rw [Matrix.mul_assoc (D.U * oneDiag D.h), hU, mul_one]
  have hHa (i : Fin 3) : ∑ j, D.H i j * a j = (D.h p : ℂ) * a i := by
    have h : (D.H * D.U) i p = (D.U * oneDiag D.h) i p := by rw [hHU]
    simp only [oneDiag, Matrix.mul_diagonal] at h
    rw [Matrix.mul_apply] at h
    rw [mul_comm (D.h p : ℂ) (a i)]
    exact h
  have hsignsum : ∑ i, (D.e i : ℂ) = 1 := calc
    _ = ∑ i, (1 - if i = p then (2 : ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = p <;> simp [he, hi] <;> norm_num
    _ = _ := by fin_cases p <;> norm_num [Finset.sum_sub_distrib, Fin.sum_univ_three]
  exact core_oneTie_15B_of_reflection D a (D.h p) hK hc0 ha0 ha href hHa hsignsum

end OMA.S_g_knyazev_argentati_sine.K3