/- Source draft for the tied branches of the k = 3 algebraic core. -/
import RitzK3.CoreOneTied

namespace OMA.S_g_knyazev_argentati_sine.K3

open Matrix
open scoped ComplexOrder

abbrev TiedMat := Matrix (Fin 3) (Fin 3) ℂ
abbrev tiedDiag (d : Fin 3 → ℝ) : TiedMat := diagonal fun i => (d i : ℂ)

theorem tied_diag_herm (d : Fin 3 → ℝ) : (tiedDiag d)ᴴ = tiedDiag d := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [tiedDiag, Matrix.conjTranspose_apply, Complex.star_def]
  · simp [tiedDiag, Matrix.conjTranspose_apply, Complex.star_def, h, Ne.symm h]

theorem tied_signed (D : CoreData) (i : Fin 3) : D.e i = 1 ∨ D.e i = -1 := by
  rw [D.e_eq i]
  split <;> simp

theorem tied_flip_sign (D : CoreData) (i : Fin 3) :
    -D.e i = if D.h i < D.kap i then 1 else -1 := by
  rcases lt_or_gt_of_ne (D.delta_ne i) with h | h
  · rw [D.e_eq i, if_neg (not_lt_of_ge h.le), if_pos h, neg_neg]
  · rw [D.e_eq i, if_pos h, if_neg (not_lt_of_ge h.le)]

theorem tied_trace_neg (A P : TiedMat) :
    ((-A) * P).trace = -((A * P).trace) := by rw [neg_mul, Matrix.trace_neg]

/-- Swap the two Ritz spaces. The multipliers change sign and T becomes its adjoint. -/
noncomputable def core_tied_swap (D : CoreData) : CoreData := by
  let C := tiedDiag D.c
  let G := tiedDiag D.g
  have hC : Cᴴ = C := tied_diag_herm D.c
  have hG : Gᴴ = G := tied_diag_herm D.g
  refine {
    D with
    h := D.kap
    kap := D.h
    e := fun i => -D.e i
    H := D.K
    K := D.H
    M := -D.N
    N := -D.M
    T := D.Tᴴ
    U := D.V
    V := D.U
    U_unitary := D.V_unitary
    V_unitary := D.U_unitary
    H_eq := D.K_eq
    K_eq := D.H_eq
    h_antitone := D.kap_antitone
    kap_antitone := D.h_antitone
    delta_ne := fun i => Ne.symm (D.delta_ne i)
    e_eq := tied_flip_sign D
    mixed := ?_
    M_herm := ?_
    N_herm := ?_
    M_contraction := ?_
    N_contraction := ?_
    M_comm := ?_
    N_comm := ?_
    M_trace := ?_
    N_trace := ?_
    eqX := ?_
    eqY := ?_
    value := ?_
    no_decoupling := ?_ }
  · obtain ⟨i, j, hi, hj⟩ := D.mixed
    exact ⟨j, i, by simp [hj], by simp [hi]⟩
  · change (-D.N)ᴴ = -D.N
    rw [Matrix.conjTranspose_neg, D.N_herm.eq]
  · change (-D.M)ᴴ = -D.M
    rw [Matrix.conjTranspose_neg, D.M_herm.eq]
  · simpa only [neg_mul_neg] using D.N_contraction
  · simpa only [neg_mul_neg] using D.M_contraction
  · simp only [neg_mul, mul_neg, D.N_comm]
  · simp only [neg_mul, mul_neg, D.M_comm]
  · intro t
    rw [tied_trace_neg, D.N_trace t, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      by_cases hi : D.kap i = t <;> simp [hi]
  · intro t
    rw [tied_trace_neg, D.M_trace t, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      by_cases hi : D.h i = t <;> simp [hi]
  · have hy : D.N * D.T = (D.N * D.K + G) * C := D.eqY
    have he := congrArg Matrix.conjTranspose hy
    have hk : D.Kᴴ = D.K := by
      rw [D.K_eq]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        tied_diag_herm, Matrix.mul_assoc]
    simp only [Matrix.conjTranspose_mul, D.N_herm.eq, Matrix.conjTranspose_add,
      hC, hG, hk] at he
    change D.Tᴴ * (-D.N) = C * (D.K * (-D.N) - G)
    simp only [mul_neg]
    rw [he, ← mul_neg]
    congr 1
    abel
  · have hx : D.T * D.M = C * (D.H * D.M - G) := D.eqX
    have he := congrArg Matrix.conjTranspose hx
    have hh : D.Hᴴ = D.H := by
      rw [D.H_eq]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        tied_diag_herm, Matrix.mul_assoc]
    simp only [Matrix.conjTranspose_mul, D.M_herm.eq, Matrix.conjTranspose_sub,
      hC, hG, hh] at he
    change (-D.M) * D.Tᴴ = ((-D.M) * D.H + G) * C
    simp only [neg_mul]
    rw [he, ← neg_mul]
    congr 1
    abel
  · simp only [mul_neg, Matrix.trace_neg]
    linear_combination D.value
  · rintro ⟨i, hi⟩
    apply D.no_decoupling
    refine ⟨i, fun j hj => ?_⟩
    obtain ⟨hk, hh, ht, ht'⟩ := hi j hj
    change (starRingEnd ℂ) (D.T j i) = 0 at ht
    change (starRingEnd ℂ) (D.T i j) = 0 at ht'
    refine ⟨hh, hk, ?_, ?_⟩
    · by_contra hn
      exact (map_ne_zero (starRingEnd ℂ)).mpr hn ht'
    · by_contra hn
      exact (map_ne_zero (starRingEnd ℂ)).mpr hn ht

def tiedRev (i : Fin 3) : Fin 3 :=
  if i = 0 then 2 else if i = 1 then 1 else 0

theorem tied_rev_zero : tiedRev 0 = 2 := by decide
theorem tied_rev_one : tiedRev 1 = 1 := by decide
theorem tied_rev_two : tiedRev 2 = 0 := by decide

theorem tied_rev_invol (i : Fin 3) : tiedRev (tiedRev i) = i := by
  fin_cases i <;> decide

theorem tied_rev_injective : Function.Injective tiedRev := by
  intro i j h
  simpa only [tied_rev_invol] using congrArg tiedRev h

theorem tied_rev_antitone : Antitone tiedRev := by
  intro i j hij
  revert i j
  decide

theorem tied_rev_sum (f : Fin 3 → ℂ) :
    (∑ i, f (tiedRev i)) = ∑ i, f i := by
  simp only [Fin.sum_univ_three, tied_rev_zero, tied_rev_one, tied_rev_two]
  abel

def tiedRevCols (A : TiedMat) : TiedMat := fun i j => A i (tiedRev j)

theorem tied_rev_unitary (A : TiedMat) (hA : Aᴴ * A = 1) :
    (tiedRevCols A)ᴴ * tiedRevCols A = 1 := by
  ext i j
  have h := congrArg (fun B : TiedMat => B (tiedRev i) (tiedRev j)) hA
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    tiedRevCols] at h ⊢
  by_cases hij : i = j
  · subst j
    simpa only [if_true] using h
  · rw [if_neg hij]
    simpa only [if_neg (fun he => hij (tied_rev_injective he))] using h

theorem tied_rev_sandwich (Q : TiedMat) (f : Fin 3 → ℂ) :
    tiedRevCols Q * diagonal (fun i => f (tiedRev i)) * (tiedRevCols Q)ᴴ =
      Q * diagonal f * Qᴴ := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, tiedRevCols]
  exact tied_rev_sum (fun k => Q i k * f k * (starRingEnd ℂ) (Q j k))

/-- Change A to -A and reverse the ordering of each Ritz basis. -/
noncomputable def core_tied_negate (D : CoreData) : CoreData := by
  let C := tiedDiag D.c
  let G := tiedDiag D.g
  have hspec (Q : TiedMat) (d : Fin 3 → ℝ) :
      -(Q * tiedDiag d * Qᴴ) =
        tiedRevCols Q * tiedDiag (fun i => -d (tiedRev i)) * (tiedRevCols Q)ᴴ := by
    simp only [tiedDiag, Complex.ofReal_neg]
    have hs := tied_rev_sandwich Q (fun i => -(d i : ℂ))
    beta_reduce at hs
    have hn : diagonal (fun i => -(d i : ℂ)) = -diagonal (fun i => (d i : ℂ)) :=
      (Matrix.diagonal_neg _).symm
    rw [hs, hn, mul_neg, neg_mul]
  have htrace (A Q : TiedMat) (d : Fin 3 → ℝ)
      (h : ∀ t : ℝ,
        (A * (Q * diagonal (fun i => if d i = t then (1 : ℂ) else 0) * Qᴴ)).trace =
          ∑ i, if d i = t then (D.e i : ℂ) else 0) (t : ℝ) :
      ((-A) * (tiedRevCols Q * diagonal (fun i => if -d (tiedRev i) = t then (1 : ℂ) else 0) *
        (tiedRevCols Q)ᴴ)).trace = ∑ i, if -d (tiedRev i) = t then ((-D.e (tiedRev i) : ℝ) : ℂ) else 0 := by
    have he (x : ℝ) : -x = t ↔ x = -t := by constructor <;> intro hh <;> linarith only [hh]
    simp only [he, Complex.ofReal_neg]
    have hs := tied_rev_sandwich Q (fun i => if d i = -t then (1 : ℂ) else 0)
    beta_reduce at hs
    rw [hs, tied_trace_neg, h (-t), ← Finset.sum_neg_distrib]
    rw [tied_rev_sum (fun i => if d i = -t then -(D.e i : ℂ) else 0)]
    exact Finset.sum_congr rfl fun i _ => by by_cases hi : d i = -t <;> simp [hi]
  refine {
    D with
    h := fun i => -D.h (tiedRev i)
    kap := fun i => -D.kap (tiedRev i)
    e := fun i => -D.e (tiedRev i)
    H := -D.H
    K := -D.K
    M := -D.M
    N := -D.N
    T := -D.T
    U := tiedRevCols D.U
    V := tiedRevCols D.V
    U_unitary := tied_rev_unitary D.U D.U_unitary
    V_unitary := tied_rev_unitary D.V D.V_unitary
    H_eq := ?_
    K_eq := ?_
    h_antitone := fun _ _ hij => neg_le_neg (D.h_antitone (tied_rev_antitone hij))
    kap_antitone := fun _ _ hij => neg_le_neg (D.kap_antitone (tied_rev_antitone hij))
    delta_ne := ?_
    e_eq := ?_
    mixed := ?_
    M_herm := ?_
    N_herm := ?_
    M_contraction := ?_
    N_contraction := ?_
    M_comm := ?_
    N_comm := ?_
    M_trace := htrace D.M D.U D.h D.M_trace
    N_trace := htrace D.N D.V D.kap D.N_trace
    eqX := ?_
    eqY := ?_
    value := ?_
    no_decoupling := ?_ }
  · rw [D.H_eq]
    exact hspec D.U D.h
  · rw [D.K_eq]
    exact hspec D.V D.kap
  · intro i hi
    exact D.delta_ne (tiedRev i) (by linarith only [hi])
  · intro i
    simpa only [neg_lt_neg_iff] using tied_flip_sign D (tiedRev i)
  · obtain ⟨i, j, hi, hj⟩ := D.mixed
    exact ⟨tiedRev j, tiedRev i, by simp [tied_rev_invol, hj], by simp [tied_rev_invol, hi]⟩
  · change (-D.M)ᴴ = -D.M
    rw [Matrix.conjTranspose_neg, D.M_herm.eq]
  · change (-D.N)ᴴ = -D.N
    rw [Matrix.conjTranspose_neg, D.N_herm.eq]
  · simpa only [neg_mul_neg] using D.M_contraction
  · simpa only [neg_mul_neg] using D.N_contraction
  · simpa only [neg_mul_neg] using D.M_comm
  · simpa only [neg_mul_neg] using D.N_comm
  · simpa only [neg_mul_neg] using D.eqX
  · simpa only [neg_mul_neg] using D.eqY
  · simpa only [neg_mul_neg] using D.value
  · intro hs
    apply D.no_decoupling
    simpa only [Matrix.neg_apply, neg_eq_zero] using hs
theorem tied_sandwich_mul (Q A B : TiedMat) (hQ : Q * Qᴴ = 1) :
    (Qᴴ * A * Q) * (Qᴴ * B * Q) = Qᴴ * (A * B) * Q := by
  calc
    _ = Qᴴ * A * (Q * Qᴴ) * B * Q := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hQ, mul_one, Matrix.mul_assoc Qᴴ A B]

theorem tied_hermitian_entry {A : TiedMat} (hA : A.IsHermitian) (i j : Fin 3) :
    (starRingEnd ℂ) (A i j) = A j i :=
  congrArg (fun B : TiedMat => B j i) hA.eq

theorem tied_row_energy (B : TiedMat) (hB : B.IsHermitian)
    (hB0 : (1 - B * B).PosSemidef) (i : Fin 3) :
    (∑ j, Complex.normSq (B i j)) ≤ 1 := by
  have hd := (Complex.le_def.mp (hB0.diag_nonneg (i := i))).1
  have he : (B * B) i i = (∑ j, (Complex.normSq (B i j) : ℂ)) := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [← tied_hermitian_entry hB i j]
    exact Complex.mul_conj (B i j)
  have he' : (B * B) i i = ((∑ j, Complex.normSq (B i j) : ℝ) : ℂ) := by
    push_cast
    exact he
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, he', Complex.zero_re, Complex.sub_re,
    Complex.one_re, Complex.ofReal_re] at hd
  exact sub_nonneg.mp hd

theorem tied_untied_multiplier (Q A : TiedMat) (d e : Fin 3 → ℝ)
    (hQ : Qᴴ * Q = 1) (hA : A.IsHermitian) (hA0 : (1 - A * A).PosSemidef)
    (he : ∀ i, e i = 1 ∨ e i = -1)
    (htie : ∀ i j, d i = d j → e i = e j)
    (htrace : ∀ t : ℝ,
      (A * (Q * diagonal (fun i => if d i = t then (1 : ℂ) else 0) * Qᴴ)).trace =
        ∑ i, if d i = t then (e i : ℂ) else 0) :
    A = Q * tiedDiag e * Qᴴ := by
  let B := Qᴴ * A * Q
  have hQQ : Q * Qᴴ = 1 := mul_eq_one_comm.mp hQ
  have hB : B.IsHermitian := by
    change (Qᴴ * A * Q)ᴴ = Qᴴ * A * Q
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hA.eq,
      Matrix.mul_assoc]
  have hB0 : (1 - B * B).PosSemidef := by
    have hs := hA0.conjTranspose_mul_mul_same Q
    rw [mul_sub, sub_mul, mul_one, hQ, ← tied_sandwich_mul Q A A hQQ] at hs
    exact hs
  have hreal (i : Fin 3) : (↑(B i i).re : ℂ) = B i i :=
    Complex.conj_eq_iff_re.mp (tied_hermitian_entry hB i i)
  have hnorm (i : Fin 3) : Complex.normSq (B i i) = (B i i).re ^ 2 := by
    conv_lhs => rw [← hreal i]
    simp [Complex.normSq_apply, pow_two]
  have hbounds (i : Fin 3) : -1 ≤ (B i i).re ∧ (B i i).re ≤ 1 := by
    have hs : Complex.normSq (B i i) ≤ ∑ j, Complex.normSq (B i j) :=
      Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (B i j)) (Finset.mem_univ i)
    have hsq := hs.trans (tied_row_energy B hB hB0 i)
    rw [hnorm] at hsq
    constructor <;> nlinarith only [hsq, sq_nonneg ((B i i).re + 1), sq_nonneg ((B i i).re - 1)]
  have hsum (t : ℝ) :
      (∑ j, if d j = t then (B j j).re else 0) = ∑ j, if d j = t then e j else 0 := by
    let P : TiedMat := diagonal fun j => if d j = t then 1 else 0
    have ht : (B * P).trace = ∑ j, if d j = t then (e j : ℂ) else 0 := calc
      _ = (Qᴴ * (A * (Q * P))).trace := by simp only [B, Matrix.mul_assoc]
      _ = (A * (Q * P * Qᴴ)).trace := by
        rw [Matrix.trace_mul_comm]
        congr 1
        simp only [Matrix.mul_assoc]
      _ = _ := htrace t
    have ht' := congrArg Complex.re ht
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, P, Complex.re_sum] at ht'
    convert ht' using 1 <;>
      exact Finset.sum_congr rfl (fun j _ => by by_cases hj : d j = t <;> simp [hj])
  have hdiag (i : Fin 3) : (B i i).re = e i := by
    have ht := hsum (d i)
    have zero_of_nonneg (f : Fin 3 → ℝ) (hf : ∀ j ∈ Finset.univ, 0 ≤ f j)
        (hs : ∑ j, f j = 0) : f i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hf).mp hs i (Finset.mem_univ i)
    rcases he i with hi | hi
    · let f : Fin 3 → ℝ := fun j => if d j = d i then e j - (B j j).re else 0
      have hs : ∑ j, f j = 0 := calc
        _ = ∑ j, ((if d j = d i then e j else 0) -
            (if d j = d i then (B j j).re else 0)) :=
          Finset.sum_congr rfl fun j _ => by by_cases hj : d j = d i <;> simp [f, hj]
        _ = 0 := by rw [Finset.sum_sub_distrib, ht, sub_self]
      have hz := zero_of_nonneg f (fun j _ => by
        by_cases hj : d j = d i
        · simpa [f, hj, htie j i hj, hi] using sub_nonneg.mpr (hbounds j).2
        · simp [f, hj]) hs
      exact (sub_eq_zero.mp (by simpa [f] using hz)).symm
    · let f : Fin 3 → ℝ := fun j => if d j = d i then (B j j).re - e j else 0
      have hs : ∑ j, f j = 0 := calc
        _ = ∑ j, ((if d j = d i then (B j j).re else 0) -
            (if d j = d i then e j else 0)) :=
          Finset.sum_congr rfl fun j _ => by by_cases hj : d j = d i <;> simp [f, hj]
        _ = 0 := by rw [Finset.sum_sub_distrib, ht, sub_self]
      have hz := zero_of_nonneg f (fun j _ => by
        by_cases hj : d j = d i
        · simpa [f, hj, htie j i hj, hi] using sub_nonneg.mpr (hbounds j).1
        · simp [f, hj]) hs
      exact sub_eq_zero.mp (by simpa [f] using hz)
  have hBD : B = tiedDiag e := by
    ext i j
    by_cases hij : i = j
    · subst j
      simpa [tiedDiag, hdiag i] using (hreal i).symm
    · have hself : Complex.normSq (B i i) = 1 := by
        rw [hnorm, hdiag]
        rcases he i with h | h <;> rw [h] <;> norm_num
      have hs : (∑ k ∈ Finset.univ.erase i, Complex.normSq (B i k)) + 1 ≤ 1 := calc
        _ = ∑ k, Complex.normSq (B i k) := by
          rw [← Finset.sum_erase_add Finset.univ (fun k => Complex.normSq (B i k))
            (Finset.mem_univ i), hself]
        _ ≤ 1 := tied_row_energy B hB hB0 i
      have hj : Complex.normSq (B i j) ≤ ∑ k ∈ Finset.univ.erase i, Complex.normSq (B i k) :=
        Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (B i k))
          (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
      have hz : Complex.normSq (B i j) = 0 :=
        le_antisymm (by linarith only [hj, hs]) (Complex.normSq_nonneg _)
      simpa [tiedDiag, hij] using Complex.normSq_eq_zero.mp hz
  calc
    A = Q * B * Qᴴ := calc
      A = (Q * Qᴴ) * A * (Q * Qᴴ) := by rw [hQQ, one_mul, mul_one]
      _ = Q * B * Qᴴ := by simp only [B, Matrix.mul_assoc]
    _ = _ := by rw [hBD]


theorem tied_reflection_sq (M : TiedMat) (a : Fin 3 → ℂ)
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
    simp only [map_sum, map_mul, map_neg, tied_hermitian_entry hHerm j] at h
    calc
      _ = ∑ k, M k j * (starRingEnd ℂ) (a k) := Finset.sum_congr rfl fun k _ => mul_comm _ _
      _ = _ := h
  ext i j
  rw [Matrix.mul_apply]
  calc
    _ = M i j - 2 * a i * ∑ k, (starRingEnd ℂ) (a k) * M k j := by
      simpa only [hM i] using reflection_apply a (fun k => M k j) i
    _ = _ := by rw [hcol j, hM, Matrix.one_apply]; ring


theorem tied_H_herm (D : CoreData) : D.H.IsHermitian := by
  change D.Hᴴ = D.H
  rw [D.H_eq]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    tied_diag_herm, Matrix.mul_assoc]

theorem tied_triple_trace (D : CoreData) (hK : CoreTriple D.kap) :
    D.N.trace = ∑ i, (D.e i : ℂ) := by
  have h := D.N_trace (D.kap 0)
  have hk (i : Fin 3) : (D.kap i = D.kap 0) = True := eq_true (hK i)
  have hI : (diagonal fun i => if D.kap i = D.kap 0 then (1 : ℂ) else 0) = (1 : TiedMat) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, Matrix.diagonal_apply, hij, hk j]
  simp only [hk, if_true] at h hI
  rwa [hI, mul_one, mul_eq_one_comm.mp D.V_unitary, mul_one] at h

theorem tied_ritz_reflection (D : CoreData) (p : Fin 3)
    (he : ∀ i, D.e i = if i = p then -1 else 1)
    (hM : D.M = D.U * tiedDiag D.e * D.Uᴴ) :
    let a := fun i => D.U i p
    (∑ i, (starRingEnd ℂ) (a i) * a i = 1) ∧
    (∀ i j, D.M i j = (if i = j then 1 else 0) - 2 * a i * (starRingEnd ℂ) (a j)) ∧
    (∀ i, ∑ j, D.H i j * a j = (D.h p : ℂ) * a i) := by
  let a : Fin 3 → ℂ := fun i => D.U i p
  have hU := D.U_unitary
  have hUU : D.U * D.Uᴴ = 1 := mul_eq_one_comm.mp hU
  refine ⟨?_, ?_, ?_⟩
  · have h := congrArg (fun X : TiedMat => X p p) hU
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
    exact h
  · intro i j
    have huu : (∑ k, D.U i k * (starRingEnd ℂ) (D.U j k)) =
        if i = j then (1 : ℂ) else 0 := by
      have h := congrArg (fun X : TiedMat => X i j) hUU
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
      exact h
    calc
      _ = ∑ k, (D.U i k * (D.e k : ℂ)) * (starRingEnd ℂ) (D.U j k) := by
        rw [hM, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun k _ => by
          simp only [tiedDiag, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
          rfl
      _ = ∑ k, (D.U i k * (starRingEnd ℂ) (D.U j k) -
          if k = p then 2 * a i * (starRingEnd ℂ) (a j) else 0) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : k = p
        · subst k
          simp only [he, if_true, Complex.ofReal_neg, Complex.ofReal_one]
          change _ = D.U i p * (starRingEnd ℂ) (D.U j p) -
            2 * D.U i p * (starRingEnd ℂ) (D.U j p)
          ring
        · simp only [he, if_neg hk, Complex.ofReal_one, mul_one, sub_zero]
      _ = _ := by
        rw [Finset.sum_sub_distrib, huu, Finset.sum_ite_eq' Finset.univ p, if_pos (Finset.mem_univ p)]
  · intro i
    have hHU : D.H * D.U = D.U * tiedDiag D.h := by
      rw [D.H_eq]
      change (D.U * tiedDiag D.h * D.Uᴴ) * D.U = _
      rw [Matrix.mul_assoc (D.U * tiedDiag D.h), hU, mul_one]
    have h := congrArg (fun B : TiedMat => B i p) hHU
    beta_reduce at h
    rw [Matrix.mul_apply, tiedDiag, Matrix.mul_diagonal] at h
    exact h.trans (mul_comm _ _)

theorem tied_signsum (D : CoreData) (p : Fin 3)
    (he : ∀ i, D.e i = if i = p then -1 else 1) :
    ∑ i, (D.e i : ℂ) = 1 := calc
  _ = ∑ i, (1 - if i = p then (2 : ℂ) else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = p <;> simp [he, hi] <;> norm_num
  _ = _ := by fin_cases p <;> norm_num [Finset.sum_sub_distrib, Fin.sum_univ_three]

theorem tied_reflection_trace (D : CoreData) (a : Fin 3 → ℂ)
    (ha : ∑ i, (starRingEnd ℂ) (a i) * a i = 1)
    (hM : ∀ i j, D.M i j = (if i = j then 1 else 0) - 2 * a i * (starRingEnd ℂ) (a j)) :
    D.M.trace = 1 := by
  have hs : ∑ i, a i * (starRingEnd ℂ) (a i) = 1 := by
    simpa only [mul_comm (a _)] using ha
  calc
    _ = (∑ _i : Fin 3, (1 : ℂ)) - 2 * (∑ i, a i * (starRingEnd ℂ) (a i)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      simp only [Matrix.trace, Matrix.diag_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [hM, if_pos rfl]; ring
    _ = _ := by rw [hs]; norm_num [Fin.sum_univ_three]

theorem tied_T_entry (D : CoreData) (hMM : D.M * D.M = 1) (i j : Fin 3) :
    D.T i j = (D.c i : ℂ) * (D.H i j - (D.g i : ℂ) * D.M i j) := by
  let C := tiedDiag D.c
  let G := tiedDiag D.g
  have hT : D.T = C * (D.H - G * D.M) := calc
    _ = (D.T * D.M) * D.M := by rw [Matrix.mul_assoc, hMM, mul_one]
    _ = _ := by
      rw [D.eqX]
      change (C * (D.H * D.M - G)) * D.M = _
      rw [Matrix.mul_assoc, sub_mul, Matrix.mul_assoc D.H, hMM, mul_one]
  have h := congrArg (fun B : TiedMat => B i j) hT
  simpa only [C, G, tiedDiag, Matrix.diagonal_mul, Matrix.sub_apply] using h

theorem tied_zero_K_sym_entry (D : CoreData) (a : Fin 3 → ℂ) (hK : D.K = 0)
    (hMM : D.M * D.M = 1)
    (hM : ∀ i j, D.M i j = (if i = j then 1 else 0) - 2 * a i * (starRingEnd ℂ) (a j))
    (i j : Fin 3) (hij : i ≠ j)
    (hfi : (D.g i : ℂ) * (D.c i : ℂ) ^ 2 = 0)
    (hfj : (D.g j : ℂ) * (D.c j : ℂ) ^ 2 ≠ 0) :
    D.H i j = -2 * a i * (starRingEnd ℂ) (a j) * (D.g j : ℂ) := by
  have hs := core_15B_symmetry D a hK hMM (by
    intro k l hkl
    rw [hM, if_neg hkl, zero_sub]
    ring) i j hij
  dsimp only at hs
  rw [hfi] at hs
  have hz : (D.H i j + 2 * a i * (starRingEnd ℂ) (a j) * (D.g j : ℂ)) *
      ((D.g j : ℂ) * (D.c j : ℂ) ^ 2) = 0 := by linear_combination hs
  have he := (mul_eq_zero.mp hz).resolve_right hfj
  linear_combination he

theorem tied_H_reverse (D : CoreData) (i j : Fin 3) (h : D.H i j = 0) :
    D.H j i = 0 := by
  rw [← tied_hermitian_entry (tied_H_herm D) i j, h, map_zero]

theorem tied_H_rank_rows (D : CoreData) (a : Fin 3 → ℂ)
    (i j : Fin 3) (h : D.H i j = -2 * a i * (starRingEnd ℂ) (a j) * (D.g j : ℂ)) :
    D.H j i = -2 * a j * (starRingEnd ℂ) (a i) * (D.g j : ℂ) := by
  rw [← tied_hermitian_entry (tied_H_herm D) i j, h]
  simp only [map_mul, map_neg, map_ofNat, Complex.conj_conj, Complex.conj_ofReal]
  ring

theorem tied_zero_K_decouple (D : CoreData) (hK : D.K = 0) (hMM : D.M * D.M = 1)
    (i : Fin 3) (hH : ∀ j, j ≠ i → D.H i j = 0)
    (hT : ∀ j, j ≠ i →
      (D.c i : ℂ) * ((D.g i : ℂ) * D.M i j) = 0 ∧
      (D.c j : ℂ) * ((D.g j : ℂ) * D.M j i) = 0) : False := by
  apply D.no_decoupling
  refine ⟨i, fun j hj => ⟨hH j hj, by rw [hK, Matrix.zero_apply], ?_, ?_⟩⟩
  · rw [tied_T_entry D hMM, hH j hj, zero_sub, mul_neg, (hT j hj).1, neg_zero]
  · rw [tied_T_entry D hMM, tied_H_reverse D i j (hH j hj), zero_sub, mul_neg, (hT j hj).2, neg_zero]

theorem tied_zero_K_decouple_zero_a (D : CoreData) (a : Fin 3 → ℂ)
    (hK : D.K = 0) (hMM : D.M * D.M = 1)
    (hM : ∀ i j, D.M i j = (if i = j then 1 else 0) - 2 * a i * (starRingEnd ℂ) (a j))
    (i : Fin 3) (ha : a i = 0) (hH : ∀ j, j ≠ i → D.H i j = 0) : False := by
  apply tied_zero_K_decouple D hK hMM i hH
  intro j hj
  constructor
  · simp [hM, ha, Ne.symm hj]
  · simp [hM, ha, hj]

end OMA.S_g_knyazev_argentati_sine.K3
