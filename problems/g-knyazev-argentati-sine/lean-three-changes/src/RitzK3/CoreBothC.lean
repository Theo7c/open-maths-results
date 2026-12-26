/- Step 16a, assembly: every both-tied `CoreData` has the normal form of `BothData`
(up to negation), and the k = 3 core is impossible. -/
import RitzK3.CoreBothB
import RitzK3.CoreTiedD

namespace OMA.S_g_knyazev_argentati_sine.K3

open Matrix
open scoped ComplexConjugate ComplexOrder

/-- A double tie at value `t` with simple index `s` of sign `+1`, total sign `1`. -/
theorem both_pair (A Q N : TiedMat) (d e : Fin 3 → ℝ) (t : ℝ) (s : Fin 3)
    (hQ : Qᴴ * Q = 1) (hA : A = Q * tiedDiag d * Qᴴ) (hcomm : N * A = A * N)
    (hk : ∀ i, i ≠ s → d i = t) (hs : d s ≠ t)
    (htr : ∀ t : ℝ,
      (N * (Q * diagonal (fun i => if d i = t then (1 : ℂ) else 0) * Qᴴ)).trace =
        ∑ i, if d i = t then (e i : ℂ) else 0)
    (es : e s = 1) (hE : ∑ i, (e i : ℂ) = 1) :
    N.trace = 1 ∧
    (∀ i j, A i j = (if i = j then (t : ℂ) else 0) +
      ((d s - t : ℝ) : ℂ) * Q i s * conj (Q j s)) ∧
    ∀ i, N i 0 * Q 0 s + N i 1 * Q 1 s + N i 2 * Q 2 s = Q i s := by
  let b : Fin 3 → ℂ := fun i => Q i s
  have hVV : Q * Qᴴ = 1 := mul_eq_one_comm.mp hQ
  have hb : conj (b 0) * b 0 + conj (b 1) * b 1 + conj (b 2) * b 2 = 1 :=
    tied_col_norm Q hQ s
  have hK (i j : Fin 3) : A i j = (if i = j then (t : ℂ) else 0) +
      ((d s - t : ℝ) : ℂ) * b i * conj (b j) := by
    have h1 : ∑ k, Q i k * conj (Q j k) = if i = j then 1 else 0 := by
      have h := congrArg (fun X : TiedMat => X i j) hVV
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
      exact h
    rw [hA, tied_sandwich_entry]
    calc
      _ = ∑ k, ((t : ℂ) * (Q i k * conj (Q j k)) +
          if k = s then ((d s - t : ℝ) : ℂ) * b i * conj (b j) else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hks : k = s
        · subst hks; rw [if_pos rfl]; push_cast; ring
        · rw [if_neg hks, hk k hks]; ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1, Finset.sum_ite_eq' Finset.univ s,
          if_pos (Finset.mem_univ s)]
        split_ifs <;> ring
  have iffs (i : Fin 3) : d i = d s ↔ i = s :=
    ⟨fun h => by_contra fun hi => hs (h.symm.trans (hk i hi)), fun h => by rw [h]⟩
  have iffp (i : Fin 3) : d i = t ↔ i ≠ s :=
    ⟨fun h hi => hs (by rw [← hi, h]), hk i⟩
  have t1 := htr (d s)
  have t2 := htr t
  simp only [iffs] at t1
  simp only [iffp] at t2
  rw [Finset.sum_ite_eq' Finset.univ s, if_pos (Finset.mem_univ s), es] at t1
  have hNtr : N.trace = 1 := by
    have hsum : (diagonal fun i => if i = s then (1 : ℂ) else 0) +
        (diagonal fun i => if i ≠ s then (1 : ℂ) else 0) = (1 : TiedMat) := by
      rw [Matrix.diagonal_add, ← Matrix.diagonal_one]
      congr 1
      funext i
      by_cases hi : i = s <;> simp [hi]
    have hP : Q * (diagonal fun i => if i = s then (1 : ℂ) else 0) * Qᴴ +
        Q * (diagonal fun i => if i ≠ s then (1 : ℂ) else 0) * Qᴴ = 1 := by
      rw [← add_mul, ← mul_add, hsum, mul_one, hVV]
    calc
      N.trace = (N * 1).trace := by rw [mul_one]
      _ = ((1 : ℝ) : ℂ) + ∑ i, if i ≠ s then (e i : ℂ) else 0 := by
        rw [← hP, mul_add, Matrix.trace_add, t1, t2]
      _ = ∑ i, (e i : ℂ) := by
        rw [← es]
        have : ((e s : ℝ) : ℂ) = ∑ i, if i = s then (e i : ℂ) else 0 := by
          rw [Finset.sum_ite_eq' Finset.univ s, if_pos (Finset.mem_univ s)]
        rw [this, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by by_cases hi : i = s <;> simp [hi]
      _ = 1 := hE
  have hq : d s - t ≠ 0 := sub_ne_zero.mpr hs
  have hqc : ((d s - t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq
  -- `b* N b = 1`
  have hbNb : conj (b 0) * (N 0 0 * b 0 + N 0 1 * b 1 + N 0 2 * b 2) +
      conj (b 1) * (N 1 0 * b 0 + N 1 1 * b 1 + N 1 2 * b 2) +
      conj (b 2) * (N 2 0 * b 0 + N 2 1 * b 1 + N 2 2 * b 2) = 1 := by
    have ent (i j : Fin 3) :
        (Q * (diagonal fun k => if k = s then (1 : ℂ) else 0) * Qᴴ) i j =
          b i * conj (b j) := by
      rw [tied_sandwich_entry]
      simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
      rw [Finset.sum_ite_eq' Finset.univ s, if_pos (Finset.mem_univ s)]
    obtain ⟨P, hP⟩ : ∃ P : TiedMat,
        P = Q * (diagonal fun k => if k = s then (1 : ℂ) else 0) * Qᴴ := ⟨_, rfl⟩
    rw [← hP] at t1 ent
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three, ent,
      Complex.ofReal_one] at t1
    linear_combination t1
  have hNb (i : Fin 3) : N i 0 * b 0 + N i 1 * b 1 + N i 2 * b 2 = b i := by
    have comm (j : Fin 3) := congrArg (fun B : TiedMat => B i j) hcomm
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hK] at comm
    have d1 (j : Fin 3) := TiedData.delta_sum (N i) j (t)
    have d2 (j : Fin 3) := TiedData.delta_sum (fun k => N k j) i (t)
    beta_reduce at d2
    have flip (k : Fin 3) : (if i = k then (t : ℂ) else 0) =
        if k = i then (t : ℂ) else 0 := by simp only [eq_comm]
    simp only [flip] at comm
    apply mul_left_cancel₀ hqc
    linear_combination b 0 * (comm 0 - d1 0 + d2 0) + b 1 * (comm 1 - d1 1 + d2 1) +
      b 2 * (comm 2 - d1 2 + d2 2) -
      ((d s - t : ℝ) : ℂ) * (N i 0 * b 0 + N i 1 * b 1 + N i 2 * b 2) * hb +
      ((d s - t : ℝ) : ℂ) * b i * hbNb
  exact ⟨hNtr, hK, hNb⟩

theorem both_normal_false (D : CoreData) (k01 : D.kap 0 = D.kap 1) (k2 : D.kap 2 < D.kap 1)
    (h12 : D.h 1 = D.h 2) (h0 : D.h 1 < D.h 0)
    (e0 : D.e 0 = 1) (e1 : D.e 1 = -1) (e2 : D.e 2 = 1) : False := by
  have hE : ∑ i, (D.e i : ℂ) = 1 := by
    rw [Fin.sum_univ_three, e0, e1, e2]; push_cast; ring
  obtain ⟨trM, hH, Mf⟩ := both_pair D.H D.U D.M D.h D.e (D.h 1) 0 D.U_unitary D.H_eq D.M_comm
    (TiedData.all0 rfl h12.symm) h0.ne' D.M_trace e0 hE
  obtain ⟨trN, hK, Nf⟩ := both_pair D.K D.V D.N D.kap D.e (D.kap 1) 2 D.V_unitary D.K_eq D.N_comm
    (TiedData.all2 k01 rfl) k2.ne D.N_trace e2 hE
  have hr : D.h 1 < D.kap 1 := tied_e_neg D e1
  have hhf := tied_col_norm D.U D.U_unitary 0
  have hhh := tied_col_norm D.V D.V_unitary 2
  let E := core_oneTie_shift D (D.kap 1) (trM.trans trN.symm)
  have EH (i j : Fin 3) : E.H i j = (if i = j then -((D.kap 1 - D.h 1 : ℝ) : ℂ) else 0) +
      ((D.h 0 - D.h 1 : ℝ) : ℂ) * D.U i 0 * conj (D.U j 0) := by
    change D.H i j - (diagonal fun _ => (D.kap 1 : ℂ)) i j = _
    rw [hH, Matrix.diagonal_apply]
    split_ifs <;> push_cast <;> ring
  have EK (i j : Fin 3) : E.K i j =
      -((D.kap 1 - D.kap 2 : ℝ) : ℂ) * D.V i 2 * conj (D.V j 2) := by
    change D.K i j - (diagonal fun _ => (D.kap 1 : ℂ)) i j = _
    rw [hK, Matrix.diagonal_apply]
    split_ifs <;> push_cast <;> ring
  have Mh := tied_hermitian_entry D.M_herm
  have Nh := tied_hermitian_entry D.N_herm
  have HM (i j : Fin 3) : (E.H * E.M) i j = -((D.kap 1 - D.h 1 : ℝ) : ℂ) * D.M i j +
      ((D.h 0 - D.h 1 : ℝ) : ℂ) * D.U i 0 * conj (D.U j 0) := by
    have m := congrArg conj (Mf j)
    simp only [map_add, map_mul, Mh] at m
    have d := TiedData.delta_sum (fun k => D.M k j) i (-((D.kap 1 - D.h 1 : ℝ) : ℂ))
    beta_reduce at d
    have fl (k : Fin 3) : (if i = k then -((D.kap 1 - D.h 1 : ℝ) : ℂ) else 0) =
        if k = i then -((D.kap 1 - D.h 1 : ℝ) : ℂ) else 0 := by simp only [eq_comm]
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [EH, fl]
    change _ * D.M 0 j + _ * D.M 1 j + _ * D.M 2 j = _
    linear_combination d + ((D.h 0 - D.h 1 : ℝ) : ℂ) * D.U i 0 * m
  have NK (i j : Fin 3) : (E.N * E.K) i j =
      -((D.kap 1 - D.kap 2 : ℝ) : ℂ) * D.V i 2 * conj (D.V j 2) := by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [EK]
    change D.N i 0 * _ + D.N i 1 * _ + D.N i 2 * _ = _
    linear_combination -((D.kap 1 - D.kap 2 : ℝ) : ℂ) * conj (D.V j 2) * Nf i
  have trM' : D.M 0 0 + D.M 1 1 + D.M 2 2 = 1 := by
    simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] using trM
  have trN' : D.N 0 0 + D.N 1 1 + D.N 2 2 = 1 := by
    simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] using trN
  let F : BothData := {
    c := D.c, g := D.g, f := fun i => D.U i 0, h := fun i => D.V i 2
    M := D.M, N := D.N, Y := E.T
    r := D.kap 1 - D.h 1, P := D.h 0 - D.h 1, Q := D.kap 1 - D.kap 2
    c0 := D.c_zero, c01 := D.c_01, c12 := D.c_12, g01 := D.g_01, g1 := D.g_1, g2 := D.g_2
    r_pos := sub_pos.mpr hr, P_pos := sub_pos.mpr h0, Q_pos := sub_pos.mpr k2
    val := by
      have v := E.value
      rw [Matrix.trace_mul_comm E.K E.N] at v
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, HM, NK] at v
      change _ = ((2 * (D.g 0 + D.g 1) : ℝ) : ℂ) at v
      have v' : ((D.h 0 - D.h 1 + (D.kap 1 - D.kap 2) - (D.kap 1 - D.h 1) : ℝ) : ℂ) =
          ((2 * (D.g 0 + D.g 1) : ℝ) : ℂ) := by
        rw [← v]
        push_cast
        linear_combination ((D.kap 1 : ℂ) - D.h 1) * trM' - ((D.h 0 : ℂ) - D.h 1) * hhf -
          ((D.kap 1 : ℂ) - D.kap 2) * hhh
      exact_mod_cast v'
    Mh := Mh, Nh := Nh, trM := trM', trN := trN', hf := hhf, hh := hhh, Mf := Mf, Nf := Nf
    eqX := by
      intro i j
      have k := congrArg (fun B : TiedMat => B i j) E.eqX
      beta_reduce at k
      rw [Matrix.diagonal_mul, Matrix.sub_apply, HM, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.diagonal_apply] at k
      refine k.trans ?_
      by_cases hij : i = j
      · subst hij
        simp only [if_true]
        change (D.c i : ℂ) * (_ - (D.g i : ℂ)) = _
        ring
      · simp only [if_neg hij, sub_zero]
        rfl
    eqY := by
      intro i j
      have k := congrArg (fun B : TiedMat => B i j) E.eqY
      beta_reduce at k
      rw [Matrix.mul_diagonal, Matrix.add_apply, NK, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.diagonal_apply] at k
      refine k.trans ?_
      by_cases hij : i = j
      · subst hij
        simp only [if_true]
        change (_ + (D.g i : ℂ)) * (D.c i : ℂ) = _
        ring
      · simp only [if_neg hij, add_zero]
        rfl
    nodec := by
      intro i hi
      refine E.no_decoupling ⟨i, fun j hj => ?_⟩
      obtain ⟨a, b, c, d⟩ := hi j hj
      refine ⟨?_, ?_, c, d⟩
      · rw [EH, if_neg (Ne.symm hj)]
        linear_combination ((D.h 0 - D.h 1 : ℝ) : ℂ) * a
      · rw [EK]
        linear_combination -((D.kap 1 - D.kap 2 : ℝ) : ℂ) * b }
  exact F.impossible

/-- On a tie of `H` with different signs the earlier sign is `-1`. -/
theorem both_adjacent_h (D : CoreData) {i j : Fin 3} (hij : i ≤ j) (hk : D.h i = D.h j)
    (hne : D.e i ≠ D.e j) : D.e i = -1 ∧ D.e j = 1 := by
  rcases tied_signed D i with hi | hi <;> rcases tied_signed D j with hj | hj
  · exact (hne (hi.trans hj.symm)).elim
  · have := tied_e_pos D hi
    have := tied_e_neg D hj
    have := D.kap_antitone hij
    linarith
  · exact ⟨hi, hj⟩
  · exact (hne (hi.trans hj.symm)).elim

theorem both_exists (d e : Fin 3 → ℝ) (h : ¬ CoreUntied d e) :
    ∃ i j, i ≤ j ∧ d i = d j ∧ e i ≠ e j := by
  simp only [CoreUntied, not_forall] at h
  obtain ⟨i, j, hd, he⟩ := h
  rcases le_total i j with hij | hij
  · exact ⟨i, j, hij, hd, he⟩
  · exact ⟨j, i, hij, hd.symm, Ne.symm he⟩

/-- `CoreData` with both spectra tied has the middle pattern: `K` tied exactly on `{0,1}` and
`H` exactly on `{1,2}`, or the image of this under negation. -/
theorem both_shape (D : CoreData) (hh : ¬ CoreUntied D.h D.e) (hk : ¬ CoreUntied D.kap D.e) :
    (D.e 0 = 1 ∧ D.e 1 = -1 ∧ D.e 2 = 1 ∧ D.kap 0 = D.kap 1 ∧ D.h 1 = D.h 2) ∨
    (D.e 0 = -1 ∧ D.e 1 = 1 ∧ D.e 2 = -1 ∧ D.kap 1 = D.kap 2 ∧ D.h 0 = D.h 1) := by
  obtain ⟨i, j, hij, hd, he⟩ := both_exists _ _ hk
  obtain ⟨k, l, hkl, hd', he'⟩ := both_exists _ _ hh
  obtain ⟨a, b⟩ := tied_adjacent D hij hd he
  obtain ⟨a', b'⟩ := both_adjacent_h D hkl hd' he'
  have n : ¬ (1 : ℝ) = -1 := by norm_num
  have n' : ¬ (-1 : ℝ) = 1 := by norm_num
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp_all

theorem coreBothTied_proved : CoreBothTied := by
  intro D hh hk
  rcases both_shape D hh hk with ⟨e0, e1, e2, k, h⟩ | ⟨e0, e1, e2, k, h⟩
  · have a0 := tied_e_pos D e0
    have a1 := tied_e_neg D e1
    have a2 := tied_e_pos D e2
    exact both_normal_false D k (by linarith) h (by linarith) e0 e1 e2
  · have a0 := tied_e_neg D e0
    have a1 := tied_e_pos D e1
    have a2 := tied_e_neg D e2
    obtain ⟨x0, x1, x2⟩ := tied_neg_kap D
    obtain ⟨b0, b1, b2⟩ := tied_neg_e D
    have y0 : (core_tied_negate D).h 0 = -D.h 2 := rfl
    have y1 : (core_tied_negate D).h 1 = -D.h 1 := rfl
    have y2 : (core_tied_negate D).h 2 = -D.h 0 := rfl
    exact both_normal_false (core_tied_negate D) (by rw [x0, x1, k]) (by rw [x1, x2]; linarith)
      (by rw [y1, y2, h]) (by rw [y0, y1]; linarith) (by rw [b0, e2, neg_neg]) (by rw [b1, e1])
      (by rw [b2, e0, neg_neg])

/-- LINK 4: the finite 3 x 3 core is contradictory. -/
theorem coreImpossible_proved : CoreImpossible :=
  core_impossible_of_tied coreExactlyOneTied_proved coreBothTied_proved

end OMA.S_g_knyazev_argentati_sine.K3
