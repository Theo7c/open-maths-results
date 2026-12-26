/- Step 15, assembly: from `CoreData` to the normal form, and the six tie shapes. -/
import RitzK3.CoreTiedB
import RitzK3.CoreTiedC

namespace OMA.S_g_knyazev_argentati_sine.K3

open Matrix
open scoped ComplexConjugate ComplexOrder

theorem tied_ritz_col (A Q : TiedMat) (d : Fin 3 → ℝ) (hQ : Qᴴ * Q = 1)
    (hA : A = Q * tiedDiag d * Qᴴ) (p i : Fin 3) :
    A i 0 * Q 0 p + A i 1 * Q 1 p + A i 2 * Q 2 p = (d p : ℂ) * Q i p := by
  have h : A * Q = Q * tiedDiag d := by
    rw [hA, Matrix.mul_assoc (Q * tiedDiag d), hQ, mul_one]
  have e := congrArg (fun B : TiedMat => B i p) h
  beta_reduce at e
  rw [Matrix.mul_apply, tiedDiag, Matrix.mul_diagonal, Fin.sum_univ_three] at e
  rw [e, mul_comm]

theorem tied_col_norm (Q : TiedMat) (hQ : Qᴴ * Q = 1) (p : Fin 3) :
    conj (Q 0 p) * Q 0 p + conj (Q 1 p) * Q 1 p + conj (Q 2 p) * Q 2 p = 1 := by
  have h := congrArg (fun X : TiedMat => X p p) hQ
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Fin.sum_univ_three] at h
  exact h

theorem tied_e_neg (D : CoreData) {i : Fin 3} (h : D.e i = -1) : D.h i < D.kap i := by
  have e := D.e_eq i
  by_cases hk : D.kap i < D.h i
  · rw [if_pos hk, h] at e; norm_num at e
  · exact lt_of_le_of_ne (not_lt.mp hk) (D.delta_ne i)

theorem tied_e_pos (D : CoreData) {i : Fin 3} (h : D.e i = 1) : D.kap i < D.h i := by
  by_contra hk
  have e := D.e_eq i
  rw [if_neg hk, h] at e; norm_num at e

/-- Everything except 15B, from the shape of `K` and the action of `N`. -/
theorem tied_core_normal (D : CoreData) (p : Fin 3) (q : ℝ) (b : Fin 3 → ℂ)
    (he : ∀ i, D.e i = if i = p then -1 else 1) (hu : CoreUntied D.h D.e)
    (hK : ∀ i j, D.K i j = (if i = j then (D.kap p : ℂ) else 0) + q * b i * conj (b j))
    (hNtr : D.N.trace = 1) (hqr : q + (D.kap p - D.h p) ≠ 0)
    (hb : q ≠ 0 → conj (b 0) * b 0 + conj (b 1) * b 1 + conj (b 2) * b 2 = 1)
    (hNb : q ≠ 0 → ∀ i, D.N i 0 * b 0 + D.N i 1 * b 1 + D.N i 2 * b 2 = b i)
    (hlow : q < 0 → ∃ i, D.h i < D.h p) :
    q = 0 ∧ 0 < D.c 0 ∧ ∀ i, D.U i p ≠ 0 := by
  have hM : D.M = D.U * tiedDiag D.e * D.Uᴴ :=
    tied_untied_multiplier D.U D.M D.h D.e D.U_unitary D.M_herm D.M_contraction
      (tied_signed D) hu D.M_trace
  obtain ⟨hs, hMe, -⟩ := tied_ritz_reflection D p he hM
  have hMM := tied_reflection_sq D.M _ D.M_herm hs hMe
  have htr : D.M.trace = D.N.trace := (tied_reflection_trace D _ hs hMe).trans hNtr.symm
  let E := core_oneTie_shift D (D.kap p) htr
  have hEK (i j : Fin 3) : E.K i j = q * b i * conj (b j) := by
    change D.K i j - (diagonal fun _ => (D.kap p : ℂ)) i j = _
    rw [hK, Matrix.diagonal_apply]; ring
  have hr : D.h p < D.kap p := tied_e_neg D (by rw [he, if_pos rfl])
  have hT := tied_T_entry E hMM
  have hHa (k i : Fin 3) := tied_ritz_col E.H E.U E.h E.U_unitary E.H_eq k i
  have hNK (i j : Fin 3) : E.N i 0 * E.K 0 j + E.N i 1 * E.K 1 j + E.N i 2 * E.K 2 j =
      q * b i * conj (b j) := by
    simp only [hEK]
    by_cases hq : q = 0
    · simp [hq]
    · have h : E.N i 0 * b 0 + E.N i 1 * b 1 + E.N i 2 * b 2 = b i := hNb hq i
      linear_combination (q : ℂ) * conj (b j) * h
  let F : TiedData := {
    c := D.c, g := D.g, H := E.H, N := D.N, a := fun i => D.U i p, h := b
    r := D.kap p - D.h p, q := q, Y := E.T
    c0 := D.c_zero, c01 := D.c_01, c12 := D.c_12, g01 := D.g_01, g1 := D.g_1, g2 := D.g_2
    r_pos := sub_pos.mpr hr, qr := hqr
    Hh := tied_hermitian_entry (tied_H_herm E)
    Nh := tied_hermitian_entry D.N_herm
    Yeq := by
      intro i j
      rw [hT]
      change _ = _ * (_ - _ * _)
      rw [← hMe i j]
      rfl
    ha := tied_col_norm D.U D.U_unitary p
    Ha := by
      intro i
      refine (hHa p i).trans ?_
      change ((D.h p - D.kap p : ℝ) : ℂ) * D.U i p = _
      push_cast; ring
    key := by
      intro i j
      have k := congrArg (fun B : TiedMat => B i j) E.eqY
      beta_reduce at k
      rw [Matrix.mul_diagonal, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
        Fin.sum_univ_three, Fin.sum_univ_three, hNK, Matrix.diagonal_apply] at k
      refine k.trans ?_
      by_cases hij : i = j
      · subst hij
        simp only [if_true]
        change _ * (D.c i : ℂ) = _ + (D.c i : ℂ) * (D.g i : ℂ)
        change (_ + (D.g i : ℂ)) * (D.c i : ℂ) = _
        ring
      · simp only [if_neg hij, add_zero]
        change _ * (D.c j : ℂ) = _
        ring
    trN := by
      simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] using hNtr
    val := by
      have v := E.value
      have a1 : (E.H * E.M).trace = E.H 0 0 + E.H 1 1 + E.H 2 2 -
          2 * ((D.h p - D.kap p : ℝ) : ℂ) := by
        have ent (i : Fin 3) : (E.H * E.M) i i = E.H i i -
            2 * ((D.h p - D.kap p : ℝ) : ℂ) * (conj (D.U i p) * D.U i p) := by
          have d := TiedData.delta_sum (E.H i) i 1
          have h1 : E.H i 0 * D.U 0 p + E.H i 1 * D.U 1 p + E.H i 2 * D.U 2 p =
            ((D.h p - D.kap p : ℝ) : ℂ) * D.U i p := hHa p i
          have h2 (k : Fin 3) : E.M k i = (if k = i then 1 else 0) -
            2 * D.U k p * conj (D.U i p) := hMe k i
          rw [Matrix.mul_apply, Fin.sum_univ_three, h2, h2, h2]
          linear_combination d - 2 * conj (D.U i p) * h1
        simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, ent]
        linear_combination -2 * ((D.h p - D.kap p : ℝ) : ℂ) * tied_col_norm D.U D.U_unitary p
      have a2 : (E.K * E.N).trace = q := by
        rw [Matrix.trace_mul_comm]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three, hNK]
        by_cases hq : q = 0
        · simp [hq]
        · linear_combination (q : ℂ) * hb hq
      rw [a1, a2] at v
      change _ = ((2 * (D.g 0 + D.g 1) : ℝ) : ℂ) at v
      push_cast at v ⊢
      linear_combination v
    Ndiag := by
      intro i
      have h1 := tied_row_energy D.N D.N_herm D.N_contraction i
      have h2 : Complex.normSq (D.N i i) ≤ ∑ j, Complex.normSq (D.N i j) :=
        Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (D.N i j)) (Finset.mem_univ i)
      rw [Complex.normSq_apply] at h2
      nlinarith [mul_self_nonneg (D.N i i).im, mul_self_nonneg ((D.N i i).re - 1)]
    hn := hb
    Nfix := hNb
    low := by
      intro hq
      obtain ⟨k, hk⟩ := hlow hq
      refine ⟨D.h k - D.kap p, fun i => D.U i k, by linarith, ?_, fun i => hHa k i⟩
      by_contra hz
      push_neg at hz
      have := tied_col_norm D.U D.U_unitary k
      simp [hz] at this
    nodec := by
      intro i hi
      exact E.no_decoupling ⟨i, fun j hj => ⟨(hi j hj).1, (hEK i j).trans (hi j hj).2.1,
        (hi j hj).2.2.1, (hi j hj).2.2.2⟩⟩ }
  have hc : D.c 0 ≠ 0 := F.case15D
  have hc' : (F.c 0 : ℂ) ≠ 0 := by exact_mod_cast hc
  have ha := F.case15C hc'
  refine ⟨?_, lt_of_le_of_ne D.c_zero (Ne.symm hc), ha⟩
  by_contra hq
  exact F.case15A hc' hq ha

theorem tied_sandwich_entry (Q : TiedMat) (d : Fin 3 → ℂ) (i j : Fin 3) :
    (Q * diagonal d * Qᴴ) i j = ∑ k, Q i k * d k * conj (Q j k) := by
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]; rfl

/-- A double tie of `K` containing the odd index `p`; `s` is the simple index. -/
theorem tied_pair_false (D : CoreData) (p s : Fin 3) (hps : s ≠ p)
    (he : ∀ i, D.e i = if i = p then -1 else 1) (hu : CoreUntied D.h D.e)
    (hk : ∀ i, i ≠ s → D.kap i = D.kap p) (hs : D.kap s ≠ D.kap p)
    (hqr : D.kap s - D.kap p + (D.kap p - D.h p) ≠ 0)
    (hlow : D.kap s - D.kap p < 0 → ∃ i, D.h i < D.h p) : False := by
  let b : Fin 3 → ℂ := fun i => D.V i s
  have hVV : D.V * D.Vᴴ = 1 := mul_eq_one_comm.mp D.V_unitary
  have hb : conj (b 0) * b 0 + conj (b 1) * b 1 + conj (b 2) * b 2 = 1 :=
    tied_col_norm D.V D.V_unitary s
  have hK (i j : Fin 3) : D.K i j = (if i = j then (D.kap p : ℂ) else 0) +
      ((D.kap s - D.kap p : ℝ) : ℂ) * b i * conj (b j) := by
    have h1 : ∑ k, D.V i k * conj (D.V j k) = if i = j then 1 else 0 := by
      have h := congrArg (fun X : TiedMat => X i j) hVV
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
      exact h
    rw [D.K_eq, tied_sandwich_entry]
    calc
      _ = ∑ k, ((D.kap p : ℂ) * (D.V i k * conj (D.V j k)) +
          if k = s then ((D.kap s - D.kap p : ℝ) : ℂ) * b i * conj (b j) else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hks : k = s
        · subst hks; rw [if_pos rfl]; push_cast; ring
        · rw [if_neg hks, hk k hks]; ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1, Finset.sum_ite_eq' Finset.univ s,
          if_pos (Finset.mem_univ s)]
        split_ifs <;> ring
  have iffs (i : Fin 3) : D.kap i = D.kap s ↔ i = s :=
    ⟨fun h => by_contra fun hi => hs (h.symm.trans (hk i hi)), fun h => by rw [h]⟩
  have iffp (i : Fin 3) : D.kap i = D.kap p ↔ i ≠ s :=
    ⟨fun h hi => hs (by rw [← hi, h]), hk i⟩
  have t1 := D.N_trace (D.kap s)
  have t2 := D.N_trace (D.kap p)
  simp only [iffs] at t1
  simp only [iffp] at t2
  have es : D.e s = 1 := by rw [he, if_neg hps]
  rw [Finset.sum_ite_eq' Finset.univ s, if_pos (Finset.mem_univ s), es] at t1
  have hNtr : D.N.trace = 1 := by
    have hsum : (diagonal fun i => if i = s then (1 : ℂ) else 0) +
        (diagonal fun i => if i ≠ s then (1 : ℂ) else 0) = (1 : TiedMat) := by
      rw [Matrix.diagonal_add, ← Matrix.diagonal_one]
      congr 1
      funext i
      by_cases hi : i = s <;> simp [hi]
    have hP : D.V * (diagonal fun i => if i = s then (1 : ℂ) else 0) * D.Vᴴ +
        D.V * (diagonal fun i => if i ≠ s then (1 : ℂ) else 0) * D.Vᴴ = 1 := by
      rw [← add_mul, ← mul_add, hsum, mul_one, hVV]
    have hE := tied_signsum D p he
    calc
      D.N.trace = (D.N * 1).trace := by rw [mul_one]
      _ = ((1 : ℝ) : ℂ) + ∑ i, if i ≠ s then (D.e i : ℂ) else 0 := by
        rw [← hP, mul_add, Matrix.trace_add, t1, t2]
      _ = ∑ i, (D.e i : ℂ) := by
        rw [← es]
        have : ((D.e s : ℝ) : ℂ) = ∑ i, if i = s then (D.e i : ℂ) else 0 := by
          rw [Finset.sum_ite_eq' Finset.univ s, if_pos (Finset.mem_univ s)]
        rw [this, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by by_cases hi : i = s <;> simp [hi]
      _ = 1 := hE
  have hq : D.kap s - D.kap p ≠ 0 := sub_ne_zero.mpr hs
  have hqc : ((D.kap s - D.kap p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq
  -- `b* N b = 1`
  have hbNb : conj (b 0) * (D.N 0 0 * b 0 + D.N 0 1 * b 1 + D.N 0 2 * b 2) +
      conj (b 1) * (D.N 1 0 * b 0 + D.N 1 1 * b 1 + D.N 1 2 * b 2) +
      conj (b 2) * (D.N 2 0 * b 0 + D.N 2 1 * b 1 + D.N 2 2 * b 2) = 1 := by
    have ent (i j : Fin 3) :
        (D.V * (diagonal fun k => if k = s then (1 : ℂ) else 0) * D.Vᴴ) i j =
          b i * conj (b j) := by
      rw [tied_sandwich_entry]
      simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
      rw [Finset.sum_ite_eq' Finset.univ s, if_pos (Finset.mem_univ s)]
    obtain ⟨P, hP⟩ : ∃ P : TiedMat,
        P = D.V * (diagonal fun k => if k = s then (1 : ℂ) else 0) * D.Vᴴ := ⟨_, rfl⟩
    rw [← hP] at t1 ent
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three, ent,
      Complex.ofReal_one] at t1
    linear_combination t1
  have hNb (i : Fin 3) : D.N i 0 * b 0 + D.N i 1 * b 1 + D.N i 2 * b 2 = b i := by
    have comm (j : Fin 3) := congrArg (fun B : TiedMat => B i j) D.N_comm
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hK] at comm
    have d1 (j : Fin 3) := TiedData.delta_sum (D.N i) j (D.kap p)
    have d2 (j : Fin 3) := TiedData.delta_sum (fun k => D.N k j) i (D.kap p)
    beta_reduce at d2
    have flip (k : Fin 3) : (if i = k then (D.kap p : ℂ) else 0) =
        if k = i then (D.kap p : ℂ) else 0 := by simp only [eq_comm]
    simp only [flip] at comm
    apply mul_left_cancel₀ hqc
    linear_combination b 0 * (comm 0 - d1 0 + d2 0) + b 1 * (comm 1 - d1 1 + d2 1) +
      b 2 * (comm 2 - d1 2 + d2 2) -
      ((D.kap s - D.kap p : ℝ) : ℂ) * (D.N i 0 * b 0 + D.N i 1 * b 1 + D.N i 2 * b 2) * hb +
      ((D.kap s - D.kap p : ℝ) : ℂ) * b i * hbNb
  exact hq (tied_core_normal D p _ b he hu hK hNtr hqr (fun _ => hb) (fun _ => hNb) hlow).1

theorem tied_triple_false (D : CoreData) (p : Fin 3)
    (he : ∀ i, D.e i = if i = p then -1 else 1) (hu : CoreUntied D.h D.e)
    (hk : CoreTriple D.kap) : False := by
  have hr : D.h p < D.kap p := tied_e_neg D (by rw [he, if_pos rfl])
  have hK (i j : Fin 3) : D.K i j = (if i = j then (D.kap p : ℂ) else 0) +
      ((0 : ℝ) : ℂ) * (0 : Fin 3 → ℂ) i * conj ((0 : Fin 3 → ℂ) j) := by
    have hd : (diagonal fun i => (D.kap i : ℂ)) = (D.kap p : ℂ) • (1 : TiedMat) := by
      rw [Matrix.smul_one_eq_diagonal]
      congr 1
      funext k
      rw [hk k, hk p]
    rw [D.K_eq, hd, Matrix.mul_smul, mul_one, Matrix.smul_mul,
      mul_eq_one_comm.mp D.V_unitary, Matrix.smul_apply, Matrix.one_apply]
    simp
  have hNtr := (tied_triple_trace D hk).trans (tied_signsum D p he)
  obtain ⟨-, hc, ha⟩ := tied_core_normal D p 0 0 he hu hK hNtr
    (by rw [zero_add]; exact (sub_pos.mpr hr).ne') (fun h => (h rfl).elim)
    (fun h => (h rfl).elim) (fun h => (lt_irrefl _ h).elim)
  exact core_oneTie_15B_of_ritz_form D p hk hc ha he
    (tied_untied_multiplier D.U D.M D.h D.e D.U_unitary D.M_herm D.M_contraction
      (tied_signed D) hu D.M_trace)

theorem tied_norm1 (D : CoreData) (k01 : D.kap 0 = D.kap 1) (k2 : D.kap 2 < D.kap 1)
    (e0 : D.e 0 = 1) (e1 : D.e 1 = -1) (e2 : D.e 2 = 1) (hu : CoreUntied D.h D.e) : False := by
  have h2 := tied_e_pos D e2
  have h21 : D.h 2 ≤ D.h 1 := D.h_antitone (by decide)
  refine tied_pair_false D 1 2 (by decide) ?_ hu ?_ k2.ne (by linarith) (fun _ => ⟨2, ?_⟩)
  · intro i; fin_cases i <;> simp [e0, e1, e2]
  · exact TiedData.all2 k01 rfl
  · refine lt_of_le_of_ne h21 fun h => ?_
    have := hu 2 1 h
    rw [e1, e2] at this; norm_num at this

theorem tied_norm2 (D : CoreData) (k12 : D.kap 1 = D.kap 2) (k0 : D.kap 1 < D.kap 0)
    (e0 : D.e 0 = 1) (e1 : D.e 1 = 1) (e2 : D.e 2 = -1) (hu : CoreUntied D.h D.e) : False := by
  have h2 := tied_e_neg D e2
  refine tied_pair_false D 2 0 (by decide) ?_ hu ?_ (by linarith : D.kap 2 < D.kap 0).ne'
    (by linarith) (fun h => by linarith)
  · intro i; fin_cases i <;> simp [e0, e1, e2]
  · exact TiedData.all0 k12 rfl

theorem tied_norm3 (D : CoreData) (k : CoreTriple D.kap)
    (e0 : D.e 0 = 1) (e1 : D.e 1 = 1) (e2 : D.e 2 = -1) (hu : CoreUntied D.h D.e) : False :=
  tied_triple_false D 2 (by intro i; fin_cases i <;> simp [e0, e1, e2]) hu k

theorem tied_neg_untied (D : CoreData) (hu : CoreUntied D.h D.e) :
    CoreUntied (core_tied_negate D).h (core_tied_negate D).e := by
  intro i j h
  change -D.h (tiedRev i) = -D.h (tiedRev j) at h
  change -D.e (tiedRev i) = -D.e (tiedRev j)
  rw [hu _ _ (neg_injective h)]

theorem tied_neg_kap (D : CoreData) :
    (core_tied_negate D).kap 0 = -D.kap 2 ∧ (core_tied_negate D).kap 1 = -D.kap 1 ∧
      (core_tied_negate D).kap 2 = -D.kap 0 := ⟨rfl, rfl, rfl⟩

theorem tied_neg_e (D : CoreData) :
    (core_tied_negate D).e 0 = -D.e 2 ∧ (core_tied_negate D).e 1 = -D.e 1 ∧
      (core_tied_negate D).e 2 = -D.e 0 := ⟨rfl, rfl, rfl⟩

theorem tied_adjacent (D : CoreData) {i j : Fin 3} (hij : i ≤ j) (hk : D.kap i = D.kap j)
    (hne : D.e i ≠ D.e j) : D.e i = 1 ∧ D.e j = -1 := by
  rcases tied_signed D i with hi | hi <;> rcases tied_signed D j with hj | hj
  · exact (hne (hi.trans hj.symm)).elim
  · exact ⟨hi, hj⟩
  · have := tied_e_neg D hi
    have := tied_e_pos D hj
    have := D.h_antitone hij
    linarith
  · exact (hne (hi.trans hj.symm)).elim

theorem coreKPair01_proved : CoreKPair01 := by
  rintro D ⟨k01, k2⟩ ht hu
  have hne : D.e 0 ≠ D.e 1 := by
    intro h
    apply ht
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact h
      | exact h.symm
      | (exfalso; simp at hij; linarith)
  obtain ⟨e0, e1⟩ := tied_adjacent D (by decide : (0 : Fin 3) ≤ 1) k01 hne
  rcases tied_signed D 2 with e2 | e2
  · exact tied_norm1 D k01 k2 e0 e1 e2 hu
  · obtain ⟨a0, a1, a2⟩ := tied_neg_kap D
    obtain ⟨b0, b1, b2⟩ := tied_neg_e D
    exact tied_norm2 (core_tied_negate D) (by rw [a1, a2, k01]) (by rw [a0, a1]; linarith)
      (by rw [b0, e2, neg_neg]) (by rw [b1, e1, neg_neg]) (by rw [b2, e0]) (tied_neg_untied D hu)

theorem coreKPair12_proved : CoreKPair12 := by
  rintro D ⟨k12, k0⟩ ht hu
  have hne : D.e 1 ≠ D.e 2 := by
    intro h
    apply ht
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact h
      | exact h.symm
      | (exfalso; simp at hij; linarith)
  obtain ⟨e1, e2⟩ := tied_adjacent D (by decide : (1 : Fin 3) ≤ 2) k12 hne
  rcases tied_signed D 0 with e0 | e0
  · exact tied_norm2 D k12 k0 e0 e1 e2 hu
  · obtain ⟨a0, a1, a2⟩ := tied_neg_kap D
    obtain ⟨b0, b1, b2⟩ := tied_neg_e D
    exact tied_norm1 (core_tied_negate D) (by rw [a0, a1, k12]) (by rw [a1, a2]; linarith)
      (by rw [b0, e2, neg_neg]) (by rw [b1, e1]) (by rw [b2, e0, neg_neg]) (tied_neg_untied D hu)

theorem coreKTriple_proved : CoreKTriple := by
  intro D k ht hu
  have k1 := k 1
  have k2 := k 2
  have hne : D.e 0 ≠ D.e 2 := by
    intro h
    have h1 : D.e 0 = D.e 1 := by
      by_contra h1
      obtain ⟨x0, x1⟩ := tied_adjacent D (by decide : (0 : Fin 3) ≤ 1) k1.symm h1
      have hx : D.e 1 ≠ D.e 2 := fun h' => h1 (h.trans h'.symm)
      obtain ⟨y1, -⟩ := tied_adjacent D (by decide : (1 : Fin 3) ≤ 2) (k1.trans k2.symm) hx
      rw [x1] at y1; norm_num at y1
    apply ht
    intro i j _
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact h
      | exact h.symm
      | exact h1
      | exact h1.symm
      | exact h1.symm.trans h
      | exact h.symm.trans h1
  obtain ⟨e0, e2⟩ := tied_adjacent D (by decide : (0 : Fin 3) ≤ 2) k2.symm hne
  rcases tied_signed D 1 with e1 | e1
  · exact tied_norm3 D k e0 e1 e2 hu
  · obtain ⟨b0, b1, b2⟩ := tied_neg_e D
    refine tied_norm3 (core_tied_negate D) (fun i => ?_)
      (by rw [b0, e2, neg_neg]) (by rw [b1, e1, neg_neg]) (by rw [b2, e0]) (tied_neg_untied D hu)
    change -D.kap (tiedRev i) = -D.kap (tiedRev 0)
    rw [k (tiedRev i), k (tiedRev 0)]

theorem tied_untied_neg {d e : Fin 3 → ℝ} : CoreUntied d (fun i => -e i) ↔ CoreUntied d e :=
  ⟨fun h i j hij => neg_injective (h i j hij), fun h i j hij => congrArg Neg.neg (h i j hij)⟩

theorem coreHPair01_proved : CoreHPair01 := fun D h ht hu =>
  coreKPair01_proved (core_tied_swap D) h (fun h' => ht (tied_untied_neg.mp h'))
    (tied_untied_neg.mpr hu)

theorem coreHPair12_proved : CoreHPair12 := fun D h ht hu =>
  coreKPair12_proved (core_tied_swap D) h (fun h' => ht (tied_untied_neg.mp h'))
    (tied_untied_neg.mpr hu)

theorem coreHTriple_proved : CoreHTriple := fun D h ht hu =>
  coreKTriple_proved (core_tied_swap D) h (fun h' => ht (tied_untied_neg.mp h'))
    (tied_untied_neg.mpr hu)

/-- Step 15: the odd value cannot be tied on exactly one side. -/
theorem coreExactlyOneTied_proved : CoreExactlyOneTied :=
  core_exactlyOneTied_of_shapes coreHPair01_proved coreHPair12_proved coreHTriple_proved
    coreKPair01_proved coreKPair12_proved coreKTriple_proved

end OMA.S_g_knyazev_argentati_sine.K3
