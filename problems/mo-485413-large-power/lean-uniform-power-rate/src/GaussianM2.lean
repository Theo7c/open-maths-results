/-
Step M2 (`uniform-power-rate.md`, section 2, G3, second half): in the eigenbasis of `W`,
`max_ij |T_ij| ≤ C √(log d/d)`, `T = Δ - 1 + S`, outside probability `10/d²`;
and the weighted Frobenius bound with which section 5 (step M7) uses it.
-/
import EntryTail
import PowerDiff

set_option autoImplicit false

namespace B301

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ENNReal

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- **(G3), entries**: in every orthonormal eigenbasis `P` of `W = BᵀB`, every entry of
`Pᵀ T P`, `T = Δ - 1 + S`, is at most `C √(log d/d)` in modulus. -/
def EventEntries (B : Mat) (C : ℝ) : Prop :=
  ∀ (P : Mat) (e : Fin d → ℝ), Pᵀ * P = 1 → gram B = P * diagonal e * Pᵀ →
    ∀ i j, |(Pᵀ * tmat B * P) i j| ≤ C * √(Real.log d / d)

/-- The constant: `24 + 3·127500`. -/
noncomputable def KM2 : ℝ := 382524

/-! ### Deterministic part -/

lemma eig_mem_gEig (B P : Mat) {e : Fin d → ℝ} (hP : Pᵀ * P = 1)
    (hW : gram B = P * diagonal e * Pᵀ) (i : Fin d) : ∃ k, gEig B k = e i := by
  have h1 : (gram B).charpoly.roots = Finset.univ.val.map e := by
    rw [hW, Matrix.mul_assoc, charpoly_mul_comm, Matrix.mul_assoc, hP, Matrix.mul_one,
      charpoly_diagonal]
    exact Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map e) ▸ by
      rw [Multiset.map_map]; rfl
  have h2 : e i ∈ Finset.univ.val.map (gEig B) := by
    rw [← gEig_charpoly, h1]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)
  obtain ⟨k, -, hk⟩ := Multiset.mem_map.1 h2
  exact ⟨k, hk⟩

lemma conj_entry (P M : Mat) (i j : Fin d) :
    (Pᵀ * M * P) i j = P.col i ⬝ᵥ M *ᵥ P.col j := by
  rw [Matrix.mul_assoc]
  rfl

lemma eventEntries_of (hd : 88000 ≤ d) (x : Fin d → Fin d → ℝ) (h1 : x ∈ goodX d)
    (h2 : EntryEvent (mat x)) (hs : Function.Injective (gEig (bmat x)))
    (h3 : ∀ i j, ¬ BadV (qpair i j) ⌈8 * Real.log d⌉₊ x) :
    EventEntries (bmat x) KM2 := by
  intro P e hP hW i j
  have hd1 : (88000 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  set B := bmat x with hB
  set L := Real.log d with hLd
  have hL : 1 ≤ L := by
    rw [hLd, Real.le_log_iff_exp_le hd0]; linarith [Real.exp_one_lt_d9]
  set k := ⌈8 * L⌉₊ with hk
  have hk9 : (k : ℝ) ≤ 9 * L := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ 8 * L); linarith
  set q := √(L / d) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hsq : √(k / d : ℝ) ≤ 3 * q := by
    rw [hq, show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    rw [← mul_div_assoc]; gcongr
  -- the columns of `P`
  have hu1 : ∀ i, P.col i ⬝ᵥ P.col i = 1 := fun i => by
    have := congrFun (congrFun hP i) i
    rwa [one_apply_eq] at this
  have heig : ∀ i, gram B *ᵥ P.col i = e i • P.col i := fun i => by
    have h4 : gram B * P = P * diagonal e := by rw [hW, Matrix.mul_assoc, hP, Matrix.mul_one]
    funext a
    have := congrFun (congrFun h4 a) i
    rw [mul_diagonal] at this
    exact this.trans (mul_comm _ _)
  obtain ⟨a, ha⟩ := eig_mem_gEig B P hP hW i
  obtain ⟨b, hb⟩ := eig_mem_gEig B P hP hW j
  have hQi : qpair a b x *ᵥ P.col i = P.col i := qpair_left a b hs (by rw [ha]; exact heig i)
  have hQj : qpair a b x *ᵥ P.col j = P.col j := qpair_right a b hs (by rw [hb]; exact heig j)
  have hF := frobSq_qpair_le a b hs
  have hmain : |P.col i ⬝ᵥ (sig d ⊙ wmat x) *ᵥ P.col j| ≤ 127500 * √(k / d) := by
    refine abs_le'.2 ⟨not_lt.1 fun h => h3 a b ⟨h1, hF, _, _, hu1 i, hu1 j, hQi, hQj, h⟩,
      not_lt.1 fun h => h3 a b ⟨h1, hF, -P.col i, P.col j, ?_, hu1 j, ?_, hQj, ?_⟩⟩
    · rw [neg_dotProduct_neg]; exact hu1 i
    · rw [mulVec_neg, hQi]
    · rw [neg_dotProduct]; exact h
  -- the diagonal and the middle block
  set t := 6 * q with ht
  have ht0 : 0 ≤ t := by positivity
  have n1 : ‖delta B - 1‖ ≤ t := by
    have e : delta B - 1 = diagonal fun i => gram B i i - 1 := by
      rw [delta, ← diagonal_one, diagonal_sub]
    rw [e, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg ht0]
    intro i
    have := h2 i i
    rwa [one_apply_eq] at this
  have n2 : ‖midS (gram B)‖ ≤ 3 * t := midS_norm _ ht0 fun a b hab => by
    have := h2 a b
    rwa [one_apply_ne hab, sub_zero] at this
  have hform : ∀ M : Mat, |P.col i ⬝ᵥ M *ᵥ P.col j| ≤ ‖M‖ := fun M => by
    have h4 : ∀ i, len (P.col i) = 1 := fun i => by rw [len, hu1, Real.sqrt_one]
    have h5 := abs_dot_le (P.col i) (M *ᵥ P.col j)
    have h6 := len_mulVec_le M (P.col j)
    rw [h4, one_mul] at h5
    rw [h4, mul_one] at h6
    exact h5.trans h6
  rw [conj_entry, tmat, skew_eq, ← add_assoc, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add]
  have h7 := (hform (delta B - 1)).trans n1
  have h8 := (hform (midS (gram B))).trans n2
  have h9 : 127500 * √(k / d : ℝ) ≤ 127500 * (3 * q) := by gcongr
  have h10 := (abs_add_le (P.col i ⬝ᵥ (delta B - 1) *ᵥ P.col j
    + P.col i ⬝ᵥ (sig d ⊙ gram B) *ᵥ P.col j) (P.col i ⬝ᵥ midS (gram B) *ᵥ P.col j)).trans
    (add_le_add (abs_add_le _ _) le_rfl)
  refine h10.trans ?_
  change |P.col i ⬝ᵥ (sig d ⊙ gram B) *ᵥ P.col j| ≤ _ at hmain
  rw [KM2]
  linarith

/-! ### The probability -/

/-- **Step M2.** For `X` with independent standard Gaussian entries and `d ≥ 88000`: outside
probability `10/d²`, for every orthonormal eigenbasis of `W = XᵀX/d` and all `i, j`,
`|T_ij| ≤ 382524 √(log d/d)`. -/
theorem gaussian_entries {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Mat} (hX : IsGaussianMatrix X P) (hd : 88000 ≤ d) :
    P {ω | ¬ EventEntries ((1 / √d : ℝ) • X ω) KM2} ≤ ENNReal.ofReal (10 / (d : ℝ) ^ 2) := by
  have hd1 : (88000 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  set L := Real.log d with hL
  have hL4 : 4 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hd0]
    have h1 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp 1 ^ 4 ≤ 3 ^ 4 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 4
    rw [h1]; linarith
  set k := ⌈8 * L⌉₊ with hk
  have hkL : 8 * L ≤ k := Nat.le_ceil _
  have hk32 : 32 ≤ k := by
    have : (32 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hkd : k ≤ d := by
    refine Nat.ceil_le.2 ?_
    have := log_small hd
    linarith
  have hexp : Real.exp (-(8 * L)) = 1 / (d : ℝ) ^ 8 := by
    rw [Real.exp_neg, one_div, show (8 : ℝ) * L = ((8 : ℕ) : ℝ) * L by norm_num,
      Real.exp_nat_mul, Real.exp_log hd0]
  refine (gaussian_transfer hX fun Y => EventEntries ((1 / √d : ℝ) • Y) KM2).trans ?_
  set S1 : Set (Fin d → Fin d → ℝ) := {x | ¬ EventE1 41 (mat x)}
  set S2 : Set (Fin d → Fin d → ℝ) := {x | ¬ EntryEvent (mat x)}
  set S3 : Set (Fin d → Fin d → ℝ) := {x | ¬ Function.Injective (gEig (bmat x))}
  set S4 : Fin d × Fin d → Set (Fin d → Fin d → ℝ) := fun p => {x | BadV (qpair p.1 p.2) k x}
  have hsub : {x | ¬ EventEntries ((1 / √d : ℝ) • mat x) KM2} ⊆ S1 ∪ (S2 ∪ (S3 ∪ ⋃ p, S4 p)) := by
    intro x hx
    by_contra hn
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hn
    obtain ⟨a1, a2, a3, a4⟩ := hn
    refine hx (eventEntries_of hd x ?_ (not_not.1 a2) (not_not.1 a3) fun i j => a4 (i, j))
    have h8 := (not_not.1 a1 : EventE1 41 (mat x)).1
    rw [gram, ← norm_sq_eq, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), div_pow,
      Real.sq_sqrt hd0.le, one_pow, one_div, inv_mul_le_iff₀ hd0] at h8
    change ‖mat x‖ ^ 2 ≤ 5 * d
    linarith
  have b1 : colLaw d S1 ≤ ENNReal.ofReal (5 / (d : ℝ) ^ 2) :=
    (eventE1_colLaw (by omega)).trans (ENNReal.ofReal_le_ofReal (by
      have := num_small hd
      calc _ ≤ 5 * (1 / (d : ℝ) ^ 2) := by gcongr
        _ = _ := by ring))
  have b2 : colLaw d S2 ≤ ENNReal.ofReal (4 / (d : ℝ) ^ 2) := entries_colLaw (by omega) (log_small hd)
  have b3 : colLaw d S3 ≤ 0 := simple_ae.le
  have hp : ∀ p, colLaw d (S4 p) ≤ ENNReal.ofReal (16 / (d : ℝ) ^ 8) := by
    intro p
    have h1 := badV_tail hd (em_qpair p.1 p.2) (qpair_act p.1 p.2) hk32 hkd
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 : Real.exp (-(k : ℝ)) ≤ 1 / (d : ℝ) ^ 8 := by
      rw [← hexp]; exact Real.exp_le_exp.2 (by linarith)
    calc _ ≤ 16 * (1 / (d : ℝ) ^ 8) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = _ := by ring
  have b4 : colLaw d (⋃ p, S4 p) ≤ ENNReal.ofReal (1 / (d : ℝ) ^ 2) := by
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun p _ => hp p).trans ?_)
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      push_cast
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have h1 : (16 : ℝ) ≤ (d : ℝ) ^ 4 := by
        calc (16 : ℝ) ≤ 88000 ^ 4 := by norm_num
          _ ≤ _ := pow_le_pow_left₀ (by norm_num) hd1 4
      calc (d : ℝ) * d * 16 * (d : ℝ) ^ 2 = 16 * (d : ℝ) ^ 4 := by ring
        _ ≤ (d : ℝ) ^ 4 * (d : ℝ) ^ 4 := by gcongr
        _ = _ := by ring
  calc _ ≤ colLaw d S1 + (colLaw d S2 + (colLaw d S3 + colLaw d (⋃ p, S4 p))) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl
          ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))))
    _ ≤ ENNReal.ofReal (5 / (d : ℝ) ^ 2) + (ENNReal.ofReal (4 / (d : ℝ) ^ 2)
        + (0 + ENNReal.ofReal (1 / (d : ℝ) ^ 2))) := by
        exact add_le_add b1 (add_le_add b2 (add_le_add b3 b4))
    _ = _ := by
        rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-! ### The form used in section 5 -/

/-- `B' (Z - D) B'` for a diagonal weight: with `a_i ≥ 0`, the matrix with entries
`√a_i T_ij √a_j` has Frobenius norm at most `C √(log d/d) ∑ a_i`. With
`a_j = h_j/(r + h_j)`, `h_j = 1/e_j`, this is the first display of section 5, radii `r₀` to `d⁶`. -/
theorem fro_weighted_le {B : Mat} {C : ℝ} (hC : 0 ≤ C) (h : EventEntries B C) {P : Mat}
    {e : Fin d → ℝ} (hP : Pᵀ * P = 1) (hW : gram B = P * diagonal e * Pᵀ) {a : Fin d → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    fro (diagonal (fun i => √(a i)) * (Pᵀ * tmat B * P) * diagonal fun i => √(a i))
      ≤ C * √(Real.log d / d) * ∑ i, a i := by
  have hs : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => ha i
  set q := C * √(Real.log d / d) with hq
  have hq0 : 0 ≤ q := mul_nonneg hC (Real.sqrt_nonneg _)
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg hq0 hs, ?_⟩
  calc _ ≤ ∑ i, ∑ j, q ^ 2 * (a i * a j) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [mul_diagonal, diagonal_mul, mul_pow, mul_pow, Real.sq_sqrt (ha i), Real.sq_sqrt (ha j)]
        have h1 := sq_le_sq' (abs_le.1 (h P e hP hW i j)).1 (abs_le.1 (h P e hP hW i j)).2
        have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (ha i) (ha j))
        linarith
    _ = _ := by rw [mul_pow q (∑ i, a i), sq (∑ i, a i), Finset.sum_mul_sum]; simp only [Finset.mul_sum]

end B301

#print axioms B301.gaussian_entries
#print axioms B301.fro_weighted_le
