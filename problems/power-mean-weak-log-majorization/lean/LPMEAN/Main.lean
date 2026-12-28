import LPMEAN.Core

/-! # LPMEAN: the final theorem -/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace LPMEAN
variable {m n : ℕ} {s : ℝ} {w : Fin n → ℝ} {B : Fin n → Mat m}

theorem mean_existsUnique (hw : ∀ j, 0 < w j) (hw1 : ∑ j, w j = 1) (hB : ∀ j, (B j).PosDef)
    (h0 : 0 < s) (h1 : s ≤ 1) : ∃! X, IsMean s w B X := by
  obtain ⟨X, hX⟩ := mean_exists hw hw1 hB h0 h1
  exact ⟨X, hX, fun Y hY => mean_unique hw hB h0 h1 hY hX⟩

lemma posMean_spec (hw : ∀ j, 0 < w j) (hw1 : ∑ j, w j = 1) (hB : ∀ j, (B j).PosDef)
    (h0 : 0 < s) (h1 : s ≤ 1) : IsMean s w B (posMean s w B) := by
  have h := mean_exists hw hw1 hB h0 h1
  rw [posMean, dite_eq_left h]
  exact h.choose_spec

/-- The comparison for every `r ≥ 1`, by steps of at most `2`. -/
theorem core_all (hw : ∀ j, 0 < w j) (hw1 : ∑ j, w j = 1) (hB : ∀ j, (B j).PosDef)
    (h0 : 0 < s) (h1 : s ≤ 1) {P : Mat m} (hP : IsMean s w B P) {k : ℕ} (hkm : k ≤ m) :
    ∀ (N : ℕ) (r : ℝ), 1 ≤ r → r ≤ 2 ^ N → ∀ R, IsMean s w (fun j => B j ^ r) R →
      top k R⁻¹ ≤ top k P⁻¹ ^ r
  | 0, r, hr, hN, R, hR => core hw hw1 hB h0 h1 hr (by norm_num at hN; linarith) hP hR hkm
  | N + 1, r, hr, hN, R, hR => by
    by_cases h2 : r ≤ 2
    · exact core hw hw1 hB h0 h1 hr h2 hP hR hkm
    push Not at h2
    have hBr : ∀ j, (B j ^ (r / 2)).PosDef := fun j => pd_rpow (hB j) _
    obtain ⟨P', hP'⟩ := mean_exists hw hw1 hBr h0 h1
    have ih := core_all hw hw1 hB h0 h1 hP hkm N (r / 2) (by linarith)
      (by rw [pow_succ] at hN; linarith) P' hP'
    have hR' : IsMean s w (fun j => (B j ^ (r / 2)) ^ (2 : ℝ)) R := by
      have e : (fun j => (B j ^ (r / 2)) ^ (2 : ℝ)) = fun j => B j ^ r := by
        funext j; rw [rpow_mul' (hB j)]; congr 1; ring
      rwa [e]
    have h := core hw hw1 hBr h0 h1 one_le_two le_rfl hP' hR' hkm
    refine (h.trans (Real.rpow_le_rpow (top_pos hP'.1.inv k).le ih zero_le_two)).trans_eq ?_
    rw [← Real.rpow_mul (top_pos hP.1.inv k).le]; congr 1; ring

lemma top_rpow {X : Mat m} (hX : X.PosDef) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    top k (X ^ t) = top k X ^ t := by
  rw [top, top, ← Real.finsetProd_rpow _ _ fun i _ => (eig_pos hX i).le]
  exact Finset.prod_congr rfl fun i _ => eig_rpow hX ht i

/-- Remark 3.11 of Jeong and Kim, with the existence and uniqueness of the mean. -/
theorem main : Statement := by
  intro m n w A hw hw1 hA
  refine ⟨fun s h0 h1 => mean_existsUnique hw hw1 hA h0 h1, fun t p q ht ht0 hp hpq => ?_⟩
  have hq : 0 < q := hp.trans_le hpq
  have h0 : 0 < -t := by linarith
  have h1 : -t ≤ 1 := by linarith
  have hB : ∀ (u : ℝ) j, ((A j ^ u)⁻¹).PosDef := fun u j => (pd_rpow (hA j) u).inv
  have e : ∀ u : ℝ, powerMean t w (fun j => A j ^ u)
      = (posMean (-t) w fun j => (A j ^ u)⁻¹)⁻¹ := fun u => ite_eq_right (not_lt.2 ht0.le)
  have hP := posMean_spec hw hw1 (hB p) h0 h1
  have hR := posMean_spec hw hw1 (hB q) h0 h1
  rw [e p, e q]
  refine ⟨hP.1.inv, fun k _ hkm => ?_⟩
  have hR' : IsMean (-t) w (fun j => (A j ^ p)⁻¹ ^ (q / p))
      (posMean (-t) w fun j => (A j ^ q)⁻¹) := by
    have e : (fun j => (A j ^ p)⁻¹ ^ (q / p)) = fun j => (A j ^ q)⁻¹ := by
      funext j
      rw [rpow_inv' (hA j), rpow_inv' (hA j), rpow_mul' (hA j)]
      congr 1; field_simp
    rwa [e]
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (q / p) one_lt_two
  have h := core_all hw hw1 (hB p) h0 h1 hP hkm N (q / p) ((one_le_div hp).2 hpq) hN.le _ hR'
  change top k _ ≤ top k _
  rw [top_rpow hR.1.inv (by positivity), top_rpow hP.1.inv (by positivity)]
  refine (Real.rpow_le_rpow (top_pos hR.1.inv k).le h (by positivity)).trans_eq ?_
  rw [← Real.rpow_mul (top_pos hP.1.inv k).le]; congr 1; field_simp

/-! ## Sanity checks on the definitions -/

/-- Order `1` is the weighted arithmetic mean. -/
theorem check_arith (hw : ∀ j, 0 < w j) (hw1 : ∑ j, w j = 1) (hB : ∀ j, (B j).PosDef) :
    powerMean 1 w B = ∑ j, w j • B j := by
  have h := posMean_spec hw hw1 hB one_pos le_rfl
  rw [powerMean, ite_eq_left one_pos]
  refine h.2.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [geo_def h.1, rpow_one' (pd_sand h.1.inv (hB j)), sand_sand_inv h.1]

/-- Order `-1` is the weighted harmonic mean. -/
theorem check_harm (hw : ∀ j, 0 < w j) (hw1 : ∑ j, w j = 1) (hB : ∀ j, (B j).PosDef) :
    powerMean (-1) w B = (∑ j, w j • (B j)⁻¹)⁻¹ := by
  rw [← check_arith hw hw1 fun j => (hB j).inv, powerMean, powerMean, ite_eq_left one_pos,
    ite_eq_right (by norm_num), neg_neg]

/-- The mean of equal matrices is that matrix, for every order. -/
theorem check_const (hw : ∀ j, 0 < w j) (hw1 : ∑ j, w j = 1) {X : Mat m} (hX : X.PosDef)
    (h0 : 0 < s) (h1 : s ≤ 1) : powerMean s w (fun _ => X) = X := by
  rw [powerMean, ite_eq_left h0]
  refine mean_unique hw (fun _ => hX) h0 h1 (posMean_spec hw hw1 (fun _ => hX) h0 h1) ⟨hX, ?_⟩
  simp only [geo_self hX]
  rw [← Finset.sum_smul, hw1, one_smul]

/-- `eigDown` lists the diagonal of a decreasing diagonal matrix in order. -/
theorem check_eig {d : Fin m → ℝ} (hd : Antitone d) :
    eigDown (diagonal fun i => (d i : ℂ)) = d := by
  refine eig_unique (isHermitian_diagonal_of_self_adjoint _ ?_) hd (charpoly_diagonal _)
  ext i; simp

end LPMEAN

#print axioms LPMEAN.main
