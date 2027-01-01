/-
Section 4 of `contact-theorem.md` (SHA-256 a63888920f3b87c2656ae877f6bc3b4cf0a03e124a45f9c2b928a21f547e2218):
"One pair must have weight exactly one".

Scope: PARTIAL. `section4_exact_pair` is the matrix form of Section 4. Its hypotheses are the facts Section 4
receives from Sections 1-3. `section4_points` is the same for points in Euclidean space; there the rank bound is
proved, but the "Local test" of Section 1 and the retained pairs of Section 3 are still HYPOTHESES.
Nothing here proves Theorem A, B or C, or says anything about Erdos problem 1084.
-/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open Finset

namespace ContactSection4

/-! ### The rank inequality -/

lemma trace_conj_sq {n : Type*} [Fintype n] [DecidableEq n] (U D : Matrix n n ℝ)
    (hU : star U * U = 1) :
    ((U * D * star U) * (U * D * star U)).trace = (D * D).trace := by
  have h1 : (U * D * star U) * (U * D * star U) = U * (D * D) * star U := by
    calc (U * D * star U) * (U * D * star U)
        = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by rw [hU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- `(tr M)^2 ≤ rank M * ‖M‖_F^2` for a real symmetric matrix. -/
theorem trace_sq_le_rank_mul {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ)
    (hM : M.IsHermitian) :
    M.trace ^ 2 ≤ (M.rank : ℝ) * ∑ i, ∑ j, M i j ^ 2 := by
  classical
  have hs : ∀ i j, M j i = M i j := fun i j => by simpa using hM.apply i j
  have e1 : ∑ i, ∑ j, M i j ^ 2 = (M * M).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs i j, pow_two]
  obtain ⟨U, hU, hA⟩ : ∃ U : Matrix n n ℝ, star U * U = 1 ∧
      M = U * Matrix.diagonal hM.eigenvalues * star U := by
    refine ⟨(hM.eigenvectorUnitary : Matrix n n ℝ), Unitary.coe_star_mul_self _, ?_⟩
    have h := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    first
      | exact h
      | simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using h
  have e2 : (M * M).trace = ∑ i, hM.eigenvalues i ^ 2 := by
    have h := trace_conj_sq U (Matrix.diagonal hM.eigenvalues) hU
    rw [← hA] at h
    rw [h, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    exact Finset.sum_congr rfl fun i _ => (pow_two _).symm
  have e3 : M.trace = ∑ i, hM.eigenvalues i := by simpa using hM.trace_eq_sum_eigenvalues
  have e4 : (M.rank : ℝ) = ((univ.filter fun i => hM.eigenvalues i ≠ 0).card : ℝ) := by
    have c : Fintype.card {i // hM.eigenvalues i ≠ 0} =
        (univ.filter fun i => hM.eigenvalues i ≠ 0).card := Fintype.card_subtype _
    rw [hM.rank_eq_card_non_zero_eigs, c]
  have e5 : ∑ i, hM.eigenvalues i = ∑ i ∈ univ.filter (fun i => hM.eigenvalues i ≠ 0),
      hM.eigenvalues i := (Finset.sum_filter_ne_zero _).symm
  rw [e1, e2, e3, e4, e5]
  refine le_trans sq_sum_le_card_mul_sum_sq ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => sq_nonneg _

/-! ### Inequality (4), abstractly -/

lemma star_ineq {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ι → ι → ℝ) (δ : ι → ℝ)
    (hS : ∀ i h, 0 ≤ S i h) (hsymm : ∀ i h, S i h = S h i) (hδ : ∀ i, 0 < δ i) (i : ι)
    (hpsd : ∀ u : ι → ℝ, (∀ h, h ≠ i → S i h = 0 → u h = 0) →
      0 ≤ ∑ h, ∑ l, u h * u l * (if h = l then 2 * δ h else - S h l)) :
    ∑ h ∈ univ.erase i, S i h ^ 2 / δ h ≤ 4 * δ i := by
  obtain ⟨u, hu⟩ : ∃ u : ι → ℝ, ∀ h, u h = if h = i then (1 : ℝ) else S i h / (2 * δ h) :=
    ⟨_, fun _ => rfl⟩
  have ui : u i = 1 := by rw [hu, if_pos rfl]
  have uh : ∀ h, h ≠ i → u h = S i h / (2 * δ h) := fun h hh => by rw [hu, if_neg hh]
  have hu0 : ∀ h, 0 ≤ u h := by
    intro h
    by_cases hh : h = i
    · rw [hh, ui]; exact zero_le_one
    · rw [uh h hh]; exact div_nonneg (hS _ _) (by linarith [hδ h])
  have h0 := hpsd u (fun h hne hz => by rw [uh h hne, hz, zero_div])
  obtain ⟨F, hF⟩ : ∃ F : ι → ι → ℝ, ∀ h l, F h l =
      u h * u l * (if h = l then 2 * δ h else - S h l) := ⟨_, fun _ _ => rfl⟩
  have h0' : 0 ≤ ∑ h, ∑ l, F h l := by simpa only [hF] using h0
  have hrow : ∀ h ∈ univ.erase i, ∑ l, F h l ≤ 0 := by
    intro h hh
    have hne : h ≠ i := Finset.ne_of_mem_erase hh
    have hp := hδ h
    have k1 := Finset.add_sum_erase univ (F h) (Finset.mem_univ h)
    have k2 := Finset.add_sum_erase (univ.erase h) (F h)
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i⟩)
    have hr : ∑ l ∈ (univ.erase h).erase i, F h l ≤ 0 := by
      refine Finset.sum_nonpos fun l hl => ?_
      have hl2 : h ≠ l := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)).symm
      rw [hF, if_neg hl2]
      have := mul_nonneg (mul_nonneg (hu0 h) (hu0 l)) (hS h l)
      linarith
    have a1 : F h h = S i h ^ 2 / (2 * δ h) := by
      rw [hF, if_pos rfl, uh h hne, div_mul_div_comm, div_mul_eq_mul_div,
        div_eq_div_iff (by positivity) (by positivity)]
      ring
    have a2 : F h i = -(S i h ^ 2 / (2 * δ h)) := by
      rw [hF, if_neg hne, ui, uh h hne, hsymm h i]
      ring
    linarith
  have k0 := Finset.add_sum_erase univ (fun h => ∑ l, F h l) (Finset.mem_univ i)
  have k0' : ∑ l, F i l + ∑ h ∈ univ.erase i, ∑ l, F h l = ∑ h, ∑ l, F h l := k0
  have k1 := Finset.add_sum_erase univ (F i) (Finset.mem_univ i)
  have k2 := Finset.sum_nonpos hrow
  have a0 : F i i = 2 * δ i := by rw [hF, if_pos rfl, ui]; ring
  have r : ∑ l ∈ univ.erase i, F i l = -(1 / 2) * ∑ l ∈ univ.erase i, S i l ^ 2 / δ l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hne : l ≠ i := Finset.ne_of_mem_erase hl
    rw [hF, if_neg hne.symm, ui, uh l hne]
    ring
  linarith

/-! ### Using a positive semidefinite principal submatrix -/

lemma local_form {P κ : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq P]
    (A : Matrix P P ℝ) (S : Finset P)
    (h : (A.submatrix (fun x : S => (x : P)) (fun x : S => (x : P))).PosSemidef)
    (e : κ → P) (z : κ → ℝ) (hz : ∀ p, e p ∉ S → z p = 0) :
    0 ≤ ∑ p, ∑ q, z p * z q * A (e p) (e q) := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset κ, ∀ p, p ∈ T ↔ e p ∈ S :=
    ⟨univ.filter fun p => e p ∈ S, fun p => by simp⟩
  have h1 := h.submatrix (fun p : T => (⟨e p, (hT p).1 p.2⟩ : S))
  have h2 := h1.dotProduct_mulVec_nonneg (fun p : T => z p)
  have h3 : 0 ≤ ∑ p : T, ∑ q : T, z p * z q * A (e p) (e q) := by
    refine h2.trans_eq ?_
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have i1 : ∀ p, ∑ q : T, z p * z q * A (e p) (e q) = ∑ q, z p * z q * A (e p) (e q) := by
    intro p
    refine (Finset.sum_coe_sort T (fun q => z p * z q * A (e p) (e q))).trans ?_
    refine Finset.sum_subset (Finset.subset_univ T) fun q _ hq => ?_
    rw [hz q (fun hh => hq ((hT q).2 hh))]
    ring
  have i2 : ∑ p : T, ∑ q, z p * z q * A (e p) (e q) = ∑ p, ∑ q, z p * z q * A (e p) (e q) := by
    refine (Finset.sum_coe_sort T (fun p => ∑ q, z p * z q * A (e p) (e q))).trans ?_
    refine Finset.sum_subset (Finset.subset_univ T) fun p _ hp => ?_
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [hz p (fun hh => hp ((hT p).2 hh))]
    ring
  rw [← i2]
  exact h3.trans_eq (Finset.sum_congr rfl fun p _ => i1 p)

/-! ### The scaled sum/difference change of basis -/

/-- Sign of endpoint `b` in the sum vector (`s = false`) or difference vector (`s = true`). -/
def chi (s b : Bool) : ℝ := if s && b then -1 else 1

lemma chi_ff : chi false false = 1 := by simp [chi]
lemma chi_ft : chi false true = 1 := by simp [chi]
lemma chi_tf : chi true false = 1 := by simp [chi]
lemma chi_tt : chi true true = -1 := by simp [chi]

/-- Column `p` is the sum or difference vector of pair `p.1`, scaled by `a p`. -/
def pairC {ι : Type*} [DecidableEq ι] (a : ι × Bool → ℝ) : Matrix (ι × Bool) (ι × Bool) ℝ :=
  fun q p => if q.1 = p.1 then chi p.2 q.2 * a p else 0

lemma sum_pairC {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι × Bool → ℝ)
    (f : ι × Bool → ℝ) (p : ι × Bool) :
    ∑ q, pairC a q p * f q = ∑ b, chi p.2 b * a p * f (p.1, b) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single p.1]
  · exact Finset.sum_congr rfl fun b _ => by simp [pairC]
  · intro j _ hj
    exact Finset.sum_eq_zero fun b _ => by simp [pairC, hj]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma conj_entry {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι × Bool → ℝ)
    (B : Matrix (ι × Bool) (ι × Bool) ℝ) (p r : ι × Bool) :
    ((pairC a).transpose * B * pairC a) p r =
      a p * a r * ∑ b, ∑ b', chi p.2 b * chi r.2 b' * B (p.1, b) (r.1, b') := by
  have h1 : ∀ j, ((pairC a).transpose * B) p j = ∑ b, chi p.2 b * a p * B (p.1, b) j := by
    intro j
    rw [Matrix.mul_apply]
    exact sum_pairC a (fun q => B q j) p
  rw [Matrix.mul_apply]
  calc ∑ j, ((pairC a).transpose * B) p j * pairC a j r
      = ∑ j, pairC a j r * ((pairC a).transpose * B) p j :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ = ∑ b', chi r.2 b' * a r * ((pairC a).transpose * B) p (r.1, b') :=
        sum_pairC a (fun j => ((pairC a).transpose * B) p j) r
    _ = a p * a r * ∑ b, ∑ b', chi p.2 b * chi r.2 b' * B (p.1, b) (r.1, b') := by
        simp only [h1, Fintype.sum_bool]
        ring

/-! ### Section 4 in matrix form -/

/-- Number of noncontacts of `x`, counted in the whole original set. -/
noncomputable def deg {P : Type*} [Fintype P] (N : Matrix P P ℝ) (x : P) : ℕ := by
  classical exact (univ.filter fun y => N x y ≠ 0).card

/-- **Section 4.** `N` is the noncontact matrix of the original set `P`; `e (i, false)`, `e (i, true)` are the
endpoints of retained pair `i`, and there are `Q = card ι` pairs. -/
theorem section4_exact_pair {P ι : Type*} [Fintype P] [DecidableEq P] [Fintype ι] [DecidableEq ι]
    (N : Matrix P P ℝ) (d : ℕ)
    (hsym : ∀ x y, N x y = N y x) (hdiag : ∀ x, N x x = 0) (hnn : ∀ x y, 0 ≤ N x y)
    (hd : 320 ^ 2 ≤ d)
    (hrank : (1 - N).rank ≤ d + 2)
    (hlocal : ∀ S : Finset P, ∑ x ∈ S, (deg N x + 1) ≤ d →
      ((1 - N).submatrix (fun x : S => (x : P)) (fun x : S => (x : P))).PosSemidef)
    (e : ι × Bool → P) (he : Function.Injective e)
    (hheavy : ∀ i, 3 / 4 < N (e (i, false)) (e (i, true)))
    (hdeg : ∀ p, (deg N (e p) : ℝ) + 1 ≤ Real.sqrt d / 2)
    (hQ : (1.68 : ℝ) * d < 2 * (Fintype.card ι : ℝ)) :
    ∃ i, N (e (i, false)) (e (i, true)) = 1 := by
  classical
  by_contra hcon
  have hne1 : ∀ i, N (e (i, false)) (e (i, true)) ≠ 1 := fun i hi => hcon ⟨i, hi⟩
  obtain ⟨S, hSdef⟩ : ∃ S : ι → ι → ℝ, ∀ i h, S i h =
      ∑ b, ∑ b', N (e (i, b)) (e (h, b')) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ : ι → ℝ, ∀ i, δ i = 1 - N (e (i, false)) (e (i, true)) :=
    ⟨_, fun _ => rfl⟩
  have hS0 : ∀ i h, 0 ≤ S i h := fun i h => by
    rw [hSdef]; exact Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun b' _ => hnn _ _
  have hSsymm : ∀ i h, S i h = S h i := fun i h => by
    rw [hSdef, hSdef, Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => hsym _ _
  have nft : ∀ i, e (i, false) ≠ e (i, true) := fun i H => by
    have := congrArg Prod.snd (he H)
    exact Bool.false_ne_true this
  have nih : ∀ i h b b', i ≠ h → e (i, b) ≠ e (h, b') := fun i h b b' hne H =>
    hne (congrArg Prod.fst (he H))
  -- entries of `1 - N` on the retained pairs
  have B1 : ∀ p, (1 - N) (e p) (e p) = 1 := fun p => by
    rw [Matrix.sub_apply, Matrix.one_apply_eq, hdiag, sub_zero]
  have B2 : ∀ i, (1 - N) (e (i, false)) (e (i, true)) = - N (e (i, false)) (e (i, true)) :=
    fun i => by rw [Matrix.sub_apply, Matrix.one_apply_ne (nft i), zero_sub]
  have B3 : ∀ i, (1 - N) (e (i, true)) (e (i, false)) = - N (e (i, false)) (e (i, true)) :=
    fun i => by
      rw [Matrix.sub_apply, Matrix.one_apply_ne (nft i).symm, zero_sub, hsym (e (i, true))]
  have B4 : ∀ i h b b', i ≠ h → (1 - N) (e (i, b)) (e (h, b')) = - N (e (i, b)) (e (h, b')) :=
    fun i h b b' hne => by rw [Matrix.sub_apply, Matrix.one_apply_ne (nih i h b b' hne), zero_sub]
  have hG : ∀ h l, ∑ b, ∑ b', (1 - N) (e (h, b)) (e (l, b')) =
      if h = l then 2 * δ h else - S h l := by
    intro h l
    by_cases hl : h = l
    · subst hl
      rw [if_pos rfl, hδdef]
      simp only [Fintype.sum_bool]
      rw [B1, B1, B2, B3]
      ring
    · rw [if_neg hl, hSdef]
      simp only [Fintype.sum_bool]
      rw [B4 h l _ _ hl, B4 h l _ _ hl, B4 h l _ _ hl, B4 h l _ _ hl]
      ring
  -- the star of pair `i` passes the local test
  have hsd : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (Nat.cast_nonneg d)
  have hs0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hstar : ∀ i, ∃ T : Finset P, (∑ x ∈ T, (deg N x + 1) ≤ d) ∧
      ∀ h b, (h = i ∨ S i h ≠ 0) → e (h, b) ∈ T := by
    intro i
    obtain ⟨H', hH'⟩ : ∃ H' : Finset ι, ∀ h, h ∈ H' ↔ S i h ≠ 0 :=
      ⟨univ.filter fun h => S i h ≠ 0, fun h => by simp⟩
    obtain ⟨nb, hnb, hnbc⟩ : ∃ nb : Finset P, (∀ y, y ∈ nb ↔
        (N (e (i, false)) y ≠ 0 ∨ N (e (i, true)) y ≠ 0)) ∧
        nb.card ≤ deg N (e (i, false)) + deg N (e (i, true)) := by
      refine ⟨(univ.filter fun y => N (e (i, false)) y ≠ 0) ∪
        (univ.filter fun y => N (e (i, true)) y ≠ 0), fun y => by simp, ?_⟩
      refine (Finset.card_union_le _ _).trans (le_of_eq ?_)
      first
        | rfl
        | (unfold deg; congr!)
    have hH'c : H'.card ≤ nb.card := by
      refine Finset.card_le_card_of_injOn
        (fun h => if e (h, false) ∈ nb then e (h, false) else e (h, true)) ?_ ?_
      · intro h hh
        have hh' : S i h ≠ 0 := (hH' h).1 (Finset.mem_coe.1 hh)
        show (if e (h, false) ∈ nb then e (h, false) else e (h, true)) ∈ (nb : Set P)
        rw [Finset.mem_coe]
        by_cases hf : e (h, false) ∈ nb
        · rw [if_pos hf]; exact hf
        · rw [if_neg hf]
          by_contra ht
          apply hh'
          rw [hnb] at hf ht
          have f1 : N (e (i, false)) (e (h, false)) = 0 := by
            by_contra hx; exact hf (Or.inl hx)
          have f2 : N (e (i, true)) (e (h, false)) = 0 := by
            by_contra hx; exact hf (Or.inr hx)
          have f3 : N (e (i, false)) (e (h, true)) = 0 := by
            by_contra hx; exact ht (Or.inl hx)
          have f4 : N (e (i, true)) (e (h, true)) = 0 := by
            by_contra hx; exact ht (Or.inr hx)
          rw [hSdef]
          simp only [Fintype.sum_bool]
          linarith
      · intro h _ h' _ hhh
        have hhh' : (if e (h, false) ∈ nb then e (h, false) else e (h, true)) =
          (if e (h', false) ∈ nb then e (h', false) else e (h', true)) := hhh
        split_ifs at hhh' <;> exact congrArg Prod.fst (he hhh')
    have hHc : (insert i H').card ≤ H'.card + 1 := Finset.card_insert_le _ _
    obtain ⟨T, hT⟩ : ∃ T : Finset P, T = ((insert i H') ×ˢ (univ : Finset Bool)).image e :=
      ⟨_, rfl⟩
    have hTc : T.card ≤ (insert i H').card * 2 := by
      rw [hT]
      refine Finset.card_image_le.trans (le_of_eq ?_)
      rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
    refine ⟨T, ?_, ?_⟩
    · have q1 := hdeg (i, false)
      have q2 := hdeg (i, true)
      have t1 : (T.card : ℝ) ≤ 2 * (Real.sqrt d - 1) := by
        have c : T.card ≤ (deg N (e (i, false)) + deg N (e (i, true)) + 1) * 2 := by omega
        have c' : (T.card : ℝ) ≤
            ((deg N (e (i, false)) : ℝ) + (deg N (e (i, true)) : ℝ) + 1) * 2 := by
          exact_mod_cast c
        linarith
      have t2 : ∑ x ∈ T, ((deg N x : ℝ) + 1) ≤ (T.card : ℝ) * (Real.sqrt d / 2) := by
        have := Finset.sum_le_card_nsmul T (fun x => (deg N x : ℝ) + 1) (Real.sqrt d / 2)
          (fun x hx => by
            rw [hT] at hx
            obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hx
            exact hdeg p)
        rwa [nsmul_eq_mul] at this
      have t3 : (T.card : ℝ) * (Real.sqrt d / 2) ≤ 2 * (Real.sqrt d - 1) * (Real.sqrt d / 2) :=
        mul_le_mul_of_nonneg_right t1 (by linarith)
      have t4 : ∑ x ∈ T, ((deg N x : ℝ) + 1) ≤ d := by nlinarith
      exact_mod_cast t4
    · intro h b hh
      rw [hT]
      refine Finset.mem_image_of_mem e (Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩)
      rcases hh with hh | hh
      · exact Finset.mem_insert.2 (Or.inl hh)
      · exact Finset.mem_insert.2 (Or.inr ((hH' h).2 hh))
  have hpsd : ∀ i, ∀ u : ι → ℝ, (∀ h, h ≠ i → S i h = 0 → u h = 0) →
      0 ≤ ∑ h, ∑ l, u h * u l * (if h = l then 2 * δ h else - S h l) := by
    intro i u hu
    obtain ⟨T, hT, hmem⟩ := hstar i
    have h1 := local_form (1 - N) T (hlocal T hT) e (fun p => u p.1) (by
      rintro ⟨h, b⟩ hp
      by_contra hne
      apply hp
      apply hmem
      by_cases hi : h = i
      · exact Or.inl hi
      · exact Or.inr fun hz => hne (hu h hi hz))
    refine h1.trans_eq ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ => ?_
    have h2 : ∀ b : Bool, ∑ q : ι × Bool, u (h, b).1 * u q.1 * (1 - N) (e (h, b)) (e q) =
        ∑ l, ∑ b', u h * u l * (1 - N) (e (h, b)) (e (l, b')) := fun b =>
      Fintype.sum_prod_type _
    refine (Finset.sum_congr rfl fun b _ => h2 b).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hG h l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
  -- every weight is below one
  have hδ : ∀ i, 0 < δ i := by
    intro i
    obtain ⟨u, hu⟩ : ∃ u : ι → ℝ, ∀ h, u h = if h = i then (1 : ℝ) else 0 := ⟨_, fun _ => rfl⟩
    have ui : u i = 1 := by rw [hu, if_pos rfl]
    have uh : ∀ h, h ≠ i → u h = 0 := fun h hh => by rw [hu, if_neg hh]
    have h1 := hpsd i u (fun h hh _ => uh h hh)
    have t : ∑ h, ∑ l, u h * u l * (if h = l then 2 * δ h else - S h l) = 2 * δ i := by
      rw [Finset.sum_eq_single i
          (fun h _ hh => Finset.sum_eq_zero fun l _ => by rw [uh h hh, zero_mul, zero_mul])
          (fun h => absurd (Finset.mem_univ i) h),
        Finset.sum_eq_single i
          (fun l _ hl => by rw [uh l hl, mul_zero, zero_mul])
          (fun h => absurd (Finset.mem_univ i) h), if_pos rfl, ui]
      ring
    rw [t] at h1
    have h2 : δ i ≠ 0 := by
      rw [hδdef]
      intro h3
      exact hne1 i (by linarith)
    exact lt_of_le_of_ne (by linarith) (Ne.symm h2)
  have h4 : ∀ i, ∑ h ∈ univ.erase i, S i h ^ 2 / δ h ≤ 4 * δ i := fun i =>
    star_ineq S δ hS0 hSsymm hδ i (hpsd i)
  have hδ4 : ∀ i, δ i < 1 / 4 := fun i => by
    have h1 := hheavy i
    rw [hδdef]
    linarith
  -- scaling factors
  obtain ⟨a, haf, hat⟩ : ∃ a : ι × Bool → ℝ, (∀ i, a (i, false) ^ 2 = 1 / (2 * δ i)) ∧
      (∀ i, a (i, true) ^ 2 = 1 / (2 * (2 - δ i))) := by
    refine ⟨fun p => cond p.2 (Real.sqrt (1 / (2 * (2 - δ p.1))))
      (Real.sqrt (1 / (2 * δ p.1))), fun i => ?_, fun i => ?_⟩
    · have h1 := hδ i
      have h2 : (0 : ℝ) ≤ 1 / (2 * δ i) := by positivity
      exact Real.sq_sqrt h2
    · have h1 := hδ4 i
      have h3 : (0 : ℝ) < 2 * (2 - δ i) := by linarith
      have h2 : (0 : ℝ) ≤ 1 / (2 * (2 - δ i)) := le_of_lt (one_div_pos.2 h3)
      exact Real.sq_sqrt h2
  obtain ⟨B, hB⟩ : ∃ B : Matrix (ι × Bool) (ι × Bool) ℝ, B = (1 - N).submatrix e e := ⟨_, rfl⟩
  have hBa : ∀ p q, B p q = (1 - N) (e p) (e q) := fun p q => by rw [hB, Matrix.submatrix_apply]
  have hBs : ∀ p q, B p q = B q p := fun p q => by
    rw [hBa, hBa, Matrix.sub_apply, Matrix.sub_apply, hsym (e p) (e q)]
    by_cases hpq : e p = e q
    · rw [hpq]
    · rw [Matrix.one_apply_ne hpq, Matrix.one_apply_ne (Ne.symm hpq)]
  obtain ⟨M, hM⟩ : ∃ M : Matrix (ι × Bool) (ι × Bool) ℝ,
      M = (pairC a).transpose * B * pairC a := ⟨_, rfl⟩
  have hMe : ∀ p r, M p r =
      a p * a r * ∑ b, ∑ b', chi p.2 b * chi r.2 b' * B (p.1, b) (r.1, b') := fun p r => by
    rw [hM]; exact conj_entry a B p r
  have hMherm : M.IsHermitian := by
    refine Matrix.IsHermitian.ext fun p r => ?_
    rw [star_trivial, hMe, hMe, Finset.sum_comm, mul_comm (a r) (a p)]
    congr 1
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [hBs (r.1, b') (p.1, b), mul_comm (chi r.2 b')]
  have hMrank : M.rank ≤ d + 2 := by
    rw [hM]
    refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
    rw [hB]
    exact (Matrix.rank_submatrix_le _ _ _).trans hrank
  -- diagonal blocks
  have D0 : ∀ i, M (i, false) (i, false) = 1 := by
    intro i
    have h1 := hδ i
    rw [hMe]
    simp only [Fintype.sum_bool, hBa, B1, B2, B3, chi_ff, chi_ft, chi_tf, chi_tt]
    have h2 : a (i, false) * a (i, false) = 1 / (2 * δ i) := by rw [← pow_two, haf]
    have h3 : N (e (i, false)) (e (i, true)) = 1 - δ i := by rw [hδdef]; ring
    rw [h2, h3]
    have h4 : 1 / (2 * δ i) * (2 * δ i) = 1 := one_div_mul_cancel (by positivity)
    linear_combination h4
  have D1 : ∀ i, M (i, true) (i, true) = 1 := by
    intro i
    have h1 := hδ4 i
    rw [hMe]
    simp only [Fintype.sum_bool, hBa, B1, B2, B3, chi_ff, chi_ft, chi_tf, chi_tt]
    have h2 : a (i, true) * a (i, true) = 1 / (2 * (2 - δ i)) := by rw [← pow_two, hat]
    have h3 : N (e (i, false)) (e (i, true)) = 1 - δ i := by rw [hδdef]; ring
    rw [h2, h3]
    have h4 : 1 / (2 * (2 - δ i)) * (2 * (2 - δ i)) = 1 :=
      one_div_mul_cancel (ne_of_gt (by linarith))
    linear_combination h4
  have D2 : ∀ i, M (i, false) (i, true) = 0 := by
    intro i
    rw [hMe]
    simp only [Fintype.sum_bool, hBa, B1, B2, B3, chi_ff, chi_ft, chi_tf, chi_tt]
    ring
  have D3 : ∀ i, M (i, true) (i, false) = 0 := by
    intro i
    have h := hMherm.apply (i, true) (i, false)
    rw [star_trivial, D2] at h
    exact h.symm
  -- off-diagonal entries
  have O : ∀ i h s t, i ≠ h → M (i, s) (h, t) ^ 2 ≤ a (i, s) ^ 2 * a (h, t) ^ 2 * S i h ^ 2 := by
    intro i h s t hne
    rw [hMe]
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ∑ b, ∑ b', chi s b * chi t b' * B (i, b) (h, b') := ⟨_, rfl⟩
    have hx' : -(S i h) ≤ x ∧ x ≤ S i h := by
      have n1 := hnn (e (i, false)) (e (h, false))
      have n2 := hnn (e (i, false)) (e (h, true))
      have n3 := hnn (e (i, true)) (e (h, false))
      have n4 := hnn (e (i, true)) (e (h, true))
      have B5 : ∀ b b', (1 - N) (e (i, b)) (e (h, b')) = - N (e (i, b)) (e (h, b')) :=
        fun b b' => B4 i h b b' hne
      rw [hx, hSdef]
      simp only [Fintype.sum_bool, hBa, B5]
      cases s <;> cases t <;> simp only [chi_ff, chi_ft, chi_tf, chi_tt] <;>
        constructor <;> linarith
    have hx2 : x ^ 2 ≤ S i h ^ 2 := sq_le_sq' hx'.1 hx'.2
    have e1 : (a (i, s) * a (h, t) * x) ^ 2 = a (i, s) ^ 2 * a (h, t) ^ 2 * x ^ 2 := by ring
    have goal' : (a (i, s) * a (h, t) * x) ^ 2 ≤ a (i, s) ^ 2 * a (h, t) ^ 2 * S i h ^ 2 := by
      rw [e1]
      exact mul_le_mul_of_nonneg_left hx2 (by positivity)
    rw [hx] at goal'
    exact goal'
  have hα : ∀ i, a (i, true) ^ 2 + a (i, false) ^ 2 ≤ 4 / 7 * (1 / δ i) := by
    intro i
    have h1 := hδ i
    have h2 := hδ4 i
    rw [haf, hat]
    have h3 : 1 / (2 * (2 - δ i)) ≤ 1 / (14 * δ i) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h5 : 1 / (14 * δ i) + 1 / (2 * δ i) = 4 / 7 * (1 / δ i) := by
      ring
    linarith
  obtain ⟨R, hR⟩ : ∃ R : ι → ι → ℝ, ∀ i h, R i h = ∑ s, ∑ t, M (i, s) (h, t) ^ 2 :=
    ⟨_, fun _ _ => rfl⟩
  have hRd : ∀ i, R i i = 2 := fun i => by
    rw [hR]
    simp only [Fintype.sum_bool]
    rw [D0, D1, D2, D3]
    norm_num
  have hRo : ∀ i h, i ≠ h → R i h ≤ 16 / 49 * (1 / δ i) * (S i h ^ 2 / δ h) := by
    intro i h hne
    have o1 := O i h true true hne
    have o2 := O i h true false hne
    have o3 := O i h false true hne
    have o4 := O i h false false hne
    have s1 : R i h ≤ (a (i, true) ^ 2 + a (i, false) ^ 2) *
        (a (h, true) ^ 2 + a (h, false) ^ 2) * S i h ^ 2 := by
      rw [hR]
      simp only [Fintype.sum_bool]
      linarith
    have s2 : (a (i, true) ^ 2 + a (i, false) ^ 2) * (a (h, true) ^ 2 + a (h, false) ^ 2) ≤
        (4 / 7 * (1 / δ i)) * (4 / 7 * (1 / δ h)) := by
      have p1 := hδ i
      exact mul_le_mul (hα i) (hα h) (by positivity) (by positivity)
    have s3 := mul_le_mul_of_nonneg_right s2 (sq_nonneg (S i h))
    have s4 : (4 / 7 * (1 / δ i)) * (4 / 7 * (1 / δ h)) * S i h ^ 2 =
        16 / 49 * (1 / δ i) * (S i h ^ 2 / δ h) := by ring
    linarith
  have hrow : ∀ i, ∑ h, R i h ≤ 162 / 49 := by
    intro i
    have p1 := hδ i
    have k := Finset.add_sum_erase univ (R i) (Finset.mem_univ i)
    have k2 : ∑ h ∈ univ.erase i, R i h ≤
        16 / 49 * (1 / δ i) * ∑ h ∈ univ.erase i, S i h ^ 2 / δ h := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun h hh => hRo i h (Finset.ne_of_mem_erase hh).symm
    have k3 : 16 / 49 * (1 / δ i) * ∑ h ∈ univ.erase i, S i h ^ 2 / δ h ≤
        16 / 49 * (1 / δ i) * (4 * δ i) := mul_le_mul_of_nonneg_left (h4 i) (by positivity)
    have k4 : 16 / 49 * (1 / δ i) * (4 * δ i) = 64 / 49 := by
      have h6 : 1 / δ i * δ i = 1 := one_div_mul_cancel (ne_of_gt p1)
      linear_combination (64 / 49 : ℝ) * h6
    rw [hRd] at k
    linarith
  have hfrob : ∑ p, ∑ r, M p r ^ 2 ≤ (Fintype.card ι : ℝ) * (162 / 49) := by
    have f1 : ∑ p, ∑ r, M p r ^ 2 = ∑ i, ∑ h, R i h := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      have f2 : ∀ s : Bool, ∑ r : ι × Bool, M (i, s) r ^ 2 = ∑ h, ∑ t, M (i, s) (h, t) ^ 2 :=
        fun s => Fintype.sum_prod_type _
      refine (Finset.sum_congr rfl fun s _ => f2 s).trans ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun h _ => (hR i h).symm
    rw [f1]
    have f3 := Finset.sum_le_card_nsmul univ (fun i => ∑ h, R i h) (162 / 49 : ℝ)
      (fun i _ => hrow i)
    rwa [nsmul_eq_mul, Finset.card_univ] at f3
  have htr : M.trace = 2 * (Fintype.card ι : ℝ) := by
    have g1 : ∀ p : ι × Bool, M p p = 1 := by
      rintro ⟨i, s⟩
      cases s
      · exact D0 i
      · exact D1 i
    have g2 : M.trace = ∑ _p : ι × Bool, (1 : ℝ) := by
      show ∑ p, M p p = _
      exact Finset.sum_congr rfl fun p _ => g1 p
    rw [g2, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_prod,
      Fintype.card_bool]
    push_cast
    ring
  have hmain := trace_sq_le_rank_mul M hMherm
  rw [htr] at hmain
  have hrk : (M.rank : ℝ) ≤ (d : ℝ) + 2 := by exact_mod_cast hMrank
  have hd' : (102400 : ℝ) ≤ d := by
    have : (102400 : ℕ) ≤ d := le_trans (by norm_num) hd
    exact_mod_cast this
  obtain ⟨Q, hQd⟩ : ∃ Q : ℝ, Q = (Fintype.card ι : ℝ) := ⟨_, rfl⟩
  rw [← hQd] at hmain hfrob hQ
  have hQ' : (84 / 100 : ℝ) * d < Q := by norm_num at hQ; linarith
  have hQpos : 0 < Q := by linarith
  have m1 : (M.rank : ℝ) * ∑ p, ∑ r, M p r ^ 2 ≤ ((d : ℝ) + 2) * (Q * (162 / 49)) :=
    mul_le_mul hrk hfrob
      (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun r _ => sq_nonneg _) (by linarith)
  have m2 : (4 * Q) * Q ≤ (((d : ℝ) + 2) * (162 / 49)) * Q := by
    have m3 : (2 * Q) ^ 2 = (4 * Q) * Q := by ring
    have m4 : ((d : ℝ) + 2) * (Q * (162 / 49)) = (((d : ℝ) + 2) * (162 / 49)) * Q := by ring
    linarith
  have m5 := le_of_mul_le_mul_right m2 hQpos
  linarith

/-! ### The same statement for points, with the rank bound proved -/

/-- The noncontact matrix of a point family. -/
noncomputable def noncontact {P : Type*} [DecidableEq P] {d : ℕ}
    (X : P → EuclideanSpace ℝ (Fin d)) : Matrix P P ℝ :=
  fun x y => if x = y then 0 else ‖X x - X y‖ ^ 2 - 1

theorem rank_one_sub_noncontact_le {P : Type*} [Fintype P] [DecidableEq P] {d : ℕ}
    (X : P → EuclideanSpace ℝ (Fin d)) : (1 - noncontact X).rank ≤ d + 2 := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix P (Fin d ⊕ Bool) ℝ, A = fun x s =>
      Sum.elim (fun k => 2 * X x k) (fun b => cond b (1 - ‖X x‖ ^ 2) 1) s := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin d ⊕ Bool) P ℝ, C = fun s y =>
      Sum.elim (fun k => X y k) (fun b => cond b 1 (- ‖X y‖ ^ 2)) s := ⟨_, rfl⟩
  have key : ∀ x y, ‖X x - X y‖ ^ 2 =
      ‖X x‖ ^ 2 + ‖X y‖ ^ 2 - ∑ k, 2 * X x k * X y k := by
    intro x y
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PiLp.sub_apply]
    ring
  have hfac : 1 - noncontact X = A * C := by
    ext x y
    have h1 : (1 - noncontact X) x y = 1 - ‖X x - X y‖ ^ 2 := by
      rw [Matrix.sub_apply]
      by_cases hxy : x = y
      · subst hxy
        simp [noncontact]
      · rw [Matrix.one_apply_ne hxy]
        simp only [noncontact, if_neg hxy]
        ring
    rw [h1, key, Matrix.mul_apply, Fintype.sum_sum_type, hA, hC]
    simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_bool, cond_true, cond_false]
    ring
  rw [hfac]
  refine (Matrix.rank_mul_le_left A C).trans ((Matrix.rank_le_card_width A).trans (le_of_eq ?_))
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]

/-- **Section 4 for points.** Distances are at least one. `hlocal` is the Local test of Section 1 and
`e, he, hheavy, hdeg, hQ` are the output (3) of Section 3; both are hypotheses. -/
theorem section4_points {P ι : Type*} [Fintype P] [DecidableEq P] [Fintype ι] [DecidableEq ι]
    (d : ℕ) (hd : 320 ^ 2 ≤ d) (X : P → EuclideanSpace ℝ (Fin d))
    (hsep : ∀ x y, x ≠ y → 1 ≤ ‖X x - X y‖)
    (hlocal : ∀ S : Finset P, ∑ x ∈ S, (deg (noncontact X) x + 1) ≤ d →
      ((1 - noncontact X).submatrix (fun x : S => (x : P)) (fun x : S => (x : P))).PosSemidef)
    (e : ι × Bool → P) (he : Function.Injective e)
    (hheavy : ∀ i, 3 / 4 < noncontact X (e (i, false)) (e (i, true)))
    (hdeg : ∀ p, (deg (noncontact X) (e p) : ℝ) + 1 ≤ Real.sqrt d / 2)
    (hQ : (1.68 : ℝ) * d < 2 * (Fintype.card ι : ℝ)) :
    ∃ i, ‖X (e (i, false)) - X (e (i, true))‖ ^ 2 = 2 := by
  have hsym : ∀ x y, noncontact X x y = noncontact X y x := by
    intro x y
    by_cases hxy : x = y
    · rw [hxy]
    · simp only [noncontact, if_neg hxy, if_neg (Ne.symm hxy), norm_sub_rev (X x) (X y)]
  have hdiag : ∀ x, noncontact X x x = 0 := fun x => if_pos rfl
  have hnn : ∀ x y, 0 ≤ noncontact X x y := by
    intro x y
    by_cases hxy : x = y
    · rw [hxy, hdiag]
    · simp only [noncontact, if_neg hxy]
      have := one_le_pow₀ (hsep x y hxy) (n := 2)
      linarith
  obtain ⟨i, hi⟩ := section4_exact_pair (noncontact X) d hsym hdiag hnn hd
    (rank_one_sub_noncontact_le X) hlocal e he hheavy hdeg hQ
  refine ⟨i, ?_⟩
  have hne : e (i, false) ≠ e (i, true) := fun H =>
    Bool.false_ne_true (congrArg Prod.snd (he H))
  simp only [noncontact, if_neg hne] at hi
  linarith

end ContactSection4

#print axioms ContactSection4.trace_sq_le_rank_mul
#print axioms ContactSection4.section4_exact_pair
#print axioms ContactSection4.rank_one_sub_noncontact_le
#print axioms ContactSection4.section4_points
