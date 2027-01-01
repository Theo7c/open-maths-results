import CONTACT.Section5
-- Restatement with Mathlib notions only (no project definitions), to check the meaning of Theorem B.
open Finset
theorem auditB {P : Type*} [Fintype P] [DecidableEq P] {d s j : ℕ} (hj : 4 ≤ j) (hsj : j + 1 ≤ s)
    (hd : 4096 * s ^ 2 ≤ d) (X : P → EuclideanSpace ℝ (Fin d))
    (hsep : ∀ x y, x ≠ y → 1 ≤ dist (X x) (X y)) (hcard : Fintype.card P = 2 * d + j)
    (hm : (SimpleGraph.fromRel fun x y => dist (X x) (X y) ≠ 1).edgeSet.ncard ≤ s * d) :
    ∃ (c : EuclideanSpace ℝ (Fin d)) (i : ℕ), {x | dist (X x) c ≠ 1 / √2}.ncard = i ∧
      j ≤ i ∧ i ≤ s - 1 ∧
      (i + 1) * (d + j - i) ≤ (SimpleGraph.fromRel fun x y => dist (X x) (X y) ≠ 1).edgeSet.ncard := by
  simp only [dist_eq_norm] at *
  obtain ⟨c, i, h1, h2, h3, h4, _⟩ := ContactSection5.theoremB hj hsj hd X hsep hcard hm
  refine ⟨c, i, ?_, h2, h3, h4⟩
  rw [← h1, ← Set.ncard_coe_finset]
  congr 1
  ext x
  rw [Finset.mem_coe, Finset.mem_compl, ContactSection5.mem_sphere, Set.mem_setOf_eq, not_iff_not]
  have h : (1 / 2 : ℝ) = (1 / √2) ^ 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [h, pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero]
#print axioms auditB
