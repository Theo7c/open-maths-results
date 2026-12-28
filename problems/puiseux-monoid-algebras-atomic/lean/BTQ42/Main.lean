import BTQ42.Cor

/-! BTQ42: the four stated results, and small checks that the definitions behave. -/
namespace BTQ42

theorem main : TheoremA ∧ CorollaryB ∧ CorollaryC ∧ CorollaryD :=
  ⟨theoremA, corollaryB, corollaryC, corollaryD⟩

/-- The hypotheses of Corollary B can hold together: `1 + X` over `ℚ` with `r = 2/3`. -/
example : ∃ f : KM ℚ ((2 : ℕ) / (3 : ℕ)), f ≠ 0 ∧ ¬ IsUnit f ∧ EPrimitive f := by
  have hr : (0 : ℚ) < (2 : ℕ) / (3 : ℕ) := by norm_num
  let x : M (((2 : ℕ) : ℚ) / (3 : ℕ)) := ⟨1, by simpa using pow_mem_M (((2 : ℕ) : ℚ) / (3 : ℕ)) 0⟩
  have hx : x ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
  let f : KM ℚ ((2 : ℕ) / (3 : ℕ)) := AddMonoidAlgebra.single 0 1 + AddMonoidAlgebra.single x 1
  have h0 : (0 : M (((2 : ℕ) : ℚ) / (3 : ℕ))) ∈ f.coeff.support := by
    simp [f, hx]
  have h1 : x ∈ f.coeff.support := by
    simp [f, hx.symm]
  have hf : f ≠ 0 := by intro h; rw [h] at h0; simp at h0
  refine ⟨f, hf, ?_, fun d hd h => ?_⟩
  · rw [isUnit_iff_deg hr hf]
    have h2 : (1 : ℚ) ≤ deg f := le_deg h1
    linarith
  · obtain ⟨t, ht⟩ := h 0 h0
    have e : (0 : ℚ) = d + t := congrArg Subtype.val ht
    have := M_nonneg' hr d
    have := M_nonneg' hr t
    exact hd (Subtype.ext (by show (d : ℚ) = 0; linarith))

/-- `M_{2/3}` is atomic, so Corollary D is not vacuous there. -/
example : AtomicM ((2 : ℕ) / (3 : ℕ)) := by
  rintro ⟨x, hx⟩
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    refine ⟨{⟨_, pow_mem_M _ n⟩}, ?_, by simp⟩
    intro a ha
    rw [Multiset.mem_singleton] at ha
    subst ha
    refine ⟨fun h => ?_, fun y z h => pow_atom (by norm_num) (by norm_num) (by norm_num) n y z
      (congrArg Subtype.val h).symm⟩
    have := congrArg Subtype.val h
    simp at this
  | zero => exact ⟨0, by simp, rfl⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨s, hs, h1⟩ := ihx
    obtain ⟨t, ht, h2⟩ := ihy
    refine ⟨s + t, fun a ha => ?_, by rw [Multiset.sum_add, h1, h2]; rfl⟩
    rcases Multiset.mem_add.1 ha with h | h
    exacts [hs a h, ht a h]

end BTQ42

#print axioms BTQ42.theoremA
#print axioms BTQ42.corollaryB
#print axioms BTQ42.corollaryC
#print axioms BTQ42.corollaryD
#print axioms BTQ42.main
