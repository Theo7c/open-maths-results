import CRIT.X2

/-! Example E4: a two-dimensional domain where part (2) fails and part (1) holds. -/

open IsLocalRing Pointwise MvPowerSeries

universe u

set_option linter.unusedVariables false

namespace TRACE216
namespace E4

/-- the exponents `(a, b)` of the monomials in `s³, t³, s⁴t², s⁵t` -/
def S : AddSubmonoid (Ex 2) where
  carrier := {e | (e 0 % 3 = 0 ∧ e 1 % 3 = 0) ∨ (e 0 % 3 = 1 ∧ e 1 % 3 = 2 ∧ 4 ≤ e 0) ∨
    (e 0 % 3 = 2 ∧ e 1 % 3 = 1 ∧ 5 ≤ e 0)}
  zero_mem' := Or.inl ⟨rfl, rfl⟩
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Finsupp.add_apply] at *; omega

/-- the exponents of the canonical module: generators `s`, `t` and `s⁵t²` over `k⟦s³, t³⟧` -/
def A : Set (Ex 2) := {e | (e 0 % 3 = 1 ∧ e 1 % 3 = 0) ∨ (e 0 % 3 = 0 ∧ e 1 % 3 = 1) ∨
    (e 0 % 3 = 2 ∧ e 1 % 3 = 2 ∧ 5 ≤ e 0)}

lemma mS {e : Ex 2} : e ∈ S ↔ (e 0 % 3 = 0 ∧ e 1 % 3 = 0) ∨ (e 0 % 3 = 1 ∧ e 1 % 3 = 2 ∧ 4 ≤ e 0) ∨
    (e 0 % 3 = 2 ∧ e 1 % 3 = 1 ∧ 5 ≤ e 0) := Iff.rfl
lemma mA {e : Ex 2} : e ∈ A ↔ (e 0 % 3 = 1 ∧ e 1 % 3 = 0) ∨ (e 0 % 3 = 0 ∧ e 1 % 3 = 1) ∨
    (e 0 % 3 = 2 ∧ e 1 % 3 = 2 ∧ 5 ≤ e 0) := Iff.rfl

lemma hA : Stab S A := by
  intro s hs a ha
  simp only [mS, mA, Finsupp.add_apply] at *; omega

variable (k : Type u) [Field k]

/-- the ring `k⟦s³, t³, s⁴t², s⁵t⟧` -/
abbrev R : Type u := RS k S
/-- its canonical module -/
abbrev W : Type u := VA k hA

instance noeth_all : IsNoetherian (R k) (PS k 2) := noeth_of_div 3 (by norm_num) fun e he => by
  have h0 : 3 ∣ e 0 := he 0
  have h1 : 3 ∣ e 1 := he 1
  rw [mS]; omega
instance : IsNoetherianRing (R k) := noeth_ring_of
instance : Module.Finite (R k) (W k) := inferInstance

noncomputable def β : Fin 3 → Ex 2 := ![x2 0 0, x2 4 2, x2 5 1]
noncomputable def ω : Fin 3 → Ex 2 := ![x2 5 2, x2 1 0, x2 0 1]

theorem canonical : ringKrullDim (R k) = (2 : ℕ) ∧ IsCM (R k) ∧ IsCanonical (R k) 2 (W k) := by
  refine mono_canonical (k := k) hA [x2 3 0, x2 0 3] ?_ ?_ ?_ ?_ (n := 3) (by norm_num) β ω ?_ ?_ ?_
    (x2 5 2) ?_ ?_ ?_ ?_
  · simp [mS]
  · intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> simp [ext2]
  · intro i hi a ha
    have : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases this with rfl | rfl
    · simp
    · simp only [SetLike.mem_coe] at *
      simp [mS, le2] at *; try omega
  · intro i hi a ha
    have : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases this with rfl | rfl
    · simp
    · simp [mA, le2] at *; try omega
  · intro i; fin_cases i <;> simp [β, mS]
  · intro i; fin_cases i <;> simp [ω, mA]
  · intro i j h
    have := congrArg (fun e : Ex 2 => e 0) h
    fin_cases i <;> fin_cases j <;> simp [β] at this ⊢
  · intro i; fin_cases i <;> simp [β, ω, ext2]
  · intro s hs
    rw [mem2]
    have hs : (s 0 % 3 = 0 ∧ s 1 % 3 = 0) ∨ (s 0 % 3 = 1 ∧ s 1 % 3 = 2 ∧ 4 ≤ s 0) ∨
      (s 0 % 3 = 2 ∧ s 1 % 3 = 1 ∧ 5 ≤ s 0) := hs
    by_cases h1 : 3 ≤ s 0 ∧ s 0 ≠ 4 ∧ s 0 ≠ 5
    · refine Or.inr (Or.inl ⟨le2.2 ?_, mS.2 ?_⟩) <;> simp <;> omega
    by_cases h2 : 3 ≤ s 1
    · refine Or.inr (Or.inr ⟨le2.2 ?_, mS.2 ?_⟩) <;> simp <;> omega
    have : (s 0 = 0 ∧ s 1 = 0) ∨ (s 0 = 4 ∧ s 1 = 2) ∨ (s 0 = 5 ∧ s 1 = 1) := by omega
    exact Or.inl (this.elim (fun h => ⟨0, ext2.2 h⟩) fun h => h.elim (fun h => ⟨1, ext2.2 h⟩)
      fun h => ⟨2, ext2.2 h⟩)
  · intro s hs
    rw [mem2]
    have hs : (s 0 % 3 = 1 ∧ s 1 % 3 = 0) ∨ (s 0 % 3 = 0 ∧ s 1 % 3 = 1) ∨
      (s 0 % 3 = 2 ∧ s 1 % 3 = 2 ∧ 5 ≤ s 0) := hs
    by_cases h1 : 3 ≤ s 0 ∧ s 0 ≠ 5
    · refine Or.inr (Or.inl ⟨le2.2 ?_, mA.2 ?_⟩) <;> simp <;> omega
    by_cases h2 : 3 ≤ s 1
    · refine Or.inr (Or.inr ⟨le2.2 ?_, mA.2 ?_⟩) <;> simp <;> omega
    have : (s 0 = 5 ∧ s 1 = 2) ∨ (s 0 = 1 ∧ s 1 = 0) ∨ (s 0 = 0 ∧ s 1 = 1) := by omega
    exact Or.inl (this.elim (fun h => ⟨0, ext2.2 h⟩) fun h => h.elim (fun h => ⟨1, ext2.2 h⟩)
      fun h => ⟨2, ext2.2 h⟩)
  · intro m hm
    simp at hm
    rcases hm with rfl | rfl <;> simp [mA, le2]

lemma hF : Face S {e | e 0 = 0 ∨ (e 0 = 3 ∧ e 1 = 0)} := by
  intro a ha b hb h; simp [mS] at *; omega
lemma hP : Face S {e | e 0 = 0} := by
  intro a ha b hb h; simp at *; omega
lemma h0 : Face S {e | e = 0} := by
  intro a ha b hb h; simp [ext2] at *; omega

theorem trace_eq : traceIdeal (R k) (W k) = mI k hF := by
  refine le_antisymm (trace_le_mI hA hF (x2 5 0) ?_ (n := 1) ![x2 1 0, x2 0 1] ?_ ?_)
    (mI_le_trace' hA hF (ι := Fin 2) ![x2 1 0, x2 0 1] ?_ ?_)
  · intro a ha; simp [mS, mA] at *; omega
  · intro i; fin_cases i <;> simp [mA]
  · intro u hu c hc h e he
    obtain ⟨h1, h2⟩ := h 1
    simp [le2, mS] at h1 h2
    simp [mS, mA, ext2] at hu hc he ⊢
    omega
  · intro i; fin_cases i <;> simp [mA]
  · intro e he h
    simp [mS] at he h
    by_cases h4 : 4 ≤ e 0
    · refine ⟨0, ?_, fun a ha => ?_⟩
      · simp [le2]; omega
      · simp [mS, mA] at ha ⊢; omega
    · refine ⟨1, ?_, fun a ha => ?_⟩
      · simp [le2]; omega
      · simp [mS, mA] at ha ⊢; omega

/-- the prime `(s³, s⁴t², s⁵t)` -/
instance pP : (mI k hP).IsPrime := mI_prime (fun a ha b hb => by simp at *; omega) rfl

lemma ass_P : mI k hP ∈ associatedPrimes (R k) (R k ⧸ traceIdeal (R k) (W k)) := by
  rw [trace_eq]
  exact ass_of_elem (mon k S (x2 0 3)) (mI_colon (by simp [mS]) fun e he => by simp [mS] at *; try omega)

lemma ass_max : maximalIdeal (R k) ∈ associatedPrimes (R k) (R k ⧸ traceIdeal (R k) (W k)) := by
  rw [trace_eq, max_eq_mI h0 fun e => Iff.rfl]
  have : (mI k h0).IsPrime := by rw [← max_eq_mI h0 fun e => Iff.rfl]; infer_instance
  exact ass_of_elem (mon k S (x2 3 0)) (mI_colon (by simp [mS]) fun e he => by
    simp [mS, ext2] at *; try omega)

lemma lt_max : mI k hP < maximalIdeal (R k) := by
  rw [max_eq_mI h0 fun e => Iff.rfl]
  exact mI_lt (m := x2 0 3) (fun e _ h => by simp at *; simp [h]) (by simp [mS]) (by simp) (by simp [ext2])

/-- **Example E4.** A two-dimensional Cohen-Macaulay local domain where part (2) of the question has the
answer no and part (1) has the answer yes. -/
theorem main : IsDomain (R k) ∧ ringKrullDim (R k) = (2 : ℕ) ∧ IsCM (R k) ∧ IsCanonical (R k) 2 (W k) ∧
    (∃ (M : Type u) (_ : AddCommGroup M) (_ : Module (R k) M),
      Module.Finite (R k) M ∧ traceIdeal (R k) (W k) = annExt (R k) M (R k) (2 + 1)) ∧
    ∃ h : ℕ, codimNG (R k) = h ∧ ∀ (T : Type u) [AddCommGroup T] [Module (R k) T],
      IsTranspose (R k) (W k) T → traceIdeal (R k) (W k) ≠ annExt (R k) T (R k) (h + 1) := by
  obtain ⟨hd, hCM, hW⟩ := canonical k
  refine ⟨inferInstance, hd, hCM, hW, yes1_of hd hCM hW fun q hq hqm => ?_,
    no2_of hd hCM hW (ass_P k) (ass_max k) (height_ne hd (lt_max k))⟩
  have hqp : q.IsPrime := hq.1
  obtain ⟨b, hb⟩ := elem_of_ass hq
  rw [trace_eq] at hb ⊢
  have h1 : mI k hP ≤ q := fun f hf => by
    have : f * f ∈ mI k hF := sq_mem (fun a ha b hb h1 h2 => by simp [mS] at *; omega) hf
    have : f * f ∈ q := (hb _).2 (Ideal.mul_mem_right _ _ this)
    exact (hqp.mem_or_mem this).elim id id
  have h2 : mI k hP ≠ ⊥ := fun h => by
    have : mon k S (x2 3 0) ∈ mI k hP := (mon_mem_mI (by simp [mS])).2 (by simp)
    rw [h, Submodule.mem_bot] at this
    have h2 := congrArg (fun f : R k => coeff (x2 3 0) (f : PS k 2)) this
    simp only [mon_coe (k := k) (S := S) (m := x2 3 0) (by simp [mS]), coeff_monomial_same] at h2
    exact one_ne_zero h2
  have := (dim_two hd h2 h1).resolve_right hqm
  subst this
  refine ⟨mon k S (x2 0 3), fun h => (mon_mem_mI (by simp [mS])).1 h (by simp), fun r hr => ?_⟩
  rw [mul_comm]
  exact (mI_colon (by simp [mS]) (fun e he => by simp [mS] at *; try omega) r).1 hr

end E4
end TRACE216
