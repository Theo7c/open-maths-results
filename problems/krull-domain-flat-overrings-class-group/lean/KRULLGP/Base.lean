import KRULLGP.Stage

/-! The starting ring `k[a,b,s,t]`, `deg a = deg b = 1`, `deg s = deg t = -1`. -/

universe u

namespace KRULLGP
open MvPolynomial

variable (k : Type u) [Field k]

/-- Variables: `(true, _)` are `a, b`; `(false, _)` are `s, t`. -/
abbrev T0 := MvPolynomial (Bool × Bool) k

def sg (b : Bool) : ℤ := if b then 1 else -1

noncomputable def δ0 : T0 k →+* LaurentPolynomial (T0 k) :=
  eval₂Hom (AddMonoidAlgebra.singleZeroRingHom.comp C) (fun i => .single (sg i.1) (X i))

/-- Kill the variables `(b, _)`. -/
noncomputable def ρ (b : Bool) : T0 k →+* T0 k := eval₂Hom C (fun i => if i.1 = b then 0 else X i)

theorem δ0_C (a : k) : δ0 k (C a) = .single 0 (C a) := by simp [δ0]
theorem δ0_X (i) : δ0 k (X i) = .single (sg i.1) (X i) := by simp [δ0]
theorem ρ_X (b i) : ρ k b (X i) = if i.1 = b then 0 else X i := by simp [ρ]

noncomputable def G0 : GS k (T0 k) where
  al := C
  δ := δ0 k
  ε t := by
    induction t using MvPolynomial.induction_on with
    | C a => rw [δ0_C, ev_single]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, hp, δ0_X, ev_single]
  N := RingHom.ker (ρ k false)
  P := RingHom.ker (ρ k true)
  hN := RingHom.ker_isPrime _
  hP := RingHom.ker_isPrime _
  δ_al := δ0_C k
  gp t := by
    induction t using MvPolynomial.induction_on with
    | C a =>
      rw [δ0_C]
      have h : ∀ n : ℤ, n ≠ 0 → (AddMonoidAlgebra.single 0 (C a) : LaurentPolynomial (T0 k)).coeff n = 0 := by
        intro n hn
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (Ne.symm hn)]
      have h0 : (AddMonoidAlgebra.single 0 (C a) : LaurentPolynomial (T0 k)).coeff 0 = C a := by
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      refine ⟨fun n hn => by rw [h n hn.ne]; exact zero_mem _, fun n hn => by rw [h n hn.ne']; exact zero_mem _,
        a, ?_, ?_⟩ <;> rw [h0, sub_self] <;> exact zero_mem _
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul, δ0_X]
      obtain ⟨b, j⟩ := i
      cases b
      · exact hp.mul_neg (by rw [RingHom.mem_ker, ρ_X]; simp) (by simp [sg])
      · exact hp.mul_pos (by rw [RingHom.mem_ker, ρ_X]; simp) (by simp [sg])

theorem G0_hm (i) : (G0 k).Hm (sg i.1) (X i) := δ0_X k i

theorem G0_good (i) : ¬ ((X i : T0 k) ∈ (G0 k).N ∧ (X i : T0 k) ∈ (G0 k).P) := by
  rintro ⟨h1, h2⟩
  obtain ⟨b, j⟩ := i
  change _ ∈ RingHom.ker _ at h1 h2
  rw [RingHom.mem_ker, ρ_X] at h1 h2
  cases b
  · simp at h2
  · simp at h1

theorem X_not_dvd {i j : Bool × Bool} (h : i ≠ j) : ¬ (X i : T0 k) ∣ X j := by
  rw [X_dvd_X]; simpa using h

end KRULLGP
