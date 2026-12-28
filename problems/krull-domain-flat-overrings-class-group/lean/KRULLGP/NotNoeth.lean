import KRULLGP.Limit

/-! A5: the degree-zero part `R` of the union is not Noetherian. -/

universe u

namespace KRULLGP

/-- If `R = T_0` is Noetherian then `T_{-1}` is finite over `R`; as `R` acts on `T / P` through `k`,
the image of `T_{-1}` in `T / P` is finite-dimensional. -/
theorem Cox.not_noetherian {k T : Type u} [Field k] [CommRing T] [IsDomain T] [Algebra k T]
    (D : Cox k T) (hc : ∀ c ∈ D.H 0, ∃ a : k, c - algebraMap k T a ∈ D.P)
    (v : ℕ → T) (hv : ∀ n, v n ∈ D.H (-1))
    (hli : LinearIndependent k fun n => Ideal.Quotient.mk D.P (v n)) : ¬ IsNoetherianRing D.R := by
  classical
  intro hN
  obtain ⟨p, hp, hpp⟩ := D.deg_one
  let J : Ideal D.R :=
    { carrier := {r | ∃ w ∈ D.H (-1), (r : T) = p * w}
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      add_mem' := by
        rintro r s ⟨w, hw, e⟩ ⟨w', hw', e'⟩
        exact ⟨w + w', add_mem hw hw', by
          change (r : T) + s = _
          rw [e, e', mul_add]⟩
      smul_mem' := by
        rintro c r ⟨w, hw, e⟩
        exact ⟨c * w, by simpa using D.mul_mem c.2 hw, by
          change (c : T) * r = _
          rw [e, mul_left_comm]⟩ }
  obtain ⟨S, hS⟩ := (isNoetherianRing_iff_ideal_fg _).1 hN J
  have hSJ : ∀ s ∈ S, ∃ w, (s : T) = p * w := fun s hs => by
    have h : s ∈ J := hS ▸ Submodule.subset_span hs
    obtain ⟨w, -, e⟩ := h
    exact ⟨w, e⟩
  let g : D.R → T ⧸ D.P := fun s => if h : ∃ w, (s : T) = p * w then Ideal.Quotient.mk D.P h.choose else 0
  have key : ∀ r ∈ Submodule.span D.R (S : Set D.R), ∃ w, (r : T) = p * w ∧
      Ideal.Quotient.mk D.P w ∈ Submodule.span k (g '' (S : Set D.R)) := by
    intro r hr
    induction hr using Submodule.span_induction with
    | mem s hs =>
      have h := hSJ s hs
      refine ⟨h.choose, h.choose_spec, Submodule.subset_span ⟨s, hs, ?_⟩⟩
      exact dif_pos h
    | zero => exact ⟨0, by simp, by rw [map_zero]; exact zero_mem _⟩
    | add r s _ _ h h' =>
      obtain ⟨w, e, hw⟩ := h
      obtain ⟨w', e', hw'⟩ := h'
      refine ⟨w + w', ?_, by rw [map_add]; exact add_mem hw hw'⟩
      change (r : T) + s = _
      rw [e, e', mul_add]
    | smul c r _ h =>
      obtain ⟨w, e, hw⟩ := h
      obtain ⟨a, ha⟩ := hc c c.2
      refine ⟨c * w, ?_, ?_⟩
      · change (c : T) * r = _
        rw [e, mul_left_comm]
      · have h1 : Ideal.Quotient.mk D.P (c * w) = a • Ideal.Quotient.mk D.P w := by
          rw [map_mul, Ideal.Quotient.eq.2 ha, Algebra.smul_def]; rfl
        rw [h1]; exact Submodule.smul_mem _ _ hw
  have hfin : Finite (g '' (S : Set D.R)) := (S.finite_toSet.image g).to_subtype
  have := hli.finite_of_le_span_finite _ (g '' (S : Set D.R)) (by
    rintro _ ⟨n, rfl⟩
    have h0 : p * v n ∈ D.H 0 := by simpa using D.mul_mem hp (hv n)
    have hm : (⟨p * v n, h0⟩ : D.R) ∈ J := ⟨v n, hv n, rfl⟩
    rw [← hS] at hm
    obtain ⟨w, e, hw⟩ := key _ hm
    have e' : v n = w := mul_left_cancel₀ hpp.ne_zero e
    change Ideal.Quotient.mk D.P (v n) ∈ _
    rw [e']; exact hw)
  exact not_finite ℕ

namespace Stg
open Adj
variable {k : Type u} [Field k] (X : Stg k)

theorem algebraMap_L (m : ℕ) (a : k) : algebraMap k X.L a = X.of m ((X.seq m).G.al a) := by
  rw [← (X.F_nice 0 m (Nat.zero_le m)).al a, of_F]; rfl

/-- `R` acts on `T / P` through `k`. -/
theorem const_mod_P {c : X.L} (hc : c ∈ X.LH 0) : ∃ a : k, c - algebraMap k X.L a ∈ X.LP := by
  obtain ⟨m, t, rfl⟩ := X.ex c
  rw [mem_LH] at hc
  obtain ⟨a, -, h⟩ := ((X.seq m).G.gp t).2.2
  rw [hc.coeff] at h
  exact ⟨a, by rw [X.algebraMap_L m, ← map_sub, mem_LP]; exact h⟩

/-- Associates of a bad prime of degree zero have degree zero. -/
theorem rep_deg {p : X.T} (h0 : X.G.Hm 0 p) (hp : p ≠ 0) (i : X.Idx) (h : i.1 = Associates.mk p) :
    X.drep i = 0 := by
  obtain ⟨v, hv⟩ := Associates.mk_eq_mk_iff_associated.1 ((X.rep_mk i).trans h)
  have h1 : X.G.Hm 0 (v * X.rep i) := by rwa [mul_comm, hv]
  obtain ⟨e, he⟩ := h1.factor (by rwa [mul_comm, hv])
  have h2 := (he.mul (X.drep_spec i)).unique h1 (by rwa [mul_comm, hv])
  rcases lt_trichotomy e 0 with h | h | h
  · exact (X.G.hN.ne_top (Ideal.eq_top_of_isUnit_mem _ (he.memN h) v.isUnit)).elim
  · omega
  · exact (X.G.hP.ne_top (Ideal.eq_top_of_isUnit_mem _ (he.memP h) v.isUnit)).elim

/-- Infinitely many bad primes of degree zero in the first stage give infinitely many elements of degree
`-1` that are linearly independent modulo `P`. -/
theorem exists_indep (u : ℕ → X.T) (hb : ∀ n, X.Bad (u n)) (h0 : ∀ n, X.G.Hm 0 (u n))
    (hne : ∀ m n, m ≠ n → ¬ u m ∣ u n) : ∃ v : ℕ → X.L, (∀ n, v n ∈ X.LH (-1)) ∧
      LinearIndependent k fun n => Ideal.Quotient.mk X.LP (v n) := by
  classical
  let i : ℕ → X.Idx := fun n => ⟨Associates.mk (u n), u n, hb n, rfl⟩
  have hi : Function.Injective i := fun m n h => by
    by_contra hmn
    exact hne m n hmn (Associates.mk_eq_mk_iff_associated.1 (congrArg Subtype.val h)).dvd
  have hN := fun i => (X.rep_bad i).2.1
  have hP := fun i => (X.rep_bad i).2.2
  let w : ℕ → (X.seq 1).T := fun n => x X.rep (i n)
  refine ⟨fun n => X.of 1 (w n), fun n => (X.mem_LH (-1) 1 (w n)).2 ?_, ?_⟩
  · have h := X.G.step_x X.rep X.drep X.drep_spec hN hP (i n)
    rw [X.rep_deg (h0 n) (hb n).1.1.ne_zero (i n) rfl] at h
    rw [show (-(|(0 : ℤ)| + 1)) = -1 by simp] at h
    exact h
  rw [linearIndependent_iff']
  intro s g hs j hj
  have e1 : ∑ n ∈ s, g n • Ideal.Quotient.mk X.LP (X.of 1 (w n)) =
      Ideal.Quotient.mk X.LP (X.of 1 (∑ n ∈ s, (X.seq 1).G.al (g n) * w n)) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, map_mul, ← X.algebraMap_L 1, Algebra.smul_def]; rfl
  rw [e1, Ideal.Quotient.eq_zero_iff_mem, mem_LP] at hs
  have e2 : X.G.φP X.rep hP (∑ n ∈ s, c X.rep (X.G.al (g n)) * x X.rep (i n)) = 0 := hs
  rw [map_sum] at e2
  have e3 := congrArg (MvPolynomial.eval fun l => if l = i j then 1 else 0) e2
  rw [map_sum, map_zero, Finset.sum_eq_single j] at e3
  · rw [map_mul, GS.φP, lift_c, lift_x, RingHom.comp_apply, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, if_pos rfl, mul_one, Ideal.Quotient.eq_zero_iff_mem] at e3
    exact GS.al_eq_zero X.G X.G.hP e3
  · intro n _ hn
    rw [map_mul, GS.φP, lift_c, lift_x, RingHom.comp_apply, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, if_neg fun h => hn (hi h), mul_zero]
  · exact fun h => (h hj).elim

end Stg
end KRULLGP
