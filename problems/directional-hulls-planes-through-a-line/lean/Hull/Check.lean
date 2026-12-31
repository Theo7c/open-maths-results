/-
Copyright 2026 Theo7c. Released under the Apache License 2.0.
Written by an AI model (Claude, Anthropic).
-/
import Hull.Main

/-!
# Sanity checks: the hypotheses hold for concrete planes, and the hull is not trivial
-/

namespace ThreePlanes

open Module

/-- The hull contains the set. -/
theorem subset_hull (D : Set (Fin 3 → ℝ)) (K : Finset (Fin 3 → ℝ)) (hK : K.Nonempty) :
    (K : Set (Fin 3 → ℝ)) ⊆ hull D K hK := fun _ hx f _ => Finset.le_sup' f hx

/-- The hull contains every segment in a direction of `D` between two points of the set. -/
theorem segment_hull {D : Set (Fin 3 → ℝ)} {K : Finset (Fin 3 → ℝ)} (hK : K.Nonempty)
    {x y : Fin 3 → ℝ} (hx : x ∈ K) (hy : y ∈ K) (h : y - x ∈ D) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    x + t • (y - x) ∈ hull D K hK := by
  intro f hf
  have k := (hf x _ h).2 (Set.mem_univ 0) (Set.mem_univ 1) (sub_nonneg.2 h1) h0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, zero_smul, add_zero, one_smul,
    add_sub_cancel] at k
  have a := mul_le_mul_of_nonneg_left (Finset.le_sup' f hx) (sub_nonneg.2 h1)
  have b := mul_le_mul_of_nonneg_left (Finset.le_sup' f hy) h0
  linarith

/-- The hull is bounded by every linear function. -/
theorem hull_linear {D : Set (Fin 3 → ℝ)} {K : Finset (Fin 3 → ℝ)} (hK : K.Nonempty)
    (l : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) {x : Fin 3 → ℝ} (hx : x ∈ hull D K hK) : l x ≤ K.sup' hK l := by
  refine hx l fun x v _ => ⟨convex_univ, fun s _ t _ a b _ _ h => le_of_eq ?_⟩
  simp only [map_add, map_smul, smul_eq_mul]
  linear_combination (-(l x)) * h

/-- The plane `a x + b y = 0`. -/
def pl (a b : ℝ) : Submodule ℝ (Fin 3 → ℝ) :=
  LinearMap.ker (a • LinearMap.proj 0 + b • LinearMap.proj 1 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ)

theorem mem_pl {a b : ℝ} {v : Fin 3 → ℝ} : v ∈ pl a b ↔ a * v 0 + b * v 1 = 0 := by
  simp [pl]

theorem finrank_pl {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) : finrank ℝ (pl a b) = 2 := by
  set l : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := a • LinearMap.proj 0 + b • LinearMap.proj 1 with hl
  have hs : Function.Surjective l := by
    refine LinearMap.surjective fun h0 => ?_
    rcases h with h | h
    · exact h (by simpa [hl] using LinearMap.congr_fun h0 (Pi.single 0 1))
    · exact h (by simpa [hl] using LinearMap.congr_fun h0 (Pi.single 1 1))
  have := l.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hs, finrank_top] at this
  simp only [finrank_self, finrank_fintype_fun_eq_card, Fintype.card_fin] at this
  show finrank ℝ (LinearMap.ker l) = 2
  omega

/-- The planes `y = 0`, `x = 0`, `x = y`, which contain the vertical axis. -/
def planes : Fin 3 → Submodule ℝ (Fin 3 → ℝ) := ![pl 0 1, pl 1 0, pl 1 (-1)]

theorem planes_injective : Function.Injective planes := by
  have m0 : ![(1 : ℝ), 0, 0] ∈ pl 0 1 := by simp [mem_pl]
  have m1 : ![(0 : ℝ), 1, 0] ∈ pl 1 0 := by simp [mem_pl]
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso
       simp only [planes, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] at h
       first
         | (rw [h] at m0; simp [mem_pl] at m0)
         | (rw [← h] at m0; simp [mem_pl] at m0)
         | (rw [h] at m1; simp [mem_pl] at m1)
         | (rw [← h] at m1; simp [mem_pl] at m1))

/-- The main theorem applies to these planes and every nonempty finite set. -/
example (K : Finset (Fin 3 → ℝ)) (hK : K.Nonempty) :
    SemialgebraicOfDegree 2 (hull (⋃ i, (planes i : Set (Fin 3 → ℝ))) K hK) := by
  refine hull_three_planes planes ?_ planes_injective
    (Submodule.span ℝ {Pi.single 2 1}) (finrank_span_singleton (by simp)) ?_ K hK
  · intro i
    fin_cases i <;> exact finrank_pl (by norm_num)
  · intro i
    rw [Submodule.span_singleton_le_iff_mem]
    fin_cases i <;> simp [planes, mem_pl]

/-- "Semialgebraic" is a real restriction: the graph-like set `{x | ∃ n : ℕ, x 0 = n}` is not of
this kind. -/
theorem not_semialgebraic : ¬ Semialgebraic {x : Fin 3 → ℝ | ∃ n : ℕ, x 0 = n} := by
  rintro ⟨d, ι, hι, p₀, p₁, -, -, h⟩
  classical
  -- one of the pieces contains infinitely many of the points `(n, 0, 0)`
  have hmem : ∀ n : ℕ, ∃ i, (Pi.single 0 (n : ℝ) : Fin 3 → ℝ) ∈
      {x | (∀ p ∈ p₀ i, MvPolynomial.eval x p = 0) ∧ ∀ p ∈ p₁ i, 0 < MvPolynomial.eval x p} := by
    intro n
    have : (Pi.single 0 (n : ℝ) : Fin 3 → ℝ) ∈ {x : Fin 3 → ℝ | ∃ n : ℕ, x 0 = n} := ⟨n, by simp⟩
    rw [h] at this
    exact Set.mem_iUnion.1 this
  choose g hg using hmem
  obtain ⟨i, hi⟩ := Finite.exists_infinite_fiber g
  have hinf : (g ⁻¹' {i}).Infinite := Set.infinite_coe_iff.1 hi
  -- restrict polynomials to the first axis
  let ρ : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] Polynomial ℝ :=
    MvPolynomial.aeval (Pi.single 0 Polynomial.X : Fin 3 → Polynomial ℝ)
  have hρ : ∀ (p : MvPolynomial (Fin 3) ℝ) (t : ℝ),
      (ρ p).eval t = MvPolynomial.eval (Pi.single 0 t : Fin 3 → ℝ) p := by
    intro p t
    have : (Polynomial.evalRingHom t).comp (ρ : MvPolynomial (Fin 3) ℝ →+* Polynomial ℝ) =
        MvPolynomial.eval (Pi.single 0 t : Fin 3 → ℝ) := by
      refine MvPolynomial.ringHom_ext (fun c => by simp [ρ]) fun j => ?_
      by_cases hj : j = 0
      · subst hj; simp [ρ]
      · simp [ρ, Pi.single_eq_of_ne hj]
    exact RingHom.congr_fun this p
  obtain ⟨n, hn⟩ := hinf.nonempty
  have hn : g n = i := hn
  -- the equations vanish on the whole axis
  have h0 : ∀ p ∈ p₀ i, ρ p = 0 := by
    intro p hp
    refine Polynomial.eq_zero_of_infinite_isRoot _ (Set.Infinite.mono ?_
      (hinf.image (Nat.cast_injective (R := ℝ)).injOn))
    rintro _ ⟨k, hk, rfl⟩
    have hk : g k = i := hk
    have := (hg k).1 p (by rw [hk]; exact hp)
    show (ρ p).eval (k : ℝ) = 0
    rw [hρ]; exact this
  -- the inequalities persist near `n`
  have ev : ∀ᶠ t in nhds (n : ℝ), ∀ p ∈ p₁ i, 0 < (ρ p).eval t := by
    rw [Filter.eventually_all_finset]
    intro p hp
    refine ((ρ p).continuous.tendsto (n : ℝ)).eventually_const_lt ?_
    rw [hρ]; exact (hg n).2 p (by rw [hn]; exact hp)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 ev
  set t : ℝ := n + min (ε / 2) (1 / 2) with ht
  have t1 : 0 < min (ε / 2) (1 / 2 : ℝ) := lt_min (by positivity) (by norm_num)
  have t2 : min (ε / 2) (1 / 2 : ℝ) ≤ 1 / 2 := min_le_right _ _
  have t3 : min (ε / 2) (1 / 2 : ℝ) ≤ ε / 2 := min_le_left _ _
  have hd : dist t n < ε := by
    rw [Real.dist_eq, ht, add_sub_cancel_left, abs_of_pos t1]; linarith
  have : (Pi.single 0 t : Fin 3 → ℝ) ∈ {x : Fin 3 → ℝ | ∃ n : ℕ, x 0 = n} := by
    rw [h]
    refine Set.mem_iUnion.2 ⟨i, fun p hp => ?_, fun p hp => ?_⟩
    · rw [← hρ, h0 p hp, Polynomial.eval_zero]
    · rw [← hρ]; exact hb hd p hp
  obtain ⟨k, hk⟩ := this
  rw [Pi.single_eq_same] at hk
  have a1 : (n : ℝ) < k := by linarith
  have a2 : (k : ℝ) < n + 1 := by linarith
  have a1 : n < k := by exact_mod_cast a1
  have a2 : k < n + 1 := by exact_mod_cast a2
  omega

end ThreePlanes

#print axioms ThreePlanes.hull_three_planes
#print axioms ThreePlanes.no_example
#print axioms ThreePlanes.not_semialgebraic
