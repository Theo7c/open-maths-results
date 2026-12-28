import BERG21.ThmB

/-! Theorem B, part 4: the reals and henselian discretely valued fields. -/

open Cardinal MvPolynomial

universe u

namespace BERG21

theorem theoremB4Real : TheoremB4Real := by
  intro h
  obtain ⟨x, hx⟩ := h.countable_family le_rfl (X := Option ℕ) (ι := ℕ)
    (fun n => X none - C (n : ℝ) - X (some n) ^ 2) (by
      intro s
      refine ⟨fun o => o.elim (s.sup id : ℕ) fun n => √((s.sup id : ℕ) - n : ℝ), fun n hn => ?_⟩
      have h1 : (n : ℝ) ≤ (s.sup id : ℕ) := by exact_mod_cast Finset.le_sup (f := id) hn
      simp only [map_sub, map_pow, eval_X, eval_C, Option.elim]
      rw [Real.sq_sqrt (by linarith)]; ring)
  obtain ⟨n, hn⟩ := exists_nat_gt (x none)
  have := hx n
  simp only [map_sub, map_pow, eval_X, eval_C] at this
  nlinarith [sq_nonneg (x (some n))]

section
variable {O k : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field k] [Algebra O k] [IsFractionRing O k]

/-- Hensel: `z^2 + z = π o^2` is solvable in `O`. -/
theorem hensel_solve [HenselianLocalRing O] {π : O} (hπ : Irreducible π) (o : O) :
    ∃ z : O, z ^ 2 + z = π * o ^ 2 := by
  have hc : π * o ^ 2 ∈ IsLocalRing.maximalIdeal O :=
    Ideal.mul_mem_right _ _ ((IsLocalRing.mem_maximalIdeal _).2 hπ.not_isUnit)
  generalize π * o ^ 2 = c at hc ⊢
  have hm : (Polynomial.X ^ 2 + Polynomial.X - Polynomial.C c : Polynomial O).Monic := by
    monicity!
  obtain ⟨z, hz, -⟩ := HenselianLocalRing.is_henselian _ hm 0
    (by simpa [-IsLocalRing.mem_maximalIdeal] using hc) (by simp)
  refine ⟨z, ?_⟩
  simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at hz
  exact sub_eq_zero.1 hz

/-- If `z^2 + z = π y^2` is solvable in `k`, then `y` is integral. -/
theorem integral_of_solve {π : O} (hπ : Irreducible π) {y z : k}
    (h : z ^ 2 + z = algebraMap O k π * y ^ 2) : ∃ o : O, algebraMap O k o = y := by
  have hinj : Function.Injective (algebraMap O k) := IsFractionRing.injective O k
  by_contra hy
  have hy0 : y ≠ 0 := by rintro rfl; exact hy ⟨0, map_zero _⟩
  obtain ⟨w, hw⟩ := (ValuationRing.isInteger_or_isInteger O y).resolve_left hy
  have hwy : algebraMap O k w * y = 1 := by rw [hw]; exact inv_mul_cancel₀ hy0
  have hw0 : w ≠ 0 := by rintro rfl; simp at hwy
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hw0 hπ
  have hn : n ≠ 0 := by
    rintro rfl
    refine hy ⟨↑u⁻¹, ?_⟩
    have h1 : algebraMap O k (↑u⁻¹) * algebraMap O k w = 1 := by
      rw [← map_mul, hu]; simp
    calc _ = algebraMap O k (↑u⁻¹) * (algebraMap O k w * y) := by rw [hwy, mul_one]
      _ = y := by rw [← mul_assoc, h1, one_mul]
  have key : (z ^ 2 + z) * algebraMap O k w ^ 2 = algebraMap O k π := by
    rw [h, mul_assoc, ← mul_pow, mul_comm y, hwy]; ring
  by_cases hz : ∃ o : O, algebraMap O k o = z
  · obtain ⟨o, rfl⟩ := hz
    have h1 : (o ^ 2 + o) * w ^ 2 = π := hinj (by simpa using key)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
    apply hπ.not_isUnit
    refine IsUnit.of_mul_eq_one ((o ^ 2 + o) * (u * π ^ m) ^ 2) (mul_left_cancel₀ hπ.ne_zero ?_)
    rw [mul_one]
    conv_rhs => rw [← h1, hu]
    rw [pow_succ]; ring
  · have hz0 : z ≠ 0 := by rintro rfl; exact hz ⟨0, map_zero _⟩
    obtain ⟨s, hs⟩ := (ValuationRing.isInteger_or_isInteger O z).resolve_left hz
    have hsz : algebraMap O k s * z = 1 := by rw [hs]; exact inv_mul_cancel₀ hz0
    have hs0 : s ≠ 0 := by rintro rfl; simp at hsz
    have hsu : ¬ IsUnit s := by
      rintro ⟨v, rfl⟩
      refine hz ⟨↑v⁻¹, ?_⟩
      have h1 : algebraMap O k (↑v⁻¹) * algebraMap O k v = 1 := by
        rw [← map_mul]; simp
      calc _ = algebraMap O k (↑v⁻¹) * (algebraMap O k v * z) := by rw [hsz, mul_one]
        _ = z := by rw [← mul_assoc, h1, one_mul]
    have h1s : IsUnit (1 + s) := by
      refine (IsLocalRing.isUnit_or_isUnit_of_isUnit_add (a := 1 + s) (b := -s) (by simp)).resolve_right ?_
      simpa using hsu
    have h1 : (1 + s) * w ^ 2 = π * s ^ 2 := by
      apply hinj
      simp only [map_mul, map_add, map_pow, map_one]
      calc _ = (algebraMap O k s * z) ^ 2 * algebraMap O k w ^ 2
            + algebraMap O k s * (algebraMap O k s * z) * algebraMap O k w ^ 2 := by rw [hsz]; ring
        _ = algebraMap O k s ^ 2 * ((z ^ 2 + z) * algebraMap O k w ^ 2) := by ring
        _ = _ := by rw [key]; ring
    obtain ⟨m, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hs0 hπ
    obtain ⟨t, ht⟩ := h1s
    have e1 := IsDiscreteValuationRing.addVal_def ((1 + s) * w ^ 2) (t * u ^ 2) hπ (2 * n)
      (by rw [← ht, hu]; push_cast; ring)
    have e2 := IsDiscreteValuationRing.addVal_def ((1 + s) * w ^ 2) (v ^ 2) hπ (2 * m + 1)
      (by rw [h1, hv]; push_cast; ring)
    have e3 : 2 * n = 2 * m + 1 := by exact_mod_cast e1.symm.trans e2
    omega
end

theorem theoremB4Henselian : TheoremB4Henselian.{u} := by
  intro O k _ _ _ _ _ _ _ h
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hinj : Function.Injective (algebraMap O k) := IsFractionRing.injective O k
  let a := algebraMap O k
  choose z hz using hensel_solve hπ
  -- variables: `inl false = x`, `inl true = x'`, `inr (inl n) = y n`, `inr (inr n) = z n`
  obtain ⟨x, hx⟩ := h.countable_family le_rfl (X := Bool ⊕ (ℕ ⊕ ℕ)) (ι := Option (ℕ ⊕ ℕ))
    (fun i => match i with
      | none => X (.inl false) * X (.inl true) - 1
      | some (.inl n) => X (.inl false) - C (a π ^ n) * X (.inr (.inl n))
      | some (.inr n) => X (.inr (.inr n)) ^ 2 + X (.inr (.inr n))
          - C (a π) * X (.inr (.inl n)) ^ 2) (by
      intro s
      let g : Option (ℕ ⊕ ℕ) → ℕ := fun i => match i with
        | some (.inl n) => n
        | _ => 0
      let N := s.sup g
      have hπ0 : a π ≠ 0 := by simpa [a] using hπ.ne_zero
      refine ⟨Sum.elim (fun b => if b then (a π ^ N)⁻¹ else a π ^ N)
        (Sum.elim (fun n => a (π ^ (N - n))) fun n => a (z (π ^ (N - n)))), ?_⟩
      rintro (_ | n | n) hi
      · simp [hπ0]
      · have hn : n ≤ N := Finset.le_sup (f := g) hi
        simp [← pow_add, Nat.add_sub_cancel' hn]
      · have := congrArg a (hz (π ^ (N - n)))
        simp only [map_sub, map_add, map_pow, map_mul, eval_X, eval_C, Sum.elim_inr,
          Sum.elim_inl] at this ⊢
        rw [this, sub_self])
  have h0 := hx none
  have h1 := fun n => hx (some (.inl n))
  have h2 := fun n => hx (some (.inr n))
  simp only [map_sub, map_add, map_mul, map_pow, eval_X, eval_C, map_one, sub_eq_zero] at h0 h1 h2
  choose o ho using fun n => integral_of_solve (O := O) hπ (h2 n)
  have h3 : ∀ n, o 0 = π ^ n * o n := fun n => hinj (by
    rw [map_mul, map_pow, ho, ho, ← h1 n]
    simpa using (h1 0).symm)
  have ho0 : o 0 = 0 := by
    by_contra hne
    obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne hπ
    have : π ^ (m + 1) ∣ ↑u * π ^ m := hu ▸ ⟨_, h3 (m + 1)⟩
    rw [Units.dvd_mul_left, pow_dvd_pow_iff hπ.ne_zero hπ.not_isUnit] at this
    omega
  have h4 : x (.inl false) = 0 := by
    rw [h1 0, ← ho 0, ho0]; simp
  rw [h4, zero_mul] at h0
  exact zero_ne_one h0

/-- `Q_p` fails `(C_ω)`. -/
theorem padic_fails (p : ℕ) [Fact p.Prime] : ¬ HasC ℵ₀ ℚ_[p] := by
  have : HenselianLocalRing ℤ_[p] := by
    refine ⟨fun f hf a h1 h2 => ?_⟩
    exact HenselianRing.is_henselian (I := IsLocalRing.maximalIdeal ℤ_[p]) f hf a h1
      (h2.map (Ideal.Quotient.mk _))
  exact theoremB4Henselian ℤ_[p] ℚ_[p]

/-- `K((t))` fails `(C_ω)`. -/
theorem laurent_fails (K : Type u) [Field K] : ¬ HasC ℵ₀ (LaurentSeries K) := by
  have : HenselianLocalRing (PowerSeries K) := by
    refine ⟨fun f hf a h1 h2 => ?_⟩
    rw [PowerSeries.maximalIdeal_eq_span_X] at h1 ⊢
    exact HenselianRing.is_henselian f hf a h1 (h2.map (Ideal.Quotient.mk _))
  exact theoremB4Henselian (PowerSeries K) (LaurentSeries K)

end BERG21
