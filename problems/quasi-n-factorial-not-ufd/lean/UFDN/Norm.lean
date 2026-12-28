import UFDN.Sub

/-! `R[x, a/x]` is integrally closed if `R` is (paper, 1e): it is `R[x,1/x] ∩ R[y,1/y]`. -/

namespace UFDN
universe u
noncomputable section

theorem icl_elem {P K : Type*} [CommRing P] [IsDomain P] [Field K] [IsIntegrallyClosed P]
    (ψ : P →+* K) (hψ : Function.Injective ψ) {F G : P} (hG : G ≠ 0) {z : K}
    (h : z * ψ G = ψ F) (hz : ψ.IsIntegralElem z) : ∃ H, ψ H = z := by
  let L := FractionRing P
  let θ : L →+* K := IsFractionRing.lift hψ
  have hθ : ∀ p, θ (algebraMap P L p) = ψ p := fun p => IsFractionRing.lift_algebraMap hψ p
  have hG' : ψ G ≠ 0 := fun e => hG (hψ (e.trans (map_zero ψ).symm))
  let w : L := algebraMap P L F / algebraMap P L G
  have hw : θ w = z := by
    simp only [w, map_div₀, hθ]
    rw [← h, mul_div_assoc, div_self hG', mul_one]
  have hi : IsIntegral P w := by
    obtain ⟨p, hp, hp'⟩ := hz
    refine ⟨p, hp, θ.injective ?_⟩
    rw [Polynomial.hom_eval₂, map_zero, hw, ← hp']
    congr 1
    exact RingHom.ext hθ
  obtain ⟨H, hH⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact ⟨H, by rw [← hθ, hH, hw]⟩

theorem icl_of_elem {P K : Type*} [CommRing P] [IsDomain P] [Field K]
    (ψ : P →+* K) (hψ : Function.Injective ψ)
    (H : ∀ (F G : P) (z : K), G ≠ 0 → z * ψ G = ψ F → ψ.IsIntegralElem z → ∃ H, ψ H = z) :
    IsIntegrallyClosed P := by
  let L := FractionRing P
  let θ : L →+* K := IsFractionRing.lift hψ
  have hθ : ∀ p, θ (algebraMap P L p) = ψ p := fun p => IsFractionRing.lift_algebraMap hψ p
  refine (isIntegrallyClosed_iff L).mpr fun {w} hw => ?_
  obtain ⟨F, G, hG, e⟩ := IsFractionRing.div_surjective (A := P) w
  have hG0 : G ≠ 0 := nonZeroDivisors.ne_zero hG
  have hG' : algebraMap P L G ≠ 0 := fun e =>
    hG0 (IsFractionRing.injective P L (e.trans (map_zero _).symm))
  obtain ⟨p, hp, hp'⟩ := hw
  obtain ⟨h, hh⟩ := H F G (θ w) hG0
    (by rw [← hθ, ← hθ, ← map_mul, ← e, div_mul_cancel₀ _ hG'])
    ⟨p, hp, by
      have := congrArg θ hp'
      rw [Polynomial.hom_eval₂, map_zero] at this
      rw [← this]; congr 1; exact (RingHom.ext hθ).symm⟩
  exact ⟨h, θ.injective (by rw [hθ, hh])⟩

variable {k : Type u} [Field k]

abbrev KK (k : Type u) [Field k] := FractionRing (A k)
abbrev io (f : A k) : KK k := algebraMap (A k) (KK k) f
theorem io_inj : Function.Injective (algebraMap (A k) (KK k)) := IsFractionRing.injective _ _
theorem io_ne {f : A k} (h : f ≠ 0) : io f ≠ 0 := fun e => h (io_inj (e.trans (map_zero _).symm))

theorem io_mul (f g : A k) : io (f * g) = io f * io g := map_mul _ _ _
theorem io_sum {ι : Type*} (s : Finset ι) (f : ι → A k) : io (∑ i ∈ s, f i) = ∑ i ∈ s, io (f i) :=
  map_sum _ _ _

theorem io_X (j : Ix) (e n : ℤ) : (io (X j e : A k)) ^ n = io (X j (e * n)) := by
  have hp : ∀ n : ℕ, (io (X j e : A k)) ^ n = io (X j (e * n)) := by
    intro n
    induction n with
    | zero => simp [io]
    | succ n ih =>
      rw [pow_succ, ih, io, io, ← map_mul, ← X_add]; congr 2; push_cast; ring
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, hp]
  · rw [zpow_neg, zpow_natCast, hp]
    refine inv_eq_of_mul_eq_one_left ?_
    rw [io, io, ← map_mul, ← X_add]; simp

variable (R : Subalgebra k (A k)) (a : A k) (j : Ix) (e : ℤ)

/-- the unit `a * x^e` -/
def un (ha0 : a ≠ 0) : (KK k)ˣ := Units.mk0 (io a * io (X j e)) (mul_ne_zero (io_ne ha0) (io_ne (X_ne j e)))

/-- evaluation of Laurent polynomials over `R` at `a * x^e` -/
def Ev (ha0 : a ≠ 0) : LaurentPolynomial R →+* KK k :=
  LaurentPolynomial.eval₂ ((algebraMap (A k) (KK k)).comp R.val.toRingHom) (un a j e ha0)

variable {R a j e}

theorem Ev_CT (ha0 : a ≠ 0) (r : R) (n : ℤ) :
    Ev R a j e ha0 (LaurentPolynomial.C r * LaurentPolynomial.T n) =
      io (r : A k) * (io a ^ n * io (X j (e * n))) := by
  rw [Ev, LaurentPolynomial.eval₂_C_mul_T, Units.val_zpow_eq_zpow_val]
  simp only [un, Units.val_mk0]
  rw [mul_zpow, io_X]; rfl

theorem Ev_eq (ha0 : a ≠ 0) (F : LaurentPolynomial R) :
    Ev R a j e ha0 F = ∑ n ∈ F.coeff.support, io (F.coeff n : A k) * (io a ^ n * io (X j (e * n))) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single F, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [LaurentPolynomial.single_eq_C_mul_T, Ev_CT]

/-- clearing the powers of `a` and reading off coefficients -/
theorem Ev_co (ha : a ∈ R) (hF : Fresh R j) (ha0 : a ≠ 0) (he : e ≠ 0) (F : LaurentPolynomial R) :
    ∃ (M : ℕ) (g : A k), io (a ^ M) * Ev R a j e ha0 F = io g ∧
      (∀ m : ℤ, co j (e * m) g = a ^ (M + m).toNat * (F.coeff m : A k)) ∧
      ∀ m ∈ F.coeff.support, 0 ≤ M + m := by
  let M : ℕ := F.coeff.support.sup Int.natAbs
  have hM : ∀ m ∈ F.coeff.support, 0 ≤ (M : ℤ) + m := fun m hm => by
    have : m.natAbs ≤ M := Finset.le_sup (f := Int.natAbs) hm
    omega
  refine ⟨M, ∑ n ∈ F.coeff.support, (a ^ (M + n).toNat * (F.coeff n : A k)) * X j (e * n),
    ?_, fun m => ?_, hM⟩
  · rw [Ev_eq, Finset.mul_sum, io_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have h1 : io (a ^ (M + n).toNat) = io (a ^ M) * io a ^ n := by
      rw [io, io, map_pow, map_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (io_ne ha0)]
      congr 1; exact Int.toNat_of_nonneg (hM n hn)
    rw [io_mul, io_mul, h1]; ring
  · rw [co_sum, Finset.sum_congr rfl (fun i _ => co_fr_X (hF _
      (R.mul_mem (R.pow_mem ha _) (F.coeff i).2)) (e * m) (e * i))]
    simp only [mul_right_inj' he]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [Finsupp.notMem_support_iff.mp h]; simp

theorem Ev_inj (ha : a ∈ R) (hF : Fresh R j) (ha0 : a ≠ 0) (he : e ≠ 0) :
    Function.Injective (Ev R a j e ha0) := by
  refine (injective_iff_map_eq_zero _).mpr fun F h => ?_
  obtain ⟨M, g, h1, h2, h3⟩ := Ev_co ha hF ha0 he F
  rw [h, mul_zero] at h1
  have hg : g = 0 := io_inj (h1.symm.trans (map_zero _).symm)
  refine AddMonoidAlgebra.coeff_eq_zero.mp (Finsupp.ext fun m => Subtype.ext ?_)
  have := h2 m
  rw [hg, co_zero] at this
  exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ ha0)

theorem laurent_icl [IsIntegrallyClosed R] : IsIntegrallyClosed (LaurentPolynomial R) :=
  isIntegrallyClosed_of_isLocalization (R := Polynomial R) _
    (Submonoid.powers (Polynomial.X : Polynomial R))
    (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero)

/-- If `S` lies in the image of `Ev`, integral fractions over `S` lie in that image. -/
theorem mem_Ev [IsIntegrallyClosed R] (ha : a ∈ R) (hF : Fresh R j) (ha0 : a ≠ 0) (he : e ≠ 0)
    (S : Subalgebra k (A k)) (hS : ∀ f ∈ S, ∃ F, Ev R a j e ha0 F = io f)
    {ψ : S →+* KK k} (hψ : ∀ s, ψ s = io (s : A k)) {F G : S} {z : KK k} (hG : G ≠ 0)
    (h : z * ψ G = ψ F) (hz : ψ.IsIntegralElem z) : ∃ H, Ev R a j e ha0 H = z := by
  have := laurent_icl (R := R)
  have inj := Ev_inj ha hF ha0 he
  choose ρ hρ using fun s : S => hS s s.2
  let ρ' : S →+* LaurentPolynomial R :=
    { toFun := ρ
      map_one' := inj (by rw [hρ, map_one]; simp [io])
      map_zero' := inj (by rw [hρ, map_zero]; simp [io])
      map_add' := fun s t => inj (by rw [map_add, hρ, hρ, hρ]; simp [io])
      map_mul' := fun s t => inj (by rw [map_mul, hρ, hρ, hρ]; simp [io]) }
  have hc : (Ev R a j e ha0).comp ρ' = ψ := RingHom.ext fun s => (hρ s).trans (hψ s).symm
  have hc' : ∀ s, Ev R a j e ha0 (ρ' s) = ψ s := fun s => RingHom.congr_fun hc s
  have hG' : ρ' G ≠ 0 := by
    intro h0
    have := hc' G
    rw [h0, map_zero, hψ] at this
    exact hG (Subtype.ext (io_inj (this.symm.trans (map_zero _).symm)))
  obtain ⟨p, hp, hp'⟩ := hz
  refine icl_elem (Ev R a j e ha0) inj hG' (F := ρ' F) (by rw [hc', hc', h]) ⟨p.map ρ', hp.map _, ?_⟩
  rw [Polynomial.eval₂_map, hc, hp']

theorem Split_icl [IsIntegrallyClosed R] (ha : a ∈ R) (hF : Fresh R j) (ha0 : a ≠ 0) :
    IsIntegrallyClosed (Split R a ha j) := by
  let ψ : Split R a ha j →+* KK k := (algebraMap (A k) (KK k)).comp (Split R a ha j).val.toRingHom
  have hψ : ∀ s, ψ s = io (s : A k) := fun _ => rfl
  have hψi : Function.Injective ψ := fun s t h => Subtype.ext (io_inj h)
  have range : ∀ (b : A k) (hb0 : b ≠ 0) (e : ℤ), (∀ f ∈ Split R a ha j, ∀ i,
      ∃ F, Ev R b j e hb0 F = io (co j i f * X j i)) →
      ∀ f ∈ Split R a ha j, ∃ F, Ev R b j e hb0 F = io f := by
    intro b hb0 e H f hf
    choose F hF using H f hf
    refine ⟨∑ i ∈ exps j f, F i, ?_⟩
    rw [map_sum]
    conv_rhs => rw [expand (Finset.Subset.refl (exps j f)), io_sum]
    exact Finset.sum_congr rfl fun i _ => hF i
  refine icl_of_elem ψ hψi fun F G z hG h hz => ?_
  obtain ⟨Hx, hx⟩ := mem_Ev (e := 1) R.one_mem hF one_ne_zero one_ne_zero (Split R a ha j)
    (range 1 one_ne_zero 1 fun f hf i => ⟨LaurentPolynomial.C ⟨co j i f, co_mem_Split hf i⟩ *
      LaurentPolynomial.T i, by rw [Ev_CT]; simp [io]⟩) hψ hG h hz
  obtain ⟨Hy, hy⟩ := mem_Ev (e := -1) ha hF ha0 (by norm_num) (Split R a ha j)
    (range a ha0 (-1) fun f hf i => by
      obtain ⟨r, hr, hr'⟩ := hf i
      by_cases hi : i < 0
      · refine ⟨LaurentPolynomial.C ⟨r, hr⟩ * LaurentPolynomial.T (-i), ?_⟩
        have : (io a) ^ (-i) = io (a ^ (-i).toNat) := by
          rw [io, io, map_pow, ← zpow_natCast]; congr 1; omega
        rw [Ev_CT, hr', this, show -1 * -i = i by ring, io_mul, io_mul]
        ring
      · refine ⟨LaurentPolynomial.C ⟨r * a ^ i.toNat, R.mul_mem hr (R.pow_mem ha _)⟩ *
          LaurentPolynomial.T (-i), ?_⟩
        have h1 : (io a) ^ (-i) * io (a ^ i.toNat) = 1 := by
          have : io (a ^ i.toNat) = io a ^ i := by
            rw [io, io, map_pow, ← zpow_natCast]; congr 1; omega
          rw [this, ← zpow_add₀ (io_ne ha0)]; simp
        rw [Ev_CT, hr', show -1 * -i = i by ring, show (-i).toNat = 0 by omega, pow_zero, one_mul]
        rw [io_mul, io_mul]
        linear_combination (io r * io (X j i)) * h1) hψ hG h hz
  obtain ⟨M, g, h1, h2, -⟩ := Ev_co (e := 1) R.one_mem hF one_ne_zero one_ne_zero Hx
  obtain ⟨M', g', h1', h2', h3'⟩ := Ev_co (e := -1) ha hF ha0 (by norm_num) Hy
  rw [hx] at h1
  rw [hy] at h1'
  have hg : io g = z := by rw [← h1]; simp [io]
  have hg' : g' = a ^ M' * g := io_inj (by
    change io g' = io (a ^ M' * g)
    rw [← h1', ← hg]; exact (map_mul _ _ _).symm)
  refine ⟨⟨g, fun i => ?_⟩, hg⟩
  by_cases hi : i < 0
  · refine ⟨Hy.coeff (-i), Subtype.property _, ?_⟩
    have := h2' (-i)
    rw [hg', show -1 * -i = i by ring, co_fr_mul (hF _ (R.pow_mem ha _)),
      show ((M' : ℤ) + -i).toNat = M' + (-i).toNat by omega, pow_add, mul_assoc] at this
    exact mul_left_cancel₀ (pow_ne_zero _ ha0) this
  · have := h2 i
    rw [one_mul, one_pow, one_mul] at this
    exact ⟨Hx.coeff i, Subtype.property _, by
      rw [this, show (-i).toNat = 0 by omega, pow_zero, one_mul]⟩
end
end UFDN
