import CRIT.ExLem
import TRACE216.Main

/-! Examples E1 and E2, over `k[[t]]` for any field `k`: rings of dimension one. In each of them
one part of the question has the answer no and the other part the answer yes. -/

open IsLocalRing

namespace TRACE216

section
variable {D R : Type} [CommRing D] [CommRing R] [Algebra D R] [IsDomain D] [IsDiscreteValuationRing D]
  (ε : R →ₐ[D] D) {t : D} (ht : Irreducible t) [IsLocalRing R]
include ht

/-- a prime containing `ker ε` and `t` is the maximal ideal -/
lemma eq_max_of_t {p : Ideal R} [hp : p.IsPrime] (h : RingHom.ker ε ≤ p) (h1 : algebraMap D R t ∈ p) :
    p = maximalIdeal R := by
  refine le_antisymm (le_maximalIdeal hp.ne_top) fun s hs => ?_
  have h2 : s - algebraMap D R (ε s) ∈ RingHom.ker ε := by
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes]; exact sub_self _
  have h3 : algebraMap D R (ε s) ∈ maximalIdeal R := by
    have := Ideal.sub_mem _ hs (le_maximalIdeal hp.ne_top (h h2))
    rwa [sub_sub_cancel] at this
  have h4 : algebraMap D R (ε s) ∈ p := by
    rcases eq_or_ne (ε s) 0 with h0 | h0
    · rw [h0, map_zero]; exact p.zero_mem
    obtain ⟨n, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 ht
    cases n with
    | zero =>
      rw [pow_zero, mul_one] at hv
      exact absurd (hv ▸ v.isUnit.map (algebraMap D R)) ((mem_maximalIdeal _).1 h3)
    | succ n =>
      rw [hv, pow_succ, ← mul_assoc, map_mul]
      exact p.mul_mem_left _ h1
  have := p.add_mem (h h2) h4
  rwa [sub_add_cancel] at this

/-- the primes containing `ker ε` -/
lemma eq_ker {p : Ideal R} [hp : p.IsPrime] (h : RingHom.ker ε ≤ p) (h1 : p ≠ maximalIdeal R) :
    p = RingHom.ker ε := by
  refine le_antisymm (fun r hr => ?_) h
  by_contra h0
  have h0 : ε r ≠ 0 := h0
  have h2 : algebraMap D R (ε r) ∈ p := by
    have h3 : r - algebraMap D R (ε r) ∈ RingHom.ker ε := by
      rw [RingHom.mem_ker, map_sub, AlgHom.commutes]; exact sub_self _
    have := p.sub_mem hr (h h3)
    rwa [sub_sub_cancel] at this
  obtain ⟨n, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 ht
  rw [hv, map_mul, map_pow] at h2
  rcases hp.mem_or_mem h2 with h2 | h2
  · exact hp.ne_top (Ideal.eq_top_of_isUnit_mem _ h2 (v.isUnit.map _))
  · exact h1 (eq_max_of_t ε ht h (hp.mem_of_pow_mem _ h2))
end

lemma trace_le_ass {R W : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [AddCommGroup W] [Module R W] {q : Ideal R}
    (hq : q ∈ associatedPrimes R (R ⧸ traceIdeal R W)) : traceIdeal R W ≤ q := by
  have := ann_le_of_ass hq
  rwa [Ideal.annihilator_quotient] at this

namespace R1
variable {D : Type} [CommRing D]

/-- `ω → R` with values in `(x, y)²` -/
def g (c1 c2 c3 : D) : Om D (R1 D) →ₗ[R1 D] R1 D where
  toFun p := ⟨0, 0, 0, c1 * p ⟨0,0,0,1,0,0⟩, c2 * p ⟨0,0,0,1,0,0⟩, c3 * p ⟨0,0,0,1,0,0⟩⟩
  map_add' p q := by
    obtain ⟨v0, v1, v2, v3, v4, v5, rfl⟩ := eq_fn p
    obtain ⟨w0, w1, w2, w3, w4, w5, rfl⟩ := eq_fn q
    rw [fn_add]; ext <;> simp <;> ring
  map_smul' r p := by
    obtain ⟨v0, v1, v2, v3, v4, v5, rfl⟩ := eq_fn p
    rw [smul_fn]; ext <;> simp <;> ring

lemma trace_eq : traceIdeal (R1 D) (Om D (R1 D)) = sq := by
  refine le_antisymm trace_le fun r hr => ?_
  obtain ⟨h1, h2, h3⟩ := hr
  refine le_iSup (fun f : Om D (R1 D) →ₗ[R1 D] R1 D => LinearMap.range f) (g r.d r.e r.f)
    ⟨fn 0 0 0 1 0 0, ?_⟩
  change (⟨0, 0, 0, r.d * _, r.e * _, r.f * _⟩ : R1 D) = r
  ext <;> simp [h1, h2, h3]

lemma ker_le {q : Ideal (R1 D)} [hq : q.IsPrime] (h : traceIdeal (R1 D) (Om D (R1 D)) ≤ q) :
    RingHom.ker (aug (D := D)) ≤ q := by
  rw [trace_eq] at h
  have hX : (X : R1 D) ∈ q := hq.mem_of_pow_mem 2 (h (by
    rw [pow_two]; refine ⟨?_, ?_, ?_⟩ <;> simp [X]))
  have hY : (Y : R1 D) ∈ q := hq.mem_of_pow_mem 2 (h (by
    rw [pow_two]; refine ⟨?_, ?_, ?_⟩ <;> simp [Y]))
  intro r hr
  have hr : r.a = 0 := hr
  have : r = ⟨r.b, r.d, r.e, 0, 0, 0⟩ * X + ⟨r.c, 0, r.f, 0, 0, 0⟩ * Y := by
    ext <;> simp [X, Y, hr]
  rw [this]
  exact q.add_mem (q.mul_mem_left _ hX) (q.mul_mem_left _ hY)
end R1

section
open R1
/-- **Example E2.** `k[[t]][x, y]/(x, y)³`: part (1) has the answer no, part (2) the answer yes. -/
theorem E2.main (k : Type) [Field k] :
    ∃ (_ : IsLocalRing (R1 (PowerSeries k))) (_ : IsNoetherianRing (R1 (PowerSeries k))),
    ringKrullDim (R1 (PowerSeries k)) = (1 : ℕ) ∧ IsCM (R1 (PowerSeries k)) ∧
    IsCanonical (R1 (PowerSeries k)) 1 (Om (PowerSeries k) (R1 (PowerSeries k))) ∧
    (¬ ∃ (M : Type) (_ : AddCommGroup M) (_ : Module (R1 (PowerSeries k)) M),
      Module.Finite (R1 (PowerSeries k)) M ∧
      traceIdeal (R1 (PowerSeries k)) (Om (PowerSeries k) (R1 (PowerSeries k))) =
        annExt (R1 (PowerSeries k)) M (R1 (PowerSeries k)) (1 + 1)) ∧
    ∃ h : ℕ, codimNG (R1 (PowerSeries k)) = h ∧
      ∀ (T : Type) [AddCommGroup T] [Module (R1 (PowerSeries k)) T],
      IsTranspose (R1 (PowerSeries k)) (Om (PowerSeries k) (R1 (PowerSeries k))) T →
      traceIdeal (R1 (PowerSeries k)) (Om (PowerSeries k) (R1 (PowerSeries k))) =
        annExt (R1 (PowerSeries k)) T (R1 (PowerSeries k)) (h + 1) := by
  let D := PowerSeries k
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible D
  have h1 : IsLocalRing (R1 D) := isLocal_of_aug aug ht (aug_nil t)
  have h2 : IsNoetherianRing (R1 D) := IsNoetherianRing.of_finite D _
  have hd : ringKrullDim (R1 D) = (1 : ℕ) := by rw [dim_one aug ht]; rfl
  have hCM := isCM_aug (R := R1 D) aug ht
  have hW := canonical (R := R1 D) aug ht
  have hpp : (RingHom.ker (aug (D := D))).IsPrime := RingHom.ker_isPrime _
  refine ⟨h1, h2, hd, hCM, hW, ?_, yes2_of hd hCM hW (RingHom.ker (aug (D := D)))
    (fun q hq h => ker_le h) (fun q hq => ?_) fun h => ?_⟩
  · rintro ⟨M, _, _, hM, h⟩
    obtain ⟨a, ha, hk⟩ := kill_two (X : R1 D) ii jj ii_inj ex hx M
    have h2 : algebraMap D (R1 D) a * (X : R1 D) ∈ traceIdeal (R1 D) (Om D (R1 D)) := by rw [h]; exact hk
    have h3 := (trace_le h2).2.1
    rw [alg_def] at h3
    simp [X] at h3
    exact ha h3
  · have hqp : q.IsPrime := hq.1
    have hle := ker_le (trace_le_ass hq)
    refine eq_ker aug ht hle fun hqm => hqp.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    obtain ⟨b, hb⟩ := elem_of_ass hq
    have htq : algebraMap D (R1 D) t ∈ q := by rw [hqm]; exact (tm (R := R1 D) aug ht).2
    have h3 := (hb _).1 htq
    rw [trace_eq] at h3
    rw [hb, one_mul, trace_eq]
    obtain ⟨h4, h5, h6⟩ := h3
    rw [alg_def] at h4 h5 h6
    simp [ht.ne_zero] at h4 h5 h6
    exact ⟨h4, h5, h6⟩
  · have h3 : (1 : R1 D) ∈ traceIdeal (R1 D) (Om D (R1 D)) := by rw [h]; trivial
    have := (trace_le h3).1
    simp at this
end

section
open R2
/-- **Example E1.** `k[[t]][x, y]/(y², x²y, x³(x - t))`: part (2) has the answer no, part (1) the
answer yes. Here `t` is any generator of the maximal ideal of `k[[t]]`. -/
theorem E1.main (k : Type) [Field k] (t : PowerSeries k) (ht : Irreducible t) :
    ∃ (_ : IsLocalRing (R2 t)) (_ : IsNoetherianRing (R2 t)),
    ringKrullDim (R2 t) = (1 : ℕ) ∧ IsCM (R2 t) ∧
    IsCanonical (R2 t) 1 (Om (PowerSeries k) (R2 t)) ∧
    (∃ (M : Type) (_ : AddCommGroup M) (_ : Module (R2 t) M),
      Module.Finite (R2 t) M ∧
      traceIdeal (R2 t) (Om (PowerSeries k) (R2 t)) = annExt (R2 t) M (R2 t) (1 + 1)) ∧
    ∃ h : ℕ, codimNG (R2 t) = h ∧ ∀ (T : Type) [AddCommGroup T] [Module (R2 t) T],
      IsTranspose (R2 t) (Om (PowerSeries k) (R2 t)) T →
      traceIdeal (R2 t) (Om (PowerSeries k) (R2 t)) ≠ annExt (R2 t) T (R2 t) (h + 1) := by
  have h1 : IsLocalRing (R2 t) := isLocal_of_aug aug ht aug_nil
  have h2 : IsNoetherianRing (R2 t) := IsNoetherianRing.of_finite (PowerSeries k) _
  have hd : ringKrullDim (R2 t) = (1 : ℕ) := by rw [dim_one aug ht]; rfl
  have hCM := isCM_aug (R := R2 t) aug ht
  have hW := canonical (R := R2 t) aug ht
  have hv : ∀ (f : Om (PowerSeries k) (R2 t) →ₗ[R2 t] R2 t) p,
      f p ∈ traceIdeal (R2 t) (Om (PowerSeries k) (R2 t)) := fun f p =>
    le_iSup (fun f : Om (PowerSeries k) (R2 t) →ₗ[R2 t] R2 t => LinearMap.range f) f ⟨p, rfl⟩
  have hXX : (X : R2 t) ^ 2 ∈ traceIdeal (R2 t) (Om (PowerSeries k) (R2 t)) := by
    have := hv f2 (fn 0 0 0 1 0 0)
    change (fun v : Fin 6 → PowerSeries k => (⟨0, 0, v 3 - t * v 2, v 2, 0, 0⟩ : R2 t)) (ev _) ∈ _ at this
    rw [ev_fn] at this
    convert this using 1
    rw [pow_two]; ext <;> simp [X]
  have hY : (Y : R2 t) ∈ traceIdeal (R2 t) (Om (PowerSeries k) (R2 t)) := by
    have := hv f3 (fn 0 0 0 0 0 1)
    change (fun v : Fin 6 → PowerSeries k => (⟨0, 0, 0, 0, v 5, v 4⟩ : R2 t)) (ev _) ∈ _ at this
    rw [ev_fn] at this
    convert this using 1
    ext <;> simp [Y]
  have hX : xt t * X ∈ traceIdeal (R2 t) (Om (PowerSeries k) (R2 t)) := by
    have := hv f1 (fn 0 0 0 0 0 1)
    change (fun v : Fin 6 → PowerSeries k =>
      (⟨0, -(t * v 5), v 5 - t * v 4, v 4, v 3 - t * v 2, v 2 - t * v 1⟩ : R2 t)) (ev _) ∈ _ at this
    rw [ev_fn] at this
    convert this using 1
    ext <;> simp [X, xt]
  have hr' : ∀ r ∈ pp t, r = ⟨r.b, r.c, r.d, 0, r.f, 0⟩ * X + ⟨r.e, 0, 0, 0, 0, 0⟩ * Y := by
    intro r hr
    have : r.a = 0 := hr
    ext <;> simp [X, Y, this]
  refine ⟨h1, h2, hd, hCM, hW, yes1_of hd hCM hW fun p hp hpm => ⟨xt t, ?_, ?_⟩,
    0, by rw [codim ht.ne_zero]; rfl, fun T _ _ hT h => ?_⟩
  all_goals try
    have hpp : p.IsPrime := hp.1
    have hle : pp t ≤ p := fun r hr => by
      rw [hr' r hr]
      exact p.add_mem (p.mul_mem_left _ (hpp.mem_of_pow_mem 2 (trace_le_ass hp hXX)))
        (p.mul_mem_left _ (trace_le_ass hp hY))
    have hpe : p = pp t := eq_ker aug ht hle hpm
  · rw [hpe]; exact xt_notMem ht.ne_zero
  · intro r hr
    rw [hpe] at hr
    rw [hr' r hr, mul_add, mul_left_comm, mul_left_comm (xt t)]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hX) (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hY))
  · have h1 : (X : R2 t) ∈ annExt (R2 t) T (R2 t) (0 + 1) := trans_kill hT X (ker_kill ht.ne_zero)
    rw [← h] at h1
    have h2 : t ∣ (X : R2 t).b := (R2.trace_le h1).2
    exact ht.not_isUnit (isUnit_of_dvd_one h2)
end
end TRACE216
