import DENSQ2.Master

/-! # Theorem 1(a) for every Dedekind domain in the paper's setting -/

namespace DENSQ2
open Set Filter Topology IsDedekindDomain HeightOneSpectrum WithZero

section
variable (D : Type*) [CommRing D] [IsDedekindDomain D] (K : Type*) [Field K] [Algebra D K]
  [IsFractionRing D K]

/-- The completed local rings `D_p` of `D`. -/
abbrev Dp (v : HeightOneSpectrum D) : Type _ := v.adicCompletionIntegers K

instance (v : HeightOneSpectrum D) : IsTopologicalRing (Dp D K v) :=
  inferInstanceAs (IsTopologicalRing (v.adicCompletionIntegers K).toSubring)

instance (v : HeightOneSpectrum D) : IsUniformAddGroup (Dp D K v) :=
  inferInstanceAs (IsUniformAddGroup (v.adicCompletionIntegers K).toSubring.toAddSubgroup)

variable {D} (v : HeightOneSpectrum D)

/-- `p^e D_p`. -/
def dball (e : ℕ) : AddSubgroup (Dp D K v) where
  carrier := {x | Valued.v (x : v.adicCompletion K) ≤ exp (-(e : ℤ))}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [mem_ofPred_eq] at ha hb ⊢
    exact (Valued.v.map_add (a : v.adicCompletion K) b).trans (max_le ha hb)
  neg_mem' {a} ha := by simpa [Valuation.map_neg] using ha

lemma mem_dball {e : ℕ} {x : Dp D K v} :
    x ∈ dball K v e ↔ Valued.v (x : v.adicCompletion K) ≤ exp (-(e : ℤ)) := Iff.rfl

lemma dball_open (e : ℕ) : IsOpen (dball K v e : Set (Dp D K v)) := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  have h1 : Valued.v ((π ^ e : K) : v.adicCompletion K) = exp (-(e : ℤ)) := by
    rw [valuedAdicCompletion_eq_valuation', map_pow, hπ, ← exp_nsmul]; simp
  have h2 := Valued.isOpen_closedBall (v.adicCompletion K)
    (r := Valued.v.restrict ((π ^ e : K) : v.adicCompletion K)) (by
      rw [Ne, Valuation.restrict_eq_zero_iff, h1]; exact exp_ne_zero)
  have h3 := h2.preimage (continuous_subtype_val (p := fun x => x ∈ v.adicCompletionIntegers K))
  convert! h3 using 1
  ext x
  simp only [SetLike.mem_coe, mem_dball, mem_preimage, mem_ofPred_eq, Valuation.restrict_le_iff, h1]

lemma dball_basis (V : Set (Dp D K v)) (hV : V ∈ 𝓝 0) :
    ∃ e, (dball K v e : Set (Dp D K v)) ⊆ V := by
  rw [nhds_subtype_eq_comap, mem_comap] at hV
  obtain ⟨W, hW, hWV⟩ := hV
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.1 hW
  set g := MonoidWithZeroHom.ValueGroup₀.embedding γ.1 with hg
  have hg0 : g ≠ 0 := by simp [hg]
  refine ⟨(log g).natAbs + 1, fun x hx => hWV (hγ ?_)⟩
  simp only [mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]
  refine lt_of_le_of_lt ((mem_dball K v).1 hx) ?_
  rw [← hg]
  conv_rhs => rw [← exp_log hg0]
  rw [exp_lt_exp]
  push_cast
  have := neg_abs_le (log g)
  omega

lemma mem_dball_algebraMap (e : ℕ) (d : D) :
    algebraMap D (Dp D K v) d ∈ dball K v e ↔ d ∈ v.asIdeal ^ e := by
  rw [mem_dball, algebraMap_adicCompletionIntegers_apply, valuedAdicCompletion_eq_valuation',
    valuation_of_algebraMap, intValuation_le_pow_iff_mem]

/-- Every element of `D_p` is congruent mod `p^e` to an element of `D`. -/
lemma approx (x : Dp D K v) (e : ℕ) : ∃ d : D, x - algebraMap D (Dp D K v) d ∈ dball K v e := by
  have h0 : ∀ y : Dp D K v, y ∈ dball K v e → ((y : v.adicCompletion K)) ∈
      ((↑) '' (dball K v e : Set (Dp D K v)) : Set (v.adicCompletion K)) := fun y hy => ⟨y, hy, rfl⟩
  have hO : IsOpen ((↑) '' (dball K v e : Set (Dp D K v)) : Set (v.adicCompletion K)) :=
    (Valued.isOpen_valuationSubring (v.adicCompletion K)).isOpenMap_subtype_val _ (dball_open K v e)
  have hO' : IsOpen ((fun z : v.adicCompletion K => (x : v.adicCompletion K) - z) ⁻¹'
      ((↑) '' (dball K v e : Set (Dp D K v)))) := hO.preimage (by fun_prop)
  obtain ⟨k, y, hy, hk⟩ := (denseRange_algebraMap K v).exists_mem_open hO'
    ⟨x, 0, (dball K v e).zero_mem, by simp⟩
  have hk' : algebraMap K (v.adicCompletion K) k = ((x - y : Dp D K v) : v.adicCompletion K) := by
    push_cast; rw [hk]; ring
  have hkv : v.valuation K k ≤ 1 := by
    have h := (x - y).2
    rw [mem_adicCompletionIntegers, ← hk', algebraMap_adicCompletion] at h
    exact (valuedAdicCompletion_eq_valuation' v k) ▸ h
  obtain ⟨d, hd⟩ := v.exists_valuation_sub_lt_of_integer hkv
    (Units.mk0 (exp (-(e:ℤ))) exp_ne_zero)
  refine ⟨d, ?_⟩
  have h1 : (x - y) - algebraMap D (Dp D K v) d ∈ dball K v e := by
    rw [mem_dball]
    have : (((x - y) - algebraMap D (Dp D K v) d : Dp D K v) : v.adicCompletion K) =
        algebraMap K (v.adicCompletion K) (k - algebraMap D K d) := by
      rw [map_sub, hk']; rfl
    rw [this, algebraMap_adicCompletion]
    change Valued.v ((k - algebraMap D K d : K) : v.adicCompletion K) ≤ _
    rw [valuedAdicCompletion_eq_valuation', Valuation.map_sub_swap]
    exact hd.le
  have := (dball K v e).add_mem h1 hy
  rwa [show x - y - algebraMap D (Dp D K v) d + y = x - algebraMap D (Dp D K v) d by ring] at this

lemma dense_algebraMap : DenseRange (algebraMap D (Dp D K v)) := by
  rw [DenseRange, dense_iff_inter_open]
  rintro U hU ⟨x, hx⟩
  have : (fun y => x - y) ⁻¹' U ∈ 𝓝 (0 : Dp D K v) :=
    ContinuousAt.preimage_mem_nhds (by fun_prop) (by simpa using hU.mem_nhds hx)
  obtain ⟨e, he⟩ := dball_basis K v _ this
  obtain ⟨d, hd⟩ := approx K v x e
  exact ⟨_, by simpa using he hd, d, rfl⟩

noncomputable def dData : LocalData (Dp D K) D where
  P v := v.asIdeal
  max v := v.isMaximal
  ne_bot v := v.ne_bot
  inj _ _ h := HeightOneSpectrum.ext h
  ball v e := dball K v e
  ball_open v e := dball_open K v e
  basis v V hV := dball_basis K v V hV
  mem_ball v e d := mem_dball_algebraMap K v e d
  dense v := dense_algebraMap K v

instance compact_Dp [Ring.HasFiniteQuotients D] : CompactSpace (Dp D K v) := by
  constructor
  rw [isCompact_iff_totallyBounded_isComplete]
  constructor
  · rw [totallyBounded_iff_subset_finite_iUnion_nhds_zero]
    intro U hU
    obtain ⟨e, he⟩ := dball_basis K v U hU
    have : Finite (D ⧸ v.asIdeal ^ e) :=
      Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero _ v.ne_bot)
    refine ⟨range fun q : D ⧸ v.asIdeal ^ e => algebraMap D (Dp D K v) q.out, finite_range _, ?_⟩
    intro x _
    obtain ⟨d, hd⟩ := approx K v x e
    simp only [mem_iUnion, mem_range, exists_prop, exists_exists_eq_and]
    refine ⟨Ideal.Quotient.mk _ d, ?_⟩
    rw [mem_vadd_set_iff_neg_vadd_mem]
    apply he
    have h2 : d - (Ideal.Quotient.mk (v.asIdeal ^ e) d).out ∈ v.asIdeal ^ e := by
      rw [← Ideal.Quotient.eq, Ideal.Quotient.mk_out]
    rw [← mem_dball_algebraMap K, map_sub] at h2
    have := (dball K v e).add_mem hd h2
    simpa [neg_add_eq_sub] using this
  · have : IsClosed ((v.adicCompletionIntegers K : Set (v.adicCompletion K))) :=
      Valued.isClosed_valuationSubring _
    have : CompleteSpace (Dp D K v) := this.completeSpace_coe
    exact isComplete_univ

instance secondCountable_Dp [Countable D] : SecondCountableTopology (Dp D K v) := by
  let b : Set (Set (Dp D K v)) := range fun q : D × ℕ =>
    (fun x => x - algebraMap D (Dp D K v) q.1) ⁻¹' (dball K v q.2 : Set (Dp D K v))
  refine TopologicalSpace.IsTopologicalBasis.secondCountableTopology (b := b) ?_ (countable_range _)
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨q, rfl⟩
    exact (dball_open K v q.2).preimage (by fun_prop)
  · intro x U hx hU
    have : (fun y => x + y) ⁻¹' U ∈ 𝓝 (0 : Dp D K v) :=
      ContinuousAt.preimage_mem_nhds (by fun_prop) (by simpa using hU.mem_nhds hx)
    obtain ⟨e, he⟩ := dball_basis K v _ this
    obtain ⟨d, hd⟩ := approx K v x e
    refine ⟨_, ⟨(d, e), rfl⟩, hd, fun y hy => ?_⟩
    have h : y - x ∈ dball K v e := by simpa using (dball K v e).sub_mem hy hd
    simpa using he h

end

/-- Theorem 1(a) for every countable Dedekind domain `D` with finite quotients and infinitely
many nonzero primes, `K` its fraction field. -/
theorem theorem1a_dedekind (D : Type*) [CommRing D] [IsDedekindDomain D] (K : Type*) [Field K]
    [Algebra D K] [IsFractionRing D K] [Countable D] [Ring.HasFiniteQuotients D]
    [Infinite (HeightOneSpectrum D)] (n : ℕ) (hn : 1 ≤ n) : Theorem1a (Dp D K) D n := by
  have : NeZero n := ⟨by omega⟩
  have : Countable (Ideal D) := by
    have h : Function.Surjective fun s : Finset D => Ideal.span (s : Set D) := fun I => by
      obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
      exact ⟨s, hs⟩
    exact h.countable
  have : Countable (HeightOneSpectrum D) :=
    Function.Injective.countable (f := fun v => v.asIdeal) fun _ _ h => HeightOneSpectrum.ext h
  exact (dData K).theorem1a

end DENSQ2
