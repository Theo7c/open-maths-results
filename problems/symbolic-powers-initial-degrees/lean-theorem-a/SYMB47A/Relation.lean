import SYMB47A.Count

/-! More than `D` generators of a primary ideal, in a local ring whose maximal ideal has `D` generators,
satisfy a homogeneous relation with a unit coefficient modulo `𝔪 K^n`. -/

namespace SYMB47A

variable {R : Type*} [CommRing R]

theorem length_quot_add {T B : Ideal R} (h : T ≤ B) :
    Module.length R (R ⧸ T) = Module.length R (Submodule.map T.mkQ B) + Module.length R (R ⧸ B) := by
  refine Module.length_eq_add_of_exact (Submodule.subtype _) (Submodule.factor h)
    (Submodule.subtype_injective _) (Submodule.factor_surjective h) ?_
  intro x
  obtain ⟨x, rfl⟩ := T.mkQ_surjective x
  simp only [Submodule.coe_subtype, Subtype.range_coe_subtype, Set.mem_ofPred_eq]
  rw [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · intro hx; exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hxy⟩
    have h1 : y - x ∈ T := (Submodule.Quotient.eq T).1 hxy
    have := B.sub_mem hy (h h1)
    simpa using this

theorem length_quot_mono {T B : Ideal R} (h : T ≤ B) : Module.length R (R ⧸ B) ≤ Module.length R (R ⧸ T) :=
  Module.length_le_of_surjective _ (Submodule.factor_surjective h)

/-- `x ↦ ∑ x_b g^b`, over exponent vectors `b` of degree `n`, modulo `T`. -/
noncomputable def ev {ν : ℕ} (g : Fin ν → R) (n : ℕ) (T : Ideal R) :
    ((Finset.piAntidiag (Finset.univ : Finset (Fin ν)) n) → R) →ₗ[R] R ⧸ T :=
  T.mkQ ∘ₗ Fintype.linearCombination R fun b => ∏ i, g i ^ (b : Fin ν → ℕ) i

theorem mem_ker_ev {ν : ℕ} (g : Fin ν → R) (n : ℕ) (T : Ideal R) (x) :
    x ∈ LinearMap.ker (ev g n T) ↔ ∑ b, x b * ∏ i, g i ^ (b : Fin ν → ℕ) i ∈ T := by
  rw [LinearMap.mem_ker, ev, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Fintype.linearCombination_apply]
  rfl

theorem span_pow_eq {ν : ℕ} (g : Fin ν → R) (n : ℕ) :
    Ideal.span (Set.range g) ^ n = Ideal.span (Set.range fun b : (Finset.piAntidiag (Finset.univ : Finset (Fin ν)) n) =>
      ∏ i, g i ^ (b : Fin ν → ℕ) i) := by
  apply le_antisymm
  · have hI : Ideal.span (Set.range g) = ∑ i : Fin ν, Ideal.span {g i} := by
      rw [Ideal.sum_eq_sup, Finset.sup_univ_eq_iSup, ← Ideal.span_iUnion, Set.iUnion_singleton_eq_range]
    rw [hI, Finset.sum_pow_eq_sum_piAntidiag, Ideal.sum_eq_sup]
    refine Finset.sup_le fun b hb => Ideal.mul_le_right.trans ?_
    simp only [Ideal.span_singleton_pow]
    rw [Ideal.prod_span_singleton, Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span ⟨⟨b, hb⟩, rfl⟩
  · rw [Ideal.span_le]
    rintro _ ⟨⟨b, hb⟩, rfl⟩
    have hs := (Finset.mem_piAntidiag.1 hb).1
    change ∏ i, g i ^ b i ∈ _
    rw [← hs, ← Finset.prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _

theorem range_ev {ν : ℕ} (g : Fin ν → R) (n : ℕ) (T : Ideal R) :
    LinearMap.range (ev g n T) = Submodule.map T.mkQ (Ideal.span (Set.range g) ^ n) := by
  rw [ev, LinearMap.range_comp, span_pow_eq, Fintype.range_linearCombination]

variable [IsLocalRing R]
open IsLocalRing

theorem length_pi_quot (ν n : ℕ) :
    Module.length R (((Finset.piAntidiag (Finset.univ : Finset (Fin ν)) n) → R) ⧸
      Submodule.pi Set.univ fun _ => (maximalIdeal R : Submodule R R)) = cnt ν n := by
  rw [(Submodule.quotientPi fun _ => (maximalIdeal R : Submodule R R)).length_eq, Module.length_pi]
  have : IsSimpleModule R (R ⧸ maximalIdeal R) := isSimpleModule_iff_isCoatom.2 (maximalIdeal.isMaximal R).out
  rw [Module.length_eq_one, mul_one, ENat.card_eq_coe_fintype_card, Fintype.card_coe]
  rfl

theorem length_le_cnt {ν : ℕ} (g : Fin ν → R) (n : ℕ) (T : Ideal R)
    (hT : maximalIdeal R * Ideal.span (Set.range g) ^ n ≤ T) :
    Module.length R (Submodule.map T.mkQ (Ideal.span (Set.range g) ^ n)) ≤ cnt ν n := by
  rw [← length_pi_quot (R := R), ← range_ev, ← (ev g n T).quotKerEquivRange.length_eq]
  refine Module.length_le_of_surjective _ (Submodule.factor_surjective (?_ : _ ≤ LinearMap.ker (ev g n T)))
  intro x hx
  rw [mem_ker_ev]
  refine Ideal.sum_mem _ fun b _ => hT (Ideal.mul_mem_mul (hx b trivial) ?_)
  rw [span_pow_eq]; exact Ideal.subset_span ⟨b, rfl⟩

theorem cnt_le_length {ν : ℕ} (g : Fin ν → R) (n : ℕ) (T : Ideal R)
    (hT : LinearMap.ker (ev g n T) ≤ Submodule.pi Set.univ fun _ => (maximalIdeal R : Submodule R R)) :
    cnt ν n ≤ Module.length R (Submodule.map T.mkQ (Ideal.span (Set.range g) ^ n)) := by
  rw [← length_pi_quot (R := R), ← range_ev, ← (ev g n T).quotKerEquivRange.length_eq]
  exact Module.length_le_of_surjective _ (Submodule.factor_surjective hT)

theorem length_max_pow {D : ℕ} (z : Fin D → R) (hz : Ideal.span (Set.range z) = maximalIdeal R) (M : ℕ) :
    Module.length R (R ⧸ maximalIdeal R ^ M) ≤ (∑ n ∈ Finset.range M, cnt D n : ℕ) := by
  induction M with
  | zero =>
    have : Subsingleton (R ⧸ maximalIdeal R ^ 0) := by
      rw [pow_zero, Ideal.one_eq_top]; exact Ideal.Quotient.subsingleton_iff.2 rfl
    simp
  | succ M ih =>
    rw [length_quot_add (Ideal.pow_le_pow_right (Nat.le_succ M)), Finset.sum_range_succ, Nat.cast_add, add_comm]
    refine add_le_add ih ?_
    have := length_le_cnt z M (maximalIdeal R ^ (M + 1)) (by rw [hz, pow_succ'])
    rwa [hz] at this

theorem length_ge {ν : ℕ} (g : Fin ν → R) (hg : Ideal.span (Set.range g) ≤ maximalIdeal R)
    (h : ∀ n, LinearMap.ker (ev g n (maximalIdeal R * Ideal.span (Set.range g) ^ n)) ≤
      Submodule.pi Set.univ fun _ => (maximalIdeal R : Submodule R R)) (M : ℕ) :
    (∑ n ∈ Finset.range M, cnt ν n : ℕ) ≤ Module.length R (R ⧸ Ideal.span (Set.range g) ^ M) := by
  induction M with
  | zero => simp
  | succ M ih =>
    refine le_trans ?_ (length_quot_mono (T := Ideal.span (Set.range g) ^ (M + 1))
      (B := maximalIdeal R * Ideal.span (Set.range g) ^ M) (by rw [pow_succ']; exact Ideal.mul_mono_left hg))
    rw [length_quot_add (Ideal.mul_le_right : maximalIdeal R * Ideal.span (Set.range g) ^ M ≤ _),
      Finset.sum_range_succ, Nat.cast_add, add_comm]
    exact add_le_add (cnt_le_length g M _ (h M)) ih

/-- The relation. -/
theorem exists_relation {D ν c : ℕ} (z : Fin D → R) (hz : Ideal.span (Set.range z) = maximalIdeal R)
    (g : Fin ν → R) (hg : Ideal.span (Set.range g) ≤ maximalIdeal R)
    (hc : maximalIdeal R ^ c ≤ Ideal.span (Set.range g)) (hν : D < ν) :
    ∃ n, ∃ x : (Finset.piAntidiag (Finset.univ : Finset (Fin ν)) n) → R,
      ∑ b, x b * ∏ i, g i ^ (b : Fin ν → ℕ) i ∈ maximalIdeal R * Ideal.span (Set.range g) ^ n ∧
      ∃ b, x b ∉ maximalIdeal R := by
  by_contra hcon
  push Not at hcon
  obtain ⟨E, hE⟩ := exists_cnt_lt c hν
  have h1 := length_ge g hg (fun n x hx b _ => hcon n x ((mem_ker_ev _ _ _ _).1 hx) b) E
  have h2 := length_quot_mono (T := maximalIdeal R ^ (c * E)) (B := Ideal.span (Set.range g) ^ E)
    (by rw [pow_mul]; exact Ideal.pow_right_mono hc E)
  have h3 := h1.trans (h2.trans (length_max_pow z hz _))
  exact absurd (Nat.cast_le.1 h3) (not_le.2 hE)

end SYMB47A

#print axioms SYMB47A.exists_relation
