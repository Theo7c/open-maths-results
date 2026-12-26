/- Bridge E2, the generic condition. Almost surely for the registry's `law`: 1 is not an
eigenvalue, every eigenvalue is simple, and products of two nonzero eigenvalues coincide only
trivially. -/
import B301Angle.Angle
import B301Angle.Base2

open MeasureTheory Set Filter Topology Polynomial Matrix
open OMA.S_mo_485413_large_power B301

namespace B301Angle

/-! ## Null sets of the law without a measurability hypothesis -/

lemma continuousOn_dir {d : ℕ} (e : UnitSphere d) : ContinuousOn (dir e) {x : E d | x ≠ 0} := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  have h : ContinuousOn (fun x : E d => ‖x‖⁻¹ • x) {x : E d | x ≠ 0} :=
    (continuousOn_id.norm.inv₀ fun x hx => norm_ne_zero_iff.2 hx).smul continuousOn_id
  refine h.congr fun x hx => ?_
  change ((dir e x : UnitSphere d) : E d) = _
  unfold dir
  rw [dif_neg hx]

/-- If the directions of `x` satisfy `P` whenever a nonzero polynomial in the entries of `x` does
not vanish, then `P` holds almost surely. No measurability of `P` is needed: the good directions
contain the image of an open set, which is a countable union of compact sets. -/
theorem ae_law_of_mvPolynomial {d : ℕ} (hd : 0 < d) (e : UnitSphere d)
    (f : MvPolynomial (Fin d × Fin d) ℝ) (hf : f ≠ 0) {P : (Fin d → UnitSphere d) → Prop}
    (h : ∀ x : Cols d, (∀ j, x j ≠ 0) → MvPolynomial.eval (fun q => x q.1 q.2) f ≠ 0 →
      P fun j => dir e (x j)) : ∀ᵐ v ∂law d, P v := by
  set U : Set (Cols d) :=
    {x | ∀ j, x j ≠ 0} ∩ {x | MvPolynomial.eval (fun q => x q.1 q.2) f ≠ 0} with hU
  have hc : Continuous fun x : Cols d => MvPolynomial.eval (fun q : Fin d × Fin d => x q.1 q.2) f :=
    (MvPolynomial.continuous_eval f).comp (continuous_pi fun q => pl_continuous_entry q.2 q.1)
  have h1 : IsOpen {x : Cols d | ∀ j, x j ≠ 0} := by
    rw [setOf_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_ne_fun (continuous_apply j) continuous_const
  have hUo : IsOpen U := h1.inter (isOpen_ne_fun hc continuous_const)
  have hUs : IsSigmaCompact U := by
    obtain ⟨F, hF, -, hFU, -⟩ := hUo.exists_iUnion_isClosed
    rw [← hFU]
    exact isSigmaCompact_iUnion _ fun n => isSigmaCompact_univ.of_isClosed_subset (hF n)
      (subset_univ _)
  let g : Cols d → Fin d → UnitSphere d := fun x j => dir e (x j)
  have hg : ContinuousOn g U := by
    refine continuousOn_pi.2 fun j => ?_
    exact (continuousOn_dir e).comp (continuous_apply j).continuousOn fun x hx => hx.1 j
  have hm : MeasurableSet (g '' U) := by
    obtain ⟨K, hK, hKU⟩ := hUs.image_of_continuousOn hg
    rw [← hKU]
    exact MeasurableSet.iUnion fun n => (hK n).measurableSet
  have h0 : law d (g '' U)ᶜ = 0 := by
    refine law_null_of_mvPolynomial hd e hm.compl f hf fun x hx hxT => ?_
    by_contra hne
    exact hxT ⟨x, ⟨hx, hne⟩, rfl⟩
  rw [ae_iff]
  have hsub : {v | ¬ P v} ⊆ (g '' U)ᶜ := by
    intro v hv hvU
    obtain ⟨x, hx, rfl⟩ := hvU
    exact hv (h x hx.1 hx.2)
  exact measure_mono_null hsub h0

/-! ## The polynomial -/

noncomputable def genX (m : ℕ) (i k : Fin (m + 1)) :
    MvPolynomial (Fin (m + 1) × Fin (m + 1)) ℝ := MvPolynomial.X (i, k)

noncomputable def genPoly (m : ℕ) : MvPolynomial (Fin (m + 1) × Fin (m + 1)) ℝ :=
  redDet (gr (genX m)) 1 * tieVal m (redComp (gr (genX m)) 1)

lemma eval_genPoly {m : ℕ} (x : Fin (m + 1) → Fin (m + 1) → ℝ) :
    ((MvPolynomial.eval (fun q : Fin (m + 1) × Fin (m + 1) => x q.1 q.2) (genPoly m) : ℝ) : ℂ) =
      redDet (toC (gr x)) 1 * tieVal m (redComp (toC (gr x)) 1) := by
  let φ : MvPolynomial (Fin (m + 1) × Fin (m + 1)) ℝ →ₐ[ℝ] ℂ :=
    (Algebra.ofId ℝ ℂ).comp (MvPolynomial.aeval fun q => x q.1 q.2)
  have hG : (gr (genX m)).map (φ : MvPolynomial (Fin (m + 1) × Fin (m + 1)) ℝ →+* ℂ) =
      toC (gr x) := by
    rw [gr_map, toC, gr_map]
    congr 1
    funext i k
    change algebraMap ℝ ℂ (MvPolynomial.aeval (fun q : Fin (m + 1) × Fin (m + 1) => x q.1 q.2)
      (MvPolynomial.X (i, k) : MvPolynomial (Fin (m + 1) × Fin (m + 1)) ℝ)) =
        algebraMap ℝ ℂ (x i k)
    rw [MvPolynomial.aeval_X]
  have h1 : φ (redDet (gr (genX m)) 1) = redDet (toC (gr x)) 1 := by
    have h := map_redDet (φ : MvPolynomial (Fin (m + 1) × Fin (m + 1)) ℝ →+* ℂ) (gr (genX m)) 1
    rw [hG, map_one] at h
    exact h
  have h2 : φ (tieVal m (redComp (gr (genX m)) 1)) = tieVal m (redComp (toC (gr x)) 1) := by
    rw [map_tieVal, map_redComp, hG, map_one]
  have h3 : φ (genPoly m) = redDet (toC (gr x)) 1 * tieVal m (redComp (toC (gr x)) 1) := by
    rw [genPoly, map_mul, h1, h2]
  exact h3

lemma redDet_one {m : ℕ} {R : Type*} [CommRing R] (G : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    redDet G 1 = G.det := by
  rw [redDet]
  congr 1
  ext i j
  simp only [redMat, Matrix.of_apply, one_mul, ite_self]

lemma genPoly_ne_zero (m : ℕ) : genPoly m ≠ 0 := by
  obtain ⟨x, hdet, hsup, hlast, f, hf, hfr⟩ := exists_base_pairs m
  intro h0
  have hreal : ∀ y : ℝ, redDet (toC (gr x)) (y : ℂ) = ((redDet (gr x) y : ℝ) : ℂ) :=
    fun y => (map_redDet (algebraMap ℝ ℂ) (gr x) y).symm
  have hzero := redDet_zero_ne _ hsup hlast
  have h1 : redDet (toC (gr x)) 1 ≠ 0 := by
    have h := hreal 1
    rw [Complex.ofReal_one] at h
    rw [h, redDet_one]
    have hg : gr x = Matrix.of x * (Matrix.of x)ᵀ := by
      ext i j
      simp only [gr, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hg, Matrix.det_mul, Matrix.det_transpose]
    exact Complex.ofReal_ne_zero.2 (mul_ne_zero hdet hdet)
  have hev : ∀ y : ℝ, (redComp (toC (gr x)) 1).eval (y : ℂ) = ((redDet (gr x) y : ℝ) : ℂ) :=
    fun y => by rw [eval_redComp, one_mul, hreal]
  have hq0 : redComp (toC (gr x)) 1 ≠ 0 := by
    intro h
    have h2 := hev 0
    rw [h, eval_zero] at h2
    exact hzero (Complex.ofReal_eq_zero.1 h2.symm)
  obtain ⟨L, hL, hq⟩ := factor_of_roots hq0 (natDegree_redComp_le _ _)
    (f := fun i => (f i : ℂ)) (fun i j hij => hf.injective (Complex.ofReal_injective hij))
    (fun i => by rw [hev, hfr, Complex.ofReal_zero])
  have h2 : tieVal m (redComp (toC (gr x)) 1) ≠ 0 := by
    rw [hq, tieVal_ne_zero_iff hL]
    refine ⟨fun i hi => ?_, fun i j k l h => hf i j k l ?_⟩
    · have h3 := hfr i
      rw [Complex.ofReal_eq_zero.1 hi] at h3
      exact hzero h3
    · have h4 : (f i : ℂ) * (f j : ℂ) = (f k : ℂ) * (f l : ℂ) := h
      exact_mod_cast h4
  have h3 := eval_genPoly x
  rw [h0, map_zero, Complex.ofReal_zero] at h3
  exact mul_ne_zero h1 h2 h3.symm

/-! ## The generic condition -/

lemma isRoot_iff_redDet {m : ℕ} (e : UnitSphere (m + 1)) {x : Cols (m + 1)} (hx : ∀ j, x j ≠ 0)
    (z : ℂ) : (cpoly fun j => dir e (x j)).IsRoot z ↔
      z * redDet (toC (gr fun i k => x i k)) z = 0 := by
  have h0 : (cpoly fun j => dir e (x j)).IsRoot z ↔
      z ∈ spectrum ℂ (cx (matA fun j => dir e (x j))) := by
    have : (cx (matA fun j => dir e (x j))).charpoly = cpoly fun j => dir e (x j) :=
      Matrix.charpoly_map _ _
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, this]
  have hd : (((m + 1 : ℕ) : ℂ))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (Nat.succ_ne_zero m))
  have h3 : (z - 1) • cx (low (wish fun i j => x i j)) + cx (wish fun i j => x i j) =
      (((m + 1 : ℕ) : ℂ))⁻¹ • pen (toC (gr fun i k => x i k)) z := by
    ext i j
    have hw : wish (fun i j => x i j) i j =
        ((m + 1 : ℕ) : ℝ)⁻¹ * gr (fun i k => x i k) i j := rfl
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, cx_apply, det_low_apply, hw,
      pen, Matrix.of_apply, toC, Matrix.map_apply, Complex.coe_algebraMap]
    split_ifs <;> push_cast <;> ring
  rw [h0, mem_spectrum_matA_iff _ _ _ (fin_hasDirections e hx)]
  refine Matrix.exists_mulVec_eq_zero_iff.trans ?_
  rw [h3, Matrix.det_smul, det_pen, mul_eq_zero]
  exact or_iff_right (pow_ne_zero _ hd)

/-- No eigenvalue 1, all eigenvalues simple, no nontrivial coincidence of products of two nonzero
eigenvalues. -/
def Generic {d : ℕ} (v : Fin d → UnitSphere d) : Prop :=
  ¬ (cpoly v).IsRoot 1 ∧ (∀ z, (cpoly v).IsRoot z → (cpoly v).rootMultiplicity z = 1) ∧
    ∀ a b c e, (cpoly v).IsRoot a → (cpoly v).IsRoot b → (cpoly v).IsRoot c →
      (cpoly v).IsRoot e → a ≠ 0 → b ≠ 0 → c ≠ 0 → e ≠ 0 → a * b = c * e →
        (a = c ∧ b = e) ∨ (a = e ∧ b = c)

lemma natDegree_cpoly {d : ℕ} (v : Fin d → UnitSphere d) : (cpoly v).natDegree = d := by
  rw [cpoly, (Matrix.charpoly_monic (matA v)).natDegree_map, Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin]

lemma generic_of_list {m : ℕ} {v : Fin (m + 1) → UnitSphere (m + 1)} {l : Fin m → ℂ}
    (hl0 : ∀ i, l i ≠ 0) (hl : PairDistinct l)
    (hroot : ∀ z, (cpoly v).IsRoot z ↔ z = 0 ∨ ∃ i, z = l i) (h1 : ¬ (cpoly v).IsRoot 1) :
    Generic v := by
  classical
  refine ⟨h1, fun z hz => ?_, ?_⟩
  · set S : Finset ℂ := insert 0 (Finset.univ.image l) with hS
    have hcard : S.card = m + 1 := by
      rw [hS, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ hl.injective,
        Finset.card_univ, Fintype.card_fin]
      intro h
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
      exact hl0 i hi
    have hmem : ∀ y, y ∈ S ↔ (cpoly v).IsRoot y := by
      intro y
      rw [hroot, hS, Finset.mem_insert, Finset.mem_image]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨i, -, hi⟩
        exact ⟨i, hi.symm⟩
      · rintro ⟨i, hi⟩
        exact ⟨i, Finset.mem_univ i, hi.symm⟩
    have heq : S.val = (cpoly v).roots := by
      refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset S.nodup).2 fun y hy => ?_) ?_
      · exact (mem_roots (cpoly_ne_zero v)).2 ((hmem y).1 hy)
      · refine (card_roots' _).trans ?_
        rw [natDegree_cpoly]
        exact hcard.ge
    rw [← count_roots, ← heq]
    exact Multiset.count_eq_one_of_mem S.nodup ((hmem z).2 hz)
  · intro a b c e ha hb hc he ha0 hb0 hc0 he0 h
    obtain ⟨i, rfl⟩ := ((hroot a).1 ha).resolve_left ha0
    obtain ⟨j, rfl⟩ := ((hroot b).1 hb).resolve_left hb0
    obtain ⟨k, rfl⟩ := ((hroot c).1 hc).resolve_left hc0
    obtain ⟨n, rfl⟩ := ((hroot e).1 he).resolve_left he0
    rcases Sym2.eq_iff.1 (hl i j k n h) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
    · exact Or.inr ⟨by rw [h1], by rw [h2]⟩

/-- **The generic condition holds almost surely.** -/
theorem ae_generic {d : ℕ} (hd : 0 < d) : ∀ᵐ v ∂law d, Generic v := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have : Nontrivial (E (m + 1)) := inferInstance
  obtain ⟨e₀, he₀⟩ := (NormedSpace.sphere_nonempty (x := (0 : E (m + 1)))).mpr zero_le_one
  let e : UnitSphere (m + 1) := ⟨e₀, he₀⟩
  refine ae_law_of_mvPolynomial hd e (genPoly m) (genPoly_ne_zero m) fun x hx hf => ?_
  have hval := Complex.ofReal_ne_zero.2 hf
  rw [eval_genPoly fun i k => x i k] at hval
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hval
  set G := toC (gr fun i k => x i k) with hG
  have hcm : (redComp G 1).coeff m ≠ 0 := fun h => h2 (by rw [tieVal, h, zero_mul])
  have hdeg := natDegree_eq_of_le_of_coeff_ne_zero (natDegree_redComp_le G 1) hcm
  obtain ⟨l, L, hL, hq⟩ := exists_factor
    (fun h => hcm (by rw [h, coeff_zero]) : redComp G 1 ≠ 0) hdeg
  rw [hq, tieVal_ne_zero_iff hL] at h2
  have hred : ∀ z, redDet G z = 0 ↔ ∃ i, z = l i := by
    intro z
    have h3 := eval_redComp G 1 z
    rw [one_mul, hq, eval_mul, eval_C, eval_prod] at h3
    rw [← h3, mul_eq_zero, or_iff_right hL, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨i, -, hi⟩
      rw [eval_sub, eval_X, eval_C] at hi
      exact ⟨i, sub_eq_zero.1 hi⟩
    · rintro ⟨i, hi⟩
      refine ⟨i, Finset.mem_univ i, ?_⟩
      rw [eval_sub, eval_X, eval_C]
      exact sub_eq_zero.2 hi
  refine generic_of_list h2.1 h2.2 (fun z => ?_) ?_
  · rw [isRoot_iff_redDet e hx, mul_eq_zero, hred]
  · rw [isRoot_iff_redDet e hx, one_mul]
    exact h1

end B301Angle

#print axioms B301Angle.ae_generic
