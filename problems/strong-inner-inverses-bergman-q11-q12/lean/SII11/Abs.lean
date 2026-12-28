import SII11.Defs

/-! # Ring theory used for Theorem 1: regular rings, Pierce ideals, finite-rank elements -/

namespace SII11
open Finset

section Reg
variable {R : Type*} [Ring R]

/-- Regularity lifts along an ideal: if `r - r z r` has an inner inverse, so has `r`. -/
theorem reg_step {r z z' : R} (h : (r - r * z * r) * z' * (r - r * z * r) = r - r * z * r) :
    r * (z + (1 - z * r) * z' * (1 - r * z)) * r = r := by
  have : r * (z + (1 - z * r) * z' * (1 - r * z)) * r
      = r * z * r + (r - r * z * r) * z' * (r - r * z * r) := by noncomm_ring
  rw [this, h]; abel

theorem isRegular_matrix (F : Type*) [Field F] (n : Type*) [Fintype n] [DecidableEq n] :
    IsRegular (Matrix n n F) := by
  intro r
  let f := Matrix.toLinAlgEquiv' r
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g', hg'⟩ := g.exists_extend
  refine ⟨Matrix.toLinAlgEquiv'.symm g', ?_⟩
  apply Matrix.toLinAlgEquiv'.injective
  rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
  ext1 v
  apply LinearMap.ext
  intro c
  change f (g' (f _)) = f _
  generalize (LinearMap.single F (fun _ => F) v) c = c
  have h1 : g' (f c) = g (f.rangeRestrict c) := by
    rw [← hg']; rfl
  have h2 := congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict c))
  rw [h1]; exact h2

theorem isRegular_pi {ι : Type*} {A : ι → Type*} [∀ i, Ring (A i)] (h : ∀ i, IsRegular (A i)) :
    IsRegular (∀ i, A i) := by
  intro r
  choose z hz using fun i => h i (r i)
  exact ⟨z, funext hz⟩

theorem countable_adjoin {F : Type*} [Field F] [Finite F] {R : Type*} [Ring R] [Algebra F R]
    {C : Set R} (hC : C.Countable) : Countable (Algebra.adjoin F C) := by
  have := Algebra.lift_cardinalMk_adjoin_le F C
  have hF : Countable F := Finite.to_countable
  rw [← Cardinal.mk_le_aleph0_iff, ← Cardinal.lift_le_aleph0]
  refine this.trans (max_le (max_le ?_ ?_) le_rfl)
  · rw [Cardinal.lift_le_aleph0, Cardinal.mk_le_aleph0_iff]; exact hF
  · rw [Cardinal.lift_le_aleph0, Cardinal.mk_le_aleph0_iff]; exact hC

theorem exists_seq {X : Type*} (a : X) (f : X → X) :
    ∃ A : ℕ → X, A 0 = a ∧ ∀ n, A (n + 1) = f (A n) :=
  ⟨fun n => Nat.rec a (fun _ => f) n, rfl, fun _ => rfl⟩

/-- A countable subset of a regular algebra over a finite field lies in a countable regular
subalgebra (Step 1 of the paper). -/
theorem exists_countable_regular {F : Type*} [Field F] [Finite F] [Algebra F R]
    (hR : IsRegular R) {C : Set R} (hC : C.Countable) :
    ∃ S : Subalgebra F R, C ⊆ S ∧ Countable S ∧ IsRegular S := by
  choose g hg using hR
  obtain ⟨A, h0, hs⟩ := exists_seq (Algebra.adjoin F C)
    (fun B : Subalgebra F R => Algebra.adjoin F ((B : Set R) ∪ g '' B))
  have hc : ∀ n, Countable (A n) := by
    intro n
    induction n with
    | zero => rw [h0]; exact countable_adjoin hC
    | succ n ih =>
      rw [hs]
      have : (A n : Set R).Countable := ih
      exact countable_adjoin (this.union (this.image g))
  have hm : Monotone A := monotone_nat_of_le_succ fun n => by
    rw [hs]; exact fun r hr => Algebra.subset_adjoin (Or.inl hr)
  have hd : Directed (· ≤ ·) A := hm.directed_le
  have hco : ((⨆ n, A n : Subalgebra F R) : Set R) = ⋃ n, (A n : Set R) :=
    Subalgebra.coe_iSup_of_directed hd
  refine ⟨⨆ n, A n, ?_, ?_, ?_⟩
  · exact fun r hr => (le_iSup A 0) (by rw [h0]; exact Algebra.subset_adjoin hr)
  · have : (((⨆ n, A n : Subalgebra F R) : Set R)).Countable := by
      rw [hco]; exact Set.countable_iUnion fun n => hc n
    exact this
  · rintro ⟨r, hr⟩
    have : r ∈ ⋃ n, (A n : Set R) := by rw [← hco]; exact hr
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 this
    refine ⟨⟨g r, (le_iSup A (n + 1)) ?_⟩, Subtype.ext (hg r)⟩
    rw [hs]; exact Algebra.subset_adjoin (Or.inr ⟨r, hn, rfl⟩)

/-! ### Pierce ideals -/

theorem pierce_dichotomy {I : TwoSidedIdeal R} (hI : IsPierceIdeal I) {e : R}
    (he : IsIdempotentElem e) (hc : e ∈ Set.center R) : e ∈ I ∨ 1 - e ∈ I := by
  by_cases heI : e ∈ I
  · exact Or.inl heI
  right
  obtain ⟨⟨hne, S, hS, hIS⟩, hmax⟩ := hI
  have hcomm : ∀ r, e * r = r * e := fun r => (Set.mem_center_iff.1 hc).comm r
  have hJ : TwoSidedIdeal.span (insert e S) = ⊤ := by
    by_contra hJ
    have hp : IsProperCentral (TwoSidedIdeal.span (insert e S)) := by
      refine ⟨hJ, _, ?_, rfl⟩
      rintro f (rfl | hf)
      · exact ⟨he, hc⟩
      · exact hS f hf
    have := hmax hp (by rw [hIS]; exact TwoSidedIdeal.span_mono (Set.subset_insert _ _))
    exact heI (this (TwoSidedIdeal.subset_span (Set.mem_insert _ _)))
  let K : TwoSidedIdeal R := TwoSidedIdeal.mk' {r | r * (1 - e) ∈ I}
    (by simp [I.zero_mem])
    (by intro x y hx hy; simpa [add_mul] using I.add_mem hx hy)
    (by intro x hx; simpa using I.neg_mem hx)
    (by intro x y hy; simpa [mul_assoc] using I.mul_mem_left x _ hy)
    (by
      intro x y hx
      have : x * y * (1 - e) = x * (1 - e) * y := by
        rw [mul_assoc, mul_assoc, mul_sub, sub_mul, hcomm y]; simp
      change x * y * (1 - e) ∈ I
      rw [this]; exact I.mul_mem_right _ _ hx)
  have hK : TwoSidedIdeal.span (insert e S) ≤ K := by
    rw [TwoSidedIdeal.span_le]
    rintro f (rfl | hf)
    · change f ∈ K
      simp only [K, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]
      rw [mul_sub, he.eq]; simp [I.zero_mem]
    · change f ∈ K
      simp only [K, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]
      exact I.mul_mem_right _ _ (by rw [hIS]; exact TwoSidedIdeal.subset_span hf)
  have h1 : (1 : R) ∈ K := hK (by rw [hJ]; trivial)
  simpa only [K, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq, one_mul] using h1

theorem sii_quotient {I : TwoSidedIdeal R} {x y : R}
    (hA : ∀ j, 1 ≤ j → x * y ^ j * x ^ j - y ^ (j - 1) * x ^ j ∈ I)
    (hB : ∀ j, 1 ≤ j → y ^ j * x ^ j * y - y ^ j * x ^ (j - 1) ∈ I) :
    IsStrongInnerInverse (I.ringCon.mk' x) (I.ringCon.mk' y) := by
  have key : ∀ a b : R, a - b ∈ I → I.ringCon.mk' a = I.ringCon.mk' b := fun a b h =>
    (RingCon.eq _).2 ((TwoSidedIdeal.rel_iff _ _ _).2 h)
  intro j hj
  constructor
  · simpa [RelA] using key _ _ (hA j hj)
  · simpa [RelB] using key _ _ (hB j hj)

/-- Steps 5 and 6: central idempotents `E j` such that `y` satisfies `A_j, B_j` away from `E j`,
and `x` has the strong inner inverse `Y j` on `E j`. -/
theorem stalkwise (x y : R) (E Y : ℕ → R) (hE : ∀ j, IsIdempotentElem (E j))
    (hc : ∀ j, E j ∈ Set.center R)
    (hA : ∀ j, 1 ≤ j → (1 - E j) * (x * y ^ j * x ^ j - y ^ (j - 1) * x ^ j) = 0)
    (hB : ∀ j, 1 ≤ j → (1 - E j) * (y ^ j * x ^ j * y - y ^ j * x ^ (j - 1)) = 0)
    (hA' : ∀ i j, 1 ≤ j → E i * (x * Y i ^ j * x ^ j - Y i ^ (j - 1) * x ^ j) = 0)
    (hB' : ∀ i j, 1 ≤ j → E i * (Y i ^ j * x ^ j * Y i - Y i ^ j * x ^ (j - 1)) = 0) :
    StalkwiseSII x := by
  intro I hI
  have k1 : ∀ e d : R, (1 - e) * d = 0 → e ∈ I → d ∈ I := by
    intro e d h he
    have : d = e * d := by rw [sub_mul, one_mul, sub_eq_zero] at h; exact h
    rw [this]; exact I.mul_mem_right _ _ he
  have k2 : ∀ e d : R, e * d = 0 → 1 - e ∈ I → d ∈ I := by
    intro e d h he
    have : d = (1 - e) * d := by rw [sub_mul, h]; simp
    rw [this]; exact I.mul_mem_right _ _ he
  by_cases h : ∀ j, E j ∈ I
  · exact ⟨_, sii_quotient (fun j hj => k1 _ _ (hA j hj) (h j))
      (fun j hj => k1 _ _ (hB j hj) (h j))⟩
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have := (pierce_dichotomy hI (hE i) (hc i)).resolve_left hi
    exact ⟨_, sii_quotient (fun j hj => k2 _ _ (hA' i j hj) this)
      (fun j hj => k2 _ _ (hB' i j hj) this)⟩

end Reg

/-! ### Finite-rank elements (Step 4) -/
section Rank
variable {F T U V : Type*} [Field F] [Ring T] [Algebra F T] [AddCommGroup U] [Module F U]
  [AddCommGroup V] [Module F V] {μ : U →ₗ[F] V →ₗ[F] T} {β : V →ₗ[F] U →ₗ[F] F}

theorem prod_dual (hμ : ∀ u v u' v', μ u v * μ u' v' = β v u' • μ u v') {r : ℕ}
    {u u' : Fin r → U} {v v' : Fin r → V}
    (h : ∀ i k, β (v i) (u' k) = if i = k then 1 else 0) :
    (∑ i, μ (u i) (v i)) * (∑ k, μ (u' k) (v' k)) = ∑ i, μ (u i) (v' i) := by
  rw [Finset.sum_mul_sum]
  simp [hμ, h, ite_smul]

/-- A family of functionals none of which is dependent on the others has a dual family. -/
theorem exists_dual {W : Type*} [AddCommGroup W] [Module F W] {r : ℕ} (φ : Fin (r + 1) → W →ₗ[F] F)
    (h : ∀ i, φ i ∉ Submodule.span F (Set.range fun k => φ (i.succAbove k))) :
    ∃ w : Fin (r + 1) → W, ∀ i k, φ k (w i) = if i = k then 1 else 0 := by
  have : ∀ i, ∃ w, ∀ k, φ k w = if i = k then 1 else 0 := by
    intro i
    have h1 := mt mem_span_of_iInf_ker_le_ker (h i)
    obtain ⟨w, hw, hw'⟩ := Set.not_subset.1 h1
    have hw2 : ∀ k, φ (i.succAbove k) w = 0 := by simpa using hw
    have hw3 : φ i w ≠ 0 := by simpa using hw'
    refine ⟨(φ i w)⁻¹ • w, fun k => ?_⟩
    by_cases hk : i = k
    · subst hk; simp [hw3]
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hk)
      simp [hw2, hk]
  choose w hw using this
  exact ⟨w, hw⟩

theorem rank_regular (hμ : ∀ u v u' v', μ u v * μ u' v' = β v u' • μ u v')
    (h1 : ∀ u, (∀ v, β v u = 0) → ∀ v, μ u v = 0)
    (h2 : ∀ v, (∀ u, β v u = 0) → ∀ u, μ u v = 0) :
    ∀ (r : ℕ) (u : Fin r → U) (v : Fin r → V), ∃ (s : ℕ) (u' : Fin s → U) (v' : Fin s → V),
      (∑ i, μ (u i) (v i)) * (∑ i, μ (u' i) (v' i)) * (∑ i, μ (u i) (v i))
        = ∑ i, μ (u i) (v i) := by
  intro r
  induction r with
  | zero => exact fun u v => ⟨0, u, v, by simp⟩
  | succ r ih =>
    intro u v
    by_cases hu : ∃ i, β.flip (u i) ∈
        Submodule.span F (Set.range fun k => β.flip (u (i.succAbove k)))
    · obtain ⟨i, hi⟩ := hu
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hi
      have h0 : ∀ w, μ (u i - ∑ k, c k • u (i.succAbove k)) w = 0 := by
        apply h1
        intro w
        have := LinearMap.congr_fun hc w
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.flip_apply] at this
        simp [← this]
      have e : ∑ i, μ (u i) (v i)
          = ∑ k, μ (u (i.succAbove k)) (v (i.succAbove k) + c k • v i) := by
        rw [Fin.sum_univ_succAbove _ i]
        have := h0 (v i)
        simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
          LinearMap.smul_apply, sub_eq_zero] at this
        simp only [map_add, map_smul, Finset.sum_add_distrib]
        rw [this, add_comm]
      rw [e]; exact ih _ _
    by_cases hv : ∃ i, β (v i) ∈ Submodule.span F (Set.range fun k => β (v (i.succAbove k)))
    · obtain ⟨i, hi⟩ := hv
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hi
      have h0 : ∀ w, μ w (v i - ∑ k, c k • v (i.succAbove k)) = 0 := by
        apply h2
        intro w
        have := LinearMap.congr_fun hc w
        simp only [LinearMap.sum_apply, LinearMap.smul_apply] at this
        simp [← this]
      have e : ∑ i, μ (u i) (v i)
          = ∑ k, μ (u (i.succAbove k) + c k • u i) (v (i.succAbove k)) := by
        rw [Fin.sum_univ_succAbove _ i]
        have := h0 (u i)
        simp only [map_sub, map_sum, map_smul, sub_eq_zero] at this
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          Finset.sum_add_distrib]
        rw [this, add_comm]
      rw [e]; exact ih _ _
    push Not at hu hv
    obtain ⟨a, ha⟩ := exists_dual (fun i => β.flip (u i)) hu
    obtain ⟨b, hb⟩ := exists_dual (fun i => β (v i)) hv
    refine ⟨r + 1, b, a, ?_⟩
    rw [prod_dual hμ (fun i k => by rw [hb k i]; simp [eq_comm]),
      prod_dual hμ (fun i k => ha i k)]

variable (μ) in
/-- The finite-rank elements. -/
def rk : Submodule F T := Submodule.span F {t | ∃ u v, t = μ u v}

theorem mem_rk {t : T} : t ∈ rk μ ↔ ∃ (r : ℕ) (u : Fin r → U) (v : Fin r → V),
    t = ∑ i, μ (u i) (v i) := by
  constructor
  · intro h
    refine Submodule.span_induction ?_ ?_ ?_ ?_ h
    · rintro _ ⟨u, v, rfl⟩; exact ⟨1, fun _ => u, fun _ => v, by simp⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
    · rintro _ _ _ _ ⟨r, u, v, rfl⟩ ⟨s, u', v', rfl⟩
      exact ⟨r + s, Fin.append u u', Fin.append v v', by simp [Fin.sum_univ_add]⟩
    · rintro c _ _ ⟨r, u, v, rfl⟩
      exact ⟨r, fun i => c • u i, v, by simp [Finset.smul_sum]⟩
  · rintro ⟨r, u, v, rfl⟩
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨_, _, rfl⟩

variable {B : Type*} [Ring B] [Algebra F B] (G : B →ₐ[F] T)

theorem rk_mul_left (hl : ∀ b u, ∃ u', ∀ v, G b * μ u v = μ u' v) (b : B) {t : T}
    (ht : t ∈ rk μ) : G b * t ∈ rk μ := by
  obtain ⟨r, u, v, rfl⟩ := mem_rk.1 ht
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨u', h⟩ := hl b (u i)
  exact Submodule.subset_span ⟨u', v i, h _⟩

theorem rk_mul_right (hr : ∀ b v, ∃ v', ∀ u, μ u v * G b = μ u v') (b : B) {t : T}
    (ht : t ∈ rk μ) : t * G b ∈ rk μ := by
  obtain ⟨r, u, v, rfl⟩ := mem_rk.1 ht
  rw [Finset.sum_mul]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨v', h⟩ := hr b (v i)
  exact Submodule.subset_span ⟨u i, v', h _⟩

theorem rk_mul (hμ : ∀ u v u' v', μ u v * μ u' v' = β v u' • μ u v') {s t : T}
    (hs : s ∈ rk μ) (ht : t ∈ rk μ) : s * t ∈ rk μ := by
  obtain ⟨r, u, v, rfl⟩ := mem_rk.1 hs
  obtain ⟨r', u', v', rfl⟩ := mem_rk.1 ht
  rw [Finset.sum_mul_sum]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ => ?_
  rw [hμ]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, rfl⟩)

/-- The algebra `G(B) + J`. -/
def bigAlg (hμ : ∀ u v u' v', μ u v * μ u' v' = β v u' • μ u v')
    (hl : ∀ b u, ∃ u', ∀ v, G b * μ u v = μ u' v)
    (hr : ∀ b v, ∃ v', ∀ u, μ u v * G b = μ u v') : Subalgebra F T where
  carrier := {t | ∃ b, ∃ j ∈ rk μ, t = G b + j}
  mul_mem' := by
    rintro _ _ ⟨b, j, hj, rfl⟩ ⟨b', j', hj', rfl⟩
    refine ⟨b * b', G b * j' + j * G b' + j * j', ?_, by rw [map_mul]; noncomm_ring⟩
    exact add_mem (add_mem (rk_mul_left G hl b hj') (rk_mul_right G hr b' hj)) (rk_mul hμ hj hj')
  add_mem' := by
    rintro _ _ ⟨b, j, hj, rfl⟩ ⟨b', j', hj', rfl⟩
    exact ⟨b + b', j + j', add_mem hj hj', by rw [map_add]; abel⟩
  algebraMap_mem' := fun c => ⟨algebraMap F B c, 0, zero_mem _, by simp⟩

/-- Step 4: `G(B) + J` is regular. -/
theorem bigAlg_regular (hB : IsRegular B)
    (hμ : ∀ u v u' v', μ u v * μ u' v' = β v u' • μ u v')
    (h1 : ∀ u, (∀ v, β v u = 0) → ∀ v, μ u v = 0)
    (h2 : ∀ v, (∀ u, β v u = 0) → ∀ u, μ u v = 0)
    (hl : ∀ b u, ∃ u', ∀ v, G b * μ u v = μ u' v)
    (hr : ∀ b v, ∃ v', ∀ u, μ u v * G b = μ u v') : IsRegular (bigAlg G hμ hl hr) := by
  rintro ⟨_, b, j, hj, rfl⟩
  obtain ⟨z, hz⟩ := hB b
  have hd : (G b + j) - (G b + j) * G z * (G b + j) ∈ rk μ := by
    have hz' : G b * G z * G b = G b := by rw [← map_mul, ← map_mul, hz]
    have : (G b + j) - (G b + j) * G z * (G b + j)
        = j - (G (b * z) * j + j * G (z * b) + j * G z * j) := by
      have e : (G b + j) * G z * (G b + j)
        = G b * G z * G b + (G b * G z * j + j * (G z * G b) + j * G z * j) := by noncomm_ring
      rw [e, hz', map_mul, map_mul]; abel
    rw [this]
    exact sub_mem hj (add_mem (add_mem (rk_mul_left G hl _ hj) (rk_mul_right G hr _ hj))
      (rk_mul hμ (rk_mul_right G hr _ hj) hj))
  obtain ⟨r, u, v, e⟩ := mem_rk.1 hd
  obtain ⟨s, u', v', h⟩ := rank_regular hμ h1 h2 r u v
  rw [← e] at h
  let Z : bigAlg G hμ hl hr := ⟨G z, z, 0, zero_mem _, by simp⟩
  let Z' : bigAlg G hμ hl hr := ⟨∑ i, μ (u' i) (v' i), 0, _, mem_rk.2 ⟨s, u', v', rfl⟩, by simp⟩
  exact ⟨_, reg_step (z := Z) (z' := Z') (Subtype.ext h)⟩

end Rank

end SII11
