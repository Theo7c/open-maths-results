import IDFD.Krull

/-! The ambient ring: `W = T⁻¹ L[s₀,s₁,...][u₁,u₂,u₃]`, with `T` the polynomials that are `1`
at `u = 0`, and its maps. -/

namespace IDFD
open MvPolynomial

variable (L : Type) [Field L]

abbrev P := MvPolynomial ℕ L
abbrev E := MvPolynomial (Fin 3) (P L)

/-- Polynomials equal to `1` at `u = 0`. -/
noncomputable def T : Submonoid (E L) :=
  Submonoid.comap (constantCoeff : E L →+* P L).toMonoidHom ⊥

variable {L} in
lemma mem_T {f : E L} : f ∈ T L ↔ constantCoeff f = 1 := by
  simp [T]

lemma T_le : T L ≤ nonZeroDivisors (E L) := by
  intro f hf
  rw [mem_nonZeroDivisors_iff_ne_zero]
  rintro rfl
  rw [mem_T] at hf
  simp at hf

/-- The ambient domain. -/
def W : Type := Localization (T L)

noncomputable instance : CommRing (W L) := inferInstanceAs (CommRing (Localization (T L)))
noncomputable instance : Algebra (E L) (W L) :=
  inferInstanceAs (Algebra (E L) (Localization (T L)))
instance : IsLocalization (T L) (W L) :=
  inferInstanceAs (IsLocalization (T L) (Localization (T L)))
noncomputable instance [Algebra ℚ L] : Algebra ℚ (W L) :=
  ((algebraMap (E L) (W L)).comp (algebraMap ℚ (E L))).toAlgebra

instance : IsDomain (W L) := IsLocalization.isDomain_of_le_nonZeroDivisors (W L) (T_le L)

variable {L}

noncomputable abbrev io : E L →+* W L := algebraMap (E L) (W L)

lemma io_injective : Function.Injective (io (L := L)) := IsLocalization.injective (W L) (T_le L)

/-- Extend a ring hom on `E` to `W`. -/
noncomputable def ext {A : Type*} [CommRing A] (g : E L →+* A)
    (hg : ∀ f : E L, constantCoeff f = 1 → IsUnit (g f)) : W L →+* A :=
  IsLocalization.lift (M := T L) (g := g) fun y => hg _ (mem_T.1 y.2)

@[simp] lemma ext_io {A : Type*} [CommRing A] (g : E L →+* A) (hg) (f : E L) :
    ext g hg (io f) = g f := IsLocalization.lift_eq _ _

lemma hom_ext {A : Type*} [CommRing A] {j k : W L →+* A} (h : ∀ f, j (io f) = k (io f)) : j = k :=
  IsLocalization.ringHom_ext (T L) (RingHom.ext h)

/-- Setting `u = 0`. -/
noncomputable def ph : W L →+* P L := ext constantCoeff fun f hf => by rw [hf]; exact isUnit_one

@[simp] lemma ph_io (f : E L) : ph (io f) = constantCoeff f := ext_io _ _ _

lemma isUnit_io {f : E L} (hf : constantCoeff f = 1) : IsUnit (io f) :=
  IsLocalization.map_units (W L) (⟨f, mem_T.2 hf⟩ : T L)

lemma constantCoeff_map' {A B : Type*} [CommRing A] [CommRing B] (r : A →+* B)
    (f : MvPolynomial (Fin 3) A) : constantCoeff (map r f) = r (constantCoeff f) := by
  simp [constantCoeff_map]

/-- The endomorphism of `W` applying `r` to coefficients. -/
noncomputable def rh (r : P L →+* P L) : W L →+* W L :=
  ext (A := W L) ((io (L := L)).comp (map r)) fun f hf => isUnit_io (show constantCoeff (map r f) = 1 by rw [constantCoeff_map', hf, map_one])

@[simp] lemma rh_io (r : P L →+* P L) (f : E L) : rh r (io f) = io (map r f) := ext_io _ _ _

lemma ph_rh (r : P L →+* P L) (w : W L) : ph (rh r w) = r (ph w) := by
  have : ph.comp (rh r) = r.comp ph := hom_ext fun f => by simp [constantCoeff_map]
  exact RingHom.congr_fun this w

lemma rh_rh (r r' : P L →+* P L) (w : W L) : rh r (rh r' w) = rh (r.comp r') w := by
  have : (rh r).comp (rh r') = rh (r.comp r') := by
    refine hom_ext (A := W L) fun f => ?_
    simp only [RingHom.comp_apply, rh_io, map_map]
  exact RingHom.congr_fun this w

/-- `sⱼ ↦ sⱼ` for `j < n`, `sₙ ↦ c`, later variables to `0`. -/
noncomputable def rr (K : Type) [Field K] (n c : ℕ) : MvPolynomial ℕ K →ₐ[K] MvPolynomial ℕ K :=
  aeval fun k => if k < n then X k else if k = n then C (c : K) else 0

lemma rr_lt {K : Type} [Field K] {n c k : ℕ} (h : k < n) : rr K n c (X k) = X k := by
  simp [rr, h]
lemma rr_eq {K : Type} [Field K] {n c : ℕ} : rr K n c (X n) = C (c : K) := by
  simp [rr]
lemma rr_ge {K : Type} [Field K] {n k : ℕ} (h : n ≤ k) : rr K n 0 (X k) = 0 := by
  by_cases h' : k = n <;> simp [rr, not_lt.2 h, h']

lemma rr_comp {K : Type} [Field K] (n c : ℕ) :
    (rr K (n + 1) c).comp (rr K n 0) = rr K n 0 := by
  ext1 k
  rw [AlgHom.comp_apply]
  rcases lt_or_ge k n with h | h
  · rw [rr_lt h, rr_lt (by omega)]
  · rw [rr_ge h, map_zero]

variable [Algebra ℚ L]

/-- Rational polynomials in the `s` variables. -/
noncomputable def qq : MvPolynomial ℕ ℚ →+* P L := map (algebraMap ℚ L)

lemma rr_qq (n c : ℕ) (p : MvPolynomial ℕ ℚ) :
    rr L n c (qq p) = qq (rr ℚ n c p) := by
  have : ((rr L n c : P L →+* P L)).comp qq = qq.comp (rr ℚ n c : _ →+* _) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [qq]
    · intro k
      simp only [qq, rr, RingHom.comp_apply, RingHom.coe_coe, map_X, aeval_X]
      split_ifs <;> simp
  exact RingHom.congr_fun this p

lemma qq_injective : Function.Injective (qq (L := L)) :=
  map_injective _ (algebraMap ℚ L).injective

instance [Countable L] : Countable (W L) := by
  have h1 : Countable (P L) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact MvPolynomial.cardinalMk_le_max.trans (by simp)
  have h2 : Countable (E L) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact MvPolynomial.cardinalMk_le_max.trans (by simp)
  exact (IsLocalization.mk'_surjective (T L) (S := W L) |>.comp
    (Function.surjective_id)).countable

end IDFD
