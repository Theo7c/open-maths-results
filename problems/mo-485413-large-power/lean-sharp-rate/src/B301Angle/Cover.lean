/- Bridge E2, conclusion, and D5. Almost surely the configuration lies in `Good_d`, `N_d` or
`Neg_d`; the three are pairwise disjoint; a strictly dominant real eigenvalue in (0,1) is almost
surely a simple root. Eigenvalues other than 1 always have modulus below 1. -/
import B301Angle.Generic

open MeasureTheory Set Filter Topology Polynomial Matrix
open OMA.S_mo_485413_large_power B301

namespace B301Angle

variable {d : ℕ}

/-- `Good_d`, word for word as in `B301Sharp/SharpTarget.lean`. -/
def GoodSet (d : ℕ) : Set (Fin d → UnitSphere d) :=
  {v | ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (cpoly v).rootMultiplicity (r : ℂ) = 1 ∧
    ∀ z : ℂ, (cpoly v).IsRoot z → z ≠ (r : ℂ) → ‖z‖ < r}

/-- `Neg_d`: a simple negative real eigenvalue strictly dominates (it is then above -1). -/
def NegSet (d : ℕ) : Set (Fin d → UnitSphere d) :=
  {v | ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (cpoly v).rootMultiplicity ((-r : ℝ) : ℂ) = 1 ∧
    ∀ z : ℂ, (cpoly v).IsRoot z → z ≠ ((-r : ℝ) : ℂ) → ‖z‖ < r}

lemma isRoot_iff_spectrum (v : Fin d → UnitSphere d) (z : ℂ) :
    (cpoly v).IsRoot z ↔ z ∈ spectrum ℂ (cx (matA v)) := by
  have : (cx (matA v)).charpoly = cpoly v := Matrix.charpoly_map _ _
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, this]

lemma isRoot_conj {v : Fin d → UnitSphere d} {z : ℂ} (h : (cpoly v).IsRoot z) :
    (cpoly v).IsRoot ((starRingEnd ℂ) z) := by
  have h1 : (cpoly v).eval ((starRingEnd ℂ) z) = (starRingEnd ℂ) ((cpoly v).eval z) :=
    eval_conj _ z
  have h2 : (cpoly v).eval z = 0 := h
  rw [h2, map_zero] at h1
  exact h1

lemma isRoot_of_mult {v : Fin d → UnitSphere d} {z : ℂ}
    (h : (cpoly v).rootMultiplicity z = 1) : (cpoly v).IsRoot z :=
  ((mult_one_iff v z).1 h).1

/-- The arithmetic behind `|z| < 1`: `(z - 1) a + b = 0` with `b ≥ 0` and `2 Re a = b + D`. -/
lemma norm_lt_one_arith {z a : ℂ} {b D : ℝ} (hb : 0 ≤ b) (hD : 0 < D)
    (h : (z - 1) * a + (b : ℂ) = 0) (hre : 2 * a.re = b + D) (hz : z ≠ 1) : ‖z‖ < 1 := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [Complex.zero_re] at hre
    linarith
  have hb' : 0 < b := by
    refine lt_of_le_of_ne hb fun h0 => hz ?_
    rw [← h0, Complex.ofReal_zero, add_zero] at h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right ha)
  have h1 : z * a = a - b := by linear_combination h
  have h2 : ‖z‖ ^ 2 * ‖a‖ ^ 2 = ‖a - b‖ ^ 2 := by rw [← h1, norm_mul, mul_pow]
  have h3 : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - b * D := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination (-b) * hre
  have ha' : 0 < ‖a‖ ^ 2 := pow_pos (norm_pos_iff.2 ha) 2
  have hbD : 0 < b * D := mul_pos hb' hD
  by_contra hlt
  have h4 : 1 ≤ ‖z‖ ^ 2 := one_le_pow₀ (not_lt.1 hlt)
  nlinarith

/-- Every eigenvalue of `A` other than 1 has modulus below 1. Holds for every configuration. -/
theorem norm_lt_one_of_isRoot {v : Fin d → UnitSphere d} {z : ℂ} (h : (cpoly v).IsRoot z)
    (hz : z ≠ 1) : ‖z‖ < 1 := by
  rw [isRoot_iff_spectrum, mem_spectrum_matA_iff (coord v) (fun _ => 1) v
    ⟨fun _ => one_pos, fun i => (one_smul ℝ _).symm⟩] at h
  obtain ⟨y, hy, hy0⟩ := h
  have hd : 0 < d := by
    obtain ⟨i, -⟩ := Function.ne_iff.1 hy
    exact lt_of_le_of_lt (Nat.zero_le _) i.isLt
  set W := wish (coord v) with hW
  have hdi : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hd)
  have hWd : ∀ i, W i i = (d : ℝ)⁻¹ := by
    intro i
    have h1 : W i i = (d : ℝ)⁻¹ * (coord v i ⬝ᵥ coord v i) := rfl
    rw [h1, det_coord_unit, mul_one]
  have hWX : W = (d : ℝ)⁻¹ • (Matrix.of (coord v) * 1 * (Matrix.of (coord v))ᵀ) := by
    rw [Matrix.mul_one]
    rfl
  have hWs : Wᵀ = W := by
    rw [hWX, Matrix.mul_one, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hb : sesq W y y = (((d : ℝ)⁻¹ * nsq (detCo (Matrix.of (coord v)) y) : ℝ) : ℂ) := by
    rw [hWX, det_sesq_smul_mat, det_sesq_conj, det_sesq_one_self, Complex.ofReal_mul]
  have hE : (z - 1) * sesq (low W) y y + sesq W y y = 0 := by
    have h1 := congrArg (fun u => star y ⬝ᵥ u) hy0
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, dotProduct_zero] at h1
    exact h1
  have hre := (det_Q_self W hWs 1 y).1
  have hQ : sesq (Qmat W 1) y y = 2 * sesq (low W) y y - sesq W y y := by
    rw [Qmat, one_smul, det_sesq_sub_mat, det_sesq_smul_mat, Complex.ofReal_ofNat]
  have hsum : ∑ i, W i i * ‖y i‖ ^ 2 = (d : ℝ)⁻¹ * nsq y := by
    rw [nsq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hWd]
  rw [hQ, hb, hsum, one_mul, Complex.sub_re, Complex.ofReal_re] at hre
  have h2 : (2 * sesq (low W) y y).re = 2 * (sesq (low W) y y).re := by
    simp [Complex.mul_re]
  rw [h2] at hre
  rw [hb] at hE
  exact norm_lt_one_arith (mul_nonneg hdi.le (det_nsq_nonneg _))
    (mul_pos hdi (det_nsq_pos hy)) hE (by linarith) hz

/-- **E2, deterministic half.** A generic configuration lies in one of the three events. -/
theorem Generic.mem_cover (hd : 2 ≤ d) {v : Fin d → UnitSphere d} (h : Generic v) :
    v ∈ GoodSet d ∪ NonrealSet d ∪ NegSet d := by
  classical
  obtain ⟨h1, hsimple, hpair⟩ := h
  have hroots : ∀ z, z ∈ (cpoly v).roots.toFinset ↔ (cpoly v).IsRoot z := fun z => by
    rw [Multiset.mem_toFinset, mem_roots (cpoly_ne_zero v)]
  have hnodup : (cpoly v).roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro z
    rw [count_roots]
    by_cases hz : (cpoly v).IsRoot z
    · exact (hsimple z hz).le
    · rw [rootMultiplicity_eq_zero hz]
      exact zero_le_one
  have hcard : (cpoly v).roots.toFinset.card = d := by
    rw [Multiset.toFinset_card_of_nodup hnodup,
      ← (IsAlgClosed.splits (cpoly v)).natDegree_eq_card_roots, natDegree_cpoly]
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ (cpoly v).roots.toFinset, y ≠ 0 :=
    Finset.exists_mem_ne (by omega) 0
  obtain ⟨z₀, hz₀, hmax⟩ := Finset.exists_max_image (cpoly v).roots.toFinset (fun z => ‖z‖) ⟨y, hy⟩
  have hz₀r := (hroots z₀).1 hz₀
  have hpos : 0 < ‖z₀‖ := (norm_pos_iff.2 hy0).trans_le (hmax y hy)
  have hz₀0 : z₀ ≠ 0 := norm_pos_iff.1 hpos
  -- only `z₀` and its conjugate have the largest modulus
  have hdom : ∀ z, (cpoly v).IsRoot z → z ≠ z₀ → z ≠ (starRingEnd ℂ) z₀ → ‖z‖ < ‖z₀‖ := by
    intro z hz hne hne'
    refine lt_of_le_of_ne (hmax z ((hroots z).2 hz)) fun heq => ?_
    have hz0 : z ≠ 0 := norm_pos_iff.1 (heq ▸ hpos)
    have hprod : z * (starRingEnd ℂ) z = z₀ * (starRingEnd ℂ) z₀ := by
      rw [Complex.mul_conj', Complex.mul_conj', heq]
    rcases hpair z _ z₀ _ hz (isRoot_conj hz) hz₀r (isRoot_conj hz₀r) hz0
      ((_root_.map_ne_zero _).2 hz0) hz₀0 ((_root_.map_ne_zero _).2 hz₀0) hprod with ⟨h, -⟩ | ⟨h, -⟩
    · exact hne h
    · exact hne' h
  by_cases him : z₀.im = 0
  swap
  · exact Or.inl (Or.inr ⟨z₀, him, hsimple z₀ hz₀r, hdom⟩)
  have hreal : z₀ = (z₀.re : ℂ) := Complex.ext (by simp) (by simpa using him)
  have hconj : (starRingEnd ℂ) z₀ = z₀ := Complex.conj_eq_iff_im.2 him
  have hlt : ‖z₀‖ < 1 := norm_lt_one_of_isRoot hz₀r fun h => h1 (h ▸ hz₀r)
  have hn : ‖z₀‖ = |z₀.re| := by
    conv_lhs => rw [hreal]
    rw [Complex.norm_real, Real.norm_eq_abs]
  rcases lt_or_ge z₀.re 0 with hneg | hnn
  · right
    have hn' : ‖z₀‖ = -z₀.re := by rw [hn, abs_of_neg hneg]
    have hz' : ((-‖z₀‖ : ℝ) : ℂ) = z₀ := by rw [hn', neg_neg]; exact hreal.symm
    refine ⟨‖z₀‖, hpos, hlt, ?_, fun z hz hne => ?_⟩
    · rw [hz']; exact hsimple z₀ hz₀r
    · rw [hz'] at hne
      exact hdom z hz hne (by rw [hconj]; exact hne)
  · left; left
    have hn' : ‖z₀‖ = z₀.re := by rw [hn, abs_of_nonneg hnn]
    have hz' : ((‖z₀‖ : ℝ) : ℂ) = z₀ := by rw [hn']; exact hreal.symm
    refine ⟨‖z₀‖, hpos, hlt, ?_, fun z hz hne => ?_⟩
    · rw [hz']; exact hsimple z₀ hz₀r
    · rw [hz'] at hne
      exact hdom z hz hne (by rw [hconj]; exact hne)

/-- **E2.** `Good_d`, `N_d` and `Neg_d` cover everything up to probability 0. -/
theorem ae_mem_cover (hd : 2 ≤ d) : ∀ᵐ v ∂law d, v ∈ GoodSet d ∪ NonrealSet d ∪ NegSet d :=
  (ae_generic (by omega)).mono fun _ h => h.mem_cover hd

/-- **D5.** Almost surely every eigenvalue is a simple root of the characteristic polynomial. -/
theorem ae_roots_simple (hd : 0 < d) :
    ∀ᵐ v ∂law d, ∀ z, (cpoly v).IsRoot z → (cpoly v).rootMultiplicity z = 1 :=
  (ae_generic hd).mono fun _ h => h.2.1

/-- **D5 as F3 uses it.** Almost surely, a real eigenvalue in (0,1) strictly larger in modulus than
every other eigenvalue (`DomReal`) puts the configuration in `Good_d`. -/
theorem ae_good_of_domReal (hd : 0 < d) : ∀ᵐ v ∂law d, DomReal (matA v) → v ∈ GoodSet d := by
  filter_upwards [ae_roots_simple hd] with v hv hdom
  obtain ⟨r, h0, h1, hr, hlt⟩ := hdom
  exact ⟨r, h0, h1, hv _ ((isRoot_iff_spectrum v _).2 hr),
    fun z hz hne => hlt z ((isRoot_iff_spectrum v z).1 hz) hne⟩

lemma domReal_of_good {v : Fin d → UnitSphere d} (h : v ∈ GoodSet d) : DomReal (matA v) := by
  obtain ⟨r, h0, h1, hr, hlt⟩ := h
  exact ⟨r, h0, h1, (isRoot_iff_spectrum v _).1 (isRoot_of_mult hr),
    fun z hz hne => hlt z ((isRoot_iff_spectrum v z).2 hz) hne⟩

theorem disjoint_good_nonreal (d : ℕ) : Disjoint (GoodSet d) (NonrealSet d) := by
  rw [Set.disjoint_left]
  rintro v ⟨r, h0, -, hr, hlt⟩ ⟨z₀, him, hz₀, hdom⟩
  have hne : z₀ ≠ (r : ℂ) := fun h => him (by rw [h, Complex.ofReal_im])
  have hne' : (r : ℂ) ≠ (starRingEnd ℂ) z₀ := fun h => him (by
    have h1 := congrArg Complex.im h
    rw [Complex.ofReal_im, Complex.conj_im] at h1
    linarith)
  have h1 := hlt z₀ (isRoot_of_mult hz₀) hne
  have h2 := hdom r (isRoot_of_mult hr) hne.symm hne'
  rw [Complex.norm_real, Real.norm_of_nonneg h0.le] at h2
  exact lt_asymm h1 h2

theorem disjoint_neg_nonreal (d : ℕ) : Disjoint (NegSet d) (NonrealSet d) := by
  rw [Set.disjoint_left]
  rintro v ⟨r, h0, -, hr, hlt⟩ ⟨z₀, him, hz₀, hdom⟩
  have hne : z₀ ≠ ((-r : ℝ) : ℂ) := fun h => him (by rw [h, Complex.ofReal_im])
  have hne' : ((-r : ℝ) : ℂ) ≠ (starRingEnd ℂ) z₀ := fun h => him (by
    have h1 := congrArg Complex.im h
    rw [Complex.ofReal_im, Complex.conj_im] at h1
    linarith)
  have h1 := hlt z₀ (isRoot_of_mult hz₀) hne
  have h2 := hdom _ (isRoot_of_mult hr) hne.symm hne'
  rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos h0] at h2
  exact lt_asymm h1 h2

theorem disjoint_good_neg (d : ℕ) : Disjoint (GoodSet d) (NegSet d) := by
  rw [Set.disjoint_left]
  rintro v ⟨r, h0, -, hr, hlt⟩ ⟨t, ht0, -, ht, hlt'⟩
  have hne : (r : ℂ) ≠ ((-t : ℝ) : ℂ) := fun h => by
    have := Complex.ofReal_injective h
    linarith
  have h1 := hlt _ (isRoot_of_mult ht) hne.symm
  have h2 := hlt' _ (isRoot_of_mult hr) hne
  rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos ht0] at h1
  rw [Complex.norm_real, Real.norm_of_nonneg h0.le] at h2
  exact lt_asymm h1 h2

end B301Angle

#print axioms B301Angle.norm_lt_one_of_isRoot
#print axioms B301Angle.ae_mem_cover
#print axioms B301Angle.ae_roots_simple
#print axioms B301Angle.ae_good_of_domReal
#print axioms B301Angle.disjoint_good_nonreal
#print axioms B301Angle.disjoint_neg_nonreal
#print axioms B301Angle.disjoint_good_neg
