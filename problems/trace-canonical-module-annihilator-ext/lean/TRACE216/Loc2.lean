import TRACE216.Ring2
import TRACE216.Gor

/-! The prime `(x, y)` of `R2 t` has height zero and a non-Gorenstein localisation. -/

open IsLocalRing

set_option linter.unusedSectionVars false

namespace TRACE216
namespace R2
variable {D : Type} [CommRing D] [IsDomain D] {t : D}

/-- `(x, y)` -/
def pp (t : D) : Ideal (R2 t) := RingHom.ker (aug (t := t) : R2 t →+* D)

lemma mem_pp (r : R2 t) : r ∈ pp t ↔ r.a = 0 := Iff.rfl

instance : (pp t).IsPrime := RingHom.ker_isPrime _

/-- `x - t` -/
def xt (t : D) : R2 t := ⟨-t, 1, 0, 0, 0, 0⟩

lemma xt_notMem (ht : t ≠ 0) : xt t ∉ pp t := by
  rw [mem_pp]; simpa [xt] using ht

lemma height_pp (ht : t ≠ 0) : (pp t).height = 0 := by
  rw [Ideal.height_eq_zero_iff]
  refine ⟨⟨inferInstance, bot_le⟩, ?_⟩
  rintro q ⟨hq, -⟩ hqp r hr
  have hX : (X : R2 t) ∈ q := by
    have h0 : xt t * X ^ 3 ∈ q := by
      have : xt t * X ^ 3 = 0 := by
        rw [pow_succ, pow_two]; ext <;> simp [xt, X]
      rw [this]; exact q.zero_mem
    rcases hq.mem_or_mem h0 with h | h
    · exact absurd (hqp h) (xt_notMem ht)
    · exact hq.mem_of_pow_mem _ h
  have hY : (Y : R2 t) ∈ q := by
    have h0 : (Y : R2 t) * Y ∈ q := by
      have : (Y : R2 t) * Y = 0 := by ext <;> simp [Y]
      rw [this]; exact q.zero_mem
    exact (hq.mem_or_mem h0).elim id id
  have hr' : r = ⟨r.b, r.c, r.d - 0, 0, r.f, 0⟩ * X + ⟨r.e, 0, 0, 0, 0, 0⟩ * Y := by
    have : r.a = 0 := hr
    ext <;> simp [X, Y, this]
  rw [hr']
  exact q.add_mem (q.mul_mem_left _ hX) (q.mul_mem_left _ hY)

/-- the localisation -/
abbrev L (t : D) : Type := Localization.AtPrime (pp t)

lemma to_zero {r : R2 t} (s : R2 t) (hs : s ∉ pp t) (h : s * r = 0) :
    algebraMap (R2 t) (L t) r = 0 :=
  (IsLocalization.map_eq_zero_iff (pp t).primeCompl (L t) r).2 ⟨⟨s, hs⟩, h⟩

/-- `x²` -/
def XX : R2 t := ⟨0, 0, 1, 0, 0, 0⟩
/-- `xy` -/
def XY : R2 t := ⟨0, 0, 0, 0, 0, 1⟩

lemma soc_of (c : R2 t) (h : ∀ r ∈ pp t, algebraMap (R2 t) (L t) (r * c) = 0) :
    ∀ z ∈ maximalIdeal (L t), z * algebraMap (R2 t) (L t) c = 0 := by
  intro z hz
  rw [← Localization.AtPrime.map_eq_maximalIdeal] at hz
  have : (pp t).map (algebraMap (R2 t) (L t)) ≤
      LinearMap.ker (LinearMap.toSpanSingleton (L t) (L t) (algebraMap (R2 t) (L t) c)) := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    change algebraMap (R2 t) (L t) r * algebraMap (R2 t) (L t) c = 0
    rw [← map_mul, h r hr]
  exact this hz

/-- products of two elements of `(x, y)` -/
def I2 : Ideal (R2 t) where
  carrier := {r | r.a = 0 ∧ r.b = 0 ∧ r.e = 0}
  add_mem' := by rintro r s ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩; simp [*]
  zero_mem' := by simp
  smul_mem' := by rintro c r ⟨h1, h2, h3⟩; simp [*]

lemma cube (ht : t ≠ 0) : maximalIdeal (L t) ^ 3 = ⊥ := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow, eq_bot_iff,
    Ideal.map_le_iff_le_comap]
  have h2 : pp t * pp t ≤ I2 := by
    rw [Ideal.mul_le]
    intro r hr s hs
    rw [mem_pp] at hr hs
    exact ⟨by simp [hr], by simp [hr, hs], by simp [hr, hs]⟩
  have h3 : pp t ^ 3 ≤ I2 * pp t := by
    rw [pow_succ, pow_two]; exact Ideal.mul_mono_left h2
  refine h3.trans (Ideal.mul_le.2 ?_)
  rintro r ⟨h4, h5, h6⟩ s hs
  rw [mem_pp] at hs
  change algebraMap (R2 t) (L t) (r * s) = 0
  refine to_zero (xt t) (xt_notMem ht) ?_
  ext <;> simp [xt, h4, h5, h6, hs]

lemma not_gor_pp (ht : t ≠ 0) : ¬ IsGor (L t) := by
  refine not_gor 3 (cube ht) (algebraMap _ _ XX) (algebraMap _ _ XY) ?_ (soc_of _ ?_) (soc_of _ ?_) ?_
  · intro h
    obtain ⟨⟨s, hs⟩, h⟩ := (IsLocalization.map_eq_zero_iff (pp t).primeCompl (L t) _).1 h
    have h : s * XX = 0 := h
    refine hs ((mem_pp _).2 ?_)
    simp [XX] at h
    exact h.1
  · intro r hr
    rw [mem_pp] at hr
    refine to_zero (xt t) (xt_notMem ht) ?_
    ext <;> simp [xt, XX, hr]
  · intro r hr
    rw [mem_pp] at hr
    refine to_zero 1 (fun h => ?_) ?_
    · rw [mem_pp] at h; simp at h
    · ext <;> simp [XY, hr]
  · intro s hs
    obtain ⟨⟨r, ⟨u, hu⟩⟩, h⟩ := IsLocalization.surj (pp t).primeCompl s
    have h : s * algebraMap (R2 t) (L t) u = algebraMap (R2 t) (L t) r := h
    have h1 : algebraMap (R2 t) (L t) (r * XX) = algebraMap (R2 t) (L t) (u * XY) := by
      rw [map_mul, map_mul, ← h, ← hs]; ring
    obtain ⟨⟨c, hc⟩, h2⟩ := (IsLocalization.eq_iff_exists (pp t).primeCompl (L t)).1 h1
    have h2 : c * (r * XX) = c * (u * XY) := h2
    have h3 := congrArg R2.f h2
    simp [XX, XY] at h3
    rcases h3 with h3 | h3
    · exact hc h3
    · exact hu h3

lemma codim (ht : t ≠ 0) : codimNG (R2 t) = 0 := by
  refine le_antisymm ?_ zero_le
  rw [← height_pp ht]
  exact iInf₂_le (⟨pp t, inferInstance⟩ : PrimeSpectrum (R2 t)) (not_gor_pp ht)

end R2
end TRACE216
