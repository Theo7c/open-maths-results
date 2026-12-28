import UFDN.PolyE
import UFDN.Nagata

/-! `T[x, b/x]` is a UFD when `T` is one and `b` is prime. -/

namespace UFDN
universe u
noncomputable section
variable {k : Type u} [Field k] {T : Subalgebra k (A k)} {b : A k} {j : Ix}

/-- `b^e` divides `f` in `T` -/
def Dv (T : Subalgebra k (A k)) (b : A k) (e : ℕ) (f : A k) : Prop := ∃ t ∈ T, f = b ^ e * t

theorem Dv.mono (hb : b ∈ T) {e e' : ℕ} (h : e' ≤ e) {f : A k} (hf : Dv T b e f) : Dv T b e' f := by
  obtain ⟨t, ht, rfl⟩ := hf
  refine ⟨b ^ (e - e') * t, T.mul_mem (T.pow_mem hb _) ht, ?_⟩
  rw [← mul_assoc, ← pow_add]; congr 2; omega
theorem Dv.mul {e e' : ℕ} {f g : A k} (hf : Dv T b e f) (hg : Dv T b e' g) :
    Dv T b (e + e') (f * g) := by
  obtain ⟨t, ht, rfl⟩ := hf
  obtain ⟨s, hs, rfl⟩ := hg
  exact ⟨t * s, T.mul_mem ht hs, by rw [pow_add]; ring⟩
theorem Dv.sum {ι : Type*} {e : ℕ} {s : Finset ι} {f : ι → A k} (h : ∀ i ∈ s, Dv T b e (f i)) :
    Dv T b e (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, T.zero_mem, by simp⟩
  | insert a s ha ih =>
    obtain ⟨t, ht, h1⟩ := h a (by simp)
    obtain ⟨t', ht', h2⟩ := ih fun i hi => h i (by simp [hi])
    exact ⟨t + t', T.add_mem ht ht', by rw [Finset.sum_insert ha, h1, h2, mul_add]⟩

theorem exps_bound (j : Ix) (f : A k) : ∃ B : ℕ, ∀ i : ℤ, i < -B → co j i f = 0 := by
  refine ⟨(exps j f).sup Int.natAbs, fun i hi => co_eq_zero fun h => ?_⟩
  have := Finset.le_sup (f := Int.natAbs) h
  omega

/-- the lowest coefficient not divisible by an extra factor `b` -/
theorem lowest (hb : b ∈ T) {f : A k} (hf : f ∈ Split T b hb j)
    (h : f * X j (-1) ∉ Split T b hb j) :
    ∃ n : ℕ, ¬ Dv T b (n + 1) (co j (-n) f) ∧ ∀ m : ℕ, n < m → Dv T b (m + 1) (co j (-m) f) := by
  classical
  obtain ⟨B, hB⟩ := exps_bound j f
  let Pr : ℕ → Prop := fun n => ¬ Dv T b (n + 1) (co j (-n) f)
  have hP : ∀ n, Pr n → n ≤ B := fun n hn => by
    by_contra hc
    exact hn ⟨0, T.zero_mem, by rw [hB _ (by omega), mul_zero]⟩
  have hex : ∃ n, Pr n := by
    by_contra hc
    push Not at hc
    refine h fun i => ?_
    rw [co_mul_X, show i - -1 = i + 1 by ring]
    by_cases hi : i < 0
    · have h1 := not_not.mp (hc (-(i + 1)).toNat)
      rw [show -(((-(i + 1)).toNat : ℕ) : ℤ) = i + 1 by omega,
        show (-(i + 1)).toNat + 1 = (-i).toNat by omega] at h1
      exact h1
    · have h1 := hf (i + 1)
      rwa [show (-(i + 1)).toNat = (-i).toNat by omega] at h1
  obtain ⟨n0, hn0⟩ := hex
  refine ⟨Nat.findGreatest Pr B, Nat.findGreatest_spec (hP n0 hn0) hn0, fun m hm => ?_⟩
  by_contra hc
  exact Nat.findGreatest_is_greatest hm (hP m hc) hc

theorem X_dvd_iff (hb : b ∈ T) {f : A k} (hf : f ∈ Split T b hb j) :
    (⟨X j 1, X_mem_Split (by norm_num)⟩ : Split T b hb j) ∣ ⟨f, hf⟩ ↔
      f * X j (-1) ∈ Split T b hb j := by
  have h1 : X j 1 * X j (-1) = (1 : A k) := by rw [← X_add]; simp
  constructor
  · rintro ⟨⟨g, hg⟩, h⟩
    have h2 : f = X j 1 * g := congrArg Subtype.val h
    have : f * X j (-1) = g := by rw [h2]; linear_combination g * h1
    rw [this]; exact hg
  · intro h
    exact ⟨⟨_, h⟩, Subtype.ext (by change f = X j 1 * (f * X j (-1)); linear_combination -f * h1)⟩

theorem prime_X_Split (hb : b ∈ T) (hp : Prime (⟨b, hb⟩ : T)) :
    Prime (⟨X j 1, X_mem_Split (by norm_num)⟩ : Split T b hb j) := by
  have hb0 : b ≠ 0 := fun h => hp.ne_zero (Subtype.ext h)
  have hbu : ∀ t ∈ T, (1 : A k) ≠ b * t := fun t ht h =>
    hp.not_isUnit (IsUnit.of_mul_eq_one (⟨t, ht⟩ : T) (Subtype.ext h.symm))
  have h11 : Fr j (1 : A k) := by
    have := Fr_alg (k := k) j 1
    rwa [map_one] at this
  refine ⟨fun h => X_ne (k := k) j 1 (congrArg Subtype.val h), fun h => ?_, ?_⟩
  · have h1 := (X_dvd_iff hb (Split T b hb j).one_mem).mp h.dvd
    obtain ⟨t, ht, h2⟩ := h1 (-1)
    rw [co_fr_X h11, ite_eq_left rfl] at h2
    exact hbu t ht (by simpa using h2)
  · rintro ⟨f, hf⟩ ⟨g, hg⟩ h
    by_contra hc
    push Not at hc
    rw [X_dvd_iff, X_dvd_iff] at hc
    have h := (X_dvd_iff hb ((Split T b hb j).mul_mem hf hg)).mp h
    obtain ⟨n, h1, h2⟩ := lowest hb hf hc.1
    obtain ⟨n', h1', h2'⟩ := lowest hb hg hc.2
    have h3 : Dv T b (n + n' + 1) (co j (-(n + n' : ℕ)) (f * g)) := by
      have := h (-(n + n' : ℕ) - 1)
      rw [co_mul_X, show -((n + n' : ℕ) : ℤ) - 1 - -1 = -((n + n' : ℕ) : ℤ) by ring,
        show (-(-((n + n' : ℕ) : ℤ) - 1)).toNat = n + n' + 1 by omega] at this
      exact this
    rw [co_mul (Finset.subset_insert (-(n : ℤ)) (exps j f)),
      ← Finset.add_sum_erase _ _ (Finset.mem_insert_self _ _)] at h3
    have h4 : Dv T b (n + n' + 1) (∑ s ∈ (insert (-(n : ℤ)) (exps j f)).erase (-(n : ℤ)),
        co j s f * co j (-((n + n' : ℕ) : ℤ) - s) g) := by
      refine Dv.sum fun s hs => ?_
      have hs' : s ≠ -(n : ℤ) := (Finset.mem_erase.mp hs).1
      rcases lt_or_gt_of_ne hs' with h5 | h5
      · have h6 := h2 (-s).toNat (by omega)
        rw [show -(((-s).toNat : ℕ) : ℤ) = s by omega] at h6
        exact (h6.mul (hg _)).mono hb (by omega)
      · have h6 := h2' (n + n' + s).toNat (by omega)
        rw [show -(((n + n' + s).toNat : ℕ) : ℤ) = -((n + n' : ℕ) : ℤ) - s by omega] at h6
        exact (Dv.mul (hf s) h6).mono hb (by omega)
    obtain ⟨r, hr, hr'⟩ := hf (-n)
    obtain ⟨r', hr1, hr1'⟩ := hg (-n')
    obtain ⟨w, hw, hw'⟩ := h3
    obtain ⟨v, hv, hv'⟩ := h4
    rw [show -((n + n' : ℕ) : ℤ) - -(n : ℤ) = -n' by push_cast; ring, hv', hr', hr1',
      show (- -(n : ℤ)).toNat = n by omega, show (- -(n' : ℤ)).toNat = n' by omega] at hw'
    have h7 : r * r' = b * (w - v) := by
      apply mul_left_cancel₀ (pow_ne_zero (n + n') hb0)
      rw [pow_succ, pow_add] at hw'
      rw [pow_add]
      linear_combination hw'
    have h8 : (⟨b, hb⟩ : T) ∣ ⟨r, hr⟩ * ⟨r', hr1⟩ :=
      ⟨⟨w - v, T.sub_mem hw hv⟩, Subtype.ext h7⟩
    rcases hp.dvd_or_dvd h8 with ⟨⟨c, hc'⟩, h9⟩ | ⟨⟨c, hc'⟩, h9⟩
    · have h9 : r = b * c := congrArg Subtype.val h9
      exact h1 ⟨c, hc', by rw [hr', show (- -(n : ℤ)).toNat = n by omega, h9, pow_succ]; ring⟩
    · have h9 : r' = b * c := congrArg Subtype.val h9
      exact h1' ⟨c, hc', by rw [hr1', show (- -(n' : ℤ)).toNat = n' by omega, h9, pow_succ]; ring⟩

theorem Split_ufd [UniqueFactorizationMonoid T] (hb : b ∈ T) (hp : Prime (⟨b, hb⟩ : T))
    (hF : Fresh T j) (hG : GD 1 T) (h1 : (1 : ℤ) ≤ j.2) (h2 : (1 : ℤ) ≤ deg wt b - j.2) :
    UniqueFactorizationMonoid (Split T b hb j) := by
  have := Poly_ufd hF
  have hb0 : b ≠ 0 := fun h => hp.ne_zero (Subtype.ext h)
  have hG' : GD 1 (Split T b hb j) := GD_Split (by norm_num) hG hb0 h1 h2
  let ι : Poly T j →+* Split T b hb j := (Subalgebra.inclusion Poly_le_Split).toRingHom
  refine nagata ι (Subalgebra.inclusion_injective _) ⟨X j 1, X_mem_Poly (by norm_num)⟩
    (prime_X_Split hb hp) ?_ ?_
  · rintro ⟨f, hf⟩
    obtain ⟨B, hB⟩ := exps_bound j f
    refine ⟨B, ⟨f * X j B, ?_⟩, Subtype.ext ?_⟩
    · refine mem_Poly.mpr ⟨fun i hi => ?_, fun i => ?_⟩ <;> rw [co_mul_X]
      · exact hB _ (by omega)
      · exact co_mem_Split hf _
    · change (X j 1 : A k) ^ B * f = f * X j B
      rw [X_pow, mul_comm]
  · rintro ⟨q, hq⟩ hq0
    have hq0' : q ≠ 0 := fun h => hq0 (Subtype.ext h)
    have hfm : FiniteMultiplicity (⟨X j 1, X_mem_Split (by norm_num)⟩ : Split T b hb j) ⟨q, hq⟩ := by
      refine ⟨(deg wt q).toNat, ?_⟩
      rintro ⟨⟨c, hc⟩, h⟩
      have h : q = X j 1 ^ ((deg wt q).toNat + 1) * c := congrArg Subtype.val h
      have hc0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at h; exact hq0' h
      have h3 := hG'.nonneg (by norm_num) hc
      have h4 := hG'.nonneg (by norm_num) hq
      have h5 := congrArg (deg wt) h
      rw [deg_mul wt (pow_ne_zero _ (X_ne j 1)) hc0, deg_pow wt (X_ne j 1), deg_X, wt_single] at h5
      push_cast at h5
      rw [Int.toNat_of_nonneg h4] at h5
      nlinarith
    exact ⟨_, hfm.exists_eq_pow_mul_and_not_dvd⟩
end
end UFDN
