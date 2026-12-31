import NEUMANN.Algebra
/-! Minimising sequences for `E_c(z) + 2 l(z)` over even `z` of mean zero, in the abstract setting. -/
open Set
namespace Neumann
namespace Sys
variable {W : Type*} [AddCommGroup W] [Module ℝ W] (S : Sys W)

/-- `E_c(u, v)`. -/
noncomputable def B (c : ℝ) (u v : W) : ℝ := S.D u v - c * S.M u v
noncomputable def Ph (c : ℝ) (z : W) : ℝ := S.B c z z + 2 * S.l z
def V (z : W) : Prop := S.s z = z ∧ S.M z S.e = 0
/-- The infimum `g(c)`, as a real number. -/
noncomputable def gR (c : ℝ) : ℝ := sInf (S.Ph c '' {z | S.V z})

variable {S}
lemma V_comb {z p : W} (hz : S.V z) (hp : S.V p) (a b : ℝ) : S.V (a • z + b • p) := by
  refine ⟨by rw [map_add, map_smul, map_smul, hz.1, hp.1], ?_⟩
  rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, hz.2, hp.2]
  simp
lemma V_zero : S.V 0 := ⟨by simp, by simp⟩

lemma Ph_comb (c a b : ℝ) (z p : W) : S.Ph c (a • z + b • p) =
    a^2 * S.B c z z + 2*a*b * S.B c z p + b^2 * S.B c p p + 2 * (a * S.l z + b * S.l p) := by
  simp only [Ph, B, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, S.Dc p z, S.Mc p z]
  ring

lemma gR_le {c K : ℝ} (hK : ∀ z, S.V z → -K ≤ S.Ph c z) {z : W} (hz : S.V z) : S.gR c ≤ S.Ph c z :=
  csInf_le ⟨-K, by rintro _ ⟨z, hz, rfl⟩; exact hK z hz⟩ ⟨z, hz, rfl⟩
lemma le_gR {c r : ℝ} (h : ∀ z, S.V z → r ≤ S.Ph c z) : r ≤ S.gR c :=
  le_csInf ⟨_, 0, V_zero, rfl⟩ (by rintro _ ⟨z, hz, rfl⟩; exact h z hz)

lemma Ph_anti {c d : ℝ} (h : c ≤ d) (z : W) : S.Ph d z ≤ S.Ph c z := by
  have := mul_le_mul_of_nonneg_right h (S.M0 z)
  simp only [Ph, B]; linarith

/-- `g` is continuous below any `d` where the functional is bounded below. -/
lemma gR_cont {d K : ℝ} (hK : ∀ z, S.V z → -K ≤ S.Ph d z) : ContinuousOn S.gR (Iio d) := by
  have low : ∀ c < d, ∀ z, S.V z → -K ≤ S.Ph c z := fun c hc z hz => (hK z hz).trans (Ph_anti hc.le z)
  have hc : ConcaveOn ℝ (Iio d) S.gR := by
    refine ⟨convex_Iio d, fun x hx y hy a b ha hb hab => le_gR fun z hz => ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (gR_le (low x hx) hz) ha
    have h2 := mul_le_mul_of_nonneg_left (gR_le (low y hy) hz) hb
    have e : S.Ph (a • x + b • y) z = a * S.Ph x z + b * S.Ph y z := by
      simp only [Ph, B, smul_eq_mul]
      linear_combination (-(S.D z z) - 2 * S.l z) * hab
    rw [e]; simp only [smul_eq_mul]; linarith
  exact hc.continuousOn isOpen_Iio

/-- Near-minimisers. -/
lemma min_seq {c K : ℝ} (hK : ∀ z, S.V z → -K ≤ S.Ph c z) (h0 : ∀ z, S.V z → 0 ≤ S.B c z z) :
    ∃ z : ℕ → W, (∀ n, S.V (z n)) ∧ (∀ n, S.gR c ≤ S.Ph c (z n) ∧ S.Ph c (z n) ≤ S.gR c + 1/(n+1)) ∧
      (∀ n p, S.V p → (S.B c (z n) p + S.l p)^2 ≤ 1/(n+1) * S.B c p p) ∧
      ∀ n m, S.B c (z n - z m) (z n - z m) ≤ 2 * (1/(n+1) + 1/(m+1)) := by
  have ex : ∀ n : ℕ, ∃ z, S.V z ∧ S.Ph c z < S.gR c + 1/((n:ℝ)+1) := fun n => by
    obtain ⟨_, ⟨z, hz, rfl⟩, h⟩ := exists_lt_of_csInf_lt (s := S.Ph c '' {z | S.V z}) ⟨_, 0, V_zero, rfl⟩
      (lt_add_of_pos_right (S.gR c) (Nat.one_div_pos_of_nat (n := n)))
    exact ⟨z, hz, h⟩
  choose z hz hlt using ex
  refine ⟨z, hz, fun n => ⟨gR_le hK (hz n), (hlt n).le⟩, fun n p hp => ?_, fun n m => ?_⟩
  · have := discrim_le_zero (a := S.B c p p) (b := 2 * (S.B c (z n) p + S.l p)) (c := 1/((n:ℝ)+1)) fun t => by
      have h := gR_le hK (V_comb (hz n) hp 1 t)
      rw [Ph_comb] at h
      have k := hlt n
      rw [Ph] at k; linarith
    rw [discrim] at this; linarith
  · have h := gR_le hK (V_comb (hz n) (hz m) (1/2) (1/2))
    rw [Ph_comb] at h
    have k1 := hlt n
    have k2 := hlt m
    have e : S.B c (z n - z m) (z n - z m) = S.B c (z n) (z n) - 2 * S.B c (z n) (z m) + S.B c (z m) (z m) := by
      simp only [B, map_sub, LinearMap.sub_apply, S.Dc (z m) (z n), S.Mc (z m) (z n)]; ring
    rw [e]; simp only [Ph] at k1 k2; linarith

/-- Adding the constant `P/(cA)` turns the constrained equation into the full one. -/
lemma to_full {c : ℝ} (hc : 0 < c) (p : W) : ∃ q, S.V q ∧ ∀ z, S.V z →
    S.B c (z + (S.l S.e / (c * S.M S.e S.e)) • S.e) p + S.l p = S.B c z q + S.l q := by
  have hA := S.A
  obtain ⟨o, v, rfl, ho, hv⟩ := S.split p
  refine ⟨v - (S.M v S.e / S.M S.e S.e) • S.e, ⟨by rw [map_sub, map_smul, hv, S.se], ?_⟩, fun z hz => ?_⟩
  · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    field_simp; ring
  · obtain ⟨c1, c2, c3⟩ := S.cross ho hz.1
    have c4 := (S.cross ho S.se).2.1
    have c5 : S.D z S.e = 0 := by rw [S.Dc, S.De]
    simp only [B, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, S.De, c3,
      S.Dc z o, S.Mc z o, c1, c2, S.Mc S.e o, c4, S.Mc S.e v, c5, hz.2]
    field_simp; ring

end Sys
end Neumann
