import TRACE216.Ring1
import TRACE216.Core1
import Mathlib.RingTheory.PowerSeries.Inverse

/-! Question 2.16 (1) has the answer no. -/

namespace TRACE216
namespace R1
variable {D : Type} [CommRing D]

/-- `R → ω³` -/
noncomputable def ii : R1 D →ₗ[R1 D] (Fin 3 → Om D (R1 D)) :=
  LinearMap.toSpanSingleton _ _ ![fn 0 0 0 1 0 0, fn 0 0 0 0 1 0, fn 0 0 0 0 0 1]

/-- `ω³ → ω⁴`, `(u,v,w) ↦ (yu, xu - yv, xv - yw, xw)` -/
noncomputable def jj : (Fin 3 → Om D (R1 D)) →ₗ[R1 D] (Fin 4 → Om D (R1 D)) :=
  LinearMap.pi ![(Y : R1 D) • LinearMap.proj 0, (X : R1 D) • LinearMap.proj 0 - (Y : R1 D) • LinearMap.proj 1,
    (X : R1 D) • LinearMap.proj 1 - (Y : R1 D) • LinearMap.proj 2, (X : R1 D) • LinearMap.proj 2]

lemma ii_apply (r : R1 D) : ii r = ![fn r.d r.b 0 r.a 0 0, fn r.e r.c r.b 0 r.a 0, fn r.f 0 r.c 0 0 r.a] := by
  funext k
  rw [ii, LinearMap.toSpanSingleton_apply, Pi.smul_apply]
  fin_cases k <;> simp [smul_fn]

lemma jj_apply (z : Fin 3 → Om D (R1 D)) : jj z =
    ![(Y : R1 D) • z 0, (X : R1 D) • z 0 - (Y : R1 D) • z 1, (X : R1 D) • z 1 - (Y : R1 D) • z 2,
      (X : R1 D) • z 2] := by
  funext k
  fin_cases k <;> rfl

lemma vec3 (z : Fin 3 → Om D (R1 D)) : z = ![z 0, z 1, z 2] := by
  funext k; fin_cases k <;> rfl

lemma ii_inj : Function.Injective (ii (D := D)) := by
  intro r s h
  rw [ii_apply, ii_apply] at h
  have h0 := fn_inj (congrFun h 0)
  have h1 := fn_inj (congrFun h 1)
  have h2 := fn_inj (congrFun h 2)
  ext
  exacts [h0.2.2.2.1, h0.2.1, h1.2.1, h0.1, h1.1, h2.1]

lemma jj_fn (u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5 w0 w1 w2 w3 w4 w5 : D) :
    jj ![fn u0 u1 u2 u3 u4 u5, fn v0 v1 v2 v3 v4 v5, fn w0 w1 w2 w3 w4 w5] =
    ![fn u2 u4 u5 0 0 0, fn (u1 - v2) (u3 - v4) (u4 - v5) 0 0 0,
      fn (v1 - w2) (v3 - w4) (v4 - w5) 0 0 0, fn w1 w3 w4 0 0 0] := by
  rw [jj_apply]
  funext k
  fin_cases k <;> simp [smul_fn, fn_sub, X, Y]

lemma ex : Function.Exact (ii (D := D)) jj := by
  intro z
  obtain ⟨u0, u1, u2, u3, u4, u5, hu⟩ := eq_fn (z 0)
  obtain ⟨v0, v1, v2, v3, v4, v5, hv⟩ := eq_fn (z 1)
  obtain ⟨w0, w1, w2, w3, w4, w5, hw⟩ := eq_fn (z 2)
  rw [vec3 z, hu, hv, hw, jj_fn]
  constructor
  · intro h
    have h0 := fn_inj ((congrFun h 0).trans fn_zero.symm)
    have h1 := fn_inj ((congrFun h 1).trans fn_zero.symm)
    have h2 := fn_inj ((congrFun h 2).trans fn_zero.symm)
    have h3 := fn_inj ((congrFun h 3).trans fn_zero.symm)
    obtain ⟨rfl, rfl, rfl, -⟩ := h0
    obtain ⟨rfl, rfl, rfl, -⟩ := h3
    obtain ⟨h1, h1', h1'', -⟩ := h1
    obtain ⟨h2, h2', h2'', -⟩ := h2
    rw [sub_eq_zero] at h1 h1' h1'' h2 h2' h2''
    subst h1 h1' h1'' h2 h2' h2''
    exact ⟨⟨_, _, _, _, _, _⟩, ii_apply _⟩
  · rintro ⟨r, hr⟩
    rw [ii_apply] at hr
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := fn_inj (congrFun hr 0)
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := fn_inj (congrFun hr 1)
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := fn_inj (congrFun hr 2)
    funext k
    fin_cases k <;> simp [fn_zero]

lemma hx (w : Fin 4 → Om D (R1 D)) : ∃ v, jj v = (X : R1 D) • w := by
  obtain ⟨p0, p1, p2, p3, p4, p5, hp⟩ := eq_fn (w 0)
  obtain ⟨q0, q1, q2, q3, q4, q5, hq⟩ := eq_fn (w 1)
  obtain ⟨r0, r1, r2, r3, r4, r5, hr⟩ := eq_fn (w 2)
  obtain ⟨s0, s1, s2, s3, s4, s5, hs⟩ := eq_fn (w 3)
  refine ⟨![fn 0 q1 p1 q3 p3 p4, fn 0 r1 0 (r3 + s4) 0 (p3 - q4), fn 0 s1 0 s3 s4 (-r4)], ?_⟩
  rw [jj_fn]
  funext k
  rw [Pi.smul_apply]
  fin_cases k <;> simp [smul_fn, X, hp, hq, hr, hs]

/-- `(x,y)²` -/
def sq : Ideal (R1 D) where
  carrier := {r | r.a = 0 ∧ r.b = 0 ∧ r.c = 0}
  add_mem' := by rintro r s ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩; simp [*]
  zero_mem' := by simp
  smul_mem' := by rintro c r ⟨h1, h2, h3⟩; simp [*]

lemma sq_of_X {r : R1 D} (h : (X : R1 D) * r = 0) : r ∈ sq := by
  simp [X] at h; exact h
lemma sq_of_Y {r : R1 D} (h : (Y : R1 D) * r = 0) : r ∈ sq := by
  simp [Y] at h; exact ⟨h.1, h.2.1, h.2.2⟩

lemma trace_le : traceIdeal (R1 D) (Om D (R1 D)) ≤ sq := by
  refine iSup_le fun f => ?_
  rintro _ ⟨p, rfl⟩
  have h1 : f (fn 0 0 0 1 0 0) ∈ (sq : Ideal (R1 D)) := sq_of_Y (by
    rw [← smul_eq_mul, ← map_smul, smul_fn]; simp only [Y]; simp [fn_zero])
  have h3 : f (fn 0 0 0 0 0 1) ∈ (sq : Ideal (R1 D)) := sq_of_X (by
    rw [← smul_eq_mul, ← map_smul, smul_fn]; simp only [X]; simp [fn_zero])
  have h2 : f (fn 0 0 0 0 1 0) ∈ (sq : Ideal (R1 D)) := by
    refine sq_of_Y ?_
    have h4 : (Y : R1 D) • fn (0:D) 0 0 0 1 0 = (X : R1 D) • fn 0 0 0 1 0 0 := by
      simp [smul_fn, X, Y]
    rw [← smul_eq_mul, ← map_smul, h4, map_smul, smul_eq_mul]
    obtain ⟨h5, h6, h7⟩ := h1
    ext <;> simp [X, h5, h6, h7]
  obtain ⟨v0, v1, v2, v3, v4, v5, rfl⟩ := eq_fn p
  have : fn v0 v1 v2 v3 v4 v5 = (⟨v3, v1, 0, v0, 0, 0⟩ : R1 D) • fn 0 0 0 1 0 0
      + ((⟨v4, 0, 0, 0, 0, 0⟩ : R1 D) • fn 0 0 0 0 1 0
      + (⟨v5, 0, v2, 0, 0, 0⟩ : R1 D) • fn 0 0 0 0 0 1) := by
    simp [smul_fn, fn_add]
  rw [this, map_add, map_add, map_smul, map_smul, map_smul]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1)
    (Ideal.add_mem _ (Ideal.mul_mem_left _ _ h2) (Ideal.mul_mem_left _ _ h3))

end R1

open R1 in
theorem not_yes1 : ¬ Yes1.{0} := by
  intro H
  let D := PowerSeries ℚ
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible D
  have : IsLocalRing (R1 D) := isLocal_of_aug aug ht (aug_nil t)
  have : IsNoetherianRing (R1 D) := IsNoetherianRing.of_finite D _
  obtain ⟨M, _, _, hM, h⟩ := H (R1 D) 1 (Om D (R1 D)) (by rw [dim_one aug ht]; rfl)
    (isCM_aug aug ht) (canonical aug ht)
  obtain ⟨a, ha, hk⟩ := kill_two (X : R1 D) ii jj ii_inj ex hx M
  have h2 : algebraMap D (R1 D) a * (X : R1 D) ∈ traceIdeal (R1 D) (Om D (R1 D)) := by rw [h]; exact hk
  have h3 := (trace_le h2).2.1
  rw [alg_def] at h3
  simp [X] at h3
  exact ha h3

end TRACE216
#print axioms TRACE216.not_yes1
