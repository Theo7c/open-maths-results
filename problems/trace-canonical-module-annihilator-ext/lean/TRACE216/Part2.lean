import TRACE216.Ring2
import TRACE216.Transpose

/-! The trace ideal of `ω` over `R2 t`, and the elements of `ω` killed by all maps to `R2 t`. -/

namespace TRACE216
namespace R2
variable {D : Type} [CommRing D] {t : D}

/-- constant term zero, `x`-coefficient divisible by `t` -/
def J : Ideal (R2 t) where
  carrier := {r | r.a = 0 ∧ t ∣ r.b}
  add_mem' := by rintro r s ⟨h1, h2⟩ ⟨h3, h4⟩; exact ⟨by simp [*], dvd_add h2 h4⟩
  zero_mem' := by simp
  smul_mem' := by
    rintro c r ⟨h1, h2⟩
    exact ⟨by simp [*], by simpa [h1] using h2.mul_left c.a⟩

lemma trace_le : traceIdeal (R2 t) (Om D (R2 t)) ≤ J := by
  refine iSup_le fun f => ?_
  rintro _ ⟨p, rfl⟩
  have h1 : f (fn 0 0 0 1 0 0) ∈ (J : Ideal (R2 t)) := by
    have h : (Y : R2 t) * f (fn 0 0 0 1 0 0) = 0 := by
      rw [← smul_eq_mul, ← map_smul, smul_fn]; simp only [Y]; simp [fn_zero]
    simp [Y] at h
    exact ⟨h.1, by rw [h.2]; exact dvd_zero _⟩
  have h2 : f (fn 0 0 0 0 0 1) ∈ (J : Ideal (R2 t)) := by
    have h : (⟨0, 0, 1, 0, 0, 0⟩ : R2 t) * f (fn 0 0 0 0 0 1) = 0 := by
      rw [← smul_eq_mul, ← map_smul, smul_fn]; simp [fn_zero]
    generalize f (fn 0 0 0 0 0 1) = r at h
    simp at h
    exact ⟨h.1, ⟨-(r.c + t * r.d), by linear_combination h.2⟩⟩
  obtain ⟨v0, v1, v2, v3, v4, v5, rfl⟩ := eq_fn p
  have : fn (t := t) v0 v1 v2 v3 v4 v5 =
      (⟨v3 - t * v2, v2 - t * v1, v1 - t * v0, v0, 0, 0⟩ : R2 t) • fn (0 : D) 0 0 1 0 0
      + (⟨v5, v4, 0, 0, 0, 0⟩ : R2 t) • fn (0 : D) 0 0 0 0 1 := by
    rw [smul_fn, smul_fn, fn_add]
    congr 1 <;> ring
  rw [this, map_add, map_smul, map_smul]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)

/-- basis values -/
def ev (p : Om D (R2 t)) : Fin 6 → D := ![p ⟨1,0,0,0,0,0⟩, p ⟨0,1,0,0,0,0⟩, p ⟨0,0,1,0,0,0⟩,
  p ⟨0,0,0,1,0,0⟩, p ⟨0,0,0,0,1,0⟩, p ⟨0,0,0,0,0,1⟩]

lemma ev_fn (v0 v1 v2 v3 v4 v5 : D) : ev (fn (t := t) v0 v1 v2 v3 v4 v5) = ![v0, v1, v2, v3, v4, v5] := by
  simp [ev]

/-- a map `ω → R` from its formula on coordinates -/
def mkf (F : (Fin 6 → D) → R2 t)
    (hadd : ∀ v0 v1 v2 v3 v4 v5 w0 w1 w2 w3 w4 w5, F ![v0 + w0, v1 + w1, v2 + w2, v3 + w3, v4 + w4, v5 + w5]
      = F ![v0, v1, v2, v3, v4, v5] + F ![w0, w1, w2, w3, w4, w5])
    (hsmul : ∀ (r : R2 t) v0 v1 v2 v3 v4 v5,
      F ![r.a * v0 + r.b * v1 + r.c * v2 + r.d * v3 + r.e * v4 + r.f * v5,
      r.a * v1 + r.b * v2 + (r.c + t * r.d) * v3 + r.e * v5,
      r.a * v2 + (r.b + t * r.c + t ^ 2 * r.d) * v3,
      (r.a + t * r.b + t ^ 2 * r.c + t ^ 3 * r.d) * v3, r.a * v4 + r.b * v5, r.a * v5]
      = r * F ![v0, v1, v2, v3, v4, v5]) : Om D (R2 t) →ₗ[R2 t] R2 t where
  toFun p := F (ev p)
  map_add' p q := by
    obtain ⟨v0, v1, v2, v3, v4, v5, rfl⟩ := eq_fn p
    obtain ⟨w0, w1, w2, w3, w4, w5, rfl⟩ := eq_fn q
    rw [fn_add, ev_fn, ev_fn, ev_fn, hadd]
  map_smul' r p := by
    obtain ⟨v0, v1, v2, v3, v4, v5, rfl⟩ := eq_fn p
    rw [smul_fn, ev_fn, ev_fn, hsmul]; rfl

/-- `e₃ ↦ y`, `e_{xy} ↦ x² - t x` -/
def f1 : Om D (R2 t) →ₗ[R2 t] R2 t :=
  mkf (fun v => ⟨0, -(t * v 5), v 5 - t * v 4, v 4, v 3 - t * v 2, v 2 - t * v 1⟩)
    (by intros; ext <;> simp <;> ring) (by intros; ext <;> simp <;> ring)

/-- `e₃ ↦ x²`, `e_{xy} ↦ 0` -/
def f2 : Om D (R2 t) →ₗ[R2 t] R2 t :=
  mkf (fun v => ⟨0, 0, v 3 - t * v 2, v 2, 0, 0⟩)
    (by intros; ext <;> simp; ring) (by intros; ext <;> simp <;> ring)

/-- `e₃ ↦ 0`, `e_{xy} ↦ y` -/
def f3 : Om D (R2 t) →ₗ[R2 t] R2 t :=
  mkf (fun v => ⟨0, 0, 0, 0, v 5, v 4⟩)
    (by intros; ext <;> simp) (by intros; ext <;> simp)

lemma ker_kill [IsDomain D] (ht : t ≠ 0) (u : Om D (R2 t))
    (h : ∀ f : Om D (R2 t) →ₗ[R2 t] R2 t, f u = 0) : (X : R2 t) • u = 0 := by
  obtain ⟨v0, v1, v2, v3, v4, v5, rfl⟩ := eq_fn u
  have h1 := h f1
  have h2 := h f2
  have h3 := h f3
  change (fun v : Fin 6 → D => (⟨0, -(t * v 5), v 5 - t * v 4, v 4, v 3 - t * v 2, v 2 - t * v 1⟩ : R2 t))
    (ev _) = 0 at h1
  change (fun v : Fin 6 → D => (⟨0, 0, v 3 - t * v 2, v 2, 0, 0⟩ : R2 t)) (ev _) = 0 at h2
  change (fun v : Fin 6 → D => (⟨0, 0, 0, 0, v 5, v 4⟩ : R2 t)) (ev _) = 0 at h3
  rw [ev_fn] at h1 h2 h3
  simp at h1 h2 h3
  obtain ⟨rfl, rfl⟩ := h3
  obtain ⟨h4, rfl⟩ := h2
  simp [ht] at h1 h4
  subst h4
  have h5 : v1 = 0 := by simpa using h1
  subst h5
  rw [smul_fn]
  simp [X, fn_zero]

end R2
end TRACE216
