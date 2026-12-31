/-
Copyright 2026 Theo7c. Released under the Apache License 2.0.
Written by an AI model (Claude, Anthropic).
-/
import Hull.HullB

/-!
# Coordinates adapted to three planes through a common line
-/

namespace ThreePlanes

open Module

abbrev V3 := Fin 3 → ℝ

/-- Two different planes containing the line `L` meet exactly in `L`. -/
theorem inf_eq {P P' L : Submodule ℝ V3} (h : finrank ℝ P = 2) (h' : finrank ℝ P' = 2)
    (hne : P ≠ P') (hL : finrank ℝ L = 1) (h1 : L ≤ P) (h2 : L ≤ P') {v : V3} (hv : v ∈ P)
    (hv' : v ∈ P') : v ∈ L := by
  have e : L = P ⊓ P' := by
    refine Submodule.eq_of_le_of_finrank_le (le_inf h1 h2) ?_
    rw [hL]
    by_contra hlt
    have a : P ⊓ P' = P := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
    have b : P ⊓ P' = P' := Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
    exact hne (a.symm.trans b)
  rw [e]; exact ⟨hv, hv'⟩

/-- A plane containing the line spanned by `w` is spanned by `w` and any further vector. -/
theorem plane_mem {P L : Submodule ℝ V3} (h : finrank ℝ P = 2) (hL : finrank ℝ L = 1)
    (h1 : L ≤ P) {w e : V3} (hw : ∀ v ∈ L, ∃ c : ℝ, c • w = v) (he : e ∈ P) (he' : e ∉ L) {v : V3}
    (hv : v ∈ P) : ∃ s t : ℝ, v = s • e + t • w := by
  have lt : L < L ⊔ Submodule.span ℝ {e} := by
    refine lt_of_le_of_ne le_sup_left fun h => he' ?_
    rw [h]
    exact (le_sup_right : _ ≤ L ⊔ Submodule.span ℝ {e}) (Submodule.mem_span_singleton_self e)
  have e1 : L ⊔ Submodule.span ℝ {e} = P := by
    refine Submodule.eq_of_le_of_finrank_le (sup_le h1 ?_) ?_
    · rw [Submodule.span_singleton_le_iff_mem]; exact he
    · have := Submodule.finrank_lt_finrank_of_lt lt; omega
  rw [← e1] at hv
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  obtain ⟨t, rfl⟩ := hw a ha
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hb
  exact ⟨s, t, add_comm _ _⟩

/-- The linear map with columns `a`, `b`, `w`. -/
def cols (a b w : V3) : (E × ℝ) →ₗ[ℝ] V3 where
  toFun q := q.1.1 • a + q.1.2 • b + q.2 • w
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add]

theorem cols_inj {P₀ P₁ L : Submodule ℝ V3} (h01 : ∀ v ∈ P₀, v ∈ P₁ → v ∈ L) (h1 : L ≤ P₁)
    {a b w : V3} (ha : a ∈ P₀) (ha' : a ∉ L) (hb : b ∈ P₁) (hb' : b ∉ L) (hw : w ∈ L)
    (hw0 : w ≠ 0) : Function.Injective (cols a b w) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨⟨x, y⟩, z⟩ h
  have h : x • a + y • b + z • w = 0 := h
  have hx : x = 0 := by
    by_contra hx
    refine ha' (h01 a ha ?_)
    have : x • a ∈ P₁ := by
      rw [show x • a = -(y • b + z • w) by rw [eq_neg_iff_add_eq_zero, ← add_assoc]; exact h]
      exact P₁.neg_mem (P₁.add_mem (P₁.smul_mem _ hb) (P₁.smul_mem _ (h1 hw)))
    exact (P₁.smul_mem_iff hx).1 this
  rw [hx, zero_smul, zero_add] at h
  have hy : y = 0 := by
    by_contra hy
    have : y • b ∈ L := by
      rw [show y • b = -(z • w) by rw [eq_neg_iff_add_eq_zero]; exact h]
      exact L.neg_mem (L.smul_mem _ hw)
    exact hb' ((L.smul_mem_iff hy).1 this)
  rw [hy, zero_smul, zero_add] at h
  have hz : z = 0 := (smul_eq_zero.1 h).resolve_right hw0
  rw [hx, hy, hz]; rfl

/-- Linear coordinates in which the three planes are spanned by the vertical direction together
with `(1,0)`, `(0,1)` and `(1,1)`. -/
theorem coords (P : Fin 3 → Submodule ℝ V3) (hP : ∀ i, finrank ℝ (P i) = 2)
    (hinj : Function.Injective P) (L : Submodule ℝ V3) (hL : finrank ℝ L = 1)
    (hLP : ∀ i, L ≤ P i) :
    ∃ Φ : (E × ℝ) ≃ₗ[ℝ] V3, ∀ v, v ∈ ⋃ i, (P i : Set V3) ↔
      ∃ d, Dir d ∧ ∃ s t : ℝ, Φ (s • d, t) = v := by
  obtain ⟨⟨w, hw⟩, hw0, hwL⟩ := finrank_eq_one_iff'.1 hL
  have hw0 : w ≠ 0 := fun h => hw0 (Subtype.ext h)
  have hwL : ∀ v ∈ L, ∃ c : ℝ, c • w = v := fun v hv =>
    (hwL ⟨v, hv⟩).imp fun c hc => congrArg Subtype.val hc
  have meet : ∀ i j, i ≠ j → ∀ v ∈ P i, v ∈ P j → v ∈ L := fun i j hij v h1 h2 =>
    inf_eq (hP i) (hP j) (fun h => hij (hinj h)) hL (hLP i) (hLP j) h1 h2
  have ex : ∀ i, ∃ e ∈ P i, e ∉ L := fun i => by
    refine SetLike.exists_of_lt (lt_of_le_of_ne (hLP i) fun h => ?_)
    have := hP i; rw [← h, hL] at this; omega
  have rk : finrank ℝ (E × ℝ) = finrank ℝ V3 := by simp [E, V3]
  obtain ⟨a, ha, ha'⟩ := ex 0
  obtain ⟨b, hb, hb'⟩ := ex 1
  obtain ⟨c, hc, hc'⟩ := ex 2
  have i1 := cols_inj (meet 0 1 (by decide)) (hLP 1) ha ha' hb hb' hw hw0
  obtain ⟨⟨⟨α, β⟩, γ⟩, hq⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rk).1 i1 c
  have hq : α • a + β • b + γ • w = c := hq
  have hα : α ≠ 0 := by
    rintro rfl
    refine hc' (meet 2 1 (by decide) c hc ?_)
    rw [← hq, zero_smul, zero_add]
    exact (P 1).add_mem ((P 1).smul_mem _ hb) ((P 1).smul_mem _ (hLP 1 hw))
  have hβ : β ≠ 0 := by
    rintro rfl
    refine hc' (meet 2 0 (by decide) c hc ?_)
    rw [← hq, zero_smul, add_zero]
    exact (P 0).add_mem ((P 0).smul_mem _ ha) ((P 0).smul_mem _ (hLP 0 hw))
  have hA : α • a ∈ P 0 := (P 0).smul_mem _ ha
  have hB : β • b ∈ P 1 := (P 1).smul_mem _ hb
  have hA' : α • a ∉ L := fun h => ha' ((L.smul_mem_iff hα).1 h)
  have hB' : β • b ∉ L := fun h => hb' ((L.smul_mem_iff hβ).1 h)
  have eC : α • a + β • b = c - γ • w := eq_sub_of_add_eq hq
  have hC : α • a + β • b ∈ P 2 := by
    rw [eC]; exact (P 2).sub_mem hc ((P 2).smul_mem _ (hLP 2 hw))
  have hC' : α • a + β • b ∉ L := by
    rw [eC]; intro h
    exact hc' (by simpa using L.add_mem h (L.smul_mem γ hw))
  have i2 := cols_inj (meet 0 1 (by decide)) (hLP 1) hA hA' hB hB' hw hw0
  refine ⟨LinearMap.linearEquivOfInjective _ i2 rk, fun v => ?_⟩
  have ap : ∀ (d : E) (s t : ℝ), LinearMap.linearEquivOfInjective _ i2 rk (s • d, t) =
      (s * d.1) • (α • a) + (s * d.2) • (β • b) + t • w := fun d s t => rfl
  simp only [ap, Set.mem_iUnion, SetLike.mem_coe]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · obtain ⟨s, t, rfl⟩ := plane_mem (hP 0) hL (hLP 0) hwL hA hA' hi
      exact ⟨(1, 0), .inl rfl, s, t, by simp⟩
    · obtain ⟨s, t, rfl⟩ := plane_mem (hP 1) hL (hLP 1) hwL hB hB' hi
      exact ⟨(0, 1), .inr (.inl rfl), s, t, by simp⟩
    · obtain ⟨s, t, rfl⟩ := plane_mem (hP 2) hL (hLP 2) hwL hC hC' hi
      exact ⟨(1, 1), .inr (.inr rfl), s, t, by simp only [mul_one, smul_add]⟩
  · rintro ⟨d, rfl | rfl | rfl, s, t, rfl⟩
    · refine ⟨0, ?_⟩
      simp only [mul_one, mul_zero, zero_smul, add_zero]
      exact (P 0).add_mem ((P 0).smul_mem _ hA) ((P 0).smul_mem _ (hLP 0 hw))
    · refine ⟨1, ?_⟩
      simp only [mul_one, mul_zero, zero_smul, zero_add]
      exact (P 1).add_mem ((P 1).smul_mem _ hB) ((P 1).smul_mem _ (hLP 1 hw))
    · refine ⟨2, ?_⟩
      simp only [mul_one, ← smul_add]
      exact (P 2).add_mem ((P 2).smul_mem _ hC) ((P 2).smul_mem _ (hLP 2 hw))

end ThreePlanes
