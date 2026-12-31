/-
Copyright 2026 Theo7c. Released under the Apache License 2.0.
Written by an AI model (Claude, Anthropic).
-/
import Hull.Cells
import Hull.Semialg
import Hull.Coord

/-!
# Directional hulls for three planes through a line are semialgebraic
-/

namespace ThreePlanes

open Module

/-- The base point of the normalisation, inside the triangle. -/
noncomputable def ctr : E := (2 / 3, 1 / 3)

/-- The affine change of coordinates that moves the data over the triangle. -/
noncomputable def nrm (Φ : (E × ℝ) ≃ₗ[ℝ] V3) (r : ℝ) (v : V3) : E × ℝ :=
  (ctr + r • (Φ.symm v).1, (Φ.symm v).2)

theorem nrm_line (Φ : (E × ℝ) ≃ₗ[ℝ] V3) (r : ℝ) (v : V3) (d : E) (s t τ : ℝ) :
    nrm Φ r (v + τ • Φ (s • d, t)) =
      ((nrm Φ r v).1 + (τ * (r * s)) • d, (nrm Φ r v).2 + τ * t) := by
  simp only [nrm, map_add, map_smul, LinearEquiv.symm_apply_apply, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_add, smul_smul, add_assoc]
  congr 4
  ring

variable {D : Set V3} {Φ : (E × ℝ) ≃ₗ[ℝ] V3}

/-- The hull is carried to the normalised hull. -/
theorem hull_iff (hD : ∀ v, v ∈ D ↔ ∃ d, Dir d ∧ ∃ s t : ℝ, Φ (s • d, t) = v) {r : ℝ}
    (hr : r ≠ 0) (K : Finset V3) (hK : K.Nonempty) (v : V3) :
    v ∈ hull D K hK ↔ nrm Φ r v ∈ NH (K.image (nrm Φ r)) := by
  constructor
  · intro hv F hF m hm
    refine (hv (fun x => F (nrm Φ r x).1 (nrm Φ r x).2) ?_).trans
      (Finset.sup'_le _ _ fun k hk => hm _ (Finset.mem_image_of_mem _ hk))
    intro x e he
    obtain ⟨d, hd, s, t, rfl⟩ := (hD e).1 he
    refine ⟨convex_univ, fun τ₁ _ τ₂ _ a b ha hb hab => ?_⟩
    have := hF d hd (nrm Φ r x).1 (τ₁ * (r * s)) ((nrm Φ r x).2 + τ₁ * t) (τ₂ * (r * s))
      ((nrm Φ r x).2 + τ₂ * t) a b ha hb hab
    simp only [nrm_line, smul_eq_mul]
    convert this using 2
    · congr 2; ring
    · linear_combination (-(nrm Φ r x).2) * hab
  · intro hv f hf
    set inv : E → ℝ → V3 := fun p z => Φ (r⁻¹ • (p - ctr), z) with hinv
    have hin : ∀ x, inv (nrm Φ r x).1 (nrm Φ r x).2 = x := by
      intro x
      simp only [hinv, nrm, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr, one_smul,
        Prod.mk.eta, LinearEquiv.apply_symm_apply]
    have := hv (fun p z => f (inv p z)) ?_ (K.sup' hK f) ?_
    · simpa only [hin] using this
    · intro d hd x s₁ z₁ s₂ z₂ a b ha hb hab
      have hm : Φ ((r⁻¹ * (s₂ - s₁)) • d, z₂ - z₁) ∈ D := (hD _).2 ⟨d, hd, _, _, rfl⟩
      have k := (hf (inv (x + s₁ • d) z₁) _ hm).2 (Set.mem_univ 0) (Set.mem_univ 1) ha hb hab
      have e : ∀ τ : ℝ, inv (x + s₁ • d) z₁ + τ • Φ ((r⁻¹ * (s₂ - s₁)) • d, z₂ - z₁) =
          inv (x + (s₁ + τ * (s₂ - s₁)) • d) (z₁ + τ * (z₂ - z₁)) := by
        intro τ
        simp only [hinv, ← map_smul, ← map_add, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
        congr 2
        module
      simp only [e, smul_eq_mul] at k
      obtain rfl : a = 1 - b := by linarith
      rw [show s₁ + ((1 - b) * 0 + b * 1) * (s₂ - s₁) = (1 - b) * s₁ + b * s₂ by ring,
        show z₁ + ((1 - b) * 0 + b * 1) * (z₂ - z₁) = (1 - b) * z₁ + b * z₂ by ring,
        show s₁ + 0 * (s₂ - s₁) = s₁ by ring, show z₁ + 0 * (z₂ - z₁) = z₁ by ring,
        show s₁ + 1 * (s₂ - s₁) = s₂ by ring, show z₁ + 1 * (z₂ - z₁) = z₂ by ring] at k
      exact k
    · intro k hk
      obtain ⟨k, hk', rfl⟩ := Finset.mem_image.1 hk
      simp only [hin]
      exact Finset.le_sup' f hk'

/-- After scaling, the data lie over the open triangle. -/
theorem exists_scale (Φ : (E × ℝ) ≃ₗ[ℝ] V3) (K : Finset V3) :
    ∃ r : ℝ, r ≠ 0 ∧ ∃ m, Dat (K.image (nrm Φ r)) m := by
  obtain ⟨C, hC⟩ := (K.image fun k => |(Φ.symm k).1.1| + |(Φ.symm k).1.2|).bddAbove
  obtain ⟨m, hm⟩ := (K.image fun k => |(Φ.symm k).2|).bddAbove
  set r : ℝ := 1 / (7 * (|C| + 1)) with hr
  have hpos : 0 < r := by positivity
  have hrC : r * (|C| + 1) = 1 / 7 := by rw [hr]; field_simp
  refine ⟨r, hpos.ne', max m 0, ?_, ?_, le_max_right _ _⟩
  · intro k hk
    obtain ⟨k, hk', rfl⟩ := Finset.mem_image.1 hk
    have h := hC (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hk'))
    have b1 : |(Φ.symm k).1.1| ≤ |C| + 1 := by
      linarith [le_abs_self C, abs_nonneg (Φ.symm k).1.2]
    have b2 : |(Φ.symm k).1.2| ≤ |C| + 1 := by
      linarith [le_abs_self C, abs_nonneg (Φ.symm k).1.1]
    have c1 := mul_le_mul_of_nonneg_left (abs_le.1 b1).1 hpos.le
    have c2 := mul_le_mul_of_nonneg_left (abs_le.1 b1).2 hpos.le
    have c3 := mul_le_mul_of_nonneg_left (abs_le.1 b2).1 hpos.le
    have c4 := mul_le_mul_of_nonneg_left (abs_le.1 b2).2 hpos.le
    rw [mul_neg, hrC] at c1 c3
    rw [hrC] at c2 c4
    refine ⟨?_, ?_, ?_⟩ <;> simp only [nrm, ctr, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] <;> linarith
  · intro k hk
    obtain ⟨k, hk', rfl⟩ := Finset.mem_image.1 hk
    exact (hm (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hk'))).trans (le_max_left _ _)

theorem nrm_poly (Φ : (E × ℝ) ≃ₗ[ℝ] V3) (r : ℝ) : PolyD 1 (fun v => (nrm Φ r v).1.1) ∧
    PolyD 1 (fun v => (nrm Φ r v).1.2) ∧ PolyD 1 (fun v => (nrm Φ r v).2) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (polyD_const 1 (2 / 3)).add ((polyD_linear
      ((LinearMap.fst ℝ ℝ ℝ) ∘ₗ (LinearMap.fst ℝ E ℝ) ∘ₗ Φ.symm.toLinearMap)).smul r)
  · exact (polyD_const 1 (1 / 3)).add ((polyD_linear
      ((LinearMap.snd ℝ ℝ ℝ) ∘ₗ (LinearMap.fst ℝ E ℝ) ∘ₗ Φ.symm.toLinearMap)).smul r)
  · exact polyD_linear ((LinearMap.snd ℝ E ℝ) ∘ₗ Φ.symm.toLinearMap)

/-- The part of the hull over one cell is semialgebraic of degree two. -/
theorem cell_sa {x y z : V3 → ℝ} (hx : PolyD 1 x) (hy : PolyD 1 y) (hz : PolyD 1 z) {A : Finset E}
    (σ : Ln A → Bool) (q₀ qp qm : Fin 6 → ℝ) : SemialgebraicOfDegree 2
      {v | (x v, y v) ∈ CCell σ ∧ qd q₀ (x v, y v) = 0 ∧ z v ≤ qd qp (x v, y v) ∧
        -z v ≤ qd qm (x v, y v)} := by
  have up : ∀ {g : V3 → ℝ}, PolyD 1 g → PolyD 2 g := fun h => h.mono (by norm_num)
  have hl : ∀ j : Ln A, PolyD 1 fun v => ln j (x v, y v) := by
    rintro ⟨a, i⟩
    unfold ln
    fin_cases i
    · exact hx.sub (polyD_const 1 _)
    · exact hy.sub (polyD_const 1 _)
    · exact (hx.sub hy).sub (polyD_const 1 _)
  have h := sa_inter (sa_inter (sa_inter (sa_pos (up hy)) (sa_pos (up (hx.sub hy))))
    (sa_inter (sa_pos (up ((polyD_const 1 1).sub hx)))
      (sa_iInter fun j => sa_nonneg (up ((hl j).smul (sg (σ j)))))))
    (sa_inter (sa_zero (polyD_qd hx hy q₀)) (sa_inter
      (sa_nonneg ((polyD_qd hx hy qp).sub (up hz))) (sa_nonneg ((polyD_qd hx hy qm).add (up hz)))))
  convert h using 1
  ext v
  simp only [CCell, Qi, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟨a, b, c⟩, d⟩, e, f, g⟩
    exact ⟨⟨⟨a, by linarith⟩, by linarith, d⟩, e, by linarith, by linarith⟩
  · rintro ⟨⟨⟨a, b⟩, c, d⟩, e, f, g⟩
    exact ⟨⟨⟨a, by linarith, by linarith⟩, d⟩, e, by linarith, by linarith⟩

/-- **Main theorem.** Let `P 0`, `P 1`, `P 2` be three distinct planes in `ℝ³` containing a common
line `L`, and let `D` be their union. The functional `D`-convex hull of every nonempty finite set
is a finite union of sets given by finitely many polynomial equations and strict inequalities of
total degree at most two. -/
theorem hull_three_planes (P : Fin 3 → Submodule ℝ (Fin 3 → ℝ)) (hP : ∀ i, finrank ℝ (P i) = 2)
    (hinj : Function.Injective P) (L : Submodule ℝ (Fin 3 → ℝ)) (hL : finrank ℝ L = 1)
    (hLP : ∀ i, L ≤ P i) (K : Finset (Fin 3 → ℝ)) (hK : K.Nonempty) :
    SemialgebraicOfDegree 2 (hull (⋃ i, (P i : Set (Fin 3 → ℝ))) K hK) := by
  obtain ⟨Φ, hΦ⟩ := coords P hP hinj L hL hLP
  obtain ⟨r, hr, m, hm⟩ := exists_scale Φ K
  obtain ⟨q₀, qp, qm, hq⟩ := NH_cells hm (hK.image _)
  obtain ⟨hx, hy, hz⟩ := nrm_poly Φ r
  have h := sa_iUnion fun σ => cell_sa hx hy hz σ.1 (q₀ σ) (qp σ) (qm σ)
  convert h using 1
  ext v
  rw [hull_iff hΦ hr K hK v, ← Prod.mk.eta (p := nrm Φ r v), hq]
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Prod.mk.eta]

/-- `S` is semialgebraic. -/
def Semialgebraic (S : Set (Fin 3 → ℝ)) : Prop := ∃ d, SemialgebraicOfDegree d S

/-- The conjectured example does not exist: for no three distinct planes meeting in a line is there
a finite set whose hull fails to be semialgebraic. -/
theorem no_example : ¬ ∃ (P : Fin 3 → Submodule ℝ (Fin 3 → ℝ)) (L : Submodule ℝ (Fin 3 → ℝ)),
    (∀ i, finrank ℝ (P i) = 2) ∧ Function.Injective P ∧ finrank ℝ L = 1 ∧
    (∀ i j, i ≠ j → P i ⊓ P j = L) ∧ ∃ (K : Finset (Fin 3 → ℝ)) (hK : K.Nonempty),
      ¬ Semialgebraic (hull (⋃ i, (P i : Set (Fin 3 → ℝ))) K hK) := by
  rintro ⟨P, L, hP, hinj, hL, hm, K, hK, h⟩
  have hLP : ∀ i, L ≤ P i := by
    intro i
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, i ≠ j := by fin_cases i <;> [exact ⟨1, by decide⟩;
      exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
    rw [← hm i j hj]; exact inf_le_left
  exact h ⟨2, hull_three_planes P hP hinj L hL hLP K hK⟩

end ThreePlanes
