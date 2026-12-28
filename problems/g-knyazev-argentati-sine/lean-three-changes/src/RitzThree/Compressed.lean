import RitzThree.RegistryThree

/-!
The bound for `m ≤ 3` with the sharper spread of Knyazev and Argentati: the spectral spread of `A`
compressed to `ran X + ran Y`, instead of the spread of the whole matrix `A`.

`Q` is a matrix whose columns are an orthonormal basis of `ran X + ran Y`; the compression is
`Qᴴ * A * Q`. `exists_basis` shows that such a `Q` exists, and the bound holds for each one.
-/

namespace OMA.S_g_knyazev_argentati_sine.Endpoint.Three

open Matrix

noncomputable section

/-- The subspace `ran X + ran Y` of `ℂ^d`. -/
def rangeSum {d k : ℕ} (X Y : Matrix (Fin d) (Fin k) ℂ) : Submodule ℂ (Fin d → ℂ) :=
  LinearMap.range X.mulVecLin ⊔ LinearMap.range Y.mulVecLin

/-- The columns of `Q` are an orthonormal basis of the subspace `S`. -/
def IsOrthonormalBasisOf {d D : ℕ} (Q : Matrix (Fin d) (Fin D) ℂ)
    (S : Submodule ℂ (Fin d → ℂ)) : Prop :=
  Qᴴ * Q = 1 ∧ LinearMap.range Q.mulVecLin = S

/-- `Q Qᴴ` fixes every matrix whose columns lie in the range of `Q`. -/
theorem proj_fix {d D k : ℕ} (Q : Matrix (Fin d) (Fin D) ℂ) (Z : Matrix (Fin d) (Fin k) ℂ)
    (hQ : Qᴴ * Q = 1) (h : LinearMap.range Z.mulVecLin ≤ LinearMap.range Q.mulVecLin) :
    Q * (Qᴴ * Z) = Z := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v => ?_
  obtain ⟨w, hw⟩ := h (LinearMap.mem_range_self Z.mulVecLin v)
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at hw
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← hw, Matrix.mulVec_mulVec w Qᴴ Q, hQ, Matrix.one_mulVec]

theorem eigenvalues_congr {n : ℕ} {B C : Matrix (Fin n) (Fin n) ℂ} (h : B = C)
    (hB : B.IsHermitian) (hC : C.IsHermitian) : hB.eigenvalues = hC.eigenvalues := by
  subst h; rfl

theorem eigs_congr {n : ℕ} {B C : Matrix (Fin n) (Fin n) ℂ} (h : B = C)
    (hB : B.IsHermitian) (hC : C.IsHermitian) : eigs B hB = eigs C hC := by
  subst h; rfl

/-- The sines depend only on `Xᴴ * Y`, also across different ambient dimensions. -/
theorem sines_congr {d D k : ℕ} {X Y : Matrix (Fin d) (Fin k) ℂ} {X' Y' : Matrix (Fin D) (Fin k) ℂ}
    (h : X'ᴴ * Y' = Xᴴ * Y) (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian)
    (hM' : ((X'ᴴ * Y')ᴴ * (X'ᴴ * Y')).IsHermitian) : sines X' Y' hM' = sines X Y hM := by
  unfold sines
  rw [eigenvalues_congr (by rw [h]) hM' hM]

/-- An orthonormal basis of any subspace of `ℂ^d`, as the columns of a matrix. -/
theorem exists_basis {d : ℕ} (S : Submodule ℂ (Fin d → ℂ)) :
    ∃ Q : Matrix (Fin d) (Fin (Module.finrank ℂ S)) ℂ, IsOrthonormalBasisOf Q S := by
  let e : EuclideanSpace ℂ (Fin d) ≃ₗ[ℂ] (Fin d → ℂ) := WithLp.linearEquiv 2 ℂ (Fin d → ℂ)
  let T : Submodule ℂ (EuclideanSpace ℂ (Fin d)) := S.comap e.toLinearMap
  have hT : T.map e.toLinearMap = S :=
    Submodule.map_comap_eq_of_surjective e.surjective S
  have hfin : Module.finrank ℂ T = Module.finrank ℂ S := by
    rw [← hT]; exact (LinearEquiv.finrank_map_eq e T).symm
  let b : OrthonormalBasis (Fin (Module.finrank ℂ S)) ℂ T :=
    (stdOrthonormalBasis ℂ T).reindex (finCongr hfin)
  refine ⟨Matrix.of fun i j => e (b j : EuclideanSpace ℂ (Fin d)) i, ?_, ?_⟩
  · ext i j
    have h := orthonormal_iff_ite.1 b.orthonormal i j
    rw [Submodule.coe_inner, PiLp.inner_apply] at h
    rw [Matrix.mul_apply, Matrix.one_apply, ← h]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [e, Matrix.conjTranspose_apply, mul_comm]
  · rw [Matrix.range_mulVecLin]
    have h1 : Set.range (Matrix.of fun i j => e (b j : EuclideanSpace ℂ (Fin d)) i).col =
        (e.toLinearMap ∘ₗ T.subtype) '' Set.range b := by
      rw [← Set.range_comp]; rfl
    have h2 : Submodule.span ℂ (Set.range b) = ⊤ := by
      have := b.toBasis.span_eq
      rwa [OrthonormalBasis.coe_toBasis] at this
    rw [h1, Submodule.span_image, h2, Submodule.map_comp, Submodule.map_top,
      Submodule.range_subtype, hT]

/-- **The bound for `m ≤ 3` with the spread of `A` compressed to `ran X + ran Y`.** Every `d`,
every `k`, and every orthonormal basis `Q` of `ran X + ran Y`. -/
theorem compressed_le_three (d D k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (X Y : Matrix (Fin d) (Fin k) ℂ) (Q : Matrix (Fin d) (Fin D) ℂ)
    (hQ : IsOrthonormalBasisOf Q (rangeSum X Y))
    (hC : (Qᴴ * A * Q).IsHermitian)
    (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Xᴴ * X = 1) (hYY : Yᴴ * Y = 1)
    (m : ℕ) (hm : m ≤ k) (hm3 : m ≤ 3) :
    topSum ((List.finRange k).map fun i =>
      |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0|) m ≤
      ∑ j ∈ Finset.range m, spread (Qᴴ * A * Q) hC (j + 1) * (sines X Y hM).getD j 0 := by
  obtain ⟨hQQ, hr⟩ := hQ
  have fX : Q * (Qᴴ * X) = X := proj_fix Q X hQQ (hr ▸ le_sup_left)
  have fY : Q * (Qᴴ * Y) = Y := proj_fix Q Y hQQ (hr ▸ le_sup_right)
  have gX : (Qᴴ * X)ᴴ * Qᴴ = Xᴴ := by rw [← Matrix.conjTranspose_mul, fX]
  have gY : (Qᴴ * Y)ᴴ * Qᴴ = Yᴴ := by rw [← Matrix.conjTranspose_mul, fY]
  have eX : (Qᴴ * X)ᴴ * (Qᴴ * A * Q) * (Qᴴ * X) = Xᴴ * A * X := by
    calc _ = ((Qᴴ * X)ᴴ * Qᴴ) * A * (Q * (Qᴴ * X)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [gX, fX]
  have eY : (Qᴴ * Y)ᴴ * (Qᴴ * A * Q) * (Qᴴ * Y) = Yᴴ * A * Y := by
    calc _ = ((Qᴴ * Y)ᴴ * Qᴴ) * A * (Q * (Qᴴ * Y)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [gY, fY]
  have eM : (Qᴴ * X)ᴴ * (Qᴴ * Y) = Xᴴ * Y := by rw [← Matrix.mul_assoc, gX]
  have nX : (Qᴴ * X)ᴴ * (Qᴴ * X) = 1 := by rw [← Matrix.mul_assoc, gX, hXX]
  have nY : (Qᴴ * Y)ᴴ * (Qᴴ * Y) = 1 := by rw [← Matrix.mul_assoc, gY, hYY]
  have hX' : ((Qᴴ * X)ᴴ * (Qᴴ * A * Q) * (Qᴴ * X)).IsHermitian := eX.symm ▸ hX
  have hY' : ((Qᴴ * Y)ᴴ * (Qᴴ * A * Q) * (Qᴴ * Y)).IsHermitian := eY.symm ▸ hY
  have hM' : (((Qᴴ * X)ᴴ * (Qᴴ * Y))ᴴ * ((Qᴴ * X)ᴴ * (Qᴴ * Y))).IsHermitian := eM.symm ▸ hM
  have key := registry_le_three D k (Qᴴ * A * Q) (Qᴴ * X) (Qᴴ * Y) hC hX' hY' hM' nX nY m hm hm3
  rw [eigs_congr eX hX' hX, eigs_congr eY hY' hY, sines_congr eM hM hM'] at key
  exact key

/-- The same with nothing left to supply: a basis `Q` of `ran X + ran Y` exists, with
`D = dim (ran X + ran Y)` columns, and the bound holds with the spread of `Qᴴ * A * Q`. -/
theorem compressed_exists (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (X Y : Matrix (Fin d) (Fin k) ℂ) (hA : A.IsHermitian)
    (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Xᴴ * X = 1) (hYY : Yᴴ * Y = 1) :
    ∃ (Q : Matrix (Fin d) (Fin (Module.finrank ℂ (rangeSum X Y))) ℂ)
      (hC : (Qᴴ * A * Q).IsHermitian), IsOrthonormalBasisOf Q (rangeSum X Y) ∧
      ∀ m ≤ k, m ≤ 3 →
        topSum ((List.finRange k).map fun i =>
          |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0|) m ≤
          ∑ j ∈ Finset.range m, spread (Qᴴ * A * Q) hC (j + 1) * (sines X Y hM).getD j 0 := by
  obtain ⟨Q, hQ⟩ := exists_basis (rangeSum X Y)
  have hC : (Qᴴ * A * Q).IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul Q hA
  exact ⟨Q, hC, hQ, fun m hm hm3 =>
    compressed_le_three d _ k A X Y Q hQ hC hX hY hM hXX hYY m hm hm3⟩

end

end OMA.S_g_knyazev_argentati_sine.Endpoint.Three

#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.compressed_le_three
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.compressed_exists
