import TCHSH.Defs
/-! **Definitions for Conjecture 1 of arXiv:1902.00870**: quantum channels, fidelity, extractability, the tilted CHSH
operator of arbitrary observables, and the target state. All spaces are finite-dimensional, as in the source. -/
open Matrix Real
open scoped Kronecker ComplexOrder MatrixOrder
noncomputable section
namespace TCHSH
variable {n m p q' : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype p] [DecidableEq p] [Fintype q'] [DecidableEq q']

/-- `id_k ⊗ Λ`: apply `Λ` to each of the `k x k` blocks -/
def ampl (k : ℕ) (Λ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (M : Matrix (Fin k × n) (Fin k × n) ℂ) : Matrix (Fin k × m) (Fin k × m) ℂ :=
  fun x y => Λ (fun i j => M (x.1, i) (y.1, j)) x.2 y.2

/-- a quantum channel: completely positive and trace preserving -/
structure IsChannel (Λ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) : Prop where
  cp : ∀ (k : ℕ) (M : Matrix (Fin k × n) (Fin k × n) ℂ), M.PosSemidef → (ampl k Λ M).PosSemidef
  tp : ∀ M, (Λ M).trace = M.trace

/-- `(Λ_A ⊗ Λ_B)(ρ)`; see `tensorMap_kronecker` -/
def tensorMap (ΛA : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (ΛB : Matrix p p ℂ →ₗ[ℂ] Matrix q' q' ℂ) (ρ : Matrix (n × p) (n × p) ℂ) :
    Matrix (m × q') (m × q') ℂ :=
  ∑ i, ∑ j, ∑ k, ∑ l, ρ (i, k) (j, l) • (ΛA (single i j 1) ⊗ₖ ΛB (single k l 1))

/-- the trace norm `‖X‖₁ = tr √(XᴴX)` -/
def traceNorm (X : Matrix n n ℂ) : ℝ := (CFC.sqrt (Xᴴ * X)).trace.re
/-- the fidelity `F(A, B) = ‖√A √B‖₁²` -/
def fidelity (A B : Matrix n n ℂ) : ℝ := traceNorm (CFC.sqrt A * CFC.sqrt B) ^ 2

/-- a density matrix -/
structure IsState (ρ : Matrix n n ℂ) : Prop where
  psd : ρ.PosSemidef
  tr : ρ.trace = 1

/-- the fidelities that local channels can reach -/
def reachable (ρ : Matrix (n × p) (n × p) ℂ) (Ψ : Matrix (m × q') (m × q') ℂ) : Set ℝ :=
  {f | ∃ (ΛA : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (ΛB : Matrix p p ℂ →ₗ[ℂ] Matrix q' q' ℂ),
    IsChannel ΛA ∧ IsChannel ΛB ∧ f = fidelity (tensorMap ΛA ΛB ρ) Ψ}
/-- the extractability `Ξ(ρ → Ψ)` -/
def extractability (ρ : Matrix (n × p) (n × p) ℂ) (Ψ : Matrix (m × q') (m × q') ℂ) : ℝ := sSup (reachable ρ Ψ)

/-- a binary observable: Hermitian with `-1 ≤ A ≤ 1` -/
structure IsObservable (A : Matrix n n ℂ) : Prop where
  herm : A.IsHermitian
  le_one : (1 - A).PosSemidef
  neg_one_le : (1 + A).PosSemidef

/-- the tilted CHSH operator `α A₀⊗1 + A₀⊗(B₀+B₁) + A₁⊗(B₀-B₁)` -/
def bellOp (α : ℝ) (A0 A1 : Matrix n n ℂ) (B0 B1 : Matrix p p ℂ) : Matrix (n × p) (n × p) ℂ :=
  (α : ℂ) • (A0 ⊗ₖ (1 : Matrix p p ℂ)) + A0 ⊗ₖ (B0 + B1) + A1 ⊗ₖ (B0 - B1)

/-- the Schmidt angle `θ_α` -/
def θ (α : ℝ) : ℝ := arcsin √((4 - α ^ 2) / (4 + α ^ 2)) / 2
abbrev QubitBasis := OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2))
/-- `cos θ |u₀⟩|v₀⟩ + sin θ |u₁⟩|v₁⟩` -/
def targetKet (α : ℝ) (u v : QubitBasis) : Fin 2 × Fin 2 → ℂ :=
  fun x => cos (θ α) * (u 0 x.1 * v 0 x.2) + sin (θ α) * (u 1 x.1 * v 1 x.2)
/-- the target state `|Φ^α⟩⟨Φ^α|` -/
def target (α : ℝ) (u v : QubitBasis) : M4 := vecMulVec (targetKet α u v) (star (targetKet α u v))

/-- **Conjecture 1** (Coopmans, Kaniewski and Schaffner). For `α ∈ [0,2)`, any finite-dimensional state `ρ` on `n ⊗ p`, any
binary observables, projective or not, with `tr(W_α ρ) = β`, and any orthonormal bases in the target state:
`Ξ(ρ → Φ^α) ≥ s_α β + μ_α`. -/
def Conjecture1 : Prop :=
  ∀ (n p : Type) [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] (α β : ℝ) (ρ : Matrix (n × p) (n × p) ℂ)
    (A0 A1 : Matrix n n ℂ) (B0 B1 : Matrix p p ℂ) (u v : QubitBasis), 0 ≤ α → α < 2 → IsState ρ →
    IsObservable A0 → IsObservable A1 → IsObservable B0 → IsObservable B1 → (bellOp α A0 A1 B0 B1 * ρ).trace = β →
    s α * β + μ α ≤ extractability ρ (target α u v)

/-! ### Channels -/

/-- the map with the given Kraus operators -/
def kraus {ι : Type*} [Fintype ι] (V : ι → Matrix m n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun ρ := ∑ i, V i * ρ * (V i)ᴴ
  map_add' x y := by simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c x := by simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]

theorem kraus_isChannel {ι : Type*} [Fintype ι] (V : ι → Matrix m n ℂ) (h : ∑ i, (V i)ᴴ * V i = 1) : IsChannel (kraus V) where
  cp k M hM := by
    have : ampl k (kraus V) M = ∑ i, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ V i) * M * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ V i)ᴴ := by
      ext ⟨a, i⟩ ⟨b, j⟩
      simp only [ampl, kraus, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      change (V r * (Matrix.of fun i j => M (a, i) (b, j)) * (V r)ᴴ) i j = _
      simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, conjTranspose_apply, Matrix.one_apply, ite_mul, Finset.sum_ite_eq, apply_ite]
    rw [this]
    exact Matrix.posSemidef_sum _ fun i _ => hM.mul_mul_conjTranspose_same _
  tp M := by
    simp only [kraus, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_sum]
    calc _ = ∑ i, ((V i)ᴴ * V i * M).trace := Finset.sum_congr rfl fun i _ => by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      _ = _ := by rw [← Matrix.trace_sum, ← Matrix.sum_mul, h, Matrix.one_mul]

omit [DecidableEq m] [Fintype m] in
theorem map_expand (L : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (z : Matrix n n ℂ) (a b : m) :
    L z a b = ∑ i, ∑ j, z i j * L (single i j 1) a b := by
  conv_lhs => rw [matrix_eq_sum_single z]
  simp only [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : single i j (z i j) = z i j • single i j (1 : ℂ) := by rw [smul_single, smul_eq_mul, mul_one]
  rw [this, map_smul, Matrix.smul_apply, smul_eq_mul]

omit [DecidableEq m] [Fintype m] in
theorem single_conj (V : Matrix m n ℂ) (i j : n) (a b : m) : (V * single i j (1 : ℂ) * Vᴴ) a b = V a i * star (V b j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_single_apply_same, mul_one, conjTranspose_apply]
  · intro x _ hx; rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hx, zero_mul]
  · simp

theorem sum_push {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ] (G : ι → κ → τ → ℂ) :
    ∑ i, ∑ j, ∑ x, G i j x = ∑ x, ∑ i, ∑ j, G i j x :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

omit [DecidableEq m] [DecidableEq q'] [Fintype m] [Fintype q'] in
/-- the defining property of `Λ_A ⊗ Λ_B` -/
theorem tensorMap_kronecker (ΛA : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (ΛB : Matrix p p ℂ →ₗ[ℂ] Matrix q' q' ℂ) (x : Matrix n n ℂ) (y : Matrix p p ℂ) :
    tensorMap ΛA ΛB (x ⊗ₖ y) = ΛA x ⊗ₖ ΛB y := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [tensorMap, Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul]
  rw [map_expand ΛA x a b, map_expand ΛB y c d, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

omit [Fintype m] [DecidableEq m] [Fintype q'] [DecidableEq q'] in
theorem tensorMap_kraus {ι κ : Type*} [Fintype ι] [Fintype κ] (V : ι → Matrix m n ℂ) (V' : κ → Matrix q' p ℂ) (ρ : Matrix (n × p) (n × p) ℂ) :
    tensorMap (kraus V) (kraus V') ρ = ∑ i, ∑ j, (V i ⊗ₖ V' j) * ρ * (V i ⊗ₖ V' j)ᴴ := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [tensorMap, kraus, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul, single_conj]
  have rhs : ∀ i j, ((V i ⊗ₖ V' j) * ρ * (V i ⊗ₖ V' j)ᴴ) (a, c) (b, d) =
      ∑ x, ∑ y, ∑ k, ∑ l, ρ (x, k) (y, l) * ((V i a x * star (V i b y)) * (V' j c k * star (V' j d l))) := by
    intro i j
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, conjTranspose_apply, Finset.sum_mul, star_mul']
    calc _ = ∑ y, ∑ l, ∑ x, ∑ k, ρ (x, k) (y, l) * ((V i a x * star (V i b y)) * (V' j c k * star (V' j d l))) := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => ?_
          ring
      _ = ∑ y, ∑ x, ∑ l, ∑ k, _ := Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ x, ∑ y, ∑ l, ∑ k, _ := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm
  simp only [rhs]
  have swap : ∀ F : ι → κ → n → n → p → p → ℂ, ∑ i, ∑ j, ∑ x, ∑ y, ∑ k, ∑ l, F i j x y k l = ∑ x, ∑ y, ∑ k, ∑ l, ∑ i, ∑ j, F i j x y k l := by
    intro F
    rw [sum_push]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [sum_push]; refine Finset.sum_congr rfl fun y _ => ?_
    rw [sum_push]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [sum_push]
  rw [swap]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

end TCHSH
