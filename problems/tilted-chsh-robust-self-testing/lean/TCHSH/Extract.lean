import TCHSH.SelfTest
import TCHSH.Sanity
/-! Fidelity with a pure state, extractability is at most 1, and the target state in the two forms used by the source. -/
open Matrix Real
open scoped Kronecker ComplexOrder MatrixOrder
noncomputable section
namespace TCHSH
variable {n m p q' : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype p] [DecidableEq p] [Fintype q'] [DecidableEq q']

theorem trace_mul_psd {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  have r2 : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self _ hB.nonneg
  have rh : (CFC.sqrt B)ᴴ = CFC.sqrt B := (CFC.sqrt_nonneg B).posSemidef.isHermitian
  have := (hA.conjTranspose_mul_mul_same (CFC.sqrt B)).trace_nonneg
  rwa [rh, Matrix.trace_mul_comm, ← Matrix.mul_assoc, r2, Matrix.trace_mul_comm] at this

/-! ### Pure states -/

theorem pure_mul (v : n → ℂ) (A : Matrix n n ℂ) :
    vecMulVec v (star v) * A * vecMulVec v (star v) = (star v ⬝ᵥ (A *ᵥ v)) • vecMulVec v (star v) := by
  rw [Matrix.mul_assoc, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul_vecMulVec, vecMulVec_smul]

theorem pure_trace (v : n → ℂ) (A : Matrix n n ℂ) : (A * vecMulVec v (star v)).trace = star v ⬝ᵥ (A *ᵥ v) := by
  rw [Matrix.mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

theorem pure_sq {v : n → ℂ} (h : star v ⬝ᵥ v = 1) : vecMulVec v (star v) * vecMulVec v (star v) = vecMulVec v (star v) := by
  rw [Matrix.vecMulVec_mul_vecMulVec, h, one_smul]

/-- for a pure state the fidelity is the overlap `tr(A Ψ)` -/
theorem fidelity_pure {A : Matrix n n ℂ} (hA : A.PosSemidef) {v : n → ℂ} (h : star v ⬝ᵥ v = 1) :
    ((fidelity A (vecMulVec v (star v)) : ℝ) : ℂ) = (A * vecMulVec v (star v)).trace := by
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = vecMulVec v (star v) := ⟨_, rfl⟩
  have hp : Ψ.PosSemidef := by rw [hΨ]; exact posSemidef_vecMulVec_self_star v
  have hs : Ψ * Ψ = Ψ := by rw [hΨ]; exact pure_sq h
  have sq : CFC.sqrt Ψ = Ψ := CFC.sqrt_unique hs hp.nonneg
  have r2 : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self _ hA.nonneg
  have rh : (CFC.sqrt A)ᴴ = CFC.sqrt A := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have hc0 : 0 ≤ star v ⬝ᵥ (A *ᵥ v) := hA.dotProduct_mulVec_nonneg v
  obtain ⟨c, hc⟩ : ∃ c : ℝ, (c : ℂ) = star v ⬝ᵥ (A *ᵥ v) := ⟨_, (Complex.ofReal_eq_re_of_isSelfAdjoint hc0.isSelfAdjoint).mp rfl⟩
  have c0 : 0 ≤ c := by rw [← hc] at hc0; exact_mod_cast hc0
  have e : (CFC.sqrt A * Ψ)ᴴ * (CFC.sqrt A * Ψ) = (c : ℂ) • Ψ := by
    rw [conjTranspose_mul, rh, hp.isHermitian.eq]
    calc _ = Ψ * (CFC.sqrt A * CFC.sqrt A) * Ψ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [r2, hΨ, pure_mul, hc]
  have r : CFC.sqrt ((c : ℂ) • Ψ) = (√c : ℂ) • Ψ := by
    refine CFC.sqrt_unique ?_ (hp.smul (by exact_mod_cast Real.sqrt_nonneg c)).nonneg
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs, ← Complex.ofReal_mul, Real.mul_self_sqrt c0]
  have t : Ψ.trace = 1 := by rw [hΨ, trace_vecMulVec, dotProduct_comm, h]
  rw [pure_trace, ← hc, ← hΨ]
  unfold fidelity traceNorm
  rw [sq, e, r, Matrix.trace_smul, t]
  simp [Real.sq_sqrt c0, ← Complex.ofReal_pow]

theorem overlap_le {A : Matrix n n ℂ} (hA : IsState A) {v : n → ℂ} (h : star v ⬝ᵥ v = 1) : fidelity A (vecMulVec v (star v)) ≤ 1 := by
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = vecMulVec v (star v) := ⟨_, rfl⟩
  have hs : Ψ * Ψ = Ψ := by rw [hΨ]; exact pure_sq h
  have hh : Ψᴴ = Ψ := by rw [hΨ]; exact (posSemidef_vecMulVec_self_star v).isHermitian
  have hP : (1 - Ψ).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self (1 - Ψ)
    rw [conjTranspose_sub, conjTranspose_one, hh, sub_mul, mul_sub, mul_sub, hs] at this; simpa using this
  have := trace_mul_psd hA.psd hP
  rw [mul_sub, mul_one, trace_sub, hA.tr, hΨ, ← fidelity_pure hA.psd h] at this
  have : (0 : ℂ) ≤ ((1 - fidelity A (vecMulVec v (star v)) : ℝ) : ℂ) := by push_cast; exact this
  have := Complex.zero_le_real.mp this
  linarith

/-! ### Product channels send states to states -/

theorem IsChannel.block {Λ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (h : IsChannel Λ) {r : Type*} [Fintype r] [DecidableEq r]
    {M : Matrix (r × n) (r × n) ℂ} (hM : M.PosSemidef) :
    (Matrix.of fun x y : r × m => Λ (fun i j => M (x.1, i) (y.1, j)) x.2 y.2).PosSemidef := by
  have e := Fintype.equivFin r
  have := (h.cp _ _ (hM.submatrix (fun x : Fin (Fintype.card r) × n => (e.symm x.1, x.2)))).submatrix (fun x : r × m => (e x.1, x.2))
  convert this using 1
  ext x y; simp [ampl]

theorem single_tr (i j : n) : (single i j (1 : ℂ)).trace = if i = j then 1 else 0 := by
  by_cases e : i = j
  · subst e; simp
  · simp [e, Matrix.trace_single_eq_of_ne]

theorem tensorMap_state {ΛA : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} {ΛB : Matrix p p ℂ →ₗ[ℂ] Matrix q' q' ℂ} (hA : IsChannel ΛA)
    (hB : IsChannel ΛB) {ρ : Matrix (n × p) (n × p) ℂ} (h : IsState ρ) : IsState (tensorMap ΛA ΛB ρ) where
  psd := by
    have h1 := hB.block h.psd
    have h2 := hA.block (h1.submatrix (Prod.swap : q' × n → n × q'))
    have h3 := h2.submatrix (Prod.swap : m × q' → q' × m)
    convert h3 using 1
    ext ⟨a, c⟩ ⟨b, d⟩
    simp only [submatrix_apply, Prod.swap_prod_mk, of_apply, Prod.fst_swap, Prod.snd_swap]
    refine Eq.trans ?_ (map_expand ΛA _ a b).symm
    simp only [tensorMap, Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    refine Eq.trans ?_ (congrArg (· * ΛA (single i j 1) a b) (map_expand ΛB (fun k l => ρ (i, k) (j, l)) c d)).symm
    beta_reduce
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  tr := by
    rw [← h.tr]
    simp only [tensorMap, trace_sum, trace_smul, trace_kronecker, hA.tp, hB.tp]
    simp only [single_tr, smul_eq_mul]
    simp [Matrix.trace, Fintype.sum_prod_type]

/-! ### The target state -/

/-- the matrix whose columns are the basis vectors -/
def Bs (u : QubitBasis) : M2 := fun i j => u j i
theorem Bs_unitary (u : QubitBasis) : (Bs u)ᴴ * Bs u = 1 := by
  ext i j
  have := (orthonormal_iff_ite.mp u.orthonormal) i j
  rw [PiLp.inner_apply] at this
  rw [Matrix.mul_apply, Matrix.one_apply, ← this]
  exact Finset.sum_congr rfl fun k _ => by simp [Bs, conjTranspose_apply, mul_comm]

def sch (α : ℝ) : Fin 2 × Fin 2 → ℂ := fun x => if x.1 = x.2 then (if x.1 = 0 then (cos (θ α) : ℂ) else (sin (θ α) : ℂ)) else 0

theorem targetKet_eq (α : ℝ) (u v : QubitBasis) : targetKet α u v = (Bs u ⊗ₖ Bs v) *ᵥ sch α := by
  ext x; simp [targetKet, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, sch, Bs, kroneckerMap_apply]; ring

theorem conj_pure (U : Matrix m n ℂ) (w : n → ℂ) : U * vecMulVec w (star w) * Uᴴ = vecMulVec (U *ᵥ w) (star (U *ᵥ w)) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, star_mulVec]

theorem target_eq (α : ℝ) (u v : QubitBasis) :
    target α u v = (Bs u ⊗ₖ Bs v) * vecMulVec (sch α) (star (sch α)) * (Bs u ⊗ₖ Bs v)ᴴ := by
  rw [target, targetKet_eq, conj_pure]

theorem targetKet_unit (α : ℝ) (u v : QubitBasis) : star (targetKet α u v) ⬝ᵥ targetKet α u v = 1 := by
  rw [targetKet_eq, star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, conjTranspose_kronecker, ← mul_kronecker_mul, Bs_unitary, Bs_unitary,
    one_kronecker_one, vecMul_one]
  have : ((cos (θ α) : ℝ) : ℂ) ^ 2 + ((sin (θ α) : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast cos_sq_add_sin_sq (θ α)
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, sch, Pi.star_apply]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  linear_combination this

/-- Alice's Schmidt basis in the appendix of the source, the eigenvectors of `(X+Z)/√2`, as columns -/
def BA : M2 := !![(cos (π / 8) : ℂ), -(sin (π / 8) : ℂ); (sin (π / 8) : ℂ), (cos (π / 8) : ℂ)]
/-- Bob's, the eigenvectors of `X` -/
def BB : M2 := !![(1 / √2 : ℂ), (1 / √2 : ℂ); (1 / √2 : ℂ), -(1 / √2 : ℂ)]

theorem r2 : (1 / (√2 : ℝ) : ℂ) ^ 2 = 1 / 2 := by rw [div_pow, sq2]; norm_num
theorem BA_unitary : BAᴴ * BA = 1 := by
  have h : ((cos (π / 8) : ℝ) : ℂ) ^ 2 + ((sin (π / 8) : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast cos_sq_add_sin_sq (π / 8)
  unfold BA
  generalize cos (π / 8) = c at *
  generalize sin (π / 8) = t at *
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] <;> grind
theorem BB_unitary : BBᴴ * BB = 1 := by
  have h := r2
  have hc : (starRingEnd ℂ) (1 / (√2 : ℝ) : ℂ) = 1 / (√2 : ℝ) := by simp
  unfold BB
  generalize (1 / (√2 : ℝ) : ℂ) = r at *
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, hc] <;> grind

theorem θ_facts {α : ℝ} (h0 : 0 ≤ α) (h2 : α < 2) :
    cos (θ α) ^ 2 = (1 + √(2 * α ^ 2 / (4 + α ^ 2))) / 2 ∧ sin (θ α) ^ 2 = (1 - √(2 * α ^ 2 / (4 + α ^ 2))) / 2 ∧
      cos (θ α) * sin (θ α) = √((4 - α ^ 2) / (4 + α ^ 2)) / 2 := by
  have hc := coeff α h0 h2
  obtain ⟨S, hS⟩ : ∃ S, S = √((4 - α ^ 2) / (4 + α ^ 2)) := ⟨_, rfl⟩
  obtain ⟨c, hc'⟩ : ∃ c, c = √(2 * α ^ 2 / (4 + α ^ 2)) := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hS]; positivity
  have c0 : 0 ≤ c := by rw [hc']; positivity
  rw [← hS, ← hc'] at hc ⊢
  have e2 : 2 * θ α = arcsin S := by rw [θ, ← hS]; ring
  have s2 : sin (2 * θ α) = S := by rw [e2, sin_arcsin (by linarith) (by nlinarith)]
  have c2 : cos (2 * θ α) = c := by
    rw [e2, cos_arcsin, show 1 - S ^ 2 = c ^ 2 by linarith, Real.sqrt_sq c0]
  rw [sin_two_mul] at s2; rw [cos_two_mul] at c2
  refine ⟨by linarith, ?_, by linarith⟩
  rw [sin_sq]; linarith

/-- the state written with Pauli matrices in the appendix is `cos θ |u₀v₀⟩ + sin θ |u₁v₁⟩` for these bases -/
theorem Φ_eq {α : ℝ} (h0 : 0 ≤ α) (h2 : α < 2) :
    Φ α = (BA ⊗ₖ BB) * vecMulVec (sch α) (star (sch α)) * (BA ⊗ₖ BB)ᴴ := by
  obtain ⟨t1, t2, t3⟩ := θ_facts h0 h2
  have h8 : 2 * (π / 8) = π / 4 := by ring
  have p1 : cos (π / 8) ^ 2 - sin (π / 8) ^ 2 = 1 / √2 := by rw [← cos_two_mul', h8, cos_pi_div_four, Real.sqrt_div_self']
  have p2 : 2 * sin (π / 8) * cos (π / 8) = 1 / √2 := by rw [← sin_two_mul, h8, sin_pi_div_four, Real.sqrt_div_self']
  have p3 := cos_sq_add_sin_sq (π / 8)
  rw [conj_pure]
  have hr := r2
  have hrc : (starRingEnd ℂ) (1 / (√2 : ℝ) : ℂ) = 1 / (√2 : ℝ) := by simp
  unfold Φ BA BB
  have t1' := congrArg Complex.ofReal t1; have t2' := congrArg Complex.ofReal t2; have t3' := congrArg Complex.ofReal t3
  have p1' := congrArg Complex.ofReal p1; have p2' := congrArg Complex.ofReal p2; have p3' := congrArg Complex.ofReal p3
  have sc : ∀ x, sch α x = if x.1 = x.2 then (if x.1 = 0 then (cos (θ α) : ℂ) else (sin (θ α) : ℂ)) else 0 := fun _ => rfl
  generalize sch α = w at *
  generalize cos (θ α) = ct at *
  generalize sin (θ α) = st at *
  generalize cos (π / 8) = c at *
  generalize sin (π / 8) = t at *
  generalize √(2 * α ^ 2 / (4 + α ^ 2)) = C at *
  generalize √((4 - α ^ 2) / (4 + α ^ 2)) = S at *
  push_cast at t1' t2' t3' p1' p2' p3'
  generalize (1 / (√2 : ℝ) : ℂ) = r at *
  have hI := Complex.I_sq
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [vecMulVec_apply]
  simp only [Pi.star_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, sc]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [X, Y, Z, Matrix.one_apply, kroneckerMap_apply, hrc] <;>
    grind

end TCHSH
