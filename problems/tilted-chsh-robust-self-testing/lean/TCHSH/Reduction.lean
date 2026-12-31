import TCHSH.SelfTest
/-! **The reduction from general binary measurements to qubit blocks** (Section III of arXiv:1902.00870).
For any two observables `-1 ≤ A₀, A₁ ≤ 1` on a finite-dimensional space there are finitely many maps `V i` into a qubit
and angles `a i ∈ [0, π/2]` with `∑ Vᴴ V = 1`, `∑ Vᴴ obs0 V = A₀` and `∑ Vᴴ obs1 V = A₁`.
This packs the projective dilation, Jordan's lemma and the pairing of the 1 x 1 blocks into one statement. -/
open Matrix Real
open scoped Kronecker ComplexOrder MatrixOrder
noncomputable section
namespace TCHSH
universe u v
variable {n : Type u} [Fintype n] [DecidableEq n] {m : Type u} [Fintype m] [DecidableEq m]

/-- `A₀, A₁` are a compression of a direct sum of qubit blocks -/
def Dec (A0 A1 : Matrix n n ℂ) : Prop :=
  ∃ (ι : Type u) (_ : Fintype ι) (V : ι → Matrix (Fin 2) n ℂ) (a : ι → ℝ), (∀ i, a i ∈ Set.Icc 0 (π / 2)) ∧
    ∑ i, (V i)ᴴ * V i = 1 ∧ ∑ i, (V i)ᴴ * obs0 (a i) * V i = A0 ∧ ∑ i, (V i)ᴴ * obs1 (a i) * V i = A1

theorem Dec.compress {A0 A1 : Matrix m m ℂ} (h : Dec A0 A1) (J : Matrix m n ℂ) (hJ : Jᴴ * J = 1) :
    Dec (Jᴴ * A0 * J) (Jᴴ * A1 * J) := by
  obtain ⟨ι, _, V, a, ha, h1, h2, h3⟩ := h
  have key : ∀ B : ι → Matrix (Fin 2) (Fin 2) ℂ, ∑ i, (V i * J)ᴴ * B i * (V i * J) = Jᴴ * (∑ i, (V i)ᴴ * B i * V i) * J := by
    intro B; rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  refine ⟨ι, inferInstance, fun i => V i * J, a, ha, ?_, ?_, ?_⟩
  · have := key fun _ => 1
    simp only [Matrix.mul_one] at this; rw [this, h1, Matrix.mul_one, hJ]
  · rw [key, h2]
  · rw [key, h3]

/-! ### The qubit side -/

/-- the matrix whose columns are the eigenvectors of `obs0 a` -/
def Fr (a : ℝ) : M2 := !![(cos (π / 4 - a / 2) : ℂ), -(sin (π / 4 - a / 2) : ℂ); (sin (π / 4 - a / 2) : ℂ), (cos (π / 4 - a / 2) : ℂ)]

theorem Fr_facts (a : ℝ) : cos (π / 4 - a / 2) ^ 2 + sin (π / 4 - a / 2) ^ 2 = 1 ∧
    cos (π / 4 - a / 2) ^ 2 - sin (π / 4 - a / 2) ^ 2 = sin a ∧ 2 * sin (π / 4 - a / 2) * cos (π / 4 - a / 2) = cos a := by
  refine ⟨cos_sq_add_sin_sq _, ?_, ?_⟩
  · rw [← cos_two_mul', ← cos_pi_div_two_sub]; congr 1; ring
  · rw [← sin_two_mul, ← sin_pi_div_two_sub]; congr 1; ring

theorem Fr_mat (a : ℝ) : (Fr a)ᴴ * Fr a = 1 ∧ (Fr a)ᴴ * obs0 a * Fr a = Z ∧
    (Fr a)ᴴ * obs1 a * Fr a = (cos (2 * a) : ℂ) • Z + (sin (2 * a) : ℂ) • X := by
  obtain ⟨h1, h2, h3⟩ := Fr_facts a
  have h4 : ((cos (2 * a) : ℝ) : ℂ) = ((cos a : ℝ) : ℂ) ^ 2 - ((sin a : ℝ) : ℂ) ^ 2 := by
    rw [cos_two_mul']; push_cast; rfl
  have h5 : ((sin (2 * a) : ℝ) : ℂ) = 2 * ((sin a : ℝ) : ℂ) * ((cos a : ℝ) : ℂ) := by
    rw [sin_two_mul]; push_cast; rfl
  rw [h4, h5]
  have hu : ∀ c t : ℝ, (!![(c : ℂ), -(t : ℂ); (t : ℂ), (c : ℂ)] : M2)ᴴ = !![(c : ℂ), (t : ℂ); -(t : ℂ), (c : ℂ)] := by
    intro c t; ext i j; fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply]
  unfold Fr obs0 obs1
  rw [hu, ← h2, ← h3]
  have h1' : ((cos (π / 4 - a / 2) : ℝ) : ℂ) ^ 2 + ((sin (π / 4 - a / 2) : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast h1
  generalize cos (π / 4 - a / 2) = c at *
  generalize sin (π / 4 - a / 2) = t at *
  push_cast
  generalize (c : ℂ) = c at *
  generalize (t : ℂ) = t at *
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, X, Z] <;> grind

/-! ### Two projective observables whose anticommutator is diagonal -/

/-- the two rows `Q j` and `M j` -/
def rows2 (Q M : Matrix n n ℂ) (j : n) : Matrix (Fin 2) n ℂ := fun r k => if r = 0 then Q j k else M j k

theorem rows2_sum (Q M : Matrix n n ℂ) (x y : n → ℂ) :
    ∑ j, (rows2 Q M j)ᴴ * (x j • Z + y j • X) * rows2 Q M j =
      Qᴴ * diagonal x * Q - Mᴴ * diagonal x * M + Qᴴ * diagonal y * M + Mᴴ * diagonal y * Q := by
  ext k l
  have e : ∀ (A B : Matrix n n ℂ) (z : n → ℂ), (Aᴴ * diagonal z * B) k l = ∑ j, star (A j k) * z j * B j l := by
    intro A B z; rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_diagonal, conjTranspose_apply]
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.sub_apply, e, e, e, e]
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two, rows2, X, Z]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp; ring

theorem rows2_one (Q M : Matrix n n ℂ) : ∑ j, (rows2 Q M j)ᴴ * rows2 Q M j = Qᴴ * Q + Mᴴ * M := by
  ext k l
  simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two, rows2]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by simp

theorem diag_comm {A : Matrix n n ℂ} {d : n → ℝ} (h : A * diagonal (fun i => (d i : ℂ)) = diagonal (fun i => (d i : ℂ)) * A)
    (f : ℝ → ℂ) : A * diagonal (fun i => f (d i)) = diagonal (fun i => f (d i)) * A := by
  ext i j
  have := congrFun (congrFun h i) j
  rw [mul_diagonal, diagonal_mul] at this ⊢
  by_cases e : A i j = 0
  · simp [e]
  · have : (d j : ℂ) = d i := mul_left_cancel₀ e (by rw [this]; ring)
    have : d j = d i := by exact_mod_cast this
    rw [this]; ring

/-- the noncommutative algebra behind the block decomposition -/
theorem block_alg {R : Type*} [Ring R] {A0 N e Q : R} (hN : N * N = e) (hA : N * A0 = -(A0 * N))
    (hQ : Q + Q = 1 + A0) (hQQ : Q * Q = Q) (hNe : N * e = N) (heN : e * N = N) (hee : e * e = e) (hQe : Q * e = e * Q)
    (h2 : ∀ x : R, x + x = 0 → x = 0) :
    N * Q = (1 - Q) * N ∧ (N * Q + (1 - e) * (1 - Q)) * (Q * N + (1 - Q) * (1 - e)) = 1 - Q ∧
      Q * (Q * N + (1 - Q) * (1 - e)) + (N * Q + (1 - e) * (1 - Q)) * Q = N := by
  have hNQ : N * Q = (1 - Q) * N := by
    refine sub_eq_zero.mp (h2 _ ?_)
    calc _ = N * (Q + Q) - (2 - (Q + Q)) * N := by noncomm_ring
      _ = N * A0 + A0 * N := by rw [hQ]; noncomm_ring
      _ = 0 := by rw [hA]; simp
  have a1 : N * Q * Q * N = (1 - Q) * e := by rw [mul_assoc N, hQQ, hNQ, mul_assoc, hN]
  have a2 : Q * (1 - Q) = 0 := by rw [mul_sub, hQQ]; simp
  have a3 : (1 - Q) * Q = 0 := by rw [sub_mul, hQQ]; simp
  have a4 : (1 - Q) * (1 - Q) = 1 - Q := by rw [mul_sub, a3]; simp
  have a5 : (1 - e) * (1 - Q) = (1 - Q) * (1 - e) := by
    have : (1 - e) * (1 - Q) - (1 - Q) * (1 - e) = e * Q - Q * e := by noncomm_ring
    rw [hQe, sub_self] at this; exact sub_eq_zero.mp this
  have a6 : (1 - e) * (1 - e) = 1 - e := by rw [mul_sub, sub_mul 1 e e, hee]; simp
  refine ⟨hNQ, ?_, ?_⟩
  · calc _ = N * Q * Q * N + N * (Q * (1 - Q)) * (1 - e) + (1 - e) * ((1 - Q) * Q) * N
          + ((1 - e) * (1 - Q)) * (1 - Q) * (1 - e) := by noncomm_ring
      _ = (1 - Q) * e + (1 - Q) * (1 - e) := by
        rw [a1, a2, a3, a5, mul_assoc (1 - Q) (1 - e), a5, ← mul_assoc, a4, mul_assoc (1 - Q) (1 - e) (1 - e), a6]; simp
      _ = _ := by noncomm_ring
  · calc _ = Q * Q * N + (Q * (1 - Q)) * (1 - e) + N * (Q * Q) + (1 - e) * ((1 - Q) * Q) := by noncomm_ring
      _ = _ := by rw [a2, a3, hQQ, hNQ]; noncomm_ring

theorem dcomm (x y : n → ℂ) : diagonal x * diagonal y = diagonal y * diagonal x := by
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; ext i; ring

theorem half_nonneg : (0 : ℂ) ≤ 1 / 2 := by
  have : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := Complex.zero_le_real.mpr (by norm_num)
  simpa using this

theorem dec_diag {A0 A1 : Matrix n n ℂ} (h0 : A0.IsHermitian) (h1 : A1.IsHermitian) (s0 : A0 * A0 = 1) (s1 : A1 * A1 = 1)
    (d : n → ℝ) (hd : A0 * A1 + A1 * A0 = (2 : ℂ) • diagonal (fun i => (d i : ℂ))) : Dec A0 A1 := by
  obtain ⟨C, hC⟩ : ∃ C, C = diagonal (fun i => (d i : ℂ)) := ⟨_, rfl⟩
  rw [← hC] at hd
  have half : ∀ {x y : Matrix n n ℂ}, (2 : ℂ) • x = (2 : ℂ) • y → x = y := fun h => smul_right_injective _ two_ne_zero h
  have c0 : A0 * C = C * A0 := half (by
    rw [← Matrix.mul_smul, ← Matrix.smul_mul, ← hd, mul_add, add_mul, ← mul_assoc, s0, mul_assoc A1, s0]; simp only [mul_assoc, one_mul, mul_one]; abel)
  have c1 : A1 * C = C * A1 := half (by
    rw [← Matrix.mul_smul, ← Matrix.smul_mul, ← hd, mul_add, add_mul, ← mul_assoc A1 A1, s1, mul_assoc A0, s1]; simp only [mul_assoc, one_mul, mul_one]; abel)
  have Ch : Cᴴ = C := by rw [hC, diagonal_conjTranspose]; congr 1; ext i; simp
  -- the part of `A1` that anticommutes with `A0`
  obtain ⟨T, hT⟩ : ∃ T, T = A1 - C * A0 := ⟨_, rfl⟩
  have Th : Tᴴ = T := by rw [hT, conjTranspose_sub, conjTranspose_mul, h0.eq, h1.eq, Ch, c0]
  have Tc : T * C = C * T := by rw [hT, sub_mul, mul_sub, c1, mul_assoc, c0]
  have TA : T * A0 = -(A0 * T) := by
    have : T * A0 + A0 * T = (A0 * A1 + A1 * A0) - (2 : ℂ) • C := by
      rw [hT, sub_mul, mul_sub, mul_assoc, s0, ← mul_assoc, c0, mul_assoc, s0, mul_one, two_smul]; abel
    rw [hd, sub_self] at this; exact eq_neg_of_add_eq_zero_left this
  have TT : T * T = 1 - C * C := by
    have : T * T = A1 * A1 - C * (A0 * A1 + A1 * A0) + C * C * (A0 * A0) := by
      calc T * T = A1 * A1 - (A1 * C) * A0 - C * A0 * A1 + C * (A0 * C) * A0 := by rw [hT]; noncomm_ring
        _ = _ := by rw [c1, c0]; noncomm_ring
    rw [this, hd, s0, s1, Matrix.mul_smul, two_smul, mul_one]; abel
  have hle : ∀ i, 0 ≤ 1 - d i ^ 2 := by
    intro i
    have p := (Matrix.posSemidef_conjTranspose_mul_self T).diag_nonneg (i := i)
    rw [Th, TT, hC, diagonal_mul_diagonal, Matrix.sub_apply, one_apply_eq, diagonal_apply_eq] at p
    have : (0 : ℂ) ≤ ((1 - d i ^ 2 : ℝ) : ℂ) := by push_cast; rw [pow_two]; exact p
    exact_mod_cast this
  have hbd : ∀ i, -1 ≤ d i ∧ d i ≤ 1 := fun i => abs_le.mp ((sq_le_one_iff_abs_le_one _).mp (by linarith [hle i]))
  obtain ⟨S, hS⟩ : ∃ S : Matrix n n ℂ, S = diagonal (fun i => (√(1 - d i ^ 2) : ℂ)) := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : Matrix n n ℂ, I = diagonal (fun i => ((√(1 - d i ^ 2))⁻¹ : ℂ)) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Matrix n n ℂ, e = S * I := ⟨_, rfl⟩
  have Sh : Sᴴ = S := by rw [hS, diagonal_conjTranspose]; congr 1; ext i; simp
  have Ih : Iᴴ = I := by rw [hI, diagonal_conjTranspose]; congr 1; ext i; simp
  have SI : S * I = I * S := by rw [hS, hI]; exact dcomm _ _
  have SS : S * S = 1 - C * C := by
    rw [hS, hC, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one, diagonal_sub]; congr 1; ext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hle i)]; push_cast; ring
  have SIS : S * I * S = S := by
    rw [hS, hI, diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; ext i
    by_cases h : (√(1 - d i ^ 2) : ℂ) = 0
    · simp [h]
    · field_simp
  have ISI : I * S * I = I := by
    rw [hS, hI, diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; ext i
    by_cases h : (√(1 - d i ^ 2) : ℂ) = 0
    · simp [h]
    · field_simp
  rw [hC] at c0 Tc
  have S0 : A0 * S = S * A0 := by rw [hS]; exact diag_comm c0 fun x => (√(1 - x ^ 2) : ℂ)
  have I0 : A0 * I = I * A0 := by rw [hI]; exact diag_comm c0 fun x => ((√(1 - x ^ 2))⁻¹ : ℂ)
  have ST : T * S = S * T := by rw [hS]; exact diag_comm Tc fun x => (√(1 - x ^ 2) : ℂ)
  have IT : T * I = I * T := by rw [hI]; exact diag_comm Tc fun x => ((√(1 - x ^ 2))⁻¹ : ℂ)
  rw [← hC] at c0 Tc
  have ee : e * e = e := by rw [he, ← mul_assoc, SIS]
  have eh : eᴴ = e := by rw [he, conjTranspose_mul, Sh, Ih, SI]
  have eS : e * S = S := by rw [he, SIS]
  have Se : S * e = S := by rw [he, SI, ← mul_assoc, SIS]
  have eT : T * e = e * T := by rw [he, ← mul_assoc, ST, mul_assoc, IT, mul_assoc]
  have e0 : A0 * e = e * A0 := by rw [he, ← mul_assoc, S0, mul_assoc, I0, mul_assoc]
  -- `T` vanishes where `S` does
  have Te : T * (1 - e) = 0 := by
    refine Matrix.conjTranspose_mul_self_eq_zero.mp ?_
    have : (1 - e)ᴴ = 1 - e := by rw [conjTranspose_sub, eh, conjTranspose_one]
    rw [conjTranspose_mul, this, Th, mul_assoc, ← mul_assoc T T, TT, ← SS, mul_sub, mul_one, mul_assoc S S, Se, sub_self, mul_zero]
  have Te' : T * e = T := by rw [mul_sub, mul_one] at Te; exact (sub_eq_zero.mp Te).symm
  obtain ⟨N, hN⟩ : ∃ N, N = I * T := ⟨_, rfl⟩
  have Nh : Nᴴ = N := by rw [hN, conjTranspose_mul, Th, Ih, IT]
  have NN : N * N = e := by
    calc N * N = I * (T * I) * T := by rw [hN]; noncomm_ring
      _ = I * I * (T * T) := by rw [IT]; noncomm_ring
      _ = I * (I * S) * S := by rw [TT, ← SS]; noncomm_ring
      _ = I * S * I * S := by rw [show I * (I * S) = I * (S * I) by rw [SI], ← mul_assoc]
      _ = e := by rw [ISI, ← SI, he]
  have NA : N * A0 = -(A0 * N) := by rw [hN, mul_assoc, TA, ← mul_assoc, I0]; noncomm_ring
  have Ne : N * e = N := by rw [hN, mul_assoc, Te']
  have eN : e * N = N := by rw [hN, ← mul_assoc, he, SI, ISI]
  have SN : S * N = T := by rw [hN, ← mul_assoc, ← he, ← eT, Te']
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix n n ℂ, Q = (1 / 2 : ℂ) • (1 + A0) := ⟨_, rfl⟩
  have Q2 : Q + Q = 1 + A0 := by rw [hQ, ← add_smul]; norm_num
  have QQ : Q * Q = Q := by
    rw [hQ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add, mul_add, s0, one_mul, one_mul, mul_one]; module
  have Qh : Qᴴ = Q := by rw [hQ, conjTranspose_smul, conjTranspose_add, h0.eq, conjTranspose_one]; simp
  have Qx : ∀ {x : Matrix n n ℂ}, A0 * x = x * A0 → Q * x = x * Q := by
    intro x hx; rw [hQ, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, hx, one_mul, mul_one]
  obtain ⟨NQ, MM, QMN⟩ := block_alg NN NA Q2 QQ Ne eN ee (Qx e0) (fun x hx => by
    rw [← two_smul ℂ] at hx; exact (smul_eq_zero.mp hx).resolve_left two_ne_zero)
  obtain ⟨M, hM⟩ : ∃ M, M = Q * N + (1 - Q) * (1 - e) := ⟨_, rfl⟩
  have Mh : Mᴴ = N * Q + (1 - e) * (1 - Q) := by
    rw [hM, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, Nh, Qh, conjTranspose_sub, conjTranspose_sub, conjTranspose_one, Qh, eh]
  rw [← hM, ← Mh] at MM QMN
  -- `C` and `S` commute with everything
  have CN : N * C = C * N := by
    rw [hN, mul_assoc, Tc, ← mul_assoc, ← mul_assoc]; congr 1; rw [hI, hC]; exact dcomm _ _
  have Ce : e * C = C * e := by
    rw [he, hS, hI, hC, diagonal_mul_diagonal]; exact dcomm _ _
  have CM : Mᴴ * C = C * Mᴴ := by
    have q := Qx c0
    rw [Mh]
    calc _ = N * (Q * C) + (1 - e) * (C - Q * C) := by noncomm_ring
      _ = (N * C) * Q + (C - e * C) * (1 - Q) := by rw [q]; noncomm_ring
      _ = _ := by rw [CN, Ce]; noncomm_ring
  have SNc : N * S = S * N := by rw [hN, mul_assoc, ST, ← mul_assoc, ← SI, mul_assoc]
  have SM : Mᴴ * S = S * Mᴴ := by
    have q := Qx S0
    rw [Mh]
    calc _ = N * (Q * S) + (1 - e) * (S - Q * S) := by noncomm_ring
      _ = (N * S) * Q + (S - e * S) * (1 - Q) := by rw [q]; noncomm_ring
      _ = S * (N * Q) + (S - S * e) * (1 - Q) := by rw [SNc, eS, Se]; noncomm_ring
      _ = _ := by noncomm_ring
  obtain ⟨a, ha⟩ : ∃ a : n → ℝ, a = fun j => arccos (d j) / 2 := ⟨_, rfl⟩
  have hcos : ∀ j, cos (2 * a j) = d j := fun j => by
    rw [ha]; simp only; rw [mul_div_cancel₀ _ two_ne_zero, cos_arccos (hbd j).1 (hbd j).2]
  have hsin : ∀ j, sin (2 * a j) = √(1 - d j ^ 2) := fun j => by
    rw [ha]; simp only; rw [mul_div_cancel₀ _ two_ne_zero, sin_arccos]
  have conv : ∀ (B : ℝ → M2) (j : n), (Fr (a j) * rows2 Q M j)ᴴ * B (a j) * (Fr (a j) * rows2 Q M j) =
      (rows2 Q M j)ᴴ * ((Fr (a j))ᴴ * B (a j) * Fr (a j)) * rows2 Q M j := by
    intro B j; rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  refine ⟨n, inferInstance, fun j => Fr (a j) * rows2 Q M j, a, fun j => ?_, ?_, ?_, ?_⟩
  · rw [ha]; exact ⟨by have := arccos_nonneg (d j); positivity, by have := arccos_le_pi (d j); simp only; linarith⟩
  · have := fun j => conv (fun _ => 1) j
    simp only [Matrix.mul_one, (Fr_mat _).1] at this
    simp only [this, rows2_one, Qh, QQ, MM]; abel
  · simp only [conv obs0, (Fr_mat _).2.1]
    have := rows2_sum Q M (fun _ => 1) (fun _ => 0)
    simp only [one_smul, zero_smul, add_zero, diagonal_one, diagonal_zero, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul] at this
    rw [this, Qh, QQ, MM, sub_sub_eq_add_sub, Q2]; abel
  · simp only [conv obs1, (Fr_mat _).2.2, hcos, hsin]
    rw [rows2_sum Q M (fun j => (d j : ℂ)) (fun j => (√(1 - d j ^ 2) : ℂ)), ← hC, ← hS, Qh, Qx c0, Qx S0, CM, SM]
    calc _ = C * (Q * Q) - C * (Mᴴ * M) + S * (Q * M + Mᴴ * Q) := by noncomm_ring
      _ = C * (Q + Q - 1) + S * N := by rw [QQ, MM, QMN]; noncomm_ring
      _ = A1 := by rw [Q2, SN, hT]; noncomm_ring

/-- **Jordan's lemma with paired blocks**, for two projective observables -/
theorem dec_proj {A0 A1 : Matrix n n ℂ} (h0 : A0.IsHermitian) (h1 : A1.IsHermitian) (s0 : A0 * A0 = 1) (s1 : A1 * A1 = 1) :
    Dec A0 A1 := by
  have hC : ((1 / 2 : ℂ) • (A0 * A1 + A1 * A0)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_smul, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, h0.eq, h1.eq, add_comm]; simp
  obtain ⟨U, hU⟩ : ∃ U : Matrix n n ℂ, U = (hC.eigenvectorUnitary : Matrix n n ℂ) := ⟨_, rfl⟩
  have U1 : Uᴴ * U = 1 := by rw [hU]; exact Unitary.coe_star_mul_self _
  have U2 : U * Uᴴ = 1 := by rw [hU]; exact Unitary.coe_mul_star_self _
  have hsp : Uᴴ * ((1 / 2 : ℂ) • (A0 * A1 + A1 * A0)) * U = diagonal (fun i => (hC.eigenvalues i : ℂ)) := by
    have := hC.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, ← hU] at this
    nth_rewrite 1 [this]
    change Uᴴ * (U * _ * Uᴴ) * U = _
    calc _ = (Uᴴ * U) * diagonal (RCLike.ofReal ∘ hC.eigenvalues) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [U1]; simp
  have cj : ∀ x y : Matrix n n ℂ, (Uᴴ * x * U) * (Uᴴ * y * U) = Uᴴ * (x * y) * U := by
    intro x y
    calc _ = Uᴴ * x * (U * Uᴴ) * y * U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [U2]; simp only [Matrix.mul_assoc, Matrix.one_mul]
  have key := dec_diag (A0 := Uᴴ * A0 * U) (A1 := Uᴴ * A1 * U) (isHermitian_conjTranspose_mul_mul _ h0) (isHermitian_conjTranspose_mul_mul _ h1)
    (by rw [cj, s0, Matrix.mul_one, U1]) (by rw [cj, s1, Matrix.mul_one, U1]) hC.eigenvalues (by
      rw [cj, cj, ← hsp, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_add, Matrix.add_mul]; norm_num)
  have := key.compress Uᴴ (by rw [conjTranspose_conjTranspose, U2])
  have back : ∀ x : Matrix n n ℂ, Uᴴᴴ * (Uᴴ * x * U) * Uᴴ = x := by
    intro x; rw [conjTranspose_conjTranspose]
    calc _ = (U * Uᴴ) * x * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = x := by rw [U2, Matrix.one_mul, Matrix.mul_one]
  rwa [back, back] at this

/-! ### Dilation of a general observable to a projective one -/

/-- the square root of `1 - A²` -/
theorem IsObservable.sq_le {A : Matrix n n ℂ} (h : IsObservable A) : (1 - A * A).PosSemidef := by
  have a := h.neg_one_le.conjTranspose_mul_mul_same (1 - A)
  have b := h.le_one.conjTranspose_mul_mul_same (1 + A)
  rw [h.le_one.isHermitian.eq] at a; rw [h.neg_one_le.isHermitian.eq] at b
  have := (a.add b).smul half_nonneg
  convert this using 1
  have : (1 - A) * (1 + A) * (1 - A) + (1 + A) * (1 - A) * (1 + A) = (2 : ℂ) • (1 - A * A) := by rw [two_smul]; noncomm_ring
  rw [this, smul_smul]; norm_num

/-- the projective dilation `[[A, √(1-A²)], [√(1-A²), -A]]` -/
def dil (A : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ := fromBlocks A (CFC.sqrt (1 - A * A)) (CFC.sqrt (1 - A * A)) (-A)
/-- the embedding into the first copy -/
def emb (n : Type u) [DecidableEq n] : Matrix (n ⊕ n) n ℂ := fromRows 1 0

theorem emb_one : (emb n)ᴴ * emb n = 1 := by
  unfold emb; rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]; simp
theorem emb_blocks (A B C D : Matrix n n ℂ) : (emb n)ᴴ * fromBlocks A B C D * emb n = A := by
  unfold emb; rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks, fromCols_mul_fromRows]; simp

theorem dil_facts {A : Matrix n n ℂ} (h : IsObservable A) : (dil A).IsHermitian ∧ dil A * dil A = 1 := by
  have p := h.sq_le
  have r2 : CFC.sqrt (1 - A * A) * CFC.sqrt (1 - A * A) = 1 - A * A := CFC.sqrt_mul_sqrt_self _ p.nonneg
  have rh : (CFC.sqrt (1 - A * A)).IsHermitian := (CFC.sqrt_nonneg (1 - A * A)).posSemidef.isHermitian
  have rc : Commute (CFC.sqrt (1 - A * A)) A := by
    refine Commute.cfcₙ_nnreal ?_ _
    exact ((Commute.one_left A).sub_left ((Commute.refl A).mul_left (Commute.refl A)))
  refine ⟨h.herm.fromBlocks rh.eq h.herm.neg, ?_⟩
  unfold dil
  rw [fromBlocks_multiply, ← fromBlocks_one]
  simp only [mul_neg, neg_mul, neg_neg, r2, rc.eq]
  congr 1 <;> abel

theorem double_facts {A : Matrix n n ℂ} (h : IsObservable A) : IsObservable (fromBlocks A 0 0 A) := by
  have psd : ∀ B : Matrix n n ℂ, B.PosSemidef → (fromBlocks B 0 0 B).PosSemidef := by
    intro B hB
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hB.isHermitian.fromBlocks (by simp) hB.isHermitian) fun x => ?_
    have a := hB.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
    have b := hB.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
    have := add_nonneg a b
    convert this using 1
    simp [fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
  refine ⟨h.herm.fromBlocks (by simp) h.herm, ?_, ?_⟩
  · convert psd _ h.le_one using 1
    rw [← fromBlocks_one, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]; simp [sub_eq_add_neg]
  · convert psd _ h.neg_one_le using 1
    rw [← fromBlocks_one, fromBlocks_add]; simp

/-- **The reduction.** Any two observables are a compression of a direct sum of qubit blocks with angles in `[0, π/2]`. -/
theorem dec_all {A0 A1 : Matrix n n ℂ} (h0 : IsObservable A0) (h1 : IsObservable A1) : Dec A0 A1 := by
  have step : ∀ {k : Type u} [Fintype k] [DecidableEq k] {B0 B1 : Matrix k k ℂ}, B0.IsHermitian → B0 * B0 = 1 → IsObservable B1 → Dec B0 B1 := by
    intro k _ _ B0 B1 hB sB hB1
    have := (dec_proj (A0 := fromBlocks B0 0 0 B0) (A1 := dil B1) (hB.fromBlocks (by simp) hB) (dil_facts hB1).1
      (by rw [fromBlocks_multiply, sB, ← fromBlocks_one]; simp) (dil_facts hB1).2).compress (emb k) emb_one
    rwa [emb_blocks, dil, emb_blocks] at this
  have := (step (dil_facts h0).1 (dil_facts h0).2 (double_facts h1)).compress (emb n) emb_one
  rwa [emb_blocks, dil, emb_blocks] at this

end TCHSH
#print axioms TCHSH.dec_all
