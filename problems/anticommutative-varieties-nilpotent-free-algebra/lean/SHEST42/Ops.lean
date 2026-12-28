import SHEST42.Defs

/-! Operators on the exterior algebra: the wrap `τ`, the maps `R v`, and the two key facts. -/
namespace SHEST42
universe u
open ExteriorAlgebra

section
variable (F : Type u) [Field F] (n : ℕ)

abbrev V0 : Type u := Fin (n + 1) → F
abbrev M0 : Type u := ExteriorAlgebra F (V0 F n)

/-- `det` in degree `n+1`, zero in all other degrees. -/
noncomputable def τ : M0 F n →ₗ[F] F :=
  liftAlternating (Pi.single (n + 1) (Matrix.detRowAlternating (n := Fin (n + 1)) (R := F)))

/-- `R v m = m ∧ v + τ(m ∧ v) • 1`. -/
noncomputable def R : V0 F n →ₗ[F] M0 F n →ₗ[F] M0 F n :=
  LinearMap.mk₂ F (fun v m => m * ι F v + τ F n (m * ι F v) • (1 : M0 F n))
    (by intro a b m; simp only [map_add, mul_add, add_smul]; abel)
    (by intro c a m; simp only [map_smul, mul_smul_comm, smul_add, smul_eq_mul, mul_smul])
    (by intro a m m'; simp only [map_add, add_mul, add_smul]; abel)
    (by intro c a m; simp only [map_smul, smul_mul_assoc, smul_add, smul_eq_mul, mul_smul])

variable {F n}

theorem R_apply (v : V0 F n) (m : M0 F n) :
    R F n v m = m * ι F v + τ F n (m * ι F v) • (1 : M0 F n) := rfl

theorem τ_ιMulti_ne {k : ℕ} (hk : k ≠ n + 1) (v : Fin k → V0 F n) : τ F n (ιMulti F k v) = 0 := by
  rw [τ, liftAlternating_apply_ιMulti, Pi.single_eq_of_ne hk]; rfl

theorem τ_ιMulti_top (v : Fin (n + 1) → V0 F n) :
    τ F n (ιMulti F (n + 1) v) = Matrix.det (Matrix.of v) := by
  rw [τ, liftAlternating_apply_ιMulti, Pi.single_eq_same]; rfl

theorem τ_power {k : ℕ} (hk : k ≠ n + 1) {x : M0 F n} (hx : x ∈ (LinearMap.range (ι F (M := V0 F n))) ^ k) :
    τ F n x = 0 := by
  have : (LinearMap.range (ι F (M := V0 F n))) ^ k ≤ LinearMap.ker (τ F n) := by
    have h := ιMulti_span_fixedDegree F (M := V0 F n) k
    rw [exteriorPower] at h
    rw [← h, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    exact τ_ιMulti_ne hk v
  exact this hx

/-! ### Small subspaces -/
variable (f : (Fin n → F) →ₗ[F] V0 F n)

noncomputable def E : Submodule F (M0 F n) := (LinearMap.range (ι F ∘ₗ f))

theorem ι_mem_E (c : Fin n → F) : ι F (f c) ∈ E f := ⟨c, rfl⟩

theorem E_le (k : ℕ) : E f ^ k ≤ (LinearMap.range (ι F (M := V0 F n))) ^ k := by
  refine pow_le_pow_left' ?_ k
  rintro _ ⟨c, rfl⟩
  exact ⟨f c, rfl⟩

theorem E_pow_top : E f ^ (n + 1) = ⊥ := by
  have h1 : E f = (LinearMap.range (ι F (M := Fin n → F))).map (ExteriorAlgebra.map f).toLinearMap := by
    rw [E, ← LinearMap.range_comp, map_comp_ι]
  have h := ιMulti_span_fixedDegree F (M := Fin n → F) (n + 1)
  rw [exteriorPower] at h
  rw [h1, ← Submodule.map_pow, ← h, Submodule.map_span, Submodule.span_eq_bot]
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  rw [AlternatingMap.map_linearDependent, map_zero]
  intro hv
  have := hv.fintype_card_le_finrank
  simp at this

noncomputable def B : Submodule F (M0 F n) := ⨆ k, E f ^ k

theorem one_mem_B : (1 : M0 F n) ∈ B f :=
  Submodule.mem_iSup_of_mem 0 (by rw [pow_zero]; exact Submodule.one_le.mp le_rfl)

theorem B_mul_le : B f * E f ≤ B f := by
  rw [B, Submodule.iSup_mul]
  exact iSup_le fun k => by rw [← pow_succ]; exact le_iSup (fun k => E f ^ k) (k + 1)

theorem τ_B_mul {x : M0 F n} (hx : x ∈ B f * E f) : τ F n x = 0 := by
  have : B f * E f ≤ LinearMap.ker (τ F n) := by
    rw [B, Submodule.iSup_mul]
    refine iSup_le fun k => ?_
    rw [← pow_succ]
    intro y hy
    by_cases hk : k + 1 = n + 1
    · rw [hk, E_pow_top, Submodule.mem_bot] at hy
      rw [hy]; exact zero_mem _
    · exact τ_power hk (E_le f _ hy)
  exact this hx

/-- What `k` operators `R u`, `u ∈ range f`, can reach. -/
noncomputable def K : ℕ → Submodule F (M0 F n)
  | 0 => ⊤
  | k + 1 => Submodule.map₂ (R F n) (LinearMap.range f) (K k)

theorem K_low (k : ℕ) (hk : k ≤ n) : K f k ≤ ⊤ * E f ^ k ⊔ B f := by
  induction k with
  | zero =>
    intro x _
    apply Submodule.mem_sup_left
    rw [pow_zero, mul_one]; trivial
  | succ k ih =>
    rw [K, Submodule.map₂_le]
    rintro _ ⟨c, rfl⟩ m hm
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (ih (by omega) hm)
    rw [R_apply]
    refine add_mem ?_ (Submodule.mem_sup_right (Submodule.smul_mem _ _ (one_mem_B f)))
    rw [add_mul]
    refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · rw [pow_succ, ← mul_assoc]; exact Submodule.mul_mem_mul ha (ι_mem_E f c)
    · exact B_mul_le f (Submodule.mul_mem_mul hb (ι_mem_E f c))

theorem K_high (j : ℕ) : K f (n + 1 + j) ≤ B f * E f ^ (j + 1) := by
  induction j with
  | zero =>
    rw [add_zero, K, Submodule.map₂_le]
    rintro _ ⟨c, rfl⟩ m hm
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (K_low f n le_rfl hm)
    have h0 : a * ι F (f c) = 0 := by
      have := Submodule.mul_mem_mul ha (ι_mem_E f c)
      rwa [mul_assoc, ← pow_succ, E_pow_top, Submodule.mul_bot, Submodule.mem_bot] at this
    have h1 := Submodule.mul_mem_mul hb (ι_mem_E f c)
    rw [R_apply, add_mul, h0, zero_add (b * _), τ_B_mul f h1, zero_smul, add_zero, zero_add, pow_one]
    exact h1
  | succ j ih =>
    rw [← add_assoc, K, Submodule.map₂_le]
    rintro _ ⟨c, rfl⟩ m hm
    have h1 := Submodule.mul_mem_mul (ih hm) (ι_mem_E f c)
    rw [mul_assoc, ← pow_succ] at h1
    have h2 : m * ι F (f c) ∈ B f * E f := by
      refine mul_le_mul' (?_ : B f * E f ^ (j + 1) ≤ B f) le_rfl (Submodule.mul_mem_mul (ih hm) (ι_mem_E f c))
      clear ih hm h1
      induction j with
      | zero => simpa using B_mul_le f
      | succ j ih =>
        rw [pow_succ, ← mul_assoc]
        exact (mul_le_mul' ih le_rfl).trans (B_mul_le f)
    rw [R_apply, τ_B_mul f h2, zero_smul, add_zero]
    exact h1

theorem K_zero (k : ℕ) (hk : 2 * n + 1 ≤ k) : K f k = ⊥ := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [eq_bot_iff, show 2 * n + 1 = n + 1 + n by ring]
    refine (K_high f n).trans ?_
    rw [E_pow_top, Submodule.mul_bot]
  | succ k _ ih => rw [K, ih, Submodule.map₂_bot_right]

/-! ### The cycle -/
/-- The basis vectors `e_1, ..., e_{n+1}` repeated periodically. -/
def e (F : Type u) [Field F] (n : ℕ) (i : ℕ) : V0 F n := Pi.single (Fin.ofNat (n + 1) i) 1

theorem e_add (q r : ℕ) : e F n (q * (n + 1) + r) = e F n r := by
  unfold e; congr 1; apply Fin.ext; simp [Fin.ofNat, Nat.add_comm]

noncomputable def p (F : Type u) [Field F] (n : ℕ) (r : ℕ) : M0 F n := ιMulti F r fun i : Fin r => e F n i

theorem p_succ (r : ℕ) : p F n (r + 1) = p F n r * ι F (e F n r) := by
  rw [p, p, ιMulti_apply, ιMulti_apply, List.ofFn_succ', List.concat_eq_append, List.prod_append]
  simp

theorem p_one : p F n 1 = ι F (e F n 0) := by
  rw [p_succ, p, ιMulti_zero_apply, one_mul]

theorem p_wrap : p F n (n + 1) * ι F (e F n 0) = 0 := by
  have h : e F n (n + 1) = e F n 0 := by simpa using e_add (F := F) (n := n) 1 0
  rw [← h, ← p_succ, p]
  apply ιMulti_eq_zero_of_not_inj
  intro hi
  have := @hi (Fin.last (n + 1)) 0 (by simpa using h)
  simp [Fin.ext_iff] at this

theorem τ_top : τ F n (p F n (n + 1)) = 1 := by
  rw [p, τ_ιMulti_top]
  have : (Matrix.of fun i : Fin (n + 1) => e F n i) = 1 := by
    ext i j
    have hi : Fin.ofNat (n + 1) (i : ℕ) = i := by ext; simp [Fin.ofNat, Nat.mod_eq_of_lt i.2]
    simp only [Matrix.of_apply, e, hi, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [this, Matrix.det_one]

theorem R_p {r : ℕ} (hr : r < n) : R F n (e F n r) (p F n r) = p F n (r + 1) := by
  rw [R_apply, ← p_succ, p, τ_ιMulti_ne (by omega), zero_smul, add_zero]

/-- One full turn of the cycle preserves `m ∧ e_1 = e_1`. -/
theorem cycle (hn : 1 ≤ n) (s : ℕ → M0 F n) (hs : ∀ r, s (r + 1) = R F n (e F n r) (s r))
    (h0 : s 0 * ι F (e F n 0) = ι F (e F n 0)) : s (n + 1) * ι F (e F n 0) = ι F (e F n 0) := by
  have h : ∀ r, r + 1 ≤ n → s (r + 1) = p F n (r + 1) := by
    intro r
    induction r with
    | zero =>
      intro _
      rw [hs, R_apply, h0, zero_add, ← p_one, p, τ_ιMulti_ne (by omega), zero_smul, add_zero]
    | succ r ih => intro hr; rw [hs, ih (by omega), R_p (by omega)]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [hs, h k le_rfl, R_apply, ← p_succ, τ_top, one_smul, add_mul, p_wrap, zero_add, one_mul]

theorem ι_e_ne : ι F (e F n 0) ≠ 0 := by
  rw [Ne, ι_eq_zero_iff, e, Pi.single_eq_zero_iff]; exact one_ne_zero
end
end SHEST42
