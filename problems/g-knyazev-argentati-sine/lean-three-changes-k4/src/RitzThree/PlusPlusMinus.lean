import RitzThree.RegistrySmall

/-!
Module 5: `Δᵢ + Δⱼ - Δₗ ≤ R₃` for `i < j < l`, every `k` and every `d`.
-/

namespace OMA.S_g_knyazev_argentati_sine.Endpoint.Three

open Matrix OMA.S_g_knyazev_argentati_sine.K3

noncomputable section

/-! ## 1. Two independent vectors -/

def Ind {k : ℕ} (x y : Fin k → ℂ) : Prop := ∀ a b : ℂ, a • x + b • y = 0 → a = 0 ∧ b = 0

theorem Ind.symm {k : ℕ} {x y : Fin k → ℂ} (h : Ind x y) : Ind y x := fun a b hab => by
  rw [add_comm] at hab
  exact (h b a hab).symm

/-- Gram-Schmidt for two vectors. -/
theorem gs_two {k : ℕ} (x y : Fin k → ℂ) (h : Ind x y) :
    ∃ (p q : Fin k → ℂ) (r : ℝ) (α β γ δ : ℂ), ip p p = 1 ∧ ip q q = 1 ∧ ip p q = 0 ∧
      p = (r : ℂ) • x ∧ q = α • x + β • y ∧ x = γ • p ∧ y = δ • p + β⁻¹ • q := by
  have hx : x ≠ 0 := by
    intro h0
    have h1 := (h 1 0 (by rw [h0, smul_zero, zero_smul, add_zero])).1
    exact one_ne_zero h1
  obtain ⟨r, hr, hp⟩ := normalize x hx
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  obtain ⟨p, hpdef⟩ : ∃ p, p = (r : ℂ) • x := ⟨_, rfl⟩
  rw [← hpdef] at hp
  obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, δ = ip p y := ⟨_, rfl⟩
  have hq0 : y - δ • p ≠ 0 := by
    intro h0
    have h1 := (h (-(δ * r)) 1 (by
      rw [← h0, hpdef, smul_smul, neg_smul, one_smul]
      abel)).2
    exact one_ne_zero h1
  obtain ⟨s, hs, hq⟩ := normalize _ hq0
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  refine ⟨p, (s : ℂ) • (y - δ • p), r, -((s : ℂ) * δ * r), s, (r : ℂ)⁻¹, δ, hp, hq, ?_, hpdef,
    ?_, ?_, ?_⟩
  · have h1 : ip p (y - δ • p) = 0 := by
      show star p ⬝ᵥ (y - δ • p) = 0
      rw [dotProduct_sub, dotProduct_smul]
      have h2 : star p ⬝ᵥ p = 1 := hp
      have h3 : star p ⬝ᵥ y = δ := hδ.symm
      rw [h2, h3, smul_eq_mul, mul_one, sub_self]
    rw [ip_smul_right, h1, mul_zero]
  · rw [hpdef, smul_sub, smul_smul, smul_smul, neg_smul]
    abel
  · rw [hpdef, smul_smul, inv_mul_cancel₀ hr', one_smul]
  · rw [smul_smul, inv_mul_cancel₀ hs', one_smul]
    abel

/-! ## 2. The two planes -/

/-- The choice of the plane, with both cases of the paper proof. `x, y` are used for the flag of
`f`, `z, z'` for the flag of `g`; all four span the same plane. -/
theorem plane_vectors {k : ℕ} (f g : Mat k k) (hf : fᴴ * f = 1) (hg : gᴴ * g = 1)
    (L : (Fin k → ℂ) →ₗ[ℂ] (Fin k → ℂ)) (i j : Fin k) (hij : i < j) :
    ∃ x y z z' : Fin k → ℂ, Ind x y ∧ Ind z z' ∧
      ((z = y ∧ z' = x) ∨ (z = x ∧ z' = y)) ∧
      x ∈ low f (i.val + 1) ∧ y ∈ low f (j.val + 1) ∧ L z ∈ high g j.val ∧ L z' ∈ high g i.val := by
  have hij' : i.val < j.val := Fin.lt_def.1 hij
  obtain ⟨x, hx0, hx1, hx2⟩ := cross_low f g hf hg L i
  obtain ⟨y, hy0, hy1, hy2⟩ := cross_low f g hf hg L j
  by_cases h : Ind x y
  · exact ⟨x, y, y, x, h, h.symm, Or.inl ⟨rfl, rfl⟩, hx1, hy1, hy2, hx2⟩
  have hLx : L x ∈ high g j.val := by
    unfold Ind at h
    push Not at h
    obtain ⟨a, b, hab, hne⟩ := h
    have ha : a ≠ 0 := by
      intro ha
      rw [ha, zero_smul, zero_add] at hab
      rcases smul_eq_zero.1 hab with h1 | h1
      · exact hne ha h1
      · exact hy0 h1
    have h1 : x = (-(a⁻¹ * b)) • y := by
      have h2 : a⁻¹ • (a • x + b • y) = 0 := by rw [hab, smul_zero]
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul] at h2
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left h2
    rw [h1, map_smul]
    exact Submodule.smul_mem _ _ hy2
  have hcard : Fintype.card ((Finset.Ioi j : Finset (Fin k)) ⊕ (Finset.Iio i : Finset (Fin k)) ⊕ Unit) <
      Module.finrank ℂ (Fin k → ℂ) := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Fintype.card_unit,
      Fin.card_Ioi, Fin.card_Iio, Module.finrank_fin_fun]
    have := j.2
    omega
  obtain ⟨w, hw0, hw⟩ := sp_exists_ne_zero (fun t :
    (Finset.Ioi j : Finset (Fin k)) ⊕ (Finset.Iio i : Finset (Fin k)) ⊕ Unit =>
      match t with
      | Sum.inl a => spCoord f a.1
      | Sum.inr (Sum.inl a) => spCoord g a.1 ∘ₗ L
      | Sum.inr (Sum.inr _) => ipL x) hcard
  have hw1 : w ∈ low f (j.val + 1) := (mem_low_coord f hf _ _).2 fun a ha =>
    hw (Sum.inl ⟨a, Finset.mem_Ioi.2 (Fin.lt_def.2 ha)⟩)
  have hw2 : L w ∈ high g i.val := (mem_high_coord g hg _ _).2 fun a ha =>
    hw (Sum.inr (Sum.inl ⟨a, Finset.mem_Iio.2 (Fin.lt_def.2 ha)⟩))
  have hw3 : ip x w = 0 := hw (Sum.inr (Sum.inr ()))
  have hind : Ind x w := by
    intro a b hab
    have h1 : ip x (a • x + b • w) = 0 := by
      rw [hab]
      exact dotProduct_zero _
    have h2 : ip x (a • x + b • w) = a * ip x x + b * ip x w := by
      show star x ⬝ᵥ (a • x + b • w) = _
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
      rfl
    rw [h2, hw3, mul_zero, add_zero] at h1
    have hxx : ip x x ≠ 0 := by
      intro h3
      have h4 : 0 < (star x ⬝ᵥ x).re := sp_dot_pos x hx0
      have h5 : star x ⬝ᵥ x = 0 := h3
      rw [h5, Complex.zero_re] at h4
      exact lt_irrefl _ h4
    have ha : a = 0 := (mul_eq_zero.1 h1).resolve_right hxx
    rw [ha, zero_smul, zero_add] at hab
    exact ⟨ha, (smul_eq_zero.1 hab).resolve_right hw0⟩
  exact ⟨x, w, x, w, hind, hind, Or.inr ⟨rfl, rfl⟩, hx1, hw1, hLx, hw2⟩

/-- All vectors of the three-dimensional step. -/
theorem triple_vectors {k : ℕ} (f g : Mat k k) (hf : fᴴ * f = 1) (hg : gᴴ * g = 1)
    (c : Fin k → ℝ) (hpos : ∀ i, 0 < c i) (i j l : Fin k) (hij : i < j) (hjl : j < l) :
    ∃ (a₀ a₁ v b₀ b₁ e : Fin k → ℂ) (ρ : ℝ) (z₀ z₁ : Fin 3 → ℂ), ρ ≠ 0 ∧
      (ip a₀ a₀ = 1 ∧ ip a₁ a₁ = 1 ∧ ip v v = 1 ∧ ip a₀ a₁ = 0 ∧ ip a₀ v = 0 ∧ ip a₁ v = 0) ∧
      (ip b₀ b₀ = 1 ∧ ip b₁ b₁ = 1 ∧ ip e e = 1 ∧ ip b₀ b₁ = 0 ∧ ip b₀ e = 0 ∧ ip b₁ e = 0) ∧
      (a₀ ∈ low f (i.val + 1) ∧ a₁ ∈ low f (j.val + 1) ∧ v ∈ high f l.val) ∧
      (b₀ ∈ high g i.val ∧ b₁ ∈ high g j.val ∧ e ∈ low g (l.val + 1)) ∧
      lkD c *ᵥ v = (ρ : ℂ) • e ∧
      lkD c *ᵥ a₀ = z₀ 0 • b₀ + z₀ 1 • b₁ + z₀ 2 • e ∧
      lkD c *ᵥ a₁ = z₁ 0 • b₀ + z₁ 1 • b₁ + z₁ 2 • e := by
  have hij' : i.val < j.val := Fin.lt_def.1 hij
  have hjl' : j.val < l.val := Fin.lt_def.1 hjl
  obtain ⟨v₀, hv0, hv1, hv2⟩ := cross_high f g hf hg (lkD c).mulVecLin l
  have hv2' : lkD c *ᵥ v₀ ∈ low g (l.val + 1) := hv2
  obtain ⟨r, hr, hv⟩ := normalize v₀ hv0
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  obtain ⟨v, hvdef⟩ : ∃ v, v = (r : ℂ) • v₀ := ⟨_, rfl⟩
  rw [← hvdef] at hv
  have hvne : v ≠ 0 := by
    rw [hvdef]
    exact smul_ne_zero hr' hv0
  have hvhigh : v ∈ high f l.val := by
    rw [hvdef]
    exact Submodule.smul_mem _ _ hv1
  have hCv : lkD c *ᵥ v ∈ low g (l.val + 1) := by
    rw [hvdef, mulVec_smul]
    exact Submodule.smul_mem _ _ hv2'
  obtain ⟨e, ρ, s, hρ, he, hve, hes⟩ := image_unit c hpos v hvne
  have helow : e ∈ low g (l.val + 1) := by
    rw [hes]
    exact Submodule.smul_mem _ _ hCv
  obtain ⟨x, y, z, z', hxy, hzz, hcase, hx, hy, hLz, hLz'⟩ :=
    plane_vectors f g hf hg (cut c e) i j hij
  have hvlow : ∀ w ∈ low f (j.val + 1), ip v w = 0 := fun w hw =>
    ip_symm_zero ((mem_high_iff f hf _ v).1 hvhigh w (low_mono f hjl' hw))
  have hx' : x ∈ low f (j.val + 1) := low_mono f (by omega) hx
  have hzl : z ∈ low f (j.val + 1) ∧ z' ∈ low f (j.val + 1) := by
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact ⟨hy, hx'⟩
    · exact ⟨hx', hy⟩
  have hLind : Ind (cut c e z) (cut c e z') := by
    intro a b hab
    rw [← map_smul, ← map_smul, ← map_add] at hab
    exact hzz a b (cut_ne_zero c hpos v e _ ρ hρ hv hve (hvlow _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ hzl.1) (Submodule.smul_mem _ _ hzl.2))) hab)
  obtain ⟨a₀, a₁, r1, α1, β1, γ1, δ1, h00, h11, h01, ha0, ha1, -, -⟩ := gs_two x y hxy
  obtain ⟨b₁, b₀, r2, α2, β2, γ2, δ2, g11, g00, g10, hb1, hb0, hzb, hzb'⟩ := gs_two _ _ hLind
  have ha0l : a₀ ∈ low f (i.val + 1) := by
    rw [ha0]
    exact Submodule.smul_mem _ _ hx
  have ha1l : a₁ ∈ low f (j.val + 1) := by
    rw [ha1]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx') (Submodule.smul_mem _ _ hy)
  have hb1h : b₁ ∈ high g j.val := by
    rw [hb1]
    exact Submodule.smul_mem _ _ hLz
  have hb0h : b₀ ∈ high g i.val := by
    rw [hb0]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (high_anti g hij'.le hLz))
      (Submodule.smul_mem _ _ hLz')
  have heb1 : ip e b₁ = 0 := by rw [hb1, ip_smul_right, ip_cut c e _ he, mul_zero]
  have heb0 : ip e b₀ = 0 := by
    rw [hb0, ← map_smul, ← map_smul, ← map_add]
    exact ip_cut c e _ he
  have hspan : ∀ s t : ℂ, ∃ m n : ℂ, cut c e (s • x + t • y) = m • b₀ + n • b₁ := by
    have hzspan : ∀ s t : ℂ, ∃ m n : ℂ, cut c e (s • z + t • z') = m • b₀ + n • b₁ := by
      intro s t
      refine ⟨t * β2⁻¹, s * γ2 + t * δ2, ?_⟩
      rw [map_add, map_smul, map_smul]
      conv_lhs => rw [hzb, hzb']
      rw [smul_add, smul_smul, smul_smul, smul_smul, add_smul]
      abel
    intro s t
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨m, n, h⟩ := hzspan t s
      refine ⟨m, n, ?_⟩
      rw [← h, h1, h2, add_comm]
    · obtain ⟨m, n, h⟩ := hzspan s t
      refine ⟨m, n, ?_⟩
      rw [← h, h1, h2]
  have hform : ∀ s t : ℂ, ∃ q : Fin 3 → ℂ,
      lkD c *ᵥ (s • x + t • y) = q 0 • b₀ + q 1 • b₁ + q 2 • e := by
    intro s t
    obtain ⟨m, n, h⟩ := hspan s t
    refine ⟨![m, n, ip e (lkD c *ᵥ (s • x + t • y))], ?_⟩
    show _ = m • b₀ + n • b₁ + ip e (lkD c *ᵥ (s • x + t • y)) • e
    rw [← h, cut_apply, sub_add_cancel]
  obtain ⟨q0, hq0⟩ := hform r1 0
  rw [zero_smul, add_zero, ← ha0] at hq0
  obtain ⟨q1, hq1⟩ := hform α1 β1
  rw [← ha1] at hq1
  exact ⟨a₀, a₁, v, b₀, b₁, e, ρ, q0, q1, hρ,
    ⟨h00, h11, hv, h01, ip_symm_zero (hvlow _ (low_mono f (by omega) ha0l)),
      ip_symm_zero (hvlow _ ha1l)⟩,
    ⟨g00, g11, he, ip_symm_zero g10, ip_symm_zero heb0, ip_symm_zero heb1⟩,
    ⟨ha0l, ha1l, hvhigh⟩, ⟨hb0h, hb1h, helow⟩, hve, hq0, hq1⟩

theorem ortho_three {k : ℕ} (x y z : Fin k → ℂ)
    (h : ip x x = 1 ∧ ip y y = 1 ∧ ip z z = 1 ∧ ip x y = 0 ∧ ip x z = 0 ∧ ip y z = 0) :
    (colsOf ![x, y, z])ᴴ * colsOf ![x, y, z] = 1 := by
  obtain ⟨hxx, hyy, hzz, hxy, hxz, hyz⟩ := h
  refine colsOf_iso _ fun p q => ?_
  fin_cases p <;> fin_cases q
  · exact hxx
  · exact hxy
  · exact hxz
  · exact ip_symm_zero hxy
  · exact hyy
  · exact hyz
  · exact ip_symm_zero hxz
  · exact ip_symm_zero hyz
  · exact hzz

/-! ## 3. Principal submatrices -/

theorem inj_pair {n : ℕ} (a b : Fin n) (h : a ≠ b) : Function.Injective ![a, b] := by
  intro p q hpq
  fin_cases p <;> fin_cases q
  · rfl
  · exact absurd hpq h
  · exact absurd hpq.symm h
  · rfl

theorem sub_form {n m : ℕ} (M : Mat n n) (ι : Fin m → Fin n) (hι : Function.Injective ι)
    (x : Fin m → ℂ) : ∃ y : Fin n → ℂ, star y ⬝ᵥ y = star x ⬝ᵥ x ∧
      star x ⬝ᵥ (M.submatrix ι ι *ᵥ x) = star y ⬝ᵥ (M *ᵥ y) := by
  obtain ⟨J, hJ⟩ : ∃ J : Mat n m, J = (1 : Mat n n).submatrix id ι := ⟨_, rfl⟩
  have hJJ : Jᴴ * J = 1 := by
    rw [hJ]
    exact lk_isom_sub (1 : Mat n n) (by rw [conjTranspose_one, Matrix.one_mul]) ι hι
  have hM : Jᴴ * M * J = M.submatrix ι ι := by
    have h : ((1 : Mat n n).submatrix id ι)ᴴ * M * (1 : Mat n n).submatrix id ι =
        ((1 : Mat n n)ᴴ * M * 1).submatrix ι ι := by
      ext a b
      rfl
    rw [hJ, h, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  exact ⟨J *ᵥ x, sp_isometry J hJJ x, by rw [← hM, sp_compress]⟩

theorem trace_sub_mul {n : ℕ} (G T : Mat n n) (a b : Fin n) :
    (G.submatrix ![a, b] ![a, b] * T.submatrix ![a, b] ![a, b]).trace =
      G a a * T a a + G a b * T b a + (G b a * T a b + G b b * T b b) := by
  rw [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  rfl

/-! ## 4. The bound -/

theorem psum_ppm {k : ℕ} (i j l : Fin k) (r : ℕ) :
    (∑ a : Fin k, if a.val < r then ((if a = i then (1 : ℝ) else 0) + (if a = j then 1 else 0) -
      if a = l then 1 else 0) else 0) =
      (if i.val < r then 1 else 0) + (if j.val < r then 1 else 0) - if l.val < r then 1 else 0 := by
  rw [← psum_single i r, ← psum_single j r, ← psum_single l r, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : a.val < r
  · simp only [if_pos h]
  · simp only [if_neg h, sub_zero, add_zero]

/-- The upper bounds for the partial traces of `T` against the flag of `g`. -/
theorem ppm_upper {k : ℕ} (g : Mat k k) (hg : gᴴ * g = 1) (b₀ b₁ e : Fin k → ℂ) (i j l : Fin k)
    (hij : i < j) (hjl : j < l) (hE : (colsOf ![b₀, b₁, e])ᴴ * colsOf ![b₀, b₁, e] = 1)
    (hb0 : b₀ ∈ high g i.val) (hb1 : b₁ ∈ high g j.val) (he : e ∈ low g (l.val + 1))
    (T : Mat 3 3) (hT : T.IsHermitian) (htr : T.trace.re = 1)
    (hT1 : ∀ x, (star x ⬝ᵥ (T *ᵥ x)).re ≤ (star x ⬝ᵥ x).re) (hT22 : (T 2 2).re ≤ 0) (r : ℕ) :
    (gram g r (colsOf ![b₀, b₁, e]) * T).trace.re ≤
      (if i.val < r then 1 else 0) + (if j.val < r then 1 else 0) - if l.val < r then 1 else 0 := by
  have hij' : i.val < j.val := Fin.lt_def.1 hij
  have hjl' : j.val < l.val := Fin.lt_def.1 hjl
  have hh0 := fun h : r ≤ i.val =>
    gram_high g hg r (colsOf ![b₀, b₁, e]) 0 (high_anti g h hb0)
  have hh1 := fun h : r ≤ j.val =>
    gram_high g hg r (colsOf ![b₀, b₁, e]) 1 (high_anti g h hb1)
  have hl2 := fun h : l.val + 1 ≤ r =>
    gram_low g hg r (colsOf ![b₀, b₁, e]) hE 2 (low_mono g h he)
  have hGh := gram_herm g r (colsOf ![b₀, b₁, e])
  have hGf := gram_form g hg r _ hE
  have hGd := gram_diag g hg r _ hE 2
  obtain ⟨G, hG⟩ : ∃ G, G = gram g r (colsOf ![b₀, b₁, e]) := ⟨_, rfl⟩
  rw [← hG] at hh0 hh1 hl2 hGh hGf hGd ⊢
  have hex : (G * T).trace = G 0 0 * T 0 0 + G 0 1 * T 1 0 + G 0 2 * T 2 0 +
      (G 1 0 * T 0 1 + G 1 1 * T 1 1 + G 1 2 * T 2 1) +
      (G 2 0 * T 0 2 + G 2 1 * T 1 2 + G 2 2 * T 2 2) := by
    rw [Matrix.trace_fin_three, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  have hTs : ∀ a b : Fin 3, a ≠ b → ∀ x,
      (star x ⬝ᵥ (T.submatrix ![a, b] ![a, b] *ᵥ x)).re ≤ (star x ⬝ᵥ x).re := by
    intro a b hab x
    obtain ⟨y, h1, h2⟩ := sub_form T ![a, b] (inj_pair a b hab) x
    rw [h2, ← h1]
    exact hT1 y
  have hGs : ∀ a b : Fin 3, a ≠ b → ∀ x,
      0 ≤ (star x ⬝ᵥ (G.submatrix ![a, b] ![a, b] *ᵥ x)).re ∧
        (star x ⬝ᵥ (G.submatrix ![a, b] ![a, b] *ᵥ x)).re ≤ (star x ⬝ᵥ x).re := by
    intro a b hab x
    obtain ⟨y, h1, h2⟩ := sub_form G ![a, b] (inj_pair a b hab) x
    rw [h2, ← h1]
    exact hGf y
  rcases lt_or_ge i.val r with hi | hi
  swap
  · -- `r ≤ i`: only the entry at `e` survives
    have h0 := hh0 hi
    have h1 := hh1 (by omega)
    rw [if_neg (not_lt.2 hi), if_neg (by omega), if_neg (by omega), hex, (h0 0).1, (h0 1).1,
      (h0 1).2, (h0 2).1, (h0 2).2, (h1 1).1, (h1 2).1, (h1 2).2]
    simp only [zero_mul, zero_add, add_zero, sub_zero]
    rw [re_mul_herm _ hGh]
    exact mul_nonpos_of_nonneg_of_nonpos hGd.1 hT22
  rcases lt_or_ge j.val r with hj | hj
  swap
  · -- `i < r ≤ j`: the column `b₁` drops out
    have h1 := hh1 hj
    have hred : (G * T).trace =
        (G.submatrix ![0, 2] ![0, 2] * T.submatrix ![0, 2] ![0, 2]).trace := by
      rw [trace_sub_mul, hex, (h1 0).1, (h1 0).2, (h1 1).1, (h1 2).1, (h1 2).2]
      ring
    have hTh : (T.submatrix ![0, 2] ![0, 2]).IsHermitian := hT.submatrix _
    have h := trace_le_count _ _ hTh (fun x => (hGs 0 2 (by decide) x).1)
      (fun x => (hGs 0 2 (by decide) x).2) (hTs 0 2 (by decide)) 1 (by norm_num) fun a ha =>
        last_eig_nonpos _ hTh 1 hT22 a (by omega)
    rw [if_pos hi, if_neg (not_lt.2 hj), if_neg (by omega), hred]
    rw [Nat.cast_one] at h
    linarith
  rcases lt_or_ge l.val r with hl | hl
  swap
  · -- `j < r ≤ l`: at most two positive eigenvalues
    have h := trace_le_count G T hT (fun x => (hGf x).1) (fun x => (hGf x).2) hT1 2 (by norm_num)
      fun a ha => last_eig_nonpos T hT 2 hT22 a (by omega)
    rw [if_pos hi, if_pos hj, if_neg (not_lt.2 hl)]
    rw [Nat.cast_ofNat] at h
    linarith
  · -- `l < r`: subtract from the full trace
    have h2 := hl2 hl
    have hTh : (T.submatrix ![0, 1] ![0, 1]).IsHermitian := hT.submatrix _
    have htr3 : (T 0 0).re + (T 1 1).re + (T 2 2).re = 1 := by
      rw [← htr, Matrix.trace_fin_three, Complex.add_re, Complex.add_re]
    have htr2 : (T.submatrix ![0, 1] ![0, 1]).trace.re = (T 0 0).re + (T 1 1).re := by
      rw [Matrix.trace_fin_two, Complex.add_re]
      rfl
    have heig : ∀ a : Fin 2, 0 ≤ (eigs _ hTh).getD a.val 0 := by
      have h3 := sp_trace_eq_eigs _ hTh
      rw [Finset.sum_range_succ, Finset.sum_range_one, htr2] at h3
      have h4 : ∀ a : Fin 2, (eigs _ hTh).getD a.val 0 ≤ 1 := fun a =>
        eig_top_le _ hTh 1 (fun x => by rw [one_mul]; exact hTs 0 1 (by decide) x) a
      have h5 : (eigs _ hTh).getD 0 0 ≤ 1 := h4 0
      have h6 : (eigs _ hTh).getD 1 0 ≤ 1 := h4 1
      intro a
      fin_cases a
      · show 0 ≤ (eigs _ hTh).getD 0 0
        linarith
      · show 0 ≤ (eigs _ hTh).getD 1 0
        linarith
    have hT0 : ∀ x, 0 ≤ (star x ⬝ᵥ (T.submatrix ![0, 1] ![0, 1] *ᵥ x)).re := by
      intro x
      have h3 := form_ge_of_eigs _ hTh 0 heig x
      rwa [zero_mul] at h3
    have hnn := trace_mul_nonneg (1 - G.submatrix ![0, 1] ![0, 1]) _ hTh (fun x => by
      rw [Matrix.sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re]
      linarith [(hGs 0 1 (by decide) x).2]) hT0
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, htr2] at hnn
    have hred : (G * T).trace =
        (G.submatrix ![0, 1] ![0, 1] * T.submatrix ![0, 1] ![0, 1]).trace + T 2 2 := by
      rw [trace_sub_mul, hex, (h2 0).1, (h2 0).2, (h2 1).1, (h2 1).2, (h2 2).1,
        Matrix.one_apply_ne (by decide), Matrix.one_apply_ne (by decide),
        Matrix.one_apply_ne (by decide), Matrix.one_apply_ne (by decide), Matrix.one_apply_eq]
      ring
    rw [if_pos hi, if_pos hj, if_pos hl, hred, Complex.add_re]
    linarith

theorem ppm_bound_pos (hC : PrincipalCertP) {d k : ℕ} (A : Mat d d) (X Y : Mat d k)
    (c : Fin k → ℝ) (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian)
    (hY : (Yᴴ * A * Y).IsHermitian) (hP : Principal X Y c) (hpos : ∀ i, 0 < c i)
    (i j l : Fin k) (hij : i < j) (hjl : j < l) :
    ∑ a, ((if a = i then (1 : ℝ) else 0) + (if a = j then 1 else 0) - if a = l then 1 else 0) *
      change hX hY a ≤ Rm A hA c 3 := by
  obtain ⟨f, η, hη, hηe, hf, -, hfd⟩ := sp_diag _ hX
  obtain ⟨g, κ, hκ, hκe, hg, -, hgd⟩ := sp_diag _ hY
  obtain ⟨a₀, a₁, v, b₀, b₁, e, ρ, z₀, z₁, hρ, hBo, hEo, ⟨ha0, ha1, hv⟩, ⟨hb0, hb1, he⟩, hCv,
    hC0, hC1⟩ := triple_vectors f g hf hg c hpos i j l hij hjl
  have hij' : i.val < j.val := Fin.lt_def.1 hij
  have hjl' : j.val < l.val := Fin.lt_def.1 hjl
  have hl := l.2
  have hB := ortho_three a₀ a₁ v hBo
  have hE := ortho_three b₀ b₁ e hEo
  have hZ : lkD c * colsOf ![a₀, a₁, v] =
      colsOf ![b₀, b₁, e] * Matrix.of fun q p => ![z₀ q, z₁ q, ![0, 0, (ρ : ℂ)] q] p := by
    refine colsOf_factor c _ _ _ fun p => ?_
    rw [Fin.sum_univ_three]
    fin_cases p
    · exact hC0
    · exact hC1
    · show lkD c *ᵥ v = (0 : ℂ) • b₀ + (0 : ℂ) • b₁ + (ρ : ℂ) • e
      rw [zero_smul, zero_smul, add_zero, zero_add]
      exact hCv
  refine engine_bound hC (by omega) (by norm_num) A X Y c hA hX hY hP hpos f g η κ hη hκ hηe hκe
    hf hg hfd hgd _ _ hB hE _ hZ 2 _ ?_ ?_ ?_
  · rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _),
      if_pos (Finset.mem_univ _)]
    norm_num
  · intro r _
    have hs0 : sgn (2 : Fin 3) 0 = 1 := if_neg (by decide)
    have hs1 : sgn (2 : Fin 3) 1 = 1 := if_neg (by decide)
    have hs2 : sgn (2 : Fin 3) 2 = -1 := if_pos rfl
    rw [psum_ppm, Fin.sum_univ_three, hs0, hs1, hs2]
    have h0 := gram_diag f hf r _ hB 0
    have h1 := gram_diag f hf r _ hB 1
    have h2 := gram_diag f hf r _ hB 2
    have hv' : r ≤ l.val → (gram f r (colsOf ![a₀, a₁, v]) 2 2).re = 0 := fun h => by
      rw [(gram_high f hf r (colsOf ![a₀, a₁, v]) 2 (high_anti f h hv) 2).1, Complex.zero_re]
    have h0' : i.val < r → (gram f r (colsOf ![a₀, a₁, v]) 0 0).re = 1 := fun h => by
      rw [(gram_low f hf r (colsOf ![a₀, a₁, v]) hB 0 (low_mono f h ha0) 0).1, Matrix.one_apply_eq,
        Complex.one_re]
    have h1' : j.val < r → (gram f r (colsOf ![a₀, a₁, v]) 1 1).re = 1 := fun h => by
      rw [(gram_low f hf r (colsOf ![a₀, a₁, v]) hB 1 (low_mono f h ha1) 1).1, Matrix.one_apply_eq,
        Complex.one_re]
    rcases lt_or_ge i.val r with hi | hi
    · rcases lt_or_ge j.val r with hj | hj
      · rcases lt_or_ge l.val r with hlr | hlr
        · rw [if_pos hi, if_pos hj, if_pos hlr, h0' hi, h1' hj]
          linarith [h2.2]
        · rw [if_pos hi, if_pos hj, if_neg (not_lt.2 hlr), h0' hi, h1' hj, hv' hlr]
          norm_num
      · rw [if_pos hi, if_neg (not_lt.2 hj), if_neg (by omega), h0' hi, hv' (by omega)]
        linarith [h1.1]
    · rw [if_neg (not_lt.2 hi), if_neg (by omega), if_neg (by omega), hv' (by omega)]
      linarith [h0.1, h1.1]
  · intro T hT r _
    rw [psum_ppm]
    refine ppm_upper g hg b₀ b₁ e i j l hij hjl hE hb0 hb1 he T hT.herm ?_ hT.le_one
      (hT.neg 2 ρ hρ hCv) r
    rw [hT.tr]
    norm_num

theorem sum_ppm {k : ℕ} (i j l : Fin k) (x : Fin k → ℝ) :
    ∑ a, ((if a = i then (1 : ℝ) else 0) + (if a = j then 1 else 0) - if a = l then 1 else 0) *
      x a = x i + x j - x l := by
  simp only [sub_mul, add_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _),
    if_pos (Finset.mem_univ _)]

/-- **Two changes of one sign, then one of the other**, with no remaining hypothesis. -/
theorem ppm_bound {d k : ℕ} (A : Mat d d) (X Y : Mat d k) (hA : A.IsHermitian)
    (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Isometry X) (hYY : Isometry Y)
    (i j l : Fin k) (hij : i < j) (hjl : j < l) :
    change hX hY i + change hX hY j - change hX hY l ≤ rhs hA hM 3 := by
  have h3 : 3 ≤ k := by
    have h1 := l.2
    have h2 := Fin.lt_def.1 hij
    have h4 := Fin.lt_def.1 hjl
    omega
  have hup := transfer_pos h3 (fun a => (if a = i then (1 : ℝ) else 0) + (if a = j then 1 else 0) -
      if a = l then 1 else 0) (by
        intro d A X Y c hA hX hY hM _ hP hc
        rw [rhs_eq_Rm A X Y c hA hP hM _ h3]
        exact ppm_bound_pos principalCertP_proved A X Y c hA hX hY hP hc i j l hij hjl)
    A X Y hA hX hY hM hXX hYY
  beta_reduce at hup
  rw [sum_ppm] at hup
  exact hup

end

end OMA.S_g_knyazev_argentati_sine.Endpoint.Three

#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.triple_vectors
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.ppm_upper
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.ppm_bound
