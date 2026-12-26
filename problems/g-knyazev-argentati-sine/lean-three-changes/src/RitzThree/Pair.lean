import RitzThree.Engine

/-!
Module 2: two changes of opposite sign. The certificate is the hypothesis `PrincipalCertP`.
-/

namespace OMA.S_g_knyazev_argentati_sine.Endpoint.Three

open Matrix OMA.S_g_knyazev_argentati_sine.K3

noncomputable section

/-! ## 1. Families of columns -/

/-- The matrix with columns `F p`. -/
def colsOf {k n : ℕ} (F : Fin n → Fin k → ℂ) : Mat k n := Matrix.of fun s p => F p s

theorem colsOf_iso {k n : ℕ} (F : Fin n → Fin k → ℂ)
    (h : ∀ p q, ip (F p) (F q) = if p = q then 1 else 0) : (colsOf F)ᴴ * colsOf F = 1 := by
  ext p q
  rw [Matrix.one_apply]
  exact h p q

theorem colsOf_factor {k n : ℕ} (c : Fin k → ℝ) (F G : Fin n → Fin k → ℂ) (Z : Mat n n)
    (h : ∀ p, lkD c *ᵥ F p = ∑ q, Z q p • G q) : lkD c * colsOf F = colsOf G * Z := by
  ext s p
  have h1 := congrFun (h p) s
  rw [Finset.sum_apply] at h1
  show (lkD c *ᵥ F p) s = ∑ q, G q s * Z q p
  rw [h1]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The unit vector in the direction of `C v`. -/
theorem image_unit {k : ℕ} (c : Fin k → ℝ) (hpos : ∀ i, 0 < c i) (v : Fin k → ℂ) (hv : v ≠ 0) :
    ∃ (e : Fin k → ℂ) (ρ s : ℝ), ρ ≠ 0 ∧ ip e e = 1 ∧ lkD c *ᵥ v = (ρ : ℂ) • e ∧
      e = (s : ℂ) • (lkD c *ᵥ v) := by
  obtain ⟨s, hs, h1⟩ := normalize (lkD c *ᵥ v) fun h => hv (diag_inj c hpos v h)
  refine ⟨(s : ℂ) • (lkD c *ᵥ v), s⁻¹, s, inv_ne_zero hs.ne', h1, ?_, rfl⟩
  rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hs.ne', Complex.ofReal_one, one_smul]

theorem re_mul_herm {n : ℕ} (G : Mat n n) (hG : G.IsHermitian) (p : Fin n) (z : ℂ) :
    (G p p * z).re = (G p p).re * z.re := by
  have h : (G p p).im = 0 := Complex.conj_eq_iff_im.1 (hG.apply p p)
  rw [Complex.mul_re, h, zero_mul, sub_zero]

/-! ## 2. The vectors -/

theorem pair_vectors {k : ℕ} (f g : Mat k k) (hf : fᴴ * f = 1) (hg : gᴴ * g = 1)
    (c : Fin k → ℝ) (hpos : ∀ i, 0 < c i) (i j : Fin k) (hij : i < j) :
    ∃ (u v e w : Fin k → ℂ) (ρ : ℝ) (α β : ℂ), ρ ≠ 0 ∧
      ip u u = 1 ∧ ip v v = 1 ∧ ip u v = 0 ∧ ip e e = 1 ∧ ip w w = 1 ∧ ip e w = 0 ∧
      u ∈ low f (i.val + 1) ∧ v ∈ high f j.val ∧ e ∈ high g i.val ∧ w ∈ low g (j.val + 1) ∧
      lkD c *ᵥ u = (ρ : ℂ) • e ∧ lkD c *ᵥ v = α • e + β • w := by
  obtain ⟨u₀, hu0, hu1, hu2⟩ := cross_low f g hf hg (lkD c).mulVecLin i
  have hu2' : lkD c *ᵥ u₀ ∈ high g i.val := hu2
  obtain ⟨r, hr, hu⟩ := normalize u₀ hu0
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  obtain ⟨u, hudef⟩ : ∃ u, u = (r : ℂ) • u₀ := ⟨_, rfl⟩
  rw [← hudef] at hu
  have hune : u ≠ 0 := by
    rw [hudef]
    exact smul_ne_zero hr' hu0
  have hulow : u ∈ low f (i.val + 1) := by
    rw [hudef]
    exact Submodule.smul_mem _ _ hu1
  have hCu : lkD c *ᵥ u ∈ high g i.val := by
    rw [hudef, mulVec_smul]
    exact Submodule.smul_mem _ _ hu2'
  obtain ⟨e, ρ, s, hρ, he, hue, hes⟩ := image_unit c hpos u hune
  have hehigh : e ∈ high g i.val := by
    rw [hes]
    exact Submodule.smul_mem _ _ hCu
  obtain ⟨v₀, hv0, hv1, hv2⟩ := cross_high f g hf hg (cut c e) j
  have huv0 : ip u v₀ = 0 :=
    (mem_high_iff f hf _ v₀).1 hv1 u (low_mono f (Nat.succ_le_of_lt (Fin.lt_def.1 hij)) hulow)
  have hw0 : cut c e v₀ ≠ 0 := fun h => hv0 (cut_ne_zero c hpos u e v₀ ρ hρ hu hue huv0 h)
  obtain ⟨t, ht, hv⟩ := normalize v₀ hv0
  obtain ⟨t', ht', hw⟩ := normalize _ hw0
  have ht'' : (t' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht'.ne'
  refine ⟨u, (t : ℂ) • v₀, e, (t' : ℂ) • cut c e v₀, ρ, (t : ℂ) * ip e (lkD c *ᵥ v₀),
    (t : ℂ) * (t' : ℂ)⁻¹, hρ, hu, hv, ?_, he, hw, ?_, hulow, Submodule.smul_mem _ _ hv1, hehigh,
    Submodule.smul_mem _ _ hv2, hue, ?_⟩
  · rw [ip_smul_right, huv0, mul_zero]
  · rw [ip_smul_right, ip_cut c e v₀ he, mul_zero]
  · rw [mulVec_smul, smul_smul, mul_assoc, inv_mul_cancel₀ ht'', mul_one, cut_apply, smul_sub,
      smul_smul]
    abel

/-! ## 3. The bound -/

theorem pair_bound_pos (hC : PrincipalCertP) {d k : ℕ} (A : Mat d d) (X Y : Mat d k)
    (c : Fin k → ℝ) (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian)
    (hY : (Yᴴ * A * Y).IsHermitian) (hP : Principal X Y c) (hpos : ∀ i, 0 < c i)
    (i j : Fin k) (hij : i < j) :
    ∑ a, ((if a = i then (1 : ℝ) else 0) - if a = j then 1 else 0) * change hX hY a ≤
      Rm A hA c 2 := by
  obtain ⟨f, η, hη, hηe, hf, -, hfd⟩ := sp_diag _ hX
  obtain ⟨g, κ, hκ, hκe, hg, -, hgd⟩ := sp_diag _ hY
  obtain ⟨u, v, e, w, ρ, α, β, hρ, huu, hvv, huv, hee, hww, hew, hu, hv, he, hw, hCu, hCv⟩ :=
    pair_vectors f g hf hg c hpos i j hij
  have hij' : i.val < j.val := Fin.lt_def.1 hij
  have hj := j.2
  have hB : (colsOf ![u, v])ᴴ * colsOf ![u, v] = 1 := by
    refine colsOf_iso _ fun p q => ?_
    fin_cases p <;> fin_cases q
    · exact huu
    · exact huv
    · exact ip_symm_zero huv
    · exact hvv
  have hE : (colsOf ![e, w])ᴴ * colsOf ![e, w] = 1 := by
    refine colsOf_iso _ fun p q => ?_
    fin_cases p <;> fin_cases q
    · exact hee
    · exact hew
    · exact ip_symm_zero hew
    · exact hww
  have hZ : lkD c * colsOf ![u, v] = colsOf ![e, w] * !![(ρ : ℂ), α; 0, β] := by
    refine colsOf_factor c _ _ _ fun p => ?_
    rw [Fin.sum_univ_two]
    fin_cases p
    · show lkD c *ᵥ u = (ρ : ℂ) • e + (0 : ℂ) • w
      rw [zero_smul, add_zero]
      exact hCu
    · exact hCv
  have hps : ∀ r, (∑ a : Fin k, if a.val < r then
      ((if a = i then (1 : ℝ) else 0) - if a = j then 1 else 0) else 0) =
      (if i.val < r then 1 else 0) - if j.val < r then 1 else 0 := by
    intro r
    rw [← psum_single i r, ← psum_single j r, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : a.val < r
    · simp only [if_pos h]
    · simp only [if_neg h, sub_zero]
  refine engine_bound hC (by omega) le_rfl A X Y c hA hX hY hP hpos f g η κ hη hκ hηe hκe hf hg
    hfd hgd _ _ hB hE _ hZ 1 _ ?_ ?_ ?_
  · rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
      if_pos (Finset.mem_univ _)]
    norm_num
  · intro r _
    have hs0 : sgn (1 : Fin 2) 0 = 1 := if_neg (by decide)
    have hs1 : sgn (1 : Fin 2) 1 = -1 := if_pos rfl
    rw [hps, Fin.sum_univ_two, hs0, hs1]
    have h0 := gram_diag f hf r _ hB 0
    have h1 := gram_diag f hf r _ hB 1
    have hvh : r ≤ j.val → (gram f r (colsOf ![u, v]) 1 1).re = 0 := fun h => by
      rw [(gram_high f hf r (colsOf ![u, v]) 1 (high_anti f h hv) 1).1, Complex.zero_re]
    have hul : i.val < r → (gram f r (colsOf ![u, v]) 0 0).re = 1 := fun h => by
      rw [(gram_low f hf r (colsOf ![u, v]) hB 0 (low_mono f h hu) 0).1, Matrix.one_apply_eq,
        Complex.one_re]
    rcases lt_or_ge i.val r with hi | hi
    · rw [if_pos hi, hul hi]
      rcases lt_or_ge j.val r with hjr | hjr
      · rw [if_pos hjr]
        linarith [h1.2]
      · rw [if_neg (not_lt.2 hjr), hvh hjr]
        norm_num
    · rw [if_neg (not_lt.2 hi), if_neg (by omega), hvh (by omega)]
      linarith [h0.1]
  · intro T hT r _
    have hT00 : 0 ≤ (T 0 0).re := hT.pos 0 0 ρ (by decide) hρ hCu
    have htr : (T 0 0).re + (T 1 1).re = 0 := by
      have h := hT.tr
      rw [Matrix.trace_fin_two, Complex.add_re] at h
      rw [h]
      norm_num
    have hGh := gram_herm g r (colsOf ![e, w])
    have h0 := gram_diag g hg r _ hE 0
    have h1 := gram_diag g hg r _ hE 1
    have hex : (gram g r (colsOf ![e, w]) * T).trace =
        gram g r (colsOf ![e, w]) 0 0 * T 0 0 + gram g r (colsOf ![e, w]) 0 1 * T 1 0 +
          (gram g r (colsOf ![e, w]) 1 0 * T 0 1 + gram g r (colsOf ![e, w]) 1 1 * T 1 1) := by
      rw [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.sum_univ_two]
    rw [hps]
    rcases lt_or_ge i.val r with hi | hi
    · rcases lt_or_ge j.val r with hjr | hjr
      · have h01 := gram_low g hg r (colsOf ![e, w]) hE 1 (low_mono g hjr hw) 0
        have h11 := (gram_low g hg r (colsOf ![e, w]) hE 1 (low_mono g hjr hw) 1).1
        rw [if_pos hi, if_pos hjr, hex, h01.1, h01.2, h11, Matrix.one_apply_ne (by decide),
          Matrix.one_apply_ne (by decide), Matrix.one_apply_eq, zero_mul, zero_mul, add_zero,
          zero_add, one_mul, Complex.add_re, re_mul_herm _ hGh]
        nlinarith [mul_nonneg (sub_nonneg.2 h0.2) hT00]
      · rw [if_pos hi, if_neg (not_lt.2 hjr), sub_zero]
        have h := trace_le_count (gram g r (colsOf ![e, w])) T hT.herm
          (fun x => (gram_form g hg r _ hE x).1) (fun x => (gram_form g hg r _ hE x).2)
          hT.le_one 1 (by norm_num) fun a ha =>
            last_eig_nonpos T hT.herm 1 (by linarith) a (by omega)
        rwa [Nat.cast_one] at h
    · have h00 := gram_high g hg r (colsOf ![e, w]) 0 (high_anti g hi he) 0
      have h10 := gram_high g hg r (colsOf ![e, w]) 0 (high_anti g hi he) 1
      rw [if_neg (not_lt.2 hi), if_neg (by omega), hex, h00.1, h10.1, h10.2, zero_mul, zero_mul,
        zero_mul, zero_add, zero_add, zero_add, re_mul_herm _ hGh]
      nlinarith [mul_nonneg h1.1 (show 0 ≤ -(T 1 1).re by linarith)]

theorem sum_pair {k : ℕ} (i j : Fin k) (x : Fin k → ℝ) :
    ∑ a, ((if a = i then (1 : ℝ) else 0) - if a = j then 1 else 0) * x a = x i - x j := by
  simp only [sub_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
    if_pos (Finset.mem_univ _)]

/-- The pair bound for arbitrary isometries. -/
theorem pair_bound (hC : PrincipalCertP) {d k : ℕ} (A : Mat d d) (X Y : Mat d k)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Isometry X) (hYY : Isometry Y)
    (i j : Fin k) (hij : i ≠ j) : |change hX hY i - change hX hY j| ≤ rhs hA hM 2 := by
  have h2 : 2 ≤ k := by
    have h1 := i.2
    have h2 := j.2
    have h3 : i.val ≠ j.val := fun h => hij (Fin.ext h)
    omega
  have key : ∀ i j : Fin k, i < j → |change hX hY i - change hX hY j| ≤ rhs hA hM 2 := by
    intro i j hlt
    have hup := transfer_pos h2 (fun a => (if a = i then (1 : ℝ) else 0) - if a = j then 1 else 0)
      (by
        intro d A X Y c hA hX hY hM _ hP hc
        rw [rhs_eq_Rm A X Y c hA hP hM _ h2]
        exact pair_bound_pos hC A X Y c hA hX hY hP hc i j hlt) A X Y hA hX hY hM hXX hYY
    have hlo := transfer_pos h2
      (fun a => -((if a = i then (1 : ℝ) else 0) - if a = j then 1 else 0)) (by
        intro d A X Y c hA hX hY hM _ hP hc
        have h := pair_bound_pos hC A Y X c hA hY hX hP.symm hc i j hlt
        rw [rhs_eq_Rm A X Y c hA hP hM _ h2]
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) h
        beta_reduce
        rw [change_swap hX hY]
        ring) A X Y hA hX hY hM hXX hYY
    beta_reduce at hup hlo
    rw [sum_pair] at hup
    simp only [neg_mul, Finset.sum_neg_distrib] at hlo
    rw [sum_pair] at hlo
    exact abs_le.2 ⟨by linarith, hup⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · rw [abs_sub_comm]
    exact key j i h

end

end OMA.S_g_knyazev_argentati_sine.Endpoint.Three

#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.pair_vectors
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.pair_bound_pos
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.pair_bound
