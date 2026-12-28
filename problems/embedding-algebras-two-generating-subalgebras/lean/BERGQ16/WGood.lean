import BERGQ16.Defs

/-! # Good algebras and Lemma 1.3 (left-handed form) -/
namespace BERGQ16.W
open Cardinal
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

/-- `uv - α(u) v - β(v) u ∈ k` for all `u, v`. Same text as `BERGQ16/BERGQ16/Degenerate.lean`. -/
def Degenerate (k A : Type u) [Field k] [Ring A] [Algebra k A] : Prop :=
  ∃ α β : A →ₗ[k] k, ∀ u v : A, ∃ c : k, u * v - α u • v - β v • u = c • (1 : A)

/-- `dim A ≥ 3`, not degenerate, not `F₂³`. -/
def Good (k A : Type u) [Field k] [Ring A] [Algebra k A] : Prop :=
  3 ≤ Module.rank k A ∧ ¬ Degenerate k A ∧ ¬ (Nat.card k = 2 ∧ Nonempty (A ≃ₐ[k] (Fin 3 → k)))

theorem exists_notMem_span_pair (h3 : 3 ≤ Module.rank k A) (x y : A) :
    ∃ v : A, v ∉ Submodule.span k ({x, y} : Set A) := by
  by_contra hc
  push Not at hc
  have h1 : Submodule.span k ({x, y} : Set A) = ⊤ := eq_top_iff.2 fun v _ => hc v
  have h2 : Module.rank k A ≤ 2 := by
    rw [← rank_top (R := k), ← h1]
    refine (rank_span_le _).trans ((Cardinal.mk_insert_le).trans ?_)
    rw [Cardinal.mk_singleton]; norm_num
  have := h3.trans h2
  norm_num at this

/-- If the left multiplication functional is common to all elements, the algebra is degenerate. -/
theorem degenerate_of_common (h3 : 3 ≤ Module.rank k A) (β : A →ₗ[k] k)
    (h : ∀ u : A, ∃ a : k, ∀ v : A, ∃ c : k, v * u - β v • u - a • v = c • (1 : A)) : Degenerate k A := by
  choose a ha using h
  obtain ⟨w, hw⟩ := exists_notMem_span_pair h3 (1 : A) 1
  have hw' : ∀ r c : k, r • w = c • (1 : A) → r = 0 := by
    intro r c hr
    by_contra h0
    apply hw
    have : w = (r⁻¹ * c) • (1 : A) := by rw [mul_smul, ← hr, smul_smul, inv_mul_cancel₀ h0, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  refine ⟨β, { toFun := a, map_add' := fun x y => ?_, map_smul' := fun r x => ?_ }, fun u v => ha v u⟩
  · obtain ⟨c1, h1⟩ := ha x w
    obtain ⟨c2, h2⟩ := ha y w
    obtain ⟨c3, h3⟩ := ha (x + y) w
    have := hw' (a (x + y) - (a x + a y)) (c1 + c2 - c3) (by
      rw [sub_smul, add_smul, sub_smul, add_smul, ← h1, ← h2, ← h3, mul_add, smul_add]; abel)
    exact sub_eq_zero.1 this
  · obtain ⟨c1, h1⟩ := ha x w
    obtain ⟨c3, h3⟩ := ha (r • x) w
    have := hw' (a (r • x) - r * a x) (r * c1 - c3) (by
      rw [sub_smul, sub_smul, mul_smul, mul_smul, ← h1, ← h3, mul_smul_comm, smul_sub, smul_sub,
        smul_comm (β w) r x]; abel)
    simpa using sub_eq_zero.1 this

/-- Three orthogonal idempotents make a copy of `k³`. -/
theorem equiv_of_idem (f g : A) (hf : f * f = f) (hg : g * g = g) (hfg : f * g = 0) (hgf : g * f = 0)
    (hli : LinearIndependent k ![1, f, g]) (hs : ∀ v : A, ∃ a b c : k, v = a • 1 + b • f + c • g) :
    Nonempty (A ≃ₐ[k] (Fin 3 → k)) := by
  let F : (Fin 3 → k) →ₐ[k] A := AlgHom.ofLinearMap
    { toFun := fun x => x 0 • f + x 1 • g + x 2 • (1 - f - g)
      map_add' := fun x y => by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun r x => by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply] }
    (by simp) (fun x y => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, mul_add, add_mul, smul_mul_smul_comm, mul_sub,
        sub_mul, mul_one, one_mul, hf, hg, hfg, hgf]
      simp)
  have hF : ∀ x, F x = x 0 • f + x 1 • g + x 2 • (1 - f - g) := fun _ => rfl
  refine ⟨(AlgEquiv.ofBijective F ⟨?_, fun v => ?_⟩).symm⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    rw [hF] at hx
    have := Fintype.linearIndependent_iff.1 hli ![x 2, x 0 - x 2, x 1 - x 2] (by
      rw [Fin.sum_univ_three]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [← hx, sub_smul, sub_smul, smul_sub, smul_sub]; abel)
    have h0 := this 0
    have h1 := this 1
    have h2 := this 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    rw [h0, sub_zero] at h1 h2
    ext i; fin_cases i <;> simp [h0, h1, h2]
  · obtain ⟨a, b, c, rfl⟩ := hs v
    refine ⟨![a + b, a + c, a], ?_⟩
    rw [hF]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_smul, smul_sub]; abel

/-- An eigenvector `δ = u + μ` of all left multiplications. -/
theorem exists_eigen (h3 : 3 ≤ Module.rank k A) {u δ : A} (hδ : δ ≠ 0)
    (h : ∀ a : A, a * δ ∈ Submodule.span k ({1, u} : Set A)) :
    ∃ (μ : k) (β : A →ₗ[k] k), ∀ v, v * (u + μ • 1) = β v • (u + μ • (1 : A)) := by
  obtain ⟨w, hw⟩ := exists_notMem_span_pair h3 (1 : A) u
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 (by simpa using h 1)
  -- `1` is not in `A δ`
  have hn : ∀ v, v * δ ≠ 1 := fun v hv => hw (by simpa [mul_assoc, hv] using h (w * v))
  have hb : b ≠ 0 := by
    rintro rfl
    have ha : a ≠ 0 := by rintro rfl; exact hδ (by rw [← hab]; simp)
    exact hn (a⁻¹ • 1) (by rw [← hab]; simp [smul_smul, mul_inv_cancel₀ ha])
  have hk : ∀ v, ∃ r : k, v * δ = r • δ := by
    intro v
    obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.1 (h v)
    have e : (v - (d * b⁻¹) • 1) * δ = (c - d * b⁻¹ * a) • 1 := by
      rw [sub_mul, ← hcd, smul_mul_assoc, one_mul, ← hab, smul_add, smul_smul, smul_smul,
        mul_assoc d b⁻¹ b, inv_mul_cancel₀ hb, mul_one, sub_smul]; abel
    by_cases h0 : c - d * b⁻¹ * a = 0
    · refine ⟨d * b⁻¹, ?_⟩
      rw [h0, zero_smul, sub_mul, smul_mul_assoc, one_mul] at e
      exact sub_eq_zero.1 e
    · exact (hn ((c - d * b⁻¹ * a)⁻¹ • (v - (d * b⁻¹) • 1)) (by
        rw [smul_mul_assoc, e, smul_smul, inv_mul_cancel₀ h0, one_smul])).elim
  choose β hβ using hk
  have e : u + (b⁻¹ * a) • (1 : A) = b⁻¹ • δ := by
    rw [← hab, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hb, one_smul, add_comm]
  have inj : ∀ r r' : k, r • δ = r' • δ → r = r' := fun r r' hr => smul_left_injective k hδ hr
  refine ⟨b⁻¹ * a, { toFun := β, map_add' := fun x y => ?_, map_smul' := fun r x => ?_ }, fun v => ?_⟩
  · exact inj _ _ (by rw [← hβ, add_mul, hβ, hβ, add_smul])
  · exact inj _ _ (by rw [← hβ, smul_mul_assoc, hβ, smul_smul]; rfl)
  · change _ = β v • _
    rw [e, mul_smul_comm, hβ, smul_comm]

/-- Lemma 1.3, left-handed. -/
theorem exists_t (hA : Good k A) : ∃ t : A, t ∉ Submodule.span k ({1} : Set A) ∧
    ∀ δ : A, (∀ a : A, a * δ ∈ Submodule.span k ({1, t} : Set A)) → δ = 0 := by
  obtain ⟨h3, hd, hF⟩ := hA
  by_contra hc
  push Not at hc
  have key : ∀ u : A, u ∉ Submodule.span k ({1} : Set A) →
      ∃ (μ : k) (β : A →ₗ[k] k), ∀ v, v * (u + μ • 1) = β v • (u + μ • (1 : A)) := fun u hu => by
    obtain ⟨δ, h, hδ⟩ := hc u hu
    exact exists_eigen h3 hδ h
  have : Nontrivial A := by
    rw [← rank_pos_iff_nontrivial (R := k)]; exact lt_of_lt_of_le (by norm_num) h3
  have li : ∀ u u' : A, u ∉ Submodule.span k ({1} : Set A) → u' ∉ Submodule.span k ({1, u} : Set A) →
      ∀ a b c : k, a • 1 + b • u + c • u' = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
    intro u u' hu hu' a b c h
    have hc0 : c = 0 := by
      by_contra h0
      apply hu'
      rw [Submodule.mem_span_pair]
      refine ⟨-(c⁻¹ * a), -(c⁻¹ * b), ?_⟩
      have : u' = c⁻¹ • (c • u') := by rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
      rw [this, eq_neg_of_add_eq_zero_right h, smul_neg, smul_add, smul_smul, smul_smul, neg_smul, neg_smul]
      abel
    rw [hc0, zero_smul, add_zero] at h
    have hb0 : b = 0 := by
      by_contra h0
      apply hu
      rw [Submodule.mem_span_singleton]
      refine ⟨-(b⁻¹ * a), ?_⟩
      have : u = b⁻¹ • (b • u) := by rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
      rw [this, eq_neg_of_add_eq_zero_right h, smul_neg, smul_smul, neg_smul]
    rw [hb0, zero_smul, add_zero] at h
    exact ⟨(smul_eq_zero.1 h).resolve_right one_ne_zero, hb0, hc0⟩
  by_cases hν : ∀ u u' : A, u ∉ Submodule.span k ({1} : Set A) → u' ∉ Submodule.span k ({1, u} : Set A) →
      ∀ (μ μ' : k) (β β' : A →ₗ[k] k), (∀ v, v * (u + μ • 1) = β v • (u + μ • (1 : A))) →
      (∀ v, v * (u' + μ' • 1) = β' v • (u' + μ' • (1 : A))) → β = β'
  · -- a common functional
    apply hd
    obtain ⟨u₀, hu₀⟩ := exists_notMem_span_pair h3 (1 : A) 1
    rw [Set.pair_eq_singleton] at hu₀
    obtain ⟨μ₀, β₀, h₀⟩ := key u₀ hu₀
    refine degenerate_of_common h3 β₀ fun u => ?_
    by_cases hu : u ∈ Submodule.span k ({1} : Set A)
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
      exact ⟨c, fun v => ⟨-(β₀ v * c), by simp [smul_smul]⟩⟩
    · obtain ⟨μ, β, h⟩ := key u hu
      have hβ : β = β₀ := by
        by_cases hu' : u ∈ Submodule.span k ({1, u₀} : Set A)
        · obtain ⟨w, hw⟩ := exists_notMem_span_pair h3 (1 : A) u₀
          have hw1 : w ∉ Submodule.span k ({1} : Set A) := fun h =>
            hw (Submodule.span_mono (by simp) h)
          have hw2 : w ∉ Submodule.span k ({1, u} : Set A) := fun h => by
            refine hw (Submodule.span_le.2 ?_ h)
            rintro _ (rfl | rfl)
            · exact Submodule.subset_span (by simp)
            · exact hu'
          obtain ⟨μ₁, β₁, h₁⟩ := key w hw1
          rw [hν u w hu hw2 _ _ _ _ h h₁, hν u₀ w hu₀ hw _ _ _ _ h₀ h₁]
        · exact (hν u₀ u hu₀ hu' _ _ _ _ h₀ h).symm
      subst hβ
      refine ⟨-μ, fun v => ⟨β v * μ, ?_⟩⟩
      have := h v
      rw [mul_add, smul_add, mul_smul_comm, mul_one, smul_smul] at this
      rw [neg_smul, sub_neg_eq_add, sub_add_eq_add_sub, this]; abel
  · -- `A = k³`
    push Not at hν
    obtain ⟨u, u', hu, hu', μ, μ', β, β', h, h', hne⟩ := hν
    have hli := li u u' hu hu'
    obtain ⟨μ₃, β₃, h₃⟩ := key (u + u') (fun hc => hu' (by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hc
      exact Submodule.mem_span_pair.2 ⟨c, -1, by rw [hc]; simp⟩))
    set p := u + μ • (1 : A) with hp
    set q := u' + μ' • (1 : A) with hq
    set ν := μ₃ - μ - μ' with hνd
    have h3e : u + u' + μ₃ • (1 : A) = p + q + ν • 1 := by
      rw [hp, hq, hνd, sub_smul, sub_smul]; abel
    rw [h3e] at h₃
    clear_value ν p q
    have lpq : ∀ a b c : k, a • 1 + b • p + c • q = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
      intro a b c hh
      have := hli (a + b * μ + c * μ') b c (by
        rw [← hh, hp, hq, smul_add, smul_add, smul_smul, smul_smul, add_smul, add_smul]; abel)
      obtain ⟨h1, rfl, rfl⟩ := this
      simpa using h1
    have e1 : ∀ v, ν • v = (β₃ v * ν) • (1 : A) + (β₃ v - β v) • p + (β₃ v - β' v) • q := by
      intro v
      have := h₃ v
      rw [mul_add, mul_add, h, h', mul_smul_comm, mul_one, smul_add, smul_add, smul_smul] at this
      rw [sub_smul, sub_smul, ← sub_eq_zero]
      rw [← sub_eq_zero] at this
      rw [← this]; abel
    have hν0 : ν ≠ 0 := by
      intro h0
      apply hne
      ext v
      have := e1 v
      rw [h0, zero_smul, mul_zero] at this
      obtain ⟨-, h1, h2⟩ := lpq _ _ _ this.symm
      rw [← sub_eq_zero.1 h1, ← sub_eq_zero.1 h2]
    have pp : β p = -ν ∧ β' p = 0 := by
      have := e1 p
      obtain ⟨h1, h2, h3⟩ := lpq (β₃ p * ν) (β₃ p - β p - ν) (β₃ p - β' p) (by
        rw [sub_smul _ ν, this]; abel)
      have h4 := (mul_eq_zero.1 h1).resolve_right hν0
      rw [h4] at h2 h3
      exact ⟨by linear_combination -h2, by linear_combination -h3⟩
    have qq : β q = 0 ∧ β' q = -ν := by
      have := e1 q
      obtain ⟨h1, h2, h3⟩ := lpq (β₃ q * ν) (β₃ q - β q) (β₃ q - β' q - ν) (by
        rw [sub_smul _ ν, this]; abel)
      have h4 := (mul_eq_zero.1 h1).resolve_right hν0
      rw [h4] at h2 h3
      exact ⟨by linear_combination -h2, by linear_combination -h3⟩
    set f := (-ν⁻¹) • p with hf
    set g := (-ν⁻¹) • q with hg
    clear_value f g
    have sc : (-ν⁻¹) * -ν = 1 := by field_simp
    have ff : f * f = f := by
      rw [hf, smul_mul_smul_comm, h, pp.1, smul_smul, mul_assoc, sc, mul_one]
    have gg : g * g = g := by
      rw [hg, smul_mul_smul_comm, h', qq.2, smul_smul, mul_assoc, sc, mul_one]
    have fg : f * g = 0 := by rw [hf, hg, smul_mul_smul_comm, h', pp.2, zero_smul, smul_zero]
    have gf : g * f = 0 := by rw [hf, hg, smul_mul_smul_comm, h, qq.1, zero_smul, smul_zero]
    have lfg : ∀ a b c : k, a • 1 + b • f + c • g = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
      intro a b c hh
      rw [hf, hg, smul_smul, smul_smul] at hh
      obtain ⟨h1, h2, h3⟩ := lpq _ _ _ hh
      have : (-ν⁻¹) ≠ 0 := neg_ne_zero.2 (inv_ne_zero hν0)
      exact ⟨h1, (mul_eq_zero.1 h2).resolve_right this, (mul_eq_zero.1 h3).resolve_right this⟩
    by_cases hl : ∃ l : k, l ≠ 0 ∧ l ≠ 1
    · obtain ⟨l, l0, l1⟩ := hl
      obtain ⟨m, γ, hm⟩ := key (f + l • g) (fun hc => by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hc
        have := (lfg c (-1) (-l) (by rw [hc]; simp)).2.1
        simp at this)
      have h1 := hm f
      have h2 := hm g
      rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm, ff, fg, mul_one] at h1
      rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm, gg, gf, mul_one] at h2
      have r1 := lfg (γ f * m) (γ f - 1 - m) (γ f * l) (by
        rw [sub_smul, sub_smul, mul_smul, mul_smul, one_smul]
        simp only [smul_add, smul_zero, add_zero] at h1
        rw [← sub_eq_zero] at h1
        rw [← neg_eq_zero, ← h1]; abel)
      have r2 := lfg (γ g * m) (γ g) (γ g * l - l - m) (by
        rw [sub_smul, sub_smul, mul_smul, mul_smul]
        simp only [smul_add, zero_add] at h2
        rw [← sub_eq_zero] at h2
        rw [← neg_eq_zero, ← h2]; abel)
      have g0 : γ f = 0 := (mul_eq_zero.1 r1.2.2).resolve_right l0
      have m1 := r1.2.1
      have m2 := r2.2.2
      rw [g0] at m1
      rw [r2.2.1] at m2
      exact l1 (by linear_combination m1 - m2)
    · push Not at hl
      refine hF ⟨?_, equiv_of_idem f g ff gg fg gf ?_ ?_⟩
      · rw [Nat.card_eq_two_iff]
        refine ⟨0, 1, zero_ne_one, ?_⟩
        ext l
        by_cases h0 : l = 0
        · simp [h0]
        · simp [hl l h0]
      · rw [Fintype.linearIndependent_iff]
        intro c hc
        rw [Fin.sum_univ_three] at hc
        obtain ⟨h1, h2, h3⟩ := lfg _ _ _ hc
        intro i; fin_cases i <;> assumption
      · intro v
        refine ⟨β₃ v, -(β₃ v - β v), -(β₃ v - β' v), ?_⟩
        have : v = ν⁻¹ • (ν • v) := by rw [smul_smul, inv_mul_cancel₀ hν0, one_smul]
        conv_lhs => rw [this, e1 v]
        rw [hf, hg]
        match_scalars <;> field_simp

/-- Finitely many test elements suffice. -/
theorem exists_finite_test {t : A} (ht : ∀ δ : A, (∀ a : A, a * δ ∈ Submodule.span k ({1, t} : Set A)) → δ = 0) :
    ∃ E : Finset A, ∀ δ : A, (∀ a ∈ E, a * δ ∈ Submodule.span k ({1, t} : Set A)) → δ = 0 := by
  classical
  let W := Submodule.span k ({1, t} : Set A)
  have : FiniteDimensional k W := FiniteDimensional.span_of_finite k (by simp)
  let N : Finset A → Submodule k A := fun E => ⨅ a ∈ insert 1 E, W.comap (LinearMap.mulLeft k a)
  have hN : ∀ E δ, δ ∈ N E ↔ ∀ a ∈ insert 1 E, a * δ ∈ W := fun E δ => by simp [N, Submodule.mem_iInf]
  have hW : ∀ E, N E ≤ W := fun E δ h => by simpa using (hN E δ).1 h 1 (by simp)
  obtain ⟨E, hE⟩ : ∃ E, ∀ E', Module.finrank k (N E) ≤ Module.finrank k (N E') :=
by
    obtain ⟨_, ⟨E, rfl⟩, h⟩ := wellFounded_lt.has_min (Set.range fun E => Module.finrank k (N E)) ⟨_, ∅, rfl⟩
    exact ⟨E, fun E' => not_lt.1 (h _ ⟨E', rfl⟩)⟩
  refine ⟨insert 1 E, fun δ hδ => ht δ fun a => ?_⟩
  by_contra ha
  have h1 : δ ∈ N E := (hN E δ).2 hδ
  have h2 : N (insert a E) < N E := by
    refine lt_of_le_of_ne (fun x hx => (hN _ _).2 fun b hb => (hN _ _).1 hx b (by
      simp only [Finset.mem_insert] at hb ⊢; tauto)) fun h => ha ?_
    rw [← h] at h1
    exact (hN _ _).1 h1 a (by simp)
  have : FiniteDimensional k (N E) := Submodule.finiteDimensional_of_le (hW E)
  exact absurd (Submodule.finrank_lt_finrank_of_lt h2) (not_lt.2 (hE _))

end BERGQ16.W
