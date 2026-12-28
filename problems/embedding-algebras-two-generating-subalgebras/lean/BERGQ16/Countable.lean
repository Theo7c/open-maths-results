import BERGQ16.Uncountable
import BERGQ16.KeyPair

/-! # The countable cases: `A₁` of type (S), of type (Tr), and `k³` -/
namespace BERGQ16
open Cardinal
universe u
variable {k A₁ A₂ A₀ : Type u} [Field k] [Ring A₁] [Algebra k A₁] [Ring A₂] [Algebra k A₂]
  [Ring A₀] [Algebra k A₀]

/-- Square-zero part of dimension at least 2 (all of type (S), and type (Tr) of dimension at least 4). -/
theorem countable_S [Nontrivial A₁] [Nontrivial A₂] [Nontrivial A₀] {α β : A₁ →ₗ[k] k} (h : IsDeg α β)
    (h₂ : Involutive k A₂) (hN : 2 ≤ Module.rank k (nil α β)) (h₀ : Module.rank k A₀ ≤ ℵ₀) :
    EmbedsInGenerated k A₁ A₂ A₀ := by
  obtain ⟨T, _, _, C, ε, g, hg, hC, -, -, hi, hgen⟩ := key_pair h₀
  have : Nontrivial T := hg.nontrivial
  obtain ⟨i, hinj⟩ : ∃ i : (Fin 2 → k) →ₗ[k] nil α β, Function.Injective i := by
    rw [← rank_le_iff_exists_linearMap]; simpa using hN
  let μ₁ : (Fin 2 → k) →ₗ[k] T :=
    (LinearMap.proj 0 : (Fin 2 → k) →ₗ[k] k).smulRight C + (LinearMap.proj 1 : (Fin 2 → k) →ₗ[k] k).smulRight ε
  have hμ : ∀ w, μ₁ w = w 0 • C + w 1 • ε := fun w => rfl
  refine embeds_of_pairs h h₂ i hinj μ₁ ?_ g hg fun a => ?_
  · rw [injective_iff_map_eq_zero]
    intro w hw
    obtain ⟨h0, h1⟩ := hi _ _ hw
    ext j; fin_cases j
    · exact h0
    · exact h1
  · set L := Algebra.adjoin k {z | ∃ w w', z = μ₁ w * μ₁ w'}
    have hc : μ₁ ![1, 0] = C := by simp [hμ]
    have he : μ₁ ![0, 1] = ε := by simp [hμ]
    have h1 : C * C ∈ L := Algebra.subset_adjoin ⟨![1, 0], ![1, 0], by rw [hc]⟩
    have h2 : C * ε ∈ L := Algebra.subset_adjoin ⟨![1, 0], ![0, 1], by rw [hc, he]⟩
    have h3 : C ∈ L := by
      have : (C * C) ^ 4 = C := by
        rw [← pow_two, ← pow_mul, show 2 * 4 = 7 + 1 from rfl, pow_succ, hC, one_mul]
      exact this ▸ pow_mem h1 4
    have h4 : ε ∈ L := by
      have : C ^ 6 * (C * ε) = ε := by rw [← mul_assoc, ← pow_succ, hC, one_mul]
      exact this ▸ mul_mem (pow_mem h3 6) h2
    refine Algebra.adjoin_le ?_ (hgen a)
    rintro _ (rfl | rfl)
    · exact h3
    · exact h4

/-- Type (Tr). -/
theorem countable_Tr [Nontrivial A₁] [Nontrivial A₂] [Nontrivial A₀] {α β : A₁ →ₗ[k] k} (h : IsDeg α β)
    (hab : α ≠ β) (h₂ : Involutive k A₂) (hN : nil α β ≠ ⊥) (h₀ : Module.rank k A₀ ≤ ℵ₀) :
    EmbedsInGenerated k A₁ A₂ A₀ := by
  obtain ⟨T, _, _, C, ε, g, hg, -, hε, -, hi, hgen⟩ := key_pair h₀
  have : Nontrivial T := hg.nontrivial
  obtain ⟨n, hn, hn0⟩ := (Submodule.ne_bot_iff _).1 hN
  obtain ⟨T', _, _, j, μ, hj, hμ, hw⟩ := exists_extend (LinearMap.toSpanSingleton k _ (⟨n, hn⟩ : nil α β))
    (LinearMap.ker_eq_bot.1 (LinearMap.ker_toSpanSingleton k (by simpa using hn0)))
    (LinearMap.toSpanSingleton k T ε) (by
      rw [injective_iff_map_eq_zero]
      intro c hc
      exact (hi 0 c (by simpa using hc)).2)
  have : Nontrivial T' := hj.nontrivial
  obtain ⟨ν, e, hν, hν', h1, h2, h3⟩ := exists_nu h μ
  let d : T →ₐ[k] Matrix (Fin 2) (Fin 2) T' := (Matrix.scalarAlgHom (Fin 2) k).comp j
  have hd : ∀ x, d x = !![j x, 0; 0, j x] := fun x => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [d]
  have hdi : Function.Injective d := fun x y e => hj (by
    have := congrFun (congrFun e 0) 0
    simpa [hd] using this)
  have hνn : ν n = j ε := by
    have := hw 1
    rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, one_smul, one_smul] at this
    rw [hν' ⟨n, hn⟩, this]
  refine embeds_of_evenWords (triRep h ν hν) (triRep_injective h ν hν fun m hm h0 => ?_)
    !![0, -j C; 1, 0] h₂ (d.comp g) (hdi.comp hg) fun a => ?_
  · exact congrArg Subtype.val (hμ ((hν' ⟨m, hm⟩).symm.trans (h0.trans (map_zero μ).symm)))
  · have key : (Algebra.adjoin k {C, ε}).map d ≤ evenWords (triRep h ν hν) !![0, -j C; 1, 0] := by
      have he : br !![0, -j C; 1, 0] (triRep h ν hν e) = !![0, j C; 1, 0] := by
        rw [triRep_apply, h1, h2, h3 hab]
        ext a b; fin_cases a <;> fin_cases b <;> simp [br]
      have hn : br !![0, -j C; 1, 0] (triRep h ν hν n) = !![-j ε, 0; 0, j ε] := by
        rw [triRep_apply, (mem_nil.1 hn).1, (mem_nil.1 hn).2, hνn]
        ext a b; fin_cases a <;> fin_cases b <;> simp [br]
      rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
      rintro _ ⟨_, (rfl | rfl), rfl⟩
      · refine Algebra.subset_adjoin ⟨e, e, ?_⟩
        rw [he, hd]
        ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · refine Algebra.subset_adjoin ⟨n, n, ?_⟩
        rw [hn, hd]
        ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ← map_mul, hε]
    exact key ⟨g a, hgen a, rfl⟩

/-- `(x₀, x₁, x₂) ↦ diag (x₀ ε + x₁ (1 - ε), x₂)`. -/
def cubeRep {T : Type u} [Ring T] [Algebra k T] (ε : T) (hε : ε * ε = ε) :
    (Fin 3 → k) →ₐ[k] Matrix (Fin 2) (Fin 2) T :=
  AlgHom.ofLinearMap
    { toFun := fun x => !![x 0 • ε + x 1 • (1 - ε), 0; 0, x 2 • 1]
      map_add' := fun x y => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [add_smul]; abel
      map_smul' := fun c x => by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_smul] }
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (fun x y => by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [smul_smul, mul_add, add_mul, mul_sub, sub_mul, hε, mul_comm])

theorem cubeRep_apply {T : Type u} [Ring T] [Algebra k T] (ε : T) (hε : ε * ε = ε) (x : Fin 3 → k) :
    cubeRep ε hε x = !![x 0 • ε + x 1 • (1 - ε), 0; 0, x 2 • 1] := rfl

/-- `A₁ ≅ k³` (Theorem C for `k³`). -/
theorem countable_cube [Nontrivial A₂] [Nontrivial A₀] (φ : A₁ ≃ₐ[k] (Fin 3 → k))
    (h₂ : Involutive k A₂) (h₀ : Module.rank k A₀ ≤ ℵ₀) : EmbedsInGenerated k A₁ A₂ A₀ := by
  have : Nontrivial A₁ := φ.symm.injective.nontrivial
  obtain ⟨T, _, _, C, ε, g, hg, hC, hε, hε1, hi, hgen⟩ := key_pair h₀
  have : Nontrivial T := hg.nontrivial
  let d : T →ₐ[k] Matrix (Fin 2) (Fin 2) T := Matrix.scalarAlgHom (Fin 2) k
  have hd : ∀ x, d x = !![x, 0; 0, x] := fun x => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [d]
  have hdi : Function.Injective d := fun x y e => by
    have := congrFun (congrFun e 0) 0
    simpa [hd] using this
  let f := (cubeRep ε hε).comp φ.toAlgHom
  have hf : ∀ x, f (φ.symm x) = !![x 0 • ε + x 1 • (1 - ε), 0; 0, x 2 • 1] := fun x => by
    simp [f, cubeRep_apply]
  have hinj : Function.Injective (cubeRep (k := k) ε hε) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [cubeRep_apply] at hx
    have h1 : x 0 • ε + x 1 • (1 - ε) = 0 := congrFun (congrFun hx 0) 0
    have h2 : x 2 • (1 : T) = 0 := congrFun (congrFun hx 1) 1
    have h3 : x 0 = 0 := by
      have := congrArg (· * ε) h1
      simp only [add_mul, smul_mul_assoc, sub_mul, hε, one_mul, sub_self, smul_zero, add_zero, zero_mul] at this
      exact (hi 0 _ (by simpa using this)).2
    rw [h3, zero_smul, zero_add] at h1
    ext j; fin_cases j
    · exact h3
    · exact (smul_eq_zero.1 h1).resolve_right (sub_ne_zero.2 (Ne.symm hε1))
    · exact (smul_eq_zero.1 h2).resolve_right one_ne_zero
  refine embeds_of_evenWords f (hinj.comp φ.injective) !![0, -C; 1, 0] h₂ (d.comp g) (hdi.comp hg) fun a => ?_
  have key : (Algebra.adjoin k {C, ε}).map d ≤ evenWords f !![0, -C; 1, 0] := by
    have he : br !![0, -C; 1, 0] (f (φ.symm ![1, 1, 0])) = !![0, C; 1, 0] := by
      rw [hf]
      ext a b; fin_cases a <;> fin_cases b <;> simp [br]
    have hc : br !![0, -C; 1, 0] (f (φ.symm ![1, 0, 0])) = !![0, ε * C; ε, 0] := by
      rw [hf]
      ext a b; fin_cases a <;> fin_cases b <;> simp [br]
    have m1 : d C ∈ evenWords f !![0, -C; 1, 0] := by
      refine Algebra.subset_adjoin ⟨φ.symm ![1, 1, 0], φ.symm ![1, 1, 0], ?_⟩
      rw [he, hd]
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have m2 : d (ε * C) ∈ evenWords f !![0, -C; 1, 0] := by
      refine Algebra.subset_adjoin ⟨φ.symm ![1, 0, 0], φ.symm ![1, 1, 0], ?_⟩
      rw [he, hc, hd]
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨_, (rfl | rfl), rfl⟩
    · exact m1
    · have := mul_mem m2 (pow_mem m1 6)
      rwa [← map_pow, ← map_mul, mul_assoc, ← pow_succ', hC, mul_one] at this
  exact key ⟨g a, hgen a, rfl⟩

end BERGQ16
