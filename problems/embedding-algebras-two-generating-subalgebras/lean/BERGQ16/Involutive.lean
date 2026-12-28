import BERGQ16.Rep

/-! # Involutive algebras (written proof, part 1, Lemma 2) -/
namespace BERGQ16
open Cardinal
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

/-- Lemma 2 (a): dimension 2. -/
theorem involutive_of_rank_two (h : Module.rank k A = 2) : Involutive k A := by
  have hf : Module.finrank k A = 2 := Module.finrank_eq_of_rank_eq (by simpa using h)
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨b, hb⟩ : ∃ b : A, b ∉ (k ∙ (1 : A)) := by
    by_contra hc; push Not at hc
    have : Module.finrank k A ≤ 1 := finrank_le_one (1 : A) fun w =>
      Submodule.mem_span_singleton.1 (hc w)
    omega
  have hli : LinearIndependent k ![(1 : A), b] := by
    rw [LinearIndependent.pair_iff' one_ne_zero]
    exact fun a ha => hb (Submodule.mem_span_singleton.2 ⟨a, ha⟩)
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hf])
  have hB0 : B 0 = 1 := by simp [B]
  have hB1 : B 1 = b := by simp [B]
  let Q : Module.End k A := B.constr k ![0, 1]
  have hQ1 : Q 1 = 0 := by rw [← hB0]; simp [Q]
  have hQb : Q b = 1 := by rw [← hB1]; simp [Q]
  obtain ⟨u, v, huv⟩ : ∃ u v : k, b * b = u • 1 + v • b := by
    refine ⟨B.repr (b * b) 0, B.repr (b * b) 1, ?_⟩
    have := B.sum_repr (b * b)
    rw [Fin.sum_univ_two, hB0, hB1] at this
    exact this.symm
  refine ⟨Module.End k A, inferInstance, inferInstance, Algebra.lmul k A, Q, b, fun x y e => ?_, ?_⟩
  · simpa using LinearMap.congr_fun e 1
  · have h1 : br Q (Algebra.lmul k A b) 1 = 1 := by simp [br, hQ1, hQb]
    have h2 : br Q (Algebra.lmul k A b) b = v • 1 - b := by simp [br, hQ1, hQb, huv]
    apply B.ext
    intro i
    fin_cases i
    · change br Q (Algebra.lmul k A b) (br Q (Algebra.lmul k A b) (B 0)) = B 0
      rw [hB0, h1, h1]
    · change br Q (Algebra.lmul k A b) (br Q (Algebra.lmul k A b) (B 1)) = B 1
      rw [hB1, h2, map_sub, map_smul, h1, h2]; abel

/-- An idempotent operator whose image and kernel are isomorphic is swapped with its complement. -/
theorem exists_swap {Y : Type u} [AddCommGroup Y] [Module k Y] (E : Module.End k Y) (hE : E * E = E)
    (φ : LinearMap.range E ≃ₗ[k] LinearMap.ker E) :
    ∃ T : Module.End k Y, T * T = 1 ∧ T * E + E * T = T := by
  have hE' : ∀ y, E (E y) = E y := fun y => LinearMap.congr_fun hE y
  let a : Y →ₗ[k] LinearMap.range E := E.rangeRestrict
  let b : Y →ₗ[k] LinearMap.ker E := (LinearMap.id - E).codRestrict _ fun y => by simp [hE']
  have a1 : ∀ x : LinearMap.range E, a x = x := by
    rintro ⟨_, y, rfl⟩; exact Subtype.ext (hE' y)
  have a2 : ∀ x : LinearMap.ker E, a x = 0 := fun x => Subtype.ext x.2
  have b1 : ∀ x : LinearMap.range E, b x = 0 := by
    rintro ⟨_, y, rfl⟩; exact Subtype.ext (by simp [b, hE'])
  have b2 : ∀ x : LinearMap.ker E, b x = x := fun x => Subtype.ext (by simp [b])
  have hab : ∀ y, ((a y : Y) + (b y : Y)) = y := fun y => by simp [a, b]
  let T : Module.End k Y := (LinearMap.ker E).subtype ∘ₗ φ.toLinearMap ∘ₗ a +
    (LinearMap.range E).subtype ∘ₗ φ.symm.toLinearMap ∘ₗ b
  have hT : ∀ y, T y = φ (a y) + φ.symm (b y) := fun y => rfl
  refine ⟨T, LinearMap.ext fun y => ?_, LinearMap.ext fun y => ?_⟩
  · change T (T y) = y
    rw [hT y, map_add, hT, hT, a2, b2, a1, b1]
    simp [hab]
  · change T (E y) + E (T y) = T y
    have e1 : E y = a y := rfl
    have e2 : E (T y) = φ.symm (b y) := by
      change (a (T y) : Y) = _
      rw [hT, map_add, a2, a1, zero_add]
    rw [e2, e1, hT, a1, b1, hT]; simp

theorem swap_br {R : Type u} [Ring R] {T E : R} (hE : E * E = E) (hT : T * E + E * T = T) :
    br (2 * (T * E) - T) E = T := by
  have h1 : E * T = T - T * E := by rw [eq_sub_iff_add_eq, add_comm, hT]
  have h3 : E * T * E = 0 := by rw [h1, sub_mul, mul_assoc, hE, sub_self]
  have h4 : br (2 * (T * E) - T) E =
      2 * (T * (E * E)) - T * E - 2 * (E * T * E) + E * T := by
    unfold br
    simp only [two_mul, sub_mul, mul_sub, add_mul, mul_add, mul_assoc]; abel
  rw [h4, hE, h3, mul_zero, sub_zero, two_mul, add_sub_cancel_right, hT]

theorem involutive_of_rep {Y : Type u} [AddCommGroup Y] [Module k Y] (f : A →ₐ[k] Module.End k Y)
    (hf : Function.Injective f) (e : A) (he : e * e = e)
    (hr : Module.rank k (LinearMap.range (f e)) = Module.rank k (LinearMap.ker (f e))) :
    Involutive k A := by
  have hfe : f e * f e = f e := by rw [← map_mul, he]
  obtain ⟨φ⟩ := nonempty_linearEquiv_of_rank_eq hr
  obtain ⟨T, hT, hTE⟩ := exists_swap (f e) hfe φ
  exact ⟨_, inferInstance, inferInstance, f, 2 * (T * f e) - T, e, hf, by rw [swap_br hfe hTE, hT]⟩

/-- Lemma 2 (b): an idempotent other than `0, 1`. -/
theorem involutive_of_idempotent (e : A) (he : e * e = e) (h0 : e ≠ 0) (h1 : e ≠ 1) : Involutive k A := by
  have : Nontrivial A := ⟨e, 0, h0⟩
  let I := Module.Free.ChooseBasisIndex k A
  let ι : Type u := ℕ × I
  have hI : Module.rank k A = #I := Module.Free.rank_eq_card_chooseBasisIndex k A
  have hle : Module.rank k A ≤ #ι := by
    rw [hI]; exact Cardinal.mk_le_of_injective (f := fun i : I => ((0, i) : ι)) fun i j h => (Prod.mk.inj h).2
  have : Nonempty I := (Module.Free.chooseBasis k A).index_nonempty
  have hinf : ℵ₀ ≤ #ι := Cardinal.aleph0_le_mk ι
  let Y := ι →₀ A
  have hY : Module.rank k Y = #ι := by
    rw [rank_finsupp']; exact Cardinal.mul_eq_left hinf hle rank_pos.ne'
  have big : ∀ (S : Submodule k Y) (a : A), a ≠ 0 → (∀ y : ι →₀ k, y.mapRange (fun c => c • a) (zero_smul _ _) ∈ S) →
      Module.rank k S = #ι := by
    intro S a ha hS
    refine le_antisymm (hY ▸ Submodule.rank_le S) ?_
    let g : (ι →₀ k) →ₗ[k] Y := Finsupp.mapRange.linearMap (LinearMap.toSpanSingleton k A a)
    have hg : Function.Injective (g.codRestrict S hS) := by
      intro x y h
      have h' : g x = g y := congrArg Subtype.val h
      ext i
      have := DFunLike.congr_fun h' i
      exact smul_left_injective k ha this
    have := LinearMap.rank_le_of_injective _ hg
    rwa [rank_finsupp_self'] at this
  let f : A →ₐ[k] Module.End k Y := Algebra.lsmul k k Y
  have hf : ∀ a y, f a y = a • y := fun _ _ => rfl
  refine involutive_of_rep f (fun x y h => ?_) e he ?_
  · obtain ⟨i⟩ : Nonempty ι := inferInstance
    have := DFunLike.congr_fun (LinearMap.congr_fun h (Finsupp.single i 1)) i
    rw [hf, hf, Finsupp.smul_apply, Finsupp.smul_apply] at this
    simpa using this
  · rw [big _ e h0 fun y => ?_, big _ (1 - e) (sub_ne_zero.2 (Ne.symm h1)) fun y => ?_]
    · rw [LinearMap.mem_ker]
      ext i; rw [hf, Finsupp.smul_apply]; simp [mul_sub, he]
    · refine ⟨y.mapRange (fun c => c • e) (zero_smul _ _), ?_⟩
      ext i; rw [hf, Finsupp.smul_apply]; simp [he]

/-- Lemma 2 for degenerate algebras, in normal form. -/
theorem IsDeg.involutive {α β : A →ₗ[k] k} (h : IsDeg α β) (hN : α ≠ β ∨ nil α β ≠ ⊥) :
    Involutive k A := by
  by_cases hab : α = β
  · obtain ⟨n, hn, hn0⟩ := (Submodule.ne_bot_iff _).1 (hN.resolve_left (not_not.2 hab))
    obtain ⟨T, _, _, j, μ, hj, hμ, hw⟩ := exists_extend (T := k) (LinearMap.toSpanSingleton k _ (⟨n, hn⟩ : nil α β))
      (LinearMap.ker_eq_bot.1 (LinearMap.ker_toSpanSingleton k (by simpa using hn0)))
      LinearMap.id (fun _ _ h => h)
    have : Nontrivial T := hj.nontrivial
    obtain ⟨ν, -, hν, hν', -⟩ := exists_nu h μ
    refine ⟨_, inferInstance, inferInstance, triRep h ν hν, !![0, 0; 1, 0], n,
      triRep_injective h ν hν fun m hm h0 => ?_, ?_⟩
    · have := hμ ((hν' ⟨m, hm⟩).symm.trans (h0.trans (map_zero μ).symm))
      exact congrArg Subtype.val this
    · have h1 : ν n = 1 := by
        have := hw 1
        rw [LinearMap.toSpanSingleton_apply, one_smul] at this
        rw [hν' ⟨n, hn⟩, this]; simp
      rw [triRep_apply, (mem_nil.1 hn).1, (mem_nil.1 hn).2, h1]
      ext i j; fin_cases i <;> fin_cases j <;> simp [br, Matrix.mul_apply, Fin.sum_univ_two]
  · obtain ⟨ν, e, hν, hν', h1, h2, h3⟩ := exists_nu h (TensorAlgebra.ι k (M := nil α β))
    refine ⟨_, inferInstance, inferInstance, triRep h ν hν, !![0, -1; 1, 0], e,
      triRep_injective h ν hν fun m hm h0 => ?_, ?_⟩
    · exact congrArg Subtype.val ((TensorAlgebra.ι_eq_zero_iff k (⟨m, hm⟩ : nil α β)).1
        ((hν' ⟨m, hm⟩).symm.trans h0))
    · rw [triRep_apply, h1, h2, h3 hab]
      ext i j; fin_cases i <;> fin_cases j <;> simp [br, Matrix.mul_apply, Fin.sum_univ_two]

/-- Lemma 2 (c): `A = k + N`, `N² = 0`, `N ≠ 0`. -/
theorem involutive_of_squareZero (N : Submodule k A) (hs : (k ∙ (1 : A)) ⊔ N = ⊤)
    (hz : ∀ n ∈ N, ∀ n' ∈ N, n * n' = 0) (hN : N ≠ ⊥) : Involutive k A := by
  obtain ⟨n, hn, hn0⟩ := (Submodule.ne_bot_iff _).1 hN
  have h1 : (1 : A) ∉ N := fun h => hn0 (by simpa using hz 1 h n hn)
  obtain ⟨f, hf, hfN⟩ := Submodule.exists_le_ker_of_notMem h1
  let α : A →ₗ[k] k := (f 1)⁻¹ • f
  have ha : α 1 = 1 := by simp [α, inv_mul_cancel₀ hf]
  have hαN : ∀ m ∈ N, α m = 0 := fun m hm => by
    have : f m = 0 := hfN hm
    simp [α, this]
  have hd : ∀ a, a - α a • 1 ∈ N := fun a => by
    obtain ⟨x, hx, m, hm, rfl⟩ := Submodule.mem_sup.1 (hs ▸ Submodule.mem_top : a ∈ (k ∙ (1 : A)) ⊔ N)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    simpa [ha, hαN m hm] using hm
  refine IsDeg.involutive (α := α) (β := α) ⟨ha, ha, fun u v => ?_⟩
    (.inr ((Submodule.ne_bot_iff _).2 ⟨n, mem_nil.2 ⟨hαN n hn, hαN n hn⟩, hn0⟩))
  have := hz _ (hd u) _ (hd v)
  rw [sub_mul, mul_sub, mul_sub] at this
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul] at this
  rw [← sub_eq_zero, ← this, mul_comm (α v)]; abel

end BERGQ16
