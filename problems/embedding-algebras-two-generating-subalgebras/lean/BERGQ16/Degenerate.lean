import BERGQ16.Rep

/-! # Degenerate algebras (`paper-proof.md`, Lemma 1.1) -/
namespace BERGQ16
open Cardinal
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

/-- `uv - α(u) v - β(v) u ∈ k` for all `u, v`. -/
def Degenerate (k A : Type u) [Field k] [Ring A] [Algebra k A] : Prop :=
  ∃ α β : A →ₗ[k] k, ∀ u v : A, ∃ c : k, u * v - α u • v - β v • u = c • (1 : A)

theorem rank_le_two (x y : A) (h : ∀ a : A, ∃ r s : k, a = r • x + s • y) : Module.rank k A ≤ 2 := by
  have : Submodule.span k ({x, y} : Set A) = ⊤ := by
    rw [eq_top_iff]; intro a _
    obtain ⟨r, s, rfl⟩ := h a
    exact Submodule.mem_span_pair.2 ⟨r, s, rfl⟩
  rw [← rank_top (R := k), ← this]
  refine (rank_span_le _).trans ((Cardinal.mk_insert_le).trans ?_)
  rw [Cardinal.mk_singleton]; norm_num

/-- Lemma 1.1, normal form. -/
theorem Degenerate.isDeg (h : Degenerate k A) (h3 : 3 ≤ Module.rank k A) :
    ∃ α β : A →ₗ[k] k, IsDeg α β := by
  have h2 : ¬ Module.rank k A ≤ 2 := fun h => by
    have := h3.trans h
    norm_num at this
  obtain ⟨α, β, h⟩ := h
  have ha : α 1 = 1 := by
    by_contra hc
    apply h2
    refine rank_le_two 1 1 fun v => ?_
    obtain ⟨c, hc'⟩ := h 1 v
    have hc0 : 1 - α 1 ≠ 0 := sub_ne_zero.2 (Ne.symm hc)
    refine ⟨(1 - α 1)⁻¹ * (c + β v), 0, ?_⟩
    have : (1 - α 1) • v = (c + β v) • (1 : A) := by
      rw [add_smul, ← hc', one_mul, sub_smul, one_smul]; abel
    rw [mul_smul, ← this, smul_smul, inv_mul_cancel₀ hc0]; simp
  have hb : β 1 = 1 := by
    by_contra hc
    apply h2
    refine rank_le_two 1 1 fun v => ?_
    obtain ⟨c, hc'⟩ := h v 1
    have hc0 : 1 - β 1 ≠ 0 := sub_ne_zero.2 (Ne.symm hc)
    refine ⟨(1 - β 1)⁻¹ * (c + α v), 0, ?_⟩
    have : (1 - β 1) • v = (c + α v) • (1 : A) := by
      rw [add_smul, ← hc', mul_one, sub_smul, one_smul]; abel
    rw [mul_smul, ← this, smul_smul, inv_mul_cancel₀ hc0]; simp
  have key : ∀ u v : A, α u = 0 → β v = 0 → u * v = 0 := by
    intro u v hu hv
    obtain ⟨c, hc⟩ := h u v
    rw [hu, hv, zero_smul, zero_smul, sub_zero, sub_zero] at hc
    by_cases c0 : c = 0
    · rw [hc, c0, zero_smul]
    exfalso; apply h2
    have hw : ∀ w, β w = 0 → ∃ r s : k, w = r • 1 + s • u := by
      intro w hw
      obtain ⟨s, hs⟩ := h v w
      obtain ⟨t, ht⟩ := h u w
      rw [hw, zero_smul, sub_zero] at hs
      rw [hu, hw, zero_smul, zero_smul, sub_zero, sub_zero] at ht
      have e : c • w = (α v * t) • 1 + s • u := by
        have h1 : (u * v) * w = c • w := by rw [hc, smul_mul_assoc, one_mul]
        rw [← h1, mul_assoc, sub_eq_iff_eq_add.1 hs, mul_add, mul_smul_comm, mul_smul_comm, mul_one, ht,
          smul_smul, add_comm]
      refine ⟨c⁻¹ * (α v * t), c⁻¹ * s, ?_⟩
      rw [mul_smul c⁻¹ (α v * t), mul_smul c⁻¹ s, ← smul_add, ← e, smul_smul, inv_mul_cancel₀ c0, one_smul]
    refine rank_le_two 1 u fun a => ?_
    obtain ⟨r, s, e⟩ := hw (a - β a • 1) (by simp [hb])
    exact ⟨r + β a, s, by rw [add_smul, add_right_comm, ← e, sub_add_cancel]⟩
  refine ⟨α, β, ha, hb, fun u v => ?_⟩
  have := key (u - α u • 1) (v - β v • 1) (by simp [ha]) (by simp [hb])
  rw [sub_mul, mul_sub, mul_sub] at this
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul] at this
  rw [← sub_eq_zero, ← this, mul_comm (β v)]; abel

/-- The rank of the square-zero part is at least `dim A - 2`, or `dim A - 1` in type (S). -/
theorem rank_le_nil (α β : A →ₗ[k] k) : Module.rank k A ≤ 2 + Module.rank k (nil α β) := by
  have h := rank_quotient_add_rank_of_divisionRing (nil α β)
  have e : nil α β = LinearMap.ker (α.prod β) := (LinearMap.ker_prod α β).symm
  have : Module.rank k (A ⧸ nil α β) ≤ 2 := by
    rw [e, (α.prod β).quotKerEquivRange.rank_eq]
    refine (Submodule.rank_le _).trans ?_
    rw [rank_prod', Module.rank_self]; norm_num
  rw [← h]; gcongr

theorem rank_le_nil_self (α : A →ₗ[k] k) : Module.rank k A ≤ 1 + Module.rank k (nil α α) := by
  have h := rank_quotient_add_rank_of_divisionRing (nil α α)
  have e : nil α α = LinearMap.ker α := inf_idem _
  have : Module.rank k (A ⧸ nil α α) ≤ 1 := by
    rw [e, α.quotKerEquivRange.rank_eq]
    refine (Submodule.rank_le _).trans ?_
    rw [Module.rank_self]
  rw [← h]; gcongr

/-- Lemma 1.1 as written: type (S) `A = k + N`, or type (Tr) `A = k + ke + N'`. -/
theorem Degenerate.cases (h : Degenerate k A) (h3 : 3 ≤ Module.rank k A) :
    (∃ N : Submodule k A, IsCompl (k ∙ (1 : A)) N ∧ ∀ n ∈ N, ∀ n' ∈ N, n * n' = 0) ∨
    (∃ (e : A) (N : Submodule k A), LinearIndependent k ![1, e] ∧
      IsCompl (Submodule.span k {1, e}) N ∧ N ≠ ⊥ ∧ e * e = e ∧
      ∀ n ∈ N, e * n = n ∧ n * e = 0 ∧ ∀ n' ∈ N, n * n' = 0) := by
  obtain ⟨α, β, h⟩ := h.isDeg h3
  have hN : ∀ n ∈ nil α β, ∀ n' ∈ nil α β, n * n' = 0 := fun n hn n' hn' => by
    rw [h.2.2, (mem_nil.1 hn).1, (mem_nil.1 hn').2]; simp
  by_cases hab : α = β
  · subst hab
    refine .inl ⟨nil α α, ⟨?_, ?_⟩, hN⟩
    · rw [Submodule.disjoint_def]
      intro x hx hn
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      have := (mem_nil.1 hn).1
      rw [map_smul, h.1, smul_eq_mul, mul_one] at this
      rw [this, zero_smul]
    · rw [codisjoint_iff, eq_top_iff]
      intro a _
      exact Submodule.mem_sup.2 ⟨α a • 1, Submodule.mem_span_singleton.2 ⟨_, rfl⟩, a - α a • 1,
        mem_nil.2 (by simp [h.1]), by abel⟩
  · obtain ⟨-, e, -, -, -, he, he'⟩ := exists_nu h (0 : nil α β →ₗ[k] A)
    replace he' := he' hab
    refine .inr ⟨e, nil α β, ?_, ⟨?_, ?_⟩, fun h0 => ?_, ?_, fun n hn => ⟨?_, ?_, hN n hn⟩⟩
    · rw [LinearIndependent.pair_iff]
      intro s t hst
      have h1 := congrArg α hst
      have h2 := congrArg β hst
      simp [h.1, he'] at h1
      simp [h.2.1, he] at h2
      exact ⟨h2, by rwa [h2, zero_add] at h1⟩
    · rw [Submodule.disjoint_def]
      intro x hx hn
      obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 hx
      have h1 := (mem_nil.1 hn).1
      have h2 := (mem_nil.1 hn).2
      simp [h.1, he'] at h1
      simp [h.2.1, he] at h2
      rw [h2, zero_add] at h1
      simp [h1, h2]
    · rw [codisjoint_iff, eq_top_iff]
      intro a _
      exact Submodule.mem_sup.2 ⟨β a • 1 + (α a - β a) • e, Submodule.mem_span_pair.2 ⟨_, _, rfl⟩,
        a - (β a • 1 + (α a - β a) • e), mem_nil.2 (by simp [h.1, h.2.1, he, he']), by abel⟩
    · have := h3.trans (rank_le_nil α β)
      rw [h0, rank_bot, add_zero] at this
      norm_num at this
    · rw [h.2.2, he, he']; simp
    · rw [h.2.2, he', (mem_nil.1 hn).2]; simp
    · rw [h.2.2, he, (mem_nil.1 hn).1]; simp

end BERGQ16
