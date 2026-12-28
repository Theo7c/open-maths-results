import TORNIL.Glue
import TORNIL.Jordan
import TORNIL.Lengths

/-! From the model to every nilpotent matrix: sharing out the zero blocks (paper, section 1). -/

namespace TORNIL
open Module Matrix

/-- What the model has to provide over `F`. -/
def Core (F : Type*) [Field F] : Prop :=
  ∀ K r r1 b : ℕ, r1 < r → 2 ≤ b → b ≤ K →
    ∃ y : ℕ → W F r (len K r1 b), (∀ l, y l ∈ Lev F r (len K r1 b) 1) ∧
      ∃ s, 0 < s ∧ opT y ^ s = 1

theorem JZ_dec {F : Type*} [Field F] (hF : Core F) {K r : ℕ} (hK : 2 ≤ K) (hr : 1 ≤ r)
    {σ : Type*} [Fintype σ] [DecidableEq σ] (hσ : Fintype.card σ + (r + 1) ≤ K * r) :
    Decomposes K (JZ F r σ) := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 2 := ⟨K - 2, by omega⟩
  set c := Fintype.card σ
  set r1 := c / (m + 1) with hr1
  set b := c % (m + 1) + 2 with hb
  have hmod : c % (m + 1) < m + 1 := Nat.mod_lt _ (by omega)
  have hdiv : (m + 1) * r1 + c % (m + 1) = c := Nat.div_add_mod _ _
  have hlt : r1 < r := by
    rw [hr1, Nat.div_lt_iff_lt_mul (by omega)]
    have e1 : (m + 2) * r = r * (m + 1) + r := by ring
    omega
  clear_value r1 b
  clear hr1
  obtain ⟨y, hy, s, hs, hT⟩ := hF (m + 2) r r1 b hlt (by omega) (by omega)
  have hle : ∀ l, 1 ≤ len (m + 2) r1 b l ∧ len (m + 2) r1 b l ≤ m + 2 := by
    intro l; unfold len; split_ifs <;> omega
  refine decomposes_of_model hr ?_ (fun l _ => (hle l).1) ?_ (fun l _ => (hle l).2) hy hs hT
  · unfold len; split_ifs <;> omega
  · rw [sum_len _ _ _ _ hlt]
    have : (m + 2) * r1 = (m + 1) * r1 + r1 := by ring
    omega

/-- The same, allowing the model to live over a smaller field. -/
def JCore (F : Type*) [Field F] : Prop :=
  ∀ K r s : ℕ, 2 ≤ K → 1 ≤ r → s + (r + 1) ≤ K * r →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], Fintype.card σ = s → Decomposes K (JZ F r σ)

universe u

theorem sufficiency {F V : Type u} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hF : JCore F) {K : ℕ} (hK : 2 ≤ K) (f : End F V) (hf : IsNilpotent f)
    (hrank : finrank F V ≤ K * finrank F (LinearMap.range f)) : DecE K f := by
  obtain ⟨d, e, b, hb⟩ := jordan_basis f hf
  let I1 := {i : Fin d // 2 ≤ e i}
  let I0 := {i : Fin d // e i = 1}
  -- the rank
  have hR : finrank F (LinearMap.range f) ≤ ∑ i : I1, (e i - 1) := by
    let g : (Σ i : I1, Fin (e i - 1)) → V := fun p => b ⟨p.1, ⟨p.2 + 1, by have := p.2.2; omega⟩⟩
    have h1 : LinearMap.range f ≤ Submodule.span F (Set.range g) := by
      rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨⟨i, j⟩, rfl⟩, rfl⟩
      rw [hb]
      split_ifs with h
      · exact Submodule.subset_span ⟨⟨⟨i, by omega⟩, ⟨j, by simp only; omega⟩⟩, rfl⟩
      · exact zero_mem _
    refine (Submodule.finrank_mono h1).trans ((finrank_range_le_card g).trans ?_)
    simp
  have hn : finrank F V = ∑ i, e i := by
    rw [finrank_eq_card_basis b]; simp
  -- counting
  have s1 : ∑ i : I1, (e i - 1) = ∑ i, if 2 ≤ e i then e i - 1 else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp) (fun i => e i - 1)).symm
  have s2 : ∑ i : I1, (K * (e i - 1) - e i) = ∑ i, if 2 ≤ e i then K * (e i - 1) - e i else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp) (fun i => K * (e i - 1) - e i)).symm
  have s3 : Fintype.card I0 = ∑ i, if e i = 1 then 1 else 0 := by
    rw [Fintype.card_subtype, Finset.card_filter]
  have hge : ∀ i, 2 ≤ e i → e i ≤ K * (e i - 1) := by
    intro i hi
    calc e i ≤ 2 * (e i - 1) := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ hK
  have hcard : Fintype.card I0 ≤ Fintype.card (Σ i : I1, Fin (K * (e i - 1) - e i)) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [s2, s3]
    have key : (∑ i, if e i = 1 then 1 else 0) + K * (∑ i, if 2 ≤ e i then e i - 1 else 0) =
        ∑ i, e i + ∑ i, if 2 ≤ e i then K * (e i - 1) - e i else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h2 : 2 ≤ e i
      · have := hge i h2
        simp only [h2, ite_true, show e i ≠ 1 by omega, ite_false]; omega
      · by_cases h1 : e i = 1
        · simp [h1]
        · have : e i = 0 := by omega
          simp [this]
    rw [hn] at hrank
    have := hrank.trans (Nat.mul_le_mul_left K hR)
    rw [s1] at this
    omega
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  let as : I0 → I1 := fun x => (emb x).1
  let σ : I1 → Type := fun i => {x : I0 // as x = i}
  have hfib : ∀ i : I1, Fintype.card (σ i) ≤ K * (e i - 1) - e i := by
    intro i
    let g : σ i → Fin (K * (e i - 1) - e i) := fun x => Fin.cast
      (congrArg (fun t : I1 => K * (e t - 1) - e t) x.2) (emb x.1).2
    have hg : Function.Injective g := by
      rintro ⟨x, hx⟩ ⟨x', hx'⟩ h
      have h1 : emb x = emb x' := by
        refine Sigma.ext (hx.trans hx'.symm) ?_
        rw [Fin.heq_ext_iff (by
          change K * (e (as x) - 1) - e (as x) = K * (e (as x') - 1) - e (as x'); rw [hx, hx'])]
        exact congrArg Fin.val h
      exact Subtype.ext (emb.injective h1)
    simpa using Fintype.card_le_of_injective g hg
  -- the regrouped basis
  let h : (Σ i : I1, Fin (e i - 1 + 1) ⊕ σ i) → Σ i, Fin (e i) := fun p =>
    match p with
    | ⟨i, .inl j⟩ => ⟨i, ⟨j, by have := j.2; have := i.2; omega⟩⟩
    | ⟨_, .inr x⟩ => ⟨x.1, ⟨0, by have := x.1.2; omega⟩⟩
  have hinj : Function.Injective h := by
    rintro ⟨i, j | x⟩ ⟨i', j' | x'⟩ hh
    · simp only [h] at hh
      obtain rfl : i = i' := Subtype.ext (congrArg Sigma.fst hh)
      have : j.val = j'.val := congrArg (fun p : Σ i, Fin (e i) => p.2.val) hh
      rw [Fin.ext this]
    · have h1 : i.1 = x'.1.1 := congrArg Sigma.fst hh
      have h2 := i.2; have h3 := x'.1.2
      rw [h1] at h2; omega
    · have h1 : x.1.1 = i'.1 := congrArg Sigma.fst hh
      have h2 := i'.2; have h3 := x.1.2
      rw [← h1] at h2; omega
    · have h1 : x.1 = x'.1 := Subtype.ext (congrArg Sigma.fst hh)
      obtain ⟨x, hx⟩ := x
      obtain ⟨x', hx'⟩ := x'
      simp only at h1
      subst h1; subst hx; subst hx'; rfl
  have hsurj : Function.Surjective h := by
    rintro ⟨i, j⟩
    have hj := j.2
    by_cases h2 : 2 ≤ e i
    · exact ⟨⟨⟨i, h2⟩, .inl ⟨j, by simp only; omega⟩⟩, rfl⟩
    · have h1 : e i = 1 := by omega
      refine ⟨⟨as ⟨i, h1⟩, .inr ⟨⟨i, h1⟩, rfl⟩⟩, ?_⟩
      have : j = ⟨0, by omega⟩ := Fin.ext (by simp only; omega)
      rw [this]
  let c := b.reindex (Equiv.ofBijective h ⟨hinj, hsurj⟩).symm
  have hc : ∀ p, c p = b (h p) := fun p => by
    simp only [c, Basis.reindex_apply, Equiv.symm_symm]; rfl
  rw [← dec_iff c]
  have hmat : LinearMap.toMatrix c c f = blockDiagonal' fun i : I1 => JZ F (e i - 1) (σ i) := by
    have hinl : ∀ (i : I1) (j : Fin (e i - 1 + 1)), f (c ⟨i, .inl j⟩) =
        if hj : j.val + 1 < e i - 1 + 1 then c ⟨i, .inl ⟨j.val + 1, hj⟩⟩ else 0 := by
      intro i j
      have := i.2
      rw [hc, hb]
      by_cases hj : j.val + 1 < e i
      · rw [dite_eq_left hj, dite_eq_left (by omega), hc]
      · rw [dite_eq_right hj, dite_eq_right (by omega)]
    have hinr : ∀ (i : I1) (x : σ i), f (c ⟨i, .inr x⟩) = 0 := by
      intro i x
      have := x.1.2
      rw [hc, hb, dite_eq_right (by simp only; omega)]
    ext ⟨i', a⟩ ⟨i, x⟩
    rw [LinearMap.toMatrix_apply]
    have hR0 : ∀ x : σ i, blockDiagonal' (fun i : I1 => JZ F (e i - 1) (σ i)) ⟨i', a⟩ ⟨i, .inr x⟩
        = 0 := by
      intro x
      by_cases hi : i' = i
      · subst hi; rw [blockDiagonal'_apply_eq]; rcases a with a | a <;> rfl
      · rw [blockDiagonal'_apply_ne _ _ _ hi]
    rcases x with j | x
    · rw [hinl]
      by_cases hi : i' = i
      · subst hi
        rw [blockDiagonal'_apply_eq]
        split_ifs with hj
        · rw [c.repr_self, Finsupp.single_apply]
          rcases a with a | a
          · simp only [JZ, Sigma.mk.injEq, heq_eq_eq, true_and, Sum.inl.injEq, Fin.ext_iff]
            simp only [eq_comm]
          · simp [JZ]
        · rcases a with a | a
          · have : a.val ≠ j.val + 1 := by omega
            simp [JZ, this]
          · simp [JZ]
      · rw [blockDiagonal'_apply_ne _ _ _ hi]
        split_ifs with hj
        · rw [c.repr_self, Finsupp.single_apply, ite_eq_right]
          intro h; exact hi (congrArg Sigma.fst h).symm
        · simp
    · rw [hinr, hR0]; simp
  rw [hmat]
  refine dec_blockDiagonal _ fun i => ?_
  have h2 := i.2
  have h3 := hge i h2
  have h4 := hfib i
  exact hF K (e i - 1) _ hK (by omega) (by omega) (σ i) rfl
end TORNIL
