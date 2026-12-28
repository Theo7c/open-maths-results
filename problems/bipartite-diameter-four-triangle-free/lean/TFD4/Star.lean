import TFD4.Compare

/-!
# Lemma 2: double stars in triangle-free graphs, and formula (0)
-/

open Finset Real

namespace TFD4

variable {V : Type*} [Fintype V]

theorem edge_bound (p' q' : ℕ) (K : ℝ) (hK : ∀ z ∈ Set.Icc (0 : ℝ) 1, split (p' + 1) (q' + 1) z ≤ K)
    (i j n : ℝ) (hi : 0 < i) (hj : 0 < j) (hn : i + j ≤ n) :
    j ^ p' * i ^ q' + i ^ p' * j ^ q' ≤ (1 / i + 1 / j) * (K * n ^ (p' + q' + 1)) := by
  have hs : 0 < i + j := by positivity
  have h := hK (i / (i + j)) ⟨by positivity, (div_le_one hs).2 (by linarith)⟩
  have h1 : 1 - i / (i + j) = j / (i + j) := by field_simp; ring
  have h2 : split (p' + 1) (q' + 1) (i / (i + j)) =
      (i ^ (p' + 1) * j ^ (q' + 1) + i ^ (q' + 1) * j ^ (p' + 1)) / (i + j) ^ (p' + q' + 2) := by
    rw [split, h1]; simp only [div_pow]; field_simp; ring
  rw [h2, div_le_iff₀ (by positivity)] at h
  have hK0 : 0 ≤ K := by
    have := hK 0 ⟨le_rfl, zero_le_one⟩
    simpa [split] using this
  have h3 : j ^ p' * i ^ q' + i ^ p' * j ^ q' =
      (1 / i + 1 / j) * ((i ^ (p' + 1) * j ^ (q' + 1) + i ^ (q' + 1) * j ^ (p' + 1)) / (i + j)) := by
    field_simp; ring
  rw [h3]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ hs]
  calc _ ≤ K * (i + j) ^ (p' + q' + 2) := h
    _ = K * (i + j) ^ (p' + q' + 1) * (i + j) := by ring
    _ ≤ _ := by gcongr

open Classical in
theorem dsum_le (G : SimpleGraph V) (hG : G.CliqueFree 3) (p' q' : ℕ) (K : ℝ)
    (hK : ∀ z ∈ Set.Icc (0 : ℝ) 1, split (p' + 1) (q' + 1) z ≤ K) :
    (dsum G p' q' : ℝ) ≤ K * (Fintype.card V : ℝ) ^ (p' + q' + 2) := by
  set n : ℝ := ((Fintype.card V : ℕ) : ℝ) with hn
  have hK0 : 0 ≤ K := by
    have := hK 0 ⟨le_rfl, zero_le_one⟩
    simpa [split] using this
  have hd : ∀ u v, G.Adj u v → (0 : ℝ) < dg G u := fun u v h => by
    unfold dg; exact_mod_cast card_pos.2 ⟨v, by simpa using h⟩
  have hdis : ∀ u v, G.Adj u v → (dg G u : ℝ) + dg G v ≤ n := by
    intro u v h
    have : Disjoint (univ.filter fun z => G.Adj u z) (univ.filter fun z => G.Adj v z) := by
      rw [disjoint_left]
      intro z hz hz'
      simp only [mem_filter, mem_univ, true_and] at hz hz'
      exact hG {u, v, z} (SimpleGraph.is3Clique_triple_iff.2 ⟨h, hz, hz'⟩)
    have h2 := card_le_univ ((univ.filter fun z => G.Adj u z) ∪ (univ.filter fun z => G.Adj v z))
    rw [card_union_of_disjoint this] at h2
    rw [hn]; unfold dg; exact_mod_cast h2
  let g : V → V → ℝ := fun u v => if G.Adj u v then (dg G v : ℝ) ^ p' * (dg G u : ℝ) ^ q' else 0
  have e0 : (dsum G p' q' : ℝ) = ∑ u, ∑ v, g u v := by simp only [g, dsum]; push_cast; rfl
  let r : V → V → ℝ := fun u v => if G.Adj u v then 1 / (dg G u : ℝ) else 0
  have e1 : ∑ u, ∑ v, r u v ≤ n := by
    calc _ ≤ ∑ _u : V, (1 : ℝ) := by
          refine sum_le_sum fun u _ => ?_
          simp only [r]
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          change (dg G u : ℝ) * (1 / dg G u) ≤ 1
          rw [mul_one_div]; exact div_self_le_one _
      _ = n := by simp [hn]
  have key : ∀ u v, g u v + g v u ≤ (r u v + r v u) * (K * n ^ (p' + q' + 1)) := by
    intro u v
    by_cases h : G.Adj u v
    · simp only [g, r, ite_eq_left h, ite_eq_left h.symm]
      exact edge_bound p' q' K hK _ _ n (hd _ _ h) (hd _ _ h.symm) (hdis _ _ h)
    · have h' : ¬ G.Adj v u := fun h' => h h'.symm
      simp [g, r, h, h']
  have s := sum_le_sum fun u (_ : u ∈ univ) => sum_le_sum fun v (_ : v ∈ univ) => key u v
  simp only [← sum_mul, sum_add_distrib] at s
  rw [sum_comm (f := fun u v => g v u), sum_comm (f := fun u v => r v u), ← e0] at s
  have h5 : 0 ≤ K * n ^ (p' + q' + 1) := by positivity
  have := mul_le_mul_of_nonneg_right e1 h5
  calc (dsum G p' q' : ℝ) ≤ n * (K * n ^ (p' + q' + 1)) := by linarith
    _ = _ := by ring

open Classical in
/-- Formula (0). -/
theorem card_doubleStar (G : SimpleGraph V) (p' q' : ℕ) :
    Nat.card (doubleStar p' q' →g G) = dsum G p' q' := by
  let e : (doubleStar p' q' →g G) ≃
      Σ e : {e : V × V // G.Adj e.1 e.2}, (Fin p' → {u // G.Adj e.1.2 u}) × (Fin q' → {u // G.Adj e.1.1 u}) :=
    { toFun := fun f => ⟨⟨(f (.inl none), f (.inr none)), f.map_rel (Or.inl rfl)⟩,
        fun i => ⟨f (.inl (some i)), f.map_rel (show (doubleStar p' q').Adj (.inr none) (.inl (some i)) from Or.inr rfl)⟩,
        fun i => ⟨f (.inr (some i)), f.map_rel (show (doubleStar p' q').Adj (.inl none) (.inr (some i)) from Or.inl rfl)⟩⟩
      invFun := fun x =>
        { toFun := fun z => match z with
            | .inl none => x.1.1.1
            | .inr none => x.1.1.2
            | .inl (some i) => (x.2.1 i).1
            | .inr (some i) => (x.2.2 i).1
          map_rel' := by
            rintro ((_ | a) | (_ | a)) ((_ | b) | (_ | b)) h <;>
              first
                | exact h.elim
                | exact x.1.2
                | exact x.1.2.symm
                | exact (x.2.1 _).2
                | exact (x.2.1 _).2.symm
                | exact (x.2.2 _).2
                | exact (x.2.2 _).2.symm
                | (rcases h with h | h <;> cases h) }
      left_inv := by
        intro f; ext z; rcases z with (_ | a) | (_ | a) <;> rfl
      right_inv := by rintro ⟨⟨⟨u, v⟩, h⟩, a, b⟩; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hc : ∀ v, Fintype.card {u // G.Adj v u} = dg G v := fun v => by
    rw [Fintype.card_subtype]; rfl
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hc]
  rw [dsum, ← Fintype.sum_prod_type' (f := fun u v => if G.Adj u v then dg G v ^ p' * dg G u ^ q' else 0),
    ← sum_filter]
  exact (sum_subtype (univ.filter fun e : V × V => G.Adj e.1 e.2) (by simp)
    (fun e : V × V => dg G e.2 ^ p' * dg G e.1 ^ q')).symm

end TFD4
