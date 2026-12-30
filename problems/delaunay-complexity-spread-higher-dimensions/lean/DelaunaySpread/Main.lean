/-
Copyright (c) 2026 Theo Coates. Released under Apache 2.0.
Written by an AI model (Claude Opus 5.6, Anthropic); not checked by a human mathematician.

The theorems.
-/
import DelaunaySpread.Config
import DelaunaySpread.Grid

namespace DelaunaySpread

/-- The sets in dimension 4, with explicit constants, for every real `r ≥ 4`. -/
theorem dim_four_explicit (r : ℝ) (hr : 4 ≤ r) : ∃ S : Finset (Pt 4), GeneralPosition S ∧
    (S : Set (Pt 4)).Nontrivial ∧ r / 4 ≤ spread S ∧ spread S ≤ 1.1 * r ∧
    (∃ K, IsDelaunayTriangulation S K) ∧
    ∀ K, IsDelaunayTriangulation S K → 0.05 * r ^ 5 ≤ (numEdges K : ℝ) := by
  obtain ⟨G, h0, hG, hGc⟩ := grid4 hr
  obtain ⟨hN1, hN2, hN3⟩ := slices hr
  obtain ⟨S, hS, hnt, hcard, hlo, hhi, hK⟩ := config (m := 2) (by norm_num) hr le_rfl _ hN1 hN2 G
    h0 hG ∅ (by simp) (by simp) (by simp)
  have hG5 : 5 < G.card := by
    have : (5 : ℝ) < G.card := by nlinarith
    exact_mod_cast this
  refine ⟨S, hS, hnt, hlo, hhi.trans ?_, ⟨_, isDelaunayTriangulation_delaunayComplex S hS ?_⟩, ?_⟩
  · rw [div_le_iff₀ (by norm_num)]; linarith
  · rw [hcard]; nlinarith
  · intro K hDT
    refine (edges4 hr hN3 hGc).trans ?_
    exact_mod_cast hK K hDT

/-- **Dimension 4.** There are point sets in general position of arbitrarily large spread `Δ` such
that every Delaunay triangulation has at least `0.03 Δ ^ 5` edges. -/
theorem dim_four (B : ℝ) : ∃ S : Finset (Pt 4), GeneralPosition S ∧
    (S : Set (Pt 4)).Nontrivial ∧ B ≤ spread S ∧ (∃ K, IsDelaunayTriangulation S K) ∧
    ∀ K, IsDelaunayTriangulation S K → 0.03 * spread S ^ 5 ≤ (numEdges K : ℝ) := by
  obtain ⟨S, h1, h2, h3, h4, h5, h6⟩ := dim_four_explicit (max 4 (4 * B)) (le_max_left _ _)
  have hr := le_max_left 4 (4 * B)
  have hB := le_max_right 4 (4 * B)
  set r := max 4 (4 * B)
  refine ⟨S, h1, h2, by linarith, h5, fun K hK => le_trans ?_ (h6 K hK)⟩
  have h7 : spread S ^ 5 ≤ (1.1 * r) ^ 5 := pow_le_pow_left₀ (by linarith) h4 5
  have h8 : 0 < r ^ 5 := by positivity
  have h9 : (1.1 * r) ^ 5 = 1.61051 * r ^ 5 := by ring
  rw [h9] at h7
  linarith

/-- **Every dimension `d ≥ 3`.** There are point sets in general position of arbitrarily large
spread `Δ` such that every Delaunay triangulation has at least `c Δ ^ (2 d - 3)` edges, where
`c > 0` depends only on `d`. -/
theorem every_dim (d : ℕ) (hd : 3 ≤ d) : ∃ c : ℝ, 0 < c ∧ ∀ B : ℝ, ∃ S : Finset (Pt d),
    GeneralPosition S ∧ (S : Set (Pt d)).Nontrivial ∧ B ≤ spread S ∧
    (∃ K, IsDelaunayTriangulation S K) ∧
    ∀ K, IsDelaunayTriangulation S K → c * spread S ^ (2 * d - 3) ≤ (numEdges K : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have hm : 0 < m := by omega
  have he : 2 * (m + 2) - 3 = 2 * m + 1 := by omega
  rw [he]
  set q : ℝ := 4 * (m + 1) with hq
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hq0 : 0 < q := by positivity
  refine ⟨1 / (2 * q ^ (2 * m) * 1.1 ^ (2 * m + 1)), by positivity, fun B => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (max 1 B)
  have hn1 : (1 : ℝ) ≤ n := (le_max_left _ _).trans hn
  have hnB : B ≤ n := (le_max_right _ _).trans hn
  set r : ℝ := q * n with hr
  have hr4 : 4 ≤ r := by rw [hr, hq]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m) (by linarith : (0 : ℝ) ≤ n)]
  let G : Finset (Fin m → ℤ) := Fintype.piFinset fun _ => Finset.Icc 0 (n : ℤ)
  have hGc : G.card = (n + 1) ^ m := by
    simp [G, Fintype.card_piFinset]
  have hG : ∀ z ∈ G, 4 * ∑ i, (z i : ℝ) ^ 2 + 1 ≤ 3 * r ^ 2 / 4 := by
    intro z hz
    have h1 : ∑ i, (z i : ℝ) ^ 2 ≤ ∑ _i : Fin m, (n : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h2 := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hz i)
      have h3 : (0 : ℝ) ≤ z i := by exact_mod_cast h2.1
      have h4 : (z i : ℝ) ≤ n := by exact_mod_cast h2.2
      exact pow_le_pow_left₀ h3 h4 2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 : 1 ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
    have h3 : 3 * r ^ 2 / 4 = 12 * (m + 1) ^ 2 * (n : ℝ) ^ 2 := by rw [hr, hq]; ring
    rw [h3]
    have h4 : (4 * (m : ℝ) + 1) * (n : ℝ) ^ 2 ≤ 12 * (m + 1) ^ 2 * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    linarith
  obtain ⟨hN1, hN2, hN3⟩ := slices hr4
  obtain ⟨S, hS, hnt, hcard, hlo, hhi, hK⟩ := config hm hr4 le_rfl _ hN1 hN2 G
    (by simp [G]) hG ∅ (by simp) (by simp) (by simp)
  have hhi : spread S ≤ 1.1 * r := by
    refine hhi.trans ?_
    rw [div_le_iff₀ (by norm_num)]; linarith
  refine ⟨S, hS, hnt, ?_, ⟨_, isDelaunayTriangulation_delaunayComplex S hS ?_⟩, ?_⟩
  · refine le_trans ?_ hlo
    rw [hr, hq]
    nlinarith
  · have h1 : m + 1 ≤ G.card := by
      rw [hGc]
      have hn' : 1 ≤ n := by exact_mod_cast hn1
      calc m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
        _ ≤ (n + 1) ^ m := Nat.pow_le_pow_left (by omega) m
    rw [hcard]
    nlinarith
  · intro K hDT
    have h1 : ((⌊r / 2⌋₊ + 1 : ℕ) : ℝ) * ((G.card : ℝ) * G.card) ≤ numEdges K := by
      exact_mod_cast hK K hDT
    refine le_trans ?_ h1
    have h2 : (n : ℝ) ^ m ≤ G.card := by
      rw [hGc]; push_cast
      exact pow_le_pow_left₀ (by linarith) (by linarith) m
    have h3 : (n : ℝ) ^ m * (n : ℝ) ^ m ≤ (G.card : ℝ) * G.card :=
      mul_le_mul h2 h2 (by positivity) (by positivity)
    have h4 : r / 2 * ((n : ℝ) ^ m * (n : ℝ) ^ m)
        ≤ ((⌊r / 2⌋₊ + 1 : ℕ) : ℝ) * ((G.card : ℝ) * G.card) :=
      mul_le_mul hN3 h3 (by positivity) (by positivity)
    refine le_trans ?_ h4
    have h5 : spread S ^ (2 * m + 1) ≤ (1.1 * r) ^ (2 * m + 1) :=
      pow_le_pow_left₀ (le_trans (by linarith) hlo) hhi _
    calc 1 / (2 * q ^ (2 * m) * 1.1 ^ (2 * m + 1)) * spread S ^ (2 * m + 1)
        ≤ 1 / (2 * q ^ (2 * m) * 1.1 ^ (2 * m + 1)) * (1.1 * r) ^ (2 * m + 1) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = r / 2 * ((n : ℝ) ^ m * (n : ℝ) ^ m) := by
          have e1 : r ^ (2 * m) = q ^ (2 * m) * ((n : ℝ) ^ m * (n : ℝ) ^ m) := by
            rw [hr, mul_pow q (n : ℝ), two_mul, pow_add (n : ℝ)]
          have e2 : q ^ (2 * m) ≠ 0 := by positivity
          have e3 : (1.1 : ℝ) ^ (2 * m + 1) ≠ 0 := by positivity
          rw [mul_pow (1.1 : ℝ) r, pow_succ r (2 * m), e1]
          generalize q ^ (2 * m) = u at e2 ⊢
          generalize (1.1 : ℝ) ^ (2 * m + 1) = v at e3 ⊢
          field_simp

lemma numEdges_le_complexity {d : ℕ} {S : Finset (Pt d)}
    {K : Geometry.SimplicialComplex ℝ (Pt d)} (hK : IsDelaunayTriangulation S K) :
    numEdges K ≤ complexity K :=
  Set.ncard_le_ncard (fun _ hs => hs.1)
    (S.powerset.finite_toSet.subset fun s hs => by simpa using hK.subset s hs)

/-- **Erickson's conjecture is false in every dimension `d ≥ 4`**, even for point sets in general
position. -/
theorem not_ericksonConjecture (d : ℕ) (hd : 4 ≤ d) : ¬ EricksonConjecture d := by
  rintro ⟨C, hC⟩
  obtain ⟨c, hc, H⟩ := every_dim d (by omega)
  obtain ⟨S, hS, hnt, hB, ⟨K, hK⟩, hE⟩ := H (max 1 (C / c + 1))
  have h1 : 1 ≤ spread S := (le_max_left _ _).trans hB
  have h2 : C / c + 1 ≤ spread S := (le_max_right _ _).trans hB
  have h3 : c * spread S ^ (2 * d - 3) ≤ C * spread S ^ d :=
    (hE K hK).trans (le_trans (by exact_mod_cast numEdges_le_complexity hK) (hC S hnt hS K hK))
  have h4 : spread S ^ (d + 1) ≤ spread S ^ (2 * d - 3) := pow_le_pow_right₀ h1 (by omega)
  have h5 : 0 < spread S ^ d := by positivity
  have h6 : c * (spread S * spread S ^ d) ≤ C * spread S ^ d := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) h3
    rwa [← pow_succ']
  have h7 : c * spread S ≤ C := by
    refine le_of_mul_le_mul_right ?_ h5
    linarith
  have h8 : C < c * spread S := by
    have : C / c < spread S := by linarith
    rwa [div_lt_iff₀ hc, mul_comm] at this
  linarith

/-! ### Dense sets in dimension 4 -/

/-- **Dense sets in dimension 4.** There are arbitrarily large sets of `n` points in general
position whose spread is between two constant multiples of `n ^ (1/4)`, and such that every Delaunay
triangulation has at least a constant times `n ^ (5/4)` edges. -/
theorem dim_four_dense : ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ ∀ B : ℕ,
    ∃ S : Finset (Pt 4), B ≤ S.card ∧ GeneralPosition S ∧
      c₁ * (S.card : ℝ) ^ (1 / 4 : ℝ) ≤ spread S ∧ spread S ≤ c₂ * (S.card : ℝ) ^ (1 / 4 : ℝ) ∧
      (∃ K, IsDelaunayTriangulation S K) ∧
      ∀ K, IsDelaunayTriangulation S K →
        c₃ * (S.card : ℝ) ^ (5 / 4 : ℝ) ≤ (numEdges K : ℝ) := by
  classical
  refine ⟨1 / 12, 7, 0.05 / 3 ^ 5, by norm_num, by norm_num, by norm_num, fun B => ?_⟩
  set n := max 4 B with hn
  have hn4 : 4 ≤ n := le_max_left _ _
  have hnB : B ≤ n := le_max_right _ _
  have hr : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  obtain ⟨G, h0, hG, hGc⟩ := grid4 hr
  obtain ⟨hN1, hN2, hN3⟩ := slices hr
  obtain ⟨X, hXc, hX1, hX2, hX3⟩ := box n hn4
  obtain ⟨S, hS, hnt, hcard, hlo, hhi, hK⟩ := config (m := 2) (R0 := 6 * n) (by norm_num) hr
    (by linarith) _ hN1 hN2 G h0 hG X hX1 hX2 hX3
  -- the number of points has order `n ^ 4`
  have hGu : G.card ≤ (2 * n + 1) ^ 2 := by
    have hsub : G ⊆ Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n := by
      intro z hz
      refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
      have h1 := hG z hz
      have h2 := Finset.single_le_sum (f := fun i => (z i : ℝ) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have h3 : (z i : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
      have h4 := abs_le_of_sq_le_sq' h3 (by linarith)
      exact ⟨by exact_mod_cast h4.1, by exact_mod_cast h4.2⟩
    refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
    rw [Fintype.card_piFinset]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; omega
  have hNu : ⌊(n : ℝ) / 2⌋₊ + 1 ≤ n := by
    have h1 := Nat.floor_le (show (0 : ℝ) ≤ n / 2 by linarith)
    have h2 : ((⌊(n : ℝ) / 2⌋₊ + 1 : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast h2
  have hlow : n ^ 4 ≤ S.card := by
    rw [hcard, hXc]
    exact (Nat.pow_le_pow_left (Nat.le_succ n) 4).trans (Nat.le_add_left _ _)
  have hupp : S.card ≤ (3 * n) ^ 4 := by
    rw [hcard, hXc]
    have h1 : (⌊(n : ℝ) / 2⌋₊ + 1) * (G.card * 2) ≤ n * ((3 * n) ^ 2 * 2) :=
      Nat.mul_le_mul hNu (Nat.mul_le_mul_right 2
        (hGu.trans (Nat.pow_le_pow_left (by omega) 2)))
    have h2 : (n + 1) ^ 4 ≤ (2 * n) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h3 : n ^ 3 * 4 ≤ n ^ 3 * n := Nat.mul_le_mul_left _ hn4
    calc _ ≤ n * ((3 * n) ^ 2 * 2) + (2 * n) ^ 4 := Nat.add_le_add h1 h2
      _ ≤ (3 * n) ^ 4 := by ring_nf at h3 ⊢; omega
  set t : ℝ := (S.card : ℝ) ^ (1 / 4 : ℝ) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ht4 : t ^ 4 = S.card := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  have ht5 : (S.card : ℝ) ^ (5 / 4 : ℝ) = t ^ 5 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  have h1 : (n : ℝ) ≤ t := by
    refine le_of_pow_le_pow_left₀ four_ne_zero ht0 ?_
    rw [ht4]; exact_mod_cast hlow
  have h2 : t ≤ 3 * n := by
    refine le_of_pow_le_pow_left₀ four_ne_zero (by positivity) ?_
    rw [ht4]; exact_mod_cast hupp
  refine ⟨S, ?_, hS, by linarith, hhi.trans ?_,
    ⟨_, isDelaunayTriangulation_delaunayComplex S hS ?_⟩, ?_⟩
  · exact hnB.trans ((Nat.le_self_pow four_ne_zero n).trans hlow)
  · rw [div_le_iff₀ (by norm_num)]; linarith
  · refine le_trans ?_ hlow
    calc 4 + 1 ≤ 4 ^ 4 := by norm_num
      _ ≤ n ^ 4 := Nat.pow_le_pow_left hn4 4
  · intro K hDT
    rw [ht5]
    have h3 : 0.05 * (n : ℝ) ^ 5 ≤ numEdges K := (edges4 hr hN3 hGc).trans (by exact_mod_cast hK K hDT)
    refine le_trans ?_ h3
    have h4 : t ^ 5 ≤ (3 * n) ^ 5 := pow_le_pow_left₀ ht0 h2 5
    rw [mul_pow] at h4
    linarith

end DelaunaySpread
