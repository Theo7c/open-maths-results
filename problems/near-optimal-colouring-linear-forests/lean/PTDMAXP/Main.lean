import PTDMAXP.Peel
import PTDMAXP.Extend
import PTDMAXP.Linear
import PTDMAXP.Gyarfas

/-! # Theorem 6 and the statement for forests -/

namespace PTDMAXP
open SimpleGraph Finset PTDMAX PTD
open scoped Classical

theorem theorem6 : Theorem6 := by
  intro n m hn hm1
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 3 := ⟨n - 3, by omega⟩
  obtain ⟨h, c0, hB⟩ := lemmaB r m hm1
  obtain ⟨k2, hND⟩ := lemmaND r h m
  let c := c0 + (h + 1) * r + 8 * m * r + 3
  let k := (9 * m) ^ c * k2
  obtain ⟨D, hD⟩ := hND (k + 2 * (h * r) + 1)
  refine ⟨D + k + h * r + c0, fun V _ G ⟨hG1, hF⟩ => ?_⟩
  cases nonempty_fintype V
  set q := max (D + k + h * r + c0) G.cliqueNum with hq
  have hq1 : D + k + h * r + c0 ≤ q := le_max_left _ _
  have hq2 : ∀ L, IsLine G L → #L ≤ q := fun L hL =>
    (IsClique.card_le_cliqueNum (by intro a ha b hb hab; exact hL.1 a ha b hb hab)).trans
      (le_max_right _ _)
  obtain ⟨N, X, L, F, S, P, hX0, hend⟩ := exists_peel (c := c) (by simp only [c]; omega)
    fun 𝓛 X h1 h2 => hB V G hF hG1 𝓛 X h1 h2
  have hc1 : (h + 1) * r + 1 < c := by simp only [c]; omega
  have hc2 : c0 ≤ c := by simp only [c]; omega
  -- colouring of the rest
  obtain ⟨g, g1, g2⟩ := gyarfas (by omega) (no_long_path hG1) c (X N) fun Q hQ hQc => by
    obtain ⟨T, hT, hTl⟩ := exists_line (G := G) Q fun u hu v hv huv => hQc hu hv huv
    exact (card_le_card (subset_inter hT hQ)).trans (hend T hTl).le
  set 𝒯 := (range N).filter fun i => q < #(L i) + k + h * r with h𝒯
  have h𝒯N : ∀ i ∈ 𝒯, i < N := fun i hi => mem_range.1 (mem_filter.1 hi).1
  have pd := P.pd hX0 hF hc1 hc2 (c' := 8 * m * r + 1) (by simp only [c]; omega) h𝒯N
  have hsp : ∀ a, Split G F (Qset G c X) ((X N).filter fun z => g z = a) (k + 2 * (h * r) + 1) 𝒯 k2 := by
    intro a
    refine hD V G hF hG1 𝒯 L F _ S _ pd (fun u hu v hv huv => ?_) fun i hi => ?_
    · obtain ⟨u1, u2⟩ := mem_filter.1 hu
      obtain ⟨v1, v2⟩ := mem_filter.1 hv
      exact g2 u u1 v v1 huv (u2.trans v2.symm)
    · have h1 := P.F4 i (h𝒯N i hi)
      rw [inter_eq_left.2 (P.P1 hX0 hF hc1 hc2 (h𝒯N i hi))] at h1
      have h2 := (mem_filter.1 hi).2
      omega
  choose e e1 e2 using fun a => (hsp a).good
  let cs : V → ℕ := fun z => g z * k2 + e (g z) z
  have cs1 : ∀ z ∈ X N, cs z < k := fun z hz => by
    have := e1 (g z) z
    calc cs z < (g z + 1) * k2 := by simp only [cs]; rw [add_mul]; omega
      _ ≤ k := Nat.mul_le_mul_right _ (g1 z hz)
  have csd : ∀ z, cs z / k2 = g z ∧ cs z % k2 = e (g z) z := fun z => by
    have := e1 (g z) z
    simp only [cs]
    rw [Nat.add_comm (g z * _), Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt this,
      Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt this]
    exact ⟨rfl, rfl⟩
  have cs2 : ∀ u ∈ X N, ∀ v ∈ X N, G.Adj u v → cs u ≠ cs v := fun u hu v hv huv h' =>
    g2 u hu v hv huv (by rw [← (csd u).1, ← (csd v).1, h'])
  have main : ∀ j ≤ N, ∃ col : V → ℕ, (∀ v ∈ X (N - j), col v < q) ∧
      (∀ u ∈ X (N - j), ∀ v ∈ X (N - j), G.Adj u v → col u ≠ col v) ∧
      ∀ v ∈ X N, col v = cs v := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨cs, fun v hv => (cs1 v hv).trans_le (by omega), cs2, fun _ _ => rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨col, a1, a2, a3⟩ := ih (by omega)
      obtain ⟨i, hi, hiN⟩ : ∃ i, i + 1 = N - j ∧ i < N := ⟨N - j - 1, by omega, by omega⟩
      have hi' : N - (j + 1) = i := by omega
      rw [← hi] at a1 a2
      have hX := P.X1 i hiN
      have hFX : F i ⊆ X i := (P.F1 i hiN).trans inter_subset_right
      have hXF : X i = X (i + 1) ∪ F i := by rw [hX, sdiff_union_of_subset hFX]
      have hQN := P.P2 (i := i) hiN.le
      obtain ⟨col', b1, b2, b3⟩ := extend (k := k) (h := h) hF (P.line i hiN).1 (P.S1 i hiN).1
        (P.S1 i hiN).2.2
        ((P.F1 i hiN).trans inter_subset_left) (fun y hy h' => by
          rw [hX] at h'; exact (mem_sdiff.1 h').2 hy) (hXF ▸ P.P1 hX0 hF hc1 hc2 hiN) (P.F2 i hiN)
        (fun y hy u hu hyu => P.P3 hiN hy (P.anti (Nat.le_succ i) hiN hu) hyu)
        (fun u hu => by rw [a3 u (hQN hu)]; exact cs1 u (hQN hu)) a1 a2 (hq2 _ (P.line i hiN).1)
        fun ht p => by
          obtain ⟨good, w1, w2, w3⟩ := e2 (p / k2) i (mem_filter.2 ⟨mem_range.2 hiN, ht⟩) (p % k2)
          refine ⟨good, w1, w2, fun y hy z hz hzp => ?_⟩
          rw [a3 z (hQN hz)] at hzp
          have := csd z
          rw [hzp] at this
          exact w3 y hy z (mem_filter.2 ⟨hQN hz, this.1.symm⟩) hz (by rw [this.1]; exact this.2.symm)
      rw [hi', hXF]
      exact ⟨col', b1, b2, fun v hv => (b3 v (P.anti (by omega) le_rfl hv)).trans (a3 v hv)⟩
  obtain ⟨col, a1, a2, -⟩ := main N le_rfl
  rw [Nat.sub_self, hX0] at a1 a2
  have hcol : G.Colorable q := ⟨Coloring.mk (fun v => (⟨col v, a1 v (mem_univ _)⟩ : Fin q))
    fun {u v} huv h' => a2 u (mem_univ _) v (mem_univ _) huv (congrArg Fin.val h')⟩
  exact hcol.chromaticNumber_le

theorem forestStatement : ForestStatement := forestStatement_of theorem6

end PTDMAXP

#print axioms PTDMAXP.theorem6
#print axioms PTDMAXP.forestStatement
