import TwoCapSplit

/-! Lets some accepted cells of a tree be proved separately (by the kernel, as in `TwoCapCell135`),
so that native evaluation is not used for them. -/

open Set
open scoped RealInnerProductSpace

namespace TwoCap
open TStar

deriving instance DecidableEq for Box

/-- no body `K` as in `TStar.Setting` has its parameters in the box -/
def Excl (b : Box) : Prop := ∀ {lam D t v : ℝ} {K : Set E3} {u0 u1 : E3}, (b.l0 : ℝ) ≤ lam →
  lam ≤ b.l1 → (b.D0 : ℝ) ≤ D → D ≤ b.D1 → Cert.ang b.i0 ≤ t → t ≤ Cert.ang b.i1 →
  ⟪u0, u1⟫ = Real.cos t → ¬ Setting K lam D v u0 u1

theorem Excl.of_cert {c : Cert} (hc : c.Checked) (hi : 0 < c.i0)
    (hm : (4 * c.tot : ℚ) / (c.N * (2 * c.N) * 1048576) < c.rhs c.m) :
    Excl ⟨c.l0, c.l1, c.D0, c.D1, c.i0, c.i1⟩ := by
  intro lam D t v K u0 u1 h1 h2 h3 h4 h5 h6 hu hK
  have ha := (Cert.tables_ok hc).t1_le
  have hpi := Real.pi_pos
  have h0 : 0 < Cert.ang c.i0 := by
    unfold Cert.ang
    have : (0 : ℝ) < c.i0 := by exact_mod_cast hi
    positivity
  exact no_setting_of_angle (h0.trans_le h5) (by
      have : t ≤ Real.pi / 2 := h6.trans ha
      linarith) hu
    (Cert.sound hc hm h1 h2 h3 h4 h5 h6) ⟨K, v, hK⟩

/-- the accepted cells that are not in the list `H` -/
def Tree.cellsBut (H : List Box) : Tree → Box → Bool
  | acc N m A B C, b => decide (b ∈ H) || (Tree.acc N m A B C).check b
  | emp, _ => true
  | cutL x s t, b => s.cellsBut H { b with l1 := x } && t.cellsBut H { b with l0 := x }
  | cutD x s t, b => s.cellsBut H { b with D1 := x } && t.cellsBut H { b with D0 := x }
  | cutA x s t, b => s.cellsBut H { b with i1 := x } && t.cellsBut H { b with i0 := x }

theorem Tree.sound_but {H : List Box} (hH : ∀ b ∈ H, Excl b) : ∀ (T : Tree) (b : Box),
    T.cover b = true → T.cellsBut H b = true → Excl b := by
  intro T
  induction T with
  | acc N m A B C =>
    intro b _ h
    simp only [cellsBut, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact hH b h
    · exact Tree.sound _ b h
  | emp => intro b h _; exact Tree.sound .emp b h
  | cutL x s t hs ht =>
    intro b g h lam D a v K u0 u1 h1 h2 h3 h4 h5 h6 hu
    simp only [cover, cellsBut, Bool.and_eq_true] at g h
    rcases le_total lam x with hx | hx
    · exact hs _ g.1 h.1 h1 hx h3 h4 h5 h6 hu
    · exact ht _ g.2 h.2 hx h2 h3 h4 h5 h6 hu
  | cutD x s t hs ht =>
    intro b g h lam D a v K u0 u1 h1 h2 h3 h4 h5 h6 hu
    simp only [cover, cellsBut, Bool.and_eq_true] at g h
    rcases le_total D x with hx | hx
    · exact hs _ g.1 h.1 h1 h2 h3 hx h5 h6 hu
    · exact ht _ g.2 h.2 h1 h2 hx h4 h5 h6 hu
  | cutA x s t hs ht =>
    intro b g h lam D a v K u0 u1 h1 h2 h3 h4 h5 h6 hu
    simp only [cover, cellsBut, Bool.and_eq_true] at g h
    rcases le_total a (Cert.ang x) with hx | hx
    · exact hs _ g.1 h.1 h1 h2 h3 h4 h5 hx hu
    · exact ht _ g.2 h.2 h1 h2 h3 h4 hx h6 hu

/-- `block`, from the exclusion of the whole box -/
theorem block_of_excl {l0 l1 D0 D1 : ℚ} (h : Excl ⟨l0, l1, D0, D1, 0, 1440⟩)
    {lam D v : ℝ} {K : Set E3} {u0 u1 : E3} (h1 : (l0 : ℝ) ≤ lam) (h2 : lam ≤ l1)
    (h3 : (D0 : ℝ) ≤ D) (h4 : D ≤ D1) : ¬ Setting K lam D v u0 u1 := by
  have key : ∀ u1 : E3, 0 ≤ ⟪u0, u1⟫ → ¬ Setting K lam D v u0 u1 := by
    intro u1 hu hK
    have hle : ⟪u0, u1⟫ ≤ 1 := by
      simpa [hK.norm_u0, hK.norm_u1] using real_inner_le_norm u0 u1
    refine h (t := Real.arccos ⟪u0, u1⟫) h1 h2 h3 h4 ?_ ?_
      (Real.cos_arccos (by linarith) hle).symm hK
    · simpa [Cert.ang] using Real.arccos_nonneg _
    · have := Real.arccos_le_pi_div_two.2 hu
      refine this.trans_eq ?_
      simp only [Cert.ang]; push_cast; ring
  intro hK
  rcases le_total 0 ⟪u0, u1⟫ with hu | hu
  · exact key u1 hu hK
  · exact key (-u1) (by rw [inner_neg_right]; linarith) (Setting_neg hK)

end TwoCap

#print axioms TwoCap.block_of_excl
#print axioms TwoCap.Tree.sound_but
