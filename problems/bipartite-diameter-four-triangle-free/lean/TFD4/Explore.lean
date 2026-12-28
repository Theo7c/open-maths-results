import TFD4.Defs

/-!
# The exploration bound (Step 0), without entropy

`Φ` is the set of homomorphisms. An explored set `S` carries a weight `Q` that depends only on the
coordinates in `S` and has total at most 1 there. Instead of summing over partial maps we sum over all maps
`W → V` and compare with `|V| ^ (|W| - |S|)`.
-/

open Finset Real

namespace TFD4

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V]

/-- Resampling one coordinate. -/
theorem sum_update (v : W) (F : (W → V) → ℝ) :
    ∑ f, ∑ u, F (Function.update f v u) = Fintype.card V * ∑ f, F f := by
  let e : ((W → V) × V) ≃ ((W → V) × V) :=
    { toFun := fun p => (Function.update p.1 v p.2, p.1 v)
      invFun := fun p => (Function.update p.1 v p.2, p.1 v)
      left_inv := by rintro ⟨f, u⟩; simp
      right_inv := by rintro ⟨f, u⟩; simp }
  have h := e.sum_comp fun p => F p.1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [e, Equiv.coe_fn_mk, sum_const, card_univ, nsmul_eq_mul] at h
  rw [h, mul_sum]

open Classical in
/-- Homomorphisms as plain functions. -/
noncomputable def Phi (H : SimpleGraph W) (G : SimpleGraph V) : Finset (W → V) :=
  univ.filter fun f => ∀ a b, H.Adj a b → G.Adj (f a) (f b)

open Classical in
/-- Common neighbourhood of the image of `P`. -/
noncomputable def cn (G : SimpleGraph V) (P : Finset W) (f : W → V) : Finset V :=
  univ.filter fun u => ∀ y ∈ P, G.Adj (f y) u

/-- `F(P)`, summed (not averaged) over all homomorphisms. -/
noncomputable def cost (H : SimpleGraph W) (G : SimpleGraph V) (P : Finset W) : ℝ :=
  ∑ f ∈ Phi H G, log #(cn G P f)

variable {H : SimpleGraph W} {G : SimpleGraph V}

theorem mem_cn {P : Finset W} {f : W → V} (hf : f ∈ Phi H G) {v : W} (hP : ∀ y ∈ P, H.Adj y v) :
    f v ∈ cn G P f := by
  simp only [Phi, mem_filter, mem_univ, true_and] at hf
  simp only [cn, mem_filter, mem_univ, true_and]
  exact fun y hy => hf _ _ (hP y hy)

theorem cost_anti {P P' : Finset W} (h : P ⊆ P') {v : W} (hP : ∀ y ∈ P', H.Adj y v) :
    cost H G P' ≤ cost H G P := by
  refine sum_le_sum fun f hf => log_le_log ?_ ?_
  · exact_mod_cast card_pos.2 ⟨_, mem_cn hf hP⟩
  · refine Nat.cast_le.2 (card_le_card fun u hu => ?_)
    simp only [cn, mem_filter, mem_univ, true_and] at hu ⊢
    exact fun y hy => hu y (h hy)

/-- `S` can be explored at total cost `c`. -/
def Reach (H : SimpleGraph W) (G : SimpleGraph V) (S : Finset W) (c : ℝ) : Prop :=
  ∃ Q : (W → V) → ℝ, (∀ f, 0 ≤ Q f) ∧ (∀ f ∈ Phi H G, 0 < Q f) ∧
    (∀ f g, (∀ w ∈ S, f w = g w) → Q f = Q g) ∧
    (∑ f, Q f) * (Fintype.card V : ℝ) ^ #S ≤ (Fintype.card V : ℝ) ^ Fintype.card W ∧
    ∑ f ∈ Phi H G, -log (Q f) ≤ c

theorem Reach.mono {S : Finset W} {c c' : ℝ} (h : Reach H G S c) (hc : c ≤ c') : Reach H G S c' := by
  obtain ⟨Q, h1, h2, h3, h4, h5⟩ := h
  exact ⟨Q, h1, h2, h3, h4, h5.trans hc⟩

open Classical in
/-- Exploring one more vertex from explored neighbours. -/
theorem Reach.step {S : Finset W} {c : ℝ} (h : Reach H G S c) {v : W} (hv : v ∉ S) {P : Finset W}
    (hPS : P ⊆ S) (hP : ∀ y ∈ P, H.Adj y v) : Reach H G (insert v S) (c + cost H G P) := by
  obtain ⟨Q, h1, h2, h3, h4, h5⟩ := h
  have hcn : ∀ f g : W → V, (∀ w ∈ S, f w = g w) → cn G P f = cn G P g := by
    intro f g hfg
    ext u
    simp only [cn, mem_filter, mem_univ, true_and]
    exact forall₂_congr fun y hy => by rw [hfg y (hPS hy)]
  refine ⟨fun f => if f v ∈ cn G P f then Q f / #(cn G P f) else 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    dsimp only
    split_ifs
    · exact div_nonneg (h1 f) (Nat.cast_nonneg _)
    · exact le_rfl
  · intro f hf
    have hm := mem_cn (P := P) hf hP
    dsimp only
    rw [ite_eq_left hm]
    exact div_pos (h2 f hf) (by exact_mod_cast card_pos.2 ⟨_, hm⟩)
  · intro f g hfg
    have h' : ∀ w ∈ S, f w = g w := fun w hw => hfg w (mem_insert_of_mem hw)
    dsimp only
    rw [hcn f g h', h3 f g h', hfg v (mem_insert_self _ _)]
  · rw [card_insert_of_notMem hv, pow_succ]
    refine le_trans ?_ h4
    have e := sum_update v fun f : W → V => if f v ∈ cn G P f then Q f / #(cn G P f) else 0
    have key : ∑ f : W → V, ∑ u : V, (if Function.update f v u v ∈ cn G P (Function.update f v u) then
        Q (Function.update f v u) / #(cn G P (Function.update f v u)) else 0) ≤ ∑ f, Q f := by
      refine sum_le_sum fun f _ => ?_
      have hu : ∀ u, ∀ w ∈ S, Function.update f v u w = f w := fun u w hw =>
        Function.update_of_ne (by rintro rfl; exact hv hw) _ _
      have : ∀ u, (if Function.update f v u v ∈ cn G P (Function.update f v u) then
          Q (Function.update f v u) / #(cn G P (Function.update f v u)) else 0)
          = if u ∈ cn G P f then Q f / #(cn G P f) else 0 := by
        intro u
        rw [hcn _ f (hu u), h3 _ f (hu u), Function.update_self]
      rw [sum_congr rfl fun u _ => this u, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      rcases Nat.eq_zero_or_pos #(cn G P f) with h0 | h0
      · rw [h0]; simpa using h1 f
      · have : (0 : ℝ) < #(cn G P f) := by exact_mod_cast h0
        exact (mul_div_cancel₀ _ this.ne').le
    have hp : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ #S := by positivity
    calc _ = (Fintype.card V * ∑ f : W → V, if f v ∈ cn G P f then Q f / #(cn G P f) else 0)
          * (Fintype.card V : ℝ) ^ #S := by ring
      _ ≤ _ := by rw [← e]; exact mul_le_mul_of_nonneg_right key hp
  · have : ∀ f ∈ Phi H G, -log (if f v ∈ cn G P f then Q f / #(cn G P f) else 0)
        = -log (Q f) + log #(cn G P f) := by
      intro f hf
      have hm := mem_cn (P := P) hf hP
      have h0 : (0 : ℝ) < #(cn G P f) := by exact_mod_cast card_pos.2 ⟨_, hm⟩
      rw [ite_eq_left hm, log_div (h2 f hf).ne' h0.ne']
      ring
    rw [sum_congr rfl this, sum_add_distrib]
    exact add_le_add h5 le_rfl

/-- Exploring a set of vertices, each at cost at most `b`. -/
theorem Reach.absorb {S : Finset W} {c b : ℝ} (h : Reach H G S c) (T : Finset W)
    (hT : ∀ v ∈ T, v ∉ S → ∃ P ⊆ S, (∀ y ∈ P, H.Adj y v) ∧ cost H G P ≤ b) :
    Reach H G (S ∪ T) (c + #(T \ S) * b) := by
  induction T using Finset.induction_on with
  | empty => simpa using h
  | insert v T hv ih =>
    have ih := ih fun w hw => hT w (mem_insert_of_mem hw)
    by_cases hS : v ∈ S
    · rwa [union_insert, insert_eq_of_mem (mem_union_left _ hS), insert_sdiff_of_mem _ hS]
    · obtain ⟨P, hPS, hP, hb⟩ := hT v (mem_insert_self _ _) hS
      have := ih.step (v := v) (by simp [hS, hv]) (hPS.trans subset_union_left) hP
      rw [union_insert, insert_sdiff_of_notMem _ hS, card_insert_of_notMem (by simp [hv])]
      refine this.mono ?_
      push_cast
      linarith

/-- The first edge, with weight `w`. -/
theorem Reach.start {x y : W} (hxy : x ≠ y) (w : V → V → ℝ) (hw : ∀ a b, 0 ≤ w a b)
    (hpos : ∀ f ∈ Phi H G, 0 < w (f x) (f y)) (hne : (Phi H G).Nonempty) :
    Reach H G {x, y} (#(Phi H G) * log (∑ a, ∑ b, w a b) - ∑ f ∈ Phi H G, log (w (f x) (f y))) := by
  set Z := ∑ a, ∑ b, w a b with hZ
  have hZ0 : 0 < Z := by
    obtain ⟨f, hf⟩ := hne
    calc 0 < w (f x) (f y) := hpos f hf
      _ ≤ ∑ b, w (f x) b := single_le_sum (f := fun b => w (f x) b) (fun b _ => hw _ b) (mem_univ _)
      _ ≤ Z := single_le_sum (f := fun a => ∑ b, w a b) (fun a _ => sum_nonneg fun b _ => hw a b) (mem_univ _)
  refine ⟨fun f => w (f x) (f y) / Z, fun f => div_nonneg (hw _ _) hZ0.le,
    fun f hf => div_pos (hpos f hf) hZ0, ?_, ?_, ?_⟩
  · intro f g h
    dsimp only
    rw [h x (by simp), h y (by simp)]
  · have e1 := sum_update y fun f : W → V => w (f x) (f y) / Z
    have e2 := sum_update x fun f : W → V => ∑ b, w (f x) b / Z
    simp only [Function.update_self, Function.update_of_ne hxy] at e1 e2
    have e3 : ∑ a, ∑ b, w a b / Z = 1 := by
      simp_rw [← sum_div]; rw [← hZ]; exact div_self hZ0.ne'
    simp only [e3, sum_const, card_univ, Fintype.card_fun, nsmul_eq_mul, mul_one] at e2
    rw [card_pair hxy]
    push_cast at e2
    rw [e2, e1]
    exact le_of_eq (by ring)
  · refine le_of_eq ?_
    rw [sum_congr rfl fun f hf => by rw [log_div (hpos f hf).ne' hZ0.ne']]
    simp only [neg_sub, sum_sub_distrib, sum_const, nsmul_eq_mul]

/-- Everything explored: Gibbs' inequality. -/
theorem Reach.finish {c : ℝ} (h : Reach H G univ c) (hne : (Phi H G).Nonempty) [Nonempty V] :
    #(Phi H G) * log #(Phi H G) ≤ c := by
  obtain ⟨Q, h1, h2, -, h4, h5⟩ := h
  have hV : (0 : ℝ) < (Fintype.card V : ℝ) ^ Fintype.card W := by
    have : 0 < Fintype.card V := Fintype.card_pos
    positivity
  have hS : ∑ f, Q f ≤ 1 := by
    rw [card_univ] at h4
    exact le_of_mul_le_mul_right (by simpa using h4) hV
  have hS' : ∑ f ∈ Phi H G, Q f ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun f _ _ => h1 f).trans hS
  have hc : (0 : ℝ) < #(Phi H G) := by exact_mod_cast card_pos.2 hne
  have key : ∑ f ∈ Phi H G, (log #(Phi H G) - -log (Q f)) ≤ ∑ f ∈ Phi H G, (#(Phi H G) * Q f - 1) := by
    refine sum_le_sum fun f hf => ?_
    have := log_le_sub_one_of_pos (mul_pos hc (h2 f hf))
    rw [log_mul hc.ne' (h2 f hf).ne'] at this
    linarith
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, mul_one] at key
  nlinarith [mul_le_mul_of_nonneg_left hS' hc.le]

end TFD4
