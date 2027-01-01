/- Section 6 of contact-theorem.md: counting noncontacts once the cross-polytope is present. -/
import CONTACT.Section5
import TA.Arith

set_option autoImplicit false

open Finset ContactSection4 ContactSection5

namespace TA

open Classical in
/-- Indicator of adjacency. -/
noncomputable def ind {P : Type*} (G : SimpleGraph P) (p q : P) : ℕ := if G.Adj p q then 1 else 0

lemma ind_comm {P : Type*} (G : SimpleGraph P) (p q : P) : ind G p q = ind G q p := by
  unfold ind; rw [G.adj_comm]

lemma ind_of {P : Type*} {G : SimpleGraph P} {p q : P} (h : G.Adj p q) : ind G p q = 1 := by
  unfold ind; exact if_pos h

lemma ind_not {P : Type*} {G : SimpleGraph P} {p q : P} (h : ¬ G.Adj p q) : ind G p q = 0 := by
  unfold ind; exact if_neg h

/-- Handshake. -/
lemma two_edges {P : Type*} [Fintype P] (G : SimpleGraph P) :
    2 * G.edgeSet.ncard = ∑ p, ∑ q, ind G p q := by
  classical
  have h := G.sum_degrees_eq_twice_card_edges
  have h1 : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [h1, ← h]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter]
  exact Finset.sum_congr rfl fun q _ => by unfold ind; congr

/-- The sign attached to a vertex. -/
def sg (b : Bool) : ℝ := if b then -1 else 1

lemma sg_sq (b : Bool) : sg b ^ 2 = 1 := by cases b <;> norm_num [sg]

variable {P : Type*} [Fintype P] [DecidableEq P] {d : ℕ}

/-- Coordinates, scaled by `√2`, in which the points `e v` are the vertices `±e_k`. -/
structure Coord (X : P → EuclideanSpace ℝ (Fin d)) (e : Fin d × Bool → P) (y : P → Fin d → ℝ) :
    Prop where
  inj : Function.Injective e
  dist : ∀ p q, ∑ k, (y p k - y q k) ^ 2 = 2 * ‖X p - X q‖ ^ 2
  vert : ∀ k b k', y (e (k, b)) k' = if k' = k then sg b else 0

lemma dist_vert (y : Fin d → ℝ) (k : Fin d) (b : Bool) :
    ∑ k', (y k' - if k' = k then sg b else 0) ^ 2 = sq y - 2 * sg b * y k + 1 := by
  have h : ∀ k', (y k' - if k' = k then sg b else 0) ^ 2 =
      y k' ^ 2 + if k' = k then (1 - 2 * sg b * y k') else 0 := by
    intro k'
    split_ifs
    · linear_combination sg_sq b
    · ring
  rw [Finset.sum_congr rfl fun k' _ => h k', Finset.sum_add_distrib, Finset.sum_ite_eq' univ k,
    if_pos (Finset.mem_univ k)]
  unfold sq; ring

/-- Number of axes on which a point misses both vertices. -/
noncomputable def bad (y : Fin d → ℝ) : ℕ := (univ.filter fun k => sq y ≠ 1 + 2 * |y k|).card

namespace Coord

variable {X : P → EuclideanSpace ℝ (Fin d)} {e : Fin d × Bool → P} {y : P → Fin d → ℝ}

lemma adj_iff (h : Coord X e y) (p q : P) :
    (graph X).Adj p q ↔ p ≠ q ∧ ∑ k, (y p k - y q k) ^ 2 ≠ 2 := by
  rw [graph_adj, h.dist]
  refine and_congr_right fun _ => not_congr ?_
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  constructor <;> intro h <;> linarith

lemma two_le (h : Coord X e y) (hsep : ∀ x y, x ≠ y → 1 ≤ ‖X x - X y‖) {p q : P} (hpq : p ≠ q) :
    2 ≤ ∑ k, (y p k - y q k) ^ 2 := by
  rw [h.dist]
  have := one_le_pow₀ (hsep p q hpq) (n := 2)
  linarith

lemma dist_e (h : Coord X e y) (p : P) (k : Fin d) (b : Bool) :
    ∑ k', (y p k' - y (e (k, b)) k') ^ 2 = sq (y p) - 2 * sg b * y p k + 1 := by
  simp only [h.vert]; exact dist_vert _ _ _

lemma bound (h : Coord X e y) (hsep : ∀ x y, x ≠ y → 1 ≤ ‖X x - X y‖) {p : P}
    (hp : ∀ v, e v ≠ p) (k : Fin d) : 1 + 2 * |y p k| ≤ sq (y p) := by
  have h1 := h.two_le hsep (hp (k, true)).symm
  have h2 := h.two_le hsep (hp (k, false)).symm
  rw [h.dist_e] at h1 h2
  simp only [sg, if_true, Bool.false_eq_true, if_false] at h1 h2
  rcases abs_cases (y p k) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rw [h3] <;> linarith

lemma vertex_sum (h : Coord X e y) (hsep : ∀ x y, x ≠ y → 1 ≤ ‖X x - X y‖) {p : P}
    (hp : ∀ v, e v ≠ p) : ∑ v, ind (graph X) p (e v) = d + bad (y p) := by
  have hb := h.bound hsep hp
  have hS : sq (y p) ≠ 1 := by
    intro hS
    have h0 : ∀ k, y p k = 0 := fun k => by
      have := hb k
      exact abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _))
    have : sq (y p) = 0 := by unfold sq; simp [h0]
    rw [this] at hS; norm_num at hS
  have key : ∀ k, ∑ b, ind (graph X) p (e (k, b)) =
      1 + if sq (y p) ≠ 1 + 2 * |y p k| then 1 else 0 := by
    intro k
    have a1 := (h.adj_iff p (e (k, true)))
    have a2 := (h.adj_iff p (e (k, false)))
    rw [h.dist_e, and_iff_right (hp _).symm] at a1 a2
    simp only [sg, if_true, Bool.false_eq_true, if_false] at a1 a2
    have hk := hb k
    rw [Fintype.sum_bool]
    by_cases hc : sq (y p) = 1 + 2 * |y p k|
    · rw [if_neg (not_not.2 hc)]
      have hne : |y p k| ≠ 0 := fun h0 => hS (by rw [hc, h0]; ring)
      rcases abs_cases (y p k) with ⟨h3, _⟩ | ⟨h3, h4⟩
      · rw [h3] at hc hne
        rw [ind_of (a1.2 fun h5 => hne (by linarith)),
          ind_not fun h5 => a2.1 h5 (by linarith)]
      · rw [h3] at hc hne
        rw [ind_not fun h5 => a1.1 h5 (by linarith),
          ind_of (a2.2 fun h5 => hne (by linarith))]
    · rw [if_pos hc]
      have hlt := lt_of_le_of_ne hk (Ne.symm hc)
      have h5 := le_abs_self (y p k)
      have h6 := neg_abs_le (y p k)
      rw [ind_of (a1.2 fun h7 => by linarith), ind_of (a2.2 fun h7 => by linarith)]
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun k _ => key k, Finset.sum_add_distrib]
  unfold bad
  rw [Finset.card_filter]
  simp

lemma vertex_vertex (h : Coord X e y) (w : Fin d × Bool) : ∑ v, ind (graph X) (e w) (e v) = 1 := by
  obtain ⟨k, b⟩ := w
  have key : ∀ v : Fin d × Bool, ind (graph X) (e (k, b)) (e v) = if v = (k, !b) then 1 else 0 := by
    rintro ⟨k', b'⟩
    have hsq : sq (y (e (k, b))) = 1 := by
      unfold sq
      simp only [h.vert, ite_pow, sg_sq]
      simp
    have ha := h.adj_iff (e (k, b)) (e (k', b'))
    rw [h.dist_e, hsq, h.vert, h.inj.ne_iff] at ha
    by_cases hk : k' = k
    · subst hk
      cases b <;> cases b'
      · rw [ind_not fun h5 => (ha.1 h5).1 rfl]; simp
      · rw [ind_of (ha.2 ⟨by simp, by norm_num [sg]⟩)]; simp
      · rw [ind_of (ha.2 ⟨by simp, by norm_num [sg]⟩)]; simp
      · rw [ind_not fun h5 => (ha.1 h5).1 rfl]; simp
    · rw [if_neg hk] at ha
      rw [ind_not fun h5 => (ha.1 h5).2 (by ring), if_neg fun h5 => hk (congrArg Prod.fst h5)]
  rw [Finset.sum_congr rfl fun v _ => key v]
  simp

lemma split_sum (h : Coord X e y) (f : P → ℕ) :
    ∑ p, f p = ∑ v, f (e v) + ∑ p ∈ (univ.image e)ᶜ, f p := by
  rw [← Finset.sum_add_sum_compl (univ.image e) f, Finset.sum_image fun a _ b _ hab => h.inj hab]

/-- Exact count of noncontacts. -/
theorem count (h : Coord X e y) (hsep : ∀ x y, x ≠ y → 1 ≤ ‖X x - X y‖) :
    2 * numNoncontacts X = 2 * d + 2 * ∑ p ∈ (univ.image e)ᶜ, (d + bad (y p)) +
      ∑ p ∈ (univ.image e)ᶜ, ∑ q ∈ (univ.image e)ᶜ, ind (graph X) p q := by
  have hout : ∀ p ∈ (univ.image e)ᶜ, ∀ v, e v ≠ p := fun p hp v hv =>
    Finset.mem_compl.1 hp (Finset.mem_image.2 ⟨v, Finset.mem_univ _, hv⟩)
  unfold numNoncontacts
  rw [two_edges, h.split_sum]
  simp only [h.split_sum (fun q => ind (graph X) _ q), Finset.sum_add_distrib, h.vertex_vertex]
  rw [Finset.sum_comm (s := (univ : Finset (Fin d × Bool))) (t := (univ.image e)ᶜ)]
  have h1 : ∑ p ∈ (univ.image e)ᶜ, ∑ v, ind (graph X) p (e v) =
      ∑ p ∈ (univ.image e)ᶜ, (d + bad (y p)) :=
    Finset.sum_congr rfl fun p hp => h.vertex_sum hsep (hout p hp)
  have h2 : ∑ p ∈ (univ.image e)ᶜ, ∑ v, ind (graph X) (e v) p =
      ∑ p ∈ (univ.image e)ᶜ, (d + bad (y p)) := by
    rw [← h1]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun v _ => ind_comm _ _ _
  have hc : ∑ _v : Fin d × Bool, 1 = 2 * d := by simp; ring
  rw [h1, h2, hc]
  simp only [Finset.sum_add_distrib]
  ring

lemma card_out (h : Coord X e y) {j : ℕ} (hcard : Fintype.card P = 2 * d + j) :
    ((univ.image e)ᶜ).card = j := by
  rw [Finset.card_compl, Finset.card_image_of_injective _ h.inj, hcard, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

/-- The unrestricted bound. -/
theorem lower_one (h : Coord X e y) (hsep : ∀ x y, x ≠ y → 1 ≤ ‖X x - X y‖) {j : ℕ}
    (hcard : Fintype.card P = 2 * d + j) : (j + 1) * d ≤ numNoncontacts X := by
  have h1 := h.count hsep
  rw [Finset.sum_add_distrib, Finset.sum_const, h.card_out hcard, smul_eq_mul] at h1
  have e1 : (j + 1) * d = j * d + d := by ring
  rw [e1]
  omega

lemma bad_one {z : Fin d → ℝ} (hb : ∀ k, 1 + 2 * |z k| ≤ sq z) (h : bad z = 1) :
    ∃ m, 1 + 2 * |z m| < sq z ∧ ∀ k, k ≠ m → sq z = 1 + 2 * |z k| := by
  obtain ⟨m, hm⟩ := Finset.card_eq_one.1 h
  have h1 : ∀ k, sq z ≠ 1 + 2 * |z k| ↔ k = m := fun k => by
    have : k ∈ (univ.filter fun k => sq z ≠ 1 + 2 * |z k|) ↔ k = m := by
      rw [hm, Finset.mem_singleton]
    rwa [Finset.mem_filter, and_iff_right (Finset.mem_univ k)] at this
  exact ⟨m, lt_of_le_of_ne (hb m) (Ne.symm ((h1 m).2 rfl)),
    fun k hk => not_not.1 fun h2 => hk ((h1 k).1 h2)⟩

/-- The bound when `d + 1` is not an odd square. -/
theorem lower_two (h : Coord X e y) (hsep : ∀ x y, x ≠ y → 1 ≤ ‖X x - X y‖) {j : ℕ}
    (hcard : Fintype.card P = 2 * d + j) (hj : 4 ≤ j) (hd : 8 ≤ d) (hodd : ¬ OddSq d) :
    (j + 1) * d + j ≤ numNoncontacts X := by
  classical
  have h1 := h.count hsep
  have hO := h.card_out hcard
  obtain ⟨O, hOdef⟩ : ∃ O, O = (univ.image e)ᶜ := ⟨_, rfl⟩
  rw [← hOdef] at h1 hO
  have hout : ∀ p ∈ O, ∀ k, 1 + 2 * |y p k| ≤ sq (y p) := fun p hp =>
    h.bound hsep fun v hv => by
      rw [hOdef] at hp
      exact Finset.mem_compl.1 hp (Finset.mem_image.2 ⟨v, Finset.mem_univ _, hv⟩)
  rw [Finset.sum_add_distrib, Finset.sum_const, hO, smul_eq_mul] at h1
  have hR : ∑ p ∈ O, ∑ q ∈ O, ind (graph X) p q =
      ((O ×ˢ O).filter fun w => (graph X).Adj w.1 w.2).card := by
    rw [Finset.card_filter, Finset.sum_product]; rfl
  rw [hR] at h1
  suffices hs : 2 * j ≤ 2 * ∑ p ∈ O, bad (y p) +
      ((O ×ˢ O).filter fun w => (graph X).Adj w.1 w.2).card by nlinarith
  obtain ⟨B, hB⟩ : ∃ B, B = O.filter fun p => bad (y p) = 0 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = O.filter fun p => ¬ bad (y p) = 0 := ⟨_, rfl⟩
  have hBN : B.card + N.card = j := by
    rw [hB, hN, Finset.card_filter_add_card_filter_not, hO]
  have mB : ∀ p, p ∈ B ↔ p ∈ O ∧ bad (y p) = 0 := fun p => by rw [hB, Finset.mem_filter]
  have mN : ∀ p, p ∈ N ↔ p ∈ O ∧ ¬ bad (y p) = 0 := fun p => by rw [hN, Finset.mem_filter]
  have full : ∀ p ∈ B, ∀ k, sq (y p) = 1 + 2 * |y p k| := fun p hp k => by
    by_contra hk
    have := Finset.card_eq_zero.1 ((mB p).1 hp).2
    exact Finset.notMem_empty k (this ▸ Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩)
  have badj : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → (graph X).Adj p q := fun p hp q hq hpq =>
    (h.adj_iff p q).2 ⟨hpq, full_full hd hodd (full p hp) (full q hq)⟩
  have hT : B.offDiag ⊆ (O ×ˢ O).filter fun w => (graph X).Adj w.1 w.2 := by
    intro w hw
    obtain ⟨w1, w2, w3⟩ := Finset.mem_offDiag.1 hw
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨((mB _).1 w1).1, ((mB _).1 w2).1⟩,
      badj _ w1 _ w2 w3⟩
  have hT1 := Finset.card_le_card hT
  rw [Finset.offDiag_card] at hT1
  have hNsum : N.card = ∑ p ∈ O, if bad (y p) = 0 then 0 else 1 := by
    rw [hN, Finset.card_filter]
    exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp_all
  have hN1 : N.card ≤ ∑ p ∈ O, bad (y p) := by
    rw [hNsum]
    exact Finset.sum_le_sum fun p _ => by split_ifs <;> omega
  by_contra hcon
  push Not at hcon
  have hb2 : B.card ≤ 2 := by
    by_contra hb3
    push Not at hb3
    obtain ⟨t, ht⟩ : ∃ t, B.card = t + 3 := ⟨B.card - 3, by omega⟩
    have : B.card * B.card - B.card = t * t + 5 * t + 6 := by
      rw [ht]; have : (t + 3) * (t + 3) = t * t + 5 * t + 6 + (t + 3) := by ring
      omega
    nlinarith
  have hb0 : 0 < B.card := by omega
  obtain ⟨p, hp⟩ := Finset.card_pos.1 hb0
  obtain ⟨q, hq, q', hq', hqq⟩ := Finset.one_lt_card.1 (show 1 < N.card by omega)
  have hbb : 2 * B.card ≤ B.card * B.card - B.card + 2 := by
    interval_cases B.card <;> norm_num
  have bad2 : ∀ z ∈ N, bad (y z) = 1 := by
    intro z hz
    by_contra hz1
    have hz' := (mN z).1 hz
    have : N.card + 1 ≤ ∑ p ∈ O, bad (y p) := by
      have e1 : 1 = ∑ p ∈ O, if p = z then 1 else 0 := by
        rw [Finset.sum_ite_eq' O z, if_pos hz'.1]
      rw [hNsum]
      conv_lhs => rw [e1]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ => ?_
      by_cases hpz : p = z
      · subst hpz; rw [if_pos rfl, if_neg hz'.2]; omega
      · rw [if_neg hpz]; split_ifs <;> omega
    omega
  have con : ∀ a ∈ O, ∀ b ∈ N, a ≠ b → ∑ k, (y a k - y b k) ^ 2 = 2 := by
    intro a ha b hb hab
    by_contra hne
    have hadj := (h.adj_iff a b).2 ⟨hab, hne⟩
    have hb' := (mN b).1 hb
    have hbB : b ∉ B := fun H => hb'.2 ((mB b).1 H).2
    have hdis : Disjoint B.offDiag {(a, b), (b, a)} := by
      rw [Finset.disjoint_left]
      intro w hw hw2
      obtain ⟨w1, w2, _⟩ := Finset.mem_offDiag.1 hw
      rcases Finset.mem_insert.1 hw2 with h3 | h3
      · rw [h3] at w2; exact hbB w2
      · rw [Finset.mem_singleton.1 h3] at w1; exact hbB w1
    have hsub : B.offDiag ∪ {(a, b), (b, a)} ⊆
        (O ×ˢ O).filter fun w => (graph X).Adj w.1 w.2 := by
      refine Finset.union_subset hT fun w hw => ?_
      rcases Finset.mem_insert.1 hw with h3 | h3
      · rw [h3]; exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb'.1⟩, hadj⟩
      · rw [Finset.mem_singleton.1 h3]
        exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hb'.1, ha⟩, hadj.symm⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdis, Finset.offDiag_card,
      Finset.card_pair fun h3 => hab (congrArg Prod.fst h3)] at this
    omega
  have hpq : ∀ z ∈ N, p ≠ z := fun z hz H => ((mN z).1 hz).2 (H ▸ ((mB p).1 hp).2)
  obtain ⟨m, m1, m2⟩ := bad_one (hout q ((mN q).1 hq).1) (bad2 q hq)
  obtain ⟨m', m1', m2'⟩ := bad_one (hout q' ((mN q').1 hq').1) (bad2 q' hq')
  exact three_point hd hodd (full p hp) m1 m2 m1' m2' (con p ((mB p).1 hp).1 q hq (hpq q hq))
    (con p ((mB p).1 hp).1 q' hq' (hpq q' hq')) (con q ((mN q).1 hq).1 q' hq' hqq)

end Coord

/-- A family of `d` orthogonal antipodal pairs on the sphere gives coordinates. -/
theorem exists_coord (hd : 1 ≤ d) {X : P → EuclideanSpace ℝ (Fin d)} {c : EuclideanSpace ℝ (Fin d)}
    {e : Fin d × Bool → P} (he : Function.Injective e) (hs : ∀ v, ‖X (e v) - c‖ ^ 2 = 1 / 2)
    (hanti : ∀ a, X (e (a, true)) - c = -(X (e (a, false)) - c))
    (horth : ∀ a b, a ≠ b → inner ℝ (X (e (a, false)) - c) (X (e (b, false)) - c) = 0) :
    ∃ y, Coord X e y := by
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hon : Orthonormal ℝ fun k : Fin d => √2 • (X (e (k, false)) - c) := by
    rw [orthonormal_iff_ite]
    intro a b
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, h2]
    split_ifs with hab
    · subst hab
      rw [real_inner_self_eq_norm_sq, hs]; norm_num
    · rw [horth a b hab, mul_zero]
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hcard : Fintype.card (Fin d) = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by simp
  have hcoe := coe_basisOfOrthonormalOfCardEqFinrank hon hcard
  let B : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    (basisOfOrthonormalOfCardEqFinrank hon hcard).toOrthonormalBasis (by rw [hcoe]; exact hon)
  have hB : ∀ k, B k = √2 • (X (e (k, false)) - c) := fun k => by
    simp only [B, Module.Basis.coe_toOrthonormalBasis, hcoe]
  refine ⟨fun p k => inner ℝ (B k) (√2 • (X p - c)), he, fun p q => ?_, fun k b k' => ?_⟩
  · have e1 : ∀ k, inner ℝ (B k) (√2 • (X p - c)) - inner ℝ (B k) (√2 • (X q - c)) =
        inner ℝ (B k) (√2 • (X p - X q)) := fun k => by
      rw [← inner_sub_right, ← smul_sub, sub_sub_sub_cancel_right]
    simp only [e1]
    have := B.sum_sq_norm_inner_right (√2 • (X p - X q))
    simp only [Real.norm_eq_abs, sq_abs] at this
    rw [this, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
  · have h3 := orthonormal_iff_ite.1 B.orthonormal k' k
    cases b
    · change inner ℝ (B k') (√2 • (X (e (k, false)) - c)) = _
      rw [← hB, h3]; rfl
    · change inner ℝ (B k') (√2 • (X (e (k, true)) - c)) = _
      rw [hanti, smul_neg, inner_neg_right, ← hB, h3]
      split_ifs <;> simp [sg]

end TA

#print axioms TA.Coord.lower_one
#print axioms TA.Coord.lower_two
#print axioms TA.exists_coord
