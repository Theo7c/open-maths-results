import TFD4.Star
import TFD4.Count

/-!
# TFD4: the final theorems
-/

open Finset Filter Asymptotics Topology

namespace TFD4

section
variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V]

/-- Opposite vertices at distance at most 4 are joined by a walk of length 3 (parity). -/
theorem walk3 {H : SimpleGraph W} {X : Finset W} (hbip : ∀ a b, H.Adj a b → (a ∈ X ↔ b ∉ X))
    {x y : W} (hx : x ∈ X) (hy : y ∉ X) (h : H.edist x y ≤ 4) :
    ∃ y' c, H.Adj x y' ∧ H.Adj y' c ∧ H.Adj c y := by
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by decide) h)
  rw [← hp] at h
  have hl : p.length ≤ 4 := by exact_mod_cast h
  rcases p with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, p⟩⟩⟩⟩⟩
  · exact absurd hx hy
  · exact ⟨_, _, h1, h1.symm, h1⟩
  · have a1 := hbip _ _ h1; have a2 := hbip _ _ h2; tauto
  · exact ⟨_, _, h1, h2, h3⟩
  · have a1 := hbip _ _ h1; have a2 := hbip _ _ h2; have a3 := hbip _ _ h3; have a4 := hbip _ _ h4; tauto
  · simp only [SimpleGraph.Walk.length_cons] at hl; omega

theorem card_hom (H : SimpleGraph W) (G : SimpleGraph V) : Nat.card (H →g G) = #(Phi H G) := by
  classical
  have e : (H →g G) ≃ {f // f ∈ Phi H G} :=
    { toFun := fun f => ⟨f, by simpa [Phi] using fun a b h => f.map_adj h⟩
      invFun := fun f => ⟨f.1, fun {a b} h => by
        have := f.2
        simp only [Phi, mem_filter, mem_univ, true_and] at this
        exact this a b h⟩
      left_inv := fun f => rfl
      right_inv := fun f => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem labelled_le (H : SimpleGraph W) (G : SimpleGraph V) : G.labelledCopyCount H ≤ #(Phi H G) := by
  have : Finite (H →g G) := Finite.of_injective (fun f => (f : W → V)) DFunLike.coe_injective
  rw [← card_hom, labelled_natCard]
  exact Nat.card_le_card_of_injective (fun f : H.Copy G => f.toHom) fun f g h => by
    ext a; exact DFunLike.congr_fun h a

theorem split_comm (p q : ℕ) (z : ℝ) : split p q z = split q p z := add_comm _ _

theorem upper_aux [Nonempty W] (H : SimpleGraph W) (X : Finset W)
    (hbip : ∀ a b, H.Adj a b → (a ∈ X ↔ b ∉ X)) (hd : H.ediam ≤ 4) (hle : #Xᶜ ≤ #X)
    (K : ℝ) (hK : ∀ z ∈ Set.Icc (0 : ℝ) 1, split #X #Xᶜ z ≤ K) (G : SimpleGraph V) (hG : G.CliqueFree 3) :
    (G.labelledCopyCount H : ℝ) ≤ K * (Fintype.card V : ℝ) ^ Fintype.card W := by
  classical
  have hcard : #X + #Xᶜ = Fintype.card W := card_add_card_compl X
  have hlab : (G.labelledCopyCount H : ℝ) ≤ #(Phi H G) := by exact_mod_cast labelled_le H G
  refine hlab.trans ?_
  rcases Nat.eq_zero_or_pos #Xᶜ with h0 | h0
  · -- one vertex
    have hX : ∀ x, x ∈ X := fun x => by
      by_contra h
      have h' : x ∈ Xᶜ := mem_compl.2 h
      rw [card_eq_zero.1 h0] at h'
      simp at h'
    have hsub : Subsingleton W := ⟨fun x y => by
      have h := (SimpleGraph.ediam_le_iff.1 hd) x y
      obtain ⟨p, -⟩ := SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by decide) h)
      rcases p with _ | ⟨h1, _⟩
      · rfl
      · exact absurd (hX _) ((hbip _ _ h1).1 (hX _))⟩
    have h1 : Fintype.card W = 1 := le_antisymm (Fintype.card_le_one_iff_subsingleton.2 hsub) Fintype.card_pos
    have hX1 : #X = 1 := by omega
    have hK1 : 1 ≤ K := by
      have := hK 0 ⟨le_rfl, zero_le_one⟩
      rw [h0, hX1] at this; simpa [split] using this
    have h2 : (#(Phi H G) : ℝ) ≤ (Fintype.card V : ℝ) ^ Fintype.card W := by
      have := card_le_univ (Phi H G)
      rw [Fintype.card_fun] at this
      exact_mod_cast this
    exact h2.trans (le_mul_of_one_le_left (by positivity) hK1)
  · obtain ⟨p', hp⟩ : ∃ p', #X = p' + 1 := ⟨#X - 1, by omega⟩
    obtain ⟨q', hq⟩ : ∃ q', #Xᶜ = q' + 1 := ⟨#Xᶜ - 1, by omega⟩
    have h1 := compare (H := H) (G := G) X hbip p' q' hp hq (by omega)
      fun x hx y hy => walk3 hbip hx hy (SimpleGraph.ediam_le_iff.1 hd x y)
    have h2 := dsum_le G hG p' q' K (by rwa [hp, hq] at hK)
    have h3 : (#(Phi H G) : ℝ) ≤ dsum G p' q' := by exact_mod_cast h1
    rw [show Fintype.card W = p' + q' + 2 by omega]
    exact h3.trans h2

theorem compl_bip {H : SimpleGraph W} {X : Finset W} (hbip : ∀ a b, H.Adj a b → (a ∈ X ↔ b ∉ X)) :
    ∀ a b, H.Adj a b → (a ∈ Xᶜ ↔ b ∉ Xᶜ) := fun a b h => by
  have := hbip a b h; simp only [mem_compl]; tauto

theorem upper [Nonempty W] (H : SimpleGraph W) (X : Finset W)
    (hbip : ∀ a b, H.Adj a b → (a ∈ X ↔ b ∉ X)) (hd : H.ediam ≤ 4)
    (K : ℝ) (hK : ∀ z ∈ Set.Icc (0 : ℝ) 1, split #X #Xᶜ z ≤ K) (G : SimpleGraph V) (hG : G.CliqueFree 3) :
    (G.labelledCopyCount H : ℝ) ≤ K * (Fintype.card V : ℝ) ^ Fintype.card W := by
  rcases le_total #Xᶜ #X with h | h
  · exact upper_aux H X hbip hd h K hK G hG
  · exact upper_aux H Xᶜ (compl_bip hbip) hd (by simpa using h) K
      (fun z hz => by rw [split_comm, compl_compl]; exact hK z hz) G hG

theorem ex_upper [Nonempty W] (H : SimpleGraph W) (X : Finset W)
    (hbip : ∀ a b, H.Adj a b → (a ∈ X ↔ b ∉ X)) (hd : H.ediam ≤ 4)
    (K : ℝ) (hK : ∀ z ∈ Set.Icc (0 : ℝ) 1, split #X #Xᶜ z ≤ K) (n : ℕ) :
    (ex n H K3 : ℝ) ≤ K / Nat.card (H ≃g H) * (n : ℝ) ^ Fintype.card W := by
  classical
  have hA : (0 : ℝ) < Nat.card (H ≃g H) := by exact_mod_cast aut_pos H
  have hne : (univ.filter fun G : SimpleGraph (Fin n) => K3.Free G).Nonempty :=
    ⟨⊥, by rw [mem_filter, free_K3_iff]; exact ⟨mem_univ _, SimpleGraph.cliqueFree_bot (by norm_num)⟩⟩
  obtain ⟨G, hG, he⟩ := exists_mem_eq_sup _ hne fun G : SimpleGraph (Fin n) => G.copyCount H
  have he' : ex n H K3 = G.copyCount H := by unfold ex; exact he
  have h := upper H X hbip hd K hK G ((free_K3_iff G).1 (mem_filter.1 hG).2)
  rw [labelled_eq, ← he', Fintype.card_fin] at h
  push_cast at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hA]
  exact h

/-- Everything about the asymptotics, for given colour classes. -/
theorem main [Nonempty W] (H : SimpleGraph W) (X : Finset W)
    (hbip : ∀ a b, H.Adj a b → (a ∈ X ↔ b ∉ X)) (hd : H.ediam ≤ 4) :
    ∃ a : ℕ → ℕ, (∀ n, a n ≤ n) ∧ 0 < M #X #Xᶜ / Nat.card (H ≃g H) ∧
      Tendsto (fun n : ℕ => (bip H (a n) (n - a n) : ℝ) / (n : ℝ) ^ Fintype.card W) atTop
        (𝓝 (M #X #Xᶜ / Nat.card (H ≃g H))) ∧
      Tendsto (fun n : ℕ => (ex n H K3 : ℝ) / (n : ℝ) ^ Fintype.card W) atTop
        (𝓝 (M #X #Xᶜ / Nat.card (H ≃g H))) := by
  have hcont : Continuous (split #X #Xᶜ) := by unfold split; fun_prop
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn (s := Set.Icc (0 : ℝ) 1)
    ⟨0, le_rfl, zero_le_one⟩ hcont.continuousOn
  have hmax : ∀ w ∈ Set.Icc (0 : ℝ) 1, split #X #Xᶜ w ≤ split #X #Xᶜ z := fun w hw => hmax hw
  have hM : M #X #Xᶜ = split #X #Xᶜ z :=
    IsGreatest.csSup_eq ⟨⟨z, hz, rfl⟩, by rintro _ ⟨w, hw, rfl⟩; exact hmax w hw⟩
  have hMpos : 0 < M #X #Xᶜ := by
    rw [hM]
    refine lt_of_lt_of_le ?_ (hmax (1 / 2) ⟨by norm_num, by norm_num⟩)
    unfold split; norm_num; positivity
  have hA : (0 : ℝ) < Nat.card (H ≃g H) := by exact_mod_cast aut_pos H
  let a : ℕ → ℕ := fun n => ⌊z * n⌋₊
  have ha : ∀ n, a n ≤ n := fun n => by
    refine Nat.floor_le_of_le ?_
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) hz.2
  have t1 : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 z) :=
    (tendsto_nat_floor_mul_div_atTop hz.1).comp tendsto_natCast_atTop_atTop
  have t2 : Tendsto (fun n : ℕ => ((n - a n : ℕ) : ℝ) / n) atTop (𝓝 (1 - z)) := by
    refine (tendsto_const_nhds.sub t1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [Nat.cast_sub (ha n), sub_div, div_self this]
  have hcard : #X + #Xᶜ = Fintype.card W := card_add_card_compl X
  let c : ℝ := Nat.card (H ≃g H)
  have t3 : Tendsto (fun n : ℕ => (((a n).descFactorial #X * (n - a n).descFactorial #Xᶜ
      + (n - a n).descFactorial #X * (a n).descFactorial #Xᶜ : ℕ) : ℝ) / (n : ℝ) ^ Fintype.card W / c)
      atTop (𝓝 (M #X #Xᶜ / c)) := by
    refine Tendsto.div_const ?_ c
    have := ((tendsto_desc t1 #X).mul (tendsto_desc t2 #Xᶜ)).add
      ((tendsto_desc t2 #X).mul (tendsto_desc t1 #Xᶜ))
    have e : z ^ #X * (1 - z) ^ #Xᶜ + (1 - z) ^ #X * z ^ #Xᶜ = M #X #Xᶜ := by rw [hM, split]; ring
    rw [e] at this
    refine this.congr fun n => ?_
    rw [← hcard, pow_add]
    push_cast
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div]
  have b1 : ∀ n : ℕ, (((a n).descFactorial #X * (n - a n).descFactorial #Xᶜ
      + (n - a n).descFactorial #X * (a n).descFactorial #Xᶜ : ℕ) : ℝ) / (n : ℝ) ^ Fintype.card W / c
      ≤ (bip H (a n) (n - a n) : ℝ) / (n : ℝ) ^ Fintype.card W := fun n => by
    have h : (((a n).descFactorial #X * (n - a n).descFactorial #Xᶜ
      + (n - a n).descFactorial #X * (a n).descFactorial #Xᶜ : ℕ) : ℝ) ≤ bip H (a n) (n - a n) * c := by
      have h' := (Nat.cast_le (α := ℝ)).2 (lower H X hbip (a n) (n - a n))
      rw [Nat.cast_mul (bip H (a n) (n - a n))] at h'
      exact h'
    rw [div_right_comm]
    gcongr
    exact (div_le_iff₀ hA).2 h
  have b2 : ∀ n : ℕ, (bip H (a n) (n - a n) : ℝ) / (n : ℝ) ^ Fintype.card W ≤
      (ex n H K3 : ℝ) / (n : ℝ) ^ Fintype.card W := fun n => by
    gcongr; exact bip_le_ex H (ha n)
  have b3 : ∀ n : ℕ, (ex n H K3 : ℝ) / (n : ℝ) ^ Fintype.card W ≤ M #X #Xᶜ / c := fun n =>
    div_le_of_le_mul₀ (by positivity) (div_pos hMpos hA).le
      (ex_upper H X hbip hd _ (fun w hw => hM ▸ hmax w hw) n)
  exact ⟨a, ha, div_pos hMpos hA,
    tendsto_of_tendsto_of_tendsto_of_le_of_le t3 tendsto_const_nhds b1 fun n => (b2 n).trans (b3 n),
    tendsto_of_tendsto_of_tendsto_of_le_of_le t3 tendsto_const_nhds (fun n => (b1 n).trans (b2 n)) b3⟩

end

theorem equiv_of_tendsto {u : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0) (m : ℕ)
    (h : Tendsto (fun n : ℕ => u n / (n : ℝ) ^ m) atTop (𝓝 c)) :
    u ~[atTop] fun n : ℕ => c * (n : ℝ) ^ m := by
  have h0 : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ m ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    positivity
  rw [isEquivalent_iff_tendsto_one h0]
  have := h.div_const c
  rw [div_self hc] at this
  refine this.congr fun n => ?_
  simp only [Pi.div_apply]
  rw [div_div, mul_comm]

/-- Conjecture 3 of Grzesik, Győri, Salia and Tompkins. -/
theorem conjecture3 : Conjecture3.{u} := by
  classical
  intro W _ _ H ⟨C⟩ hd
  let X : Finset W := univ.filter fun w => C w = 0
  have hbip : ∀ a b, H.Adj a b → (a ∈ X ↔ b ∉ X) := by
    intro a b h
    have := C.valid h
    simp only [X, mem_filter, mem_univ, true_and]
    generalize C a = x at *
    generalize C b = y at *
    revert this; revert x y; decide
  obtain ⟨a, ha, hpos, h1, h2⟩ := main H X hbip hd
  exact ⟨a, ha, (equiv_of_tendsto hpos.ne' _ h1).trans (equiv_of_tendsto hpos.ne' _ h2).symm⟩

theorem theorem3 : Theorem3.{u} := by
  intro W _ _ _ H X hbip hd
  obtain ⟨a, -, -, -, h2⟩ := main H X hbip hd
  exact h2

theorem theorem1 : Theorem1.{u} := by
  classical
  intro W V _ _ _ H G X p' q' hbip hp hq hqp h
  rw [card_hom, card_doubleStar]
  exact compare X hbip p' q' hp hq hqp fun x hx y hy =>
    walk3 hbip hx hy ((h x hx y hy).trans (by norm_num))

end TFD4

#print axioms TFD4.conjecture3
#print axioms TFD4.theorem3
#print axioms TFD4.theorem1
