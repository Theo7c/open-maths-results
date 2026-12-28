import TFD4.Explore

/-!
# Theorem 1: comparison with a double star, in any host graph
-/

open Finset Real

namespace TFD4

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V]

open Classical in
/-- Degree. -/
noncomputable def dg (G : SimpleGraph V) (v : V) : ℕ := #(univ.filter fun u => G.Adj v u)

open Classical in
/-- Formula (0): the number of homomorphisms from the double star `D(p'+1, q'+1)`. -/
noncomputable def dsum (G : SimpleGraph V) (p' q' : ℕ) : ℕ :=
  ∑ u, ∑ v, if G.Adj u v then dg G v ^ p' * dg G u ^ q' else 0

variable {H : SimpleGraph W} {G : SimpleGraph V}

open Classical in
theorem cost_single (x : W) : cost H G {x} = ∑ f ∈ Phi H G, log (dg G (f x)) := by
  refine sum_congr rfl fun f _ => ?_
  have h : cn G {x} f = univ.filter fun u => G.Adj (f x) u := by ext u; simp [cn]
  rw [h]; rfl

set_option maxHeartbeats 1000000 in
open Classical in
theorem compare (X : Finset W) (hbip : ∀ a b, H.Adj a b → (a ∈ X ↔ b ∉ X)) (p' q' : ℕ)
    (hp : #X = p' + 1) (hq : #Xᶜ = q' + 1) (hqp : q' ≤ p')
    (h3 : ∀ x ∈ X, ∀ y ∉ X, ∃ y' c, H.Adj x y' ∧ H.Adj y' c ∧ H.Adj c y) :
    #(Phi H G) ≤ dsum G p' q' := by
  rcases (Phi H G).eq_empty_or_nonempty with he | hne
  · simp [he]
  let N : W → Finset W := fun x => univ.filter fun y => H.Adj x y
  have hN : ∀ x y, y ∈ N x ↔ H.Adj x y := by simp [N]
  let F : Finset W → ℝ := cost H G
  have hXne : X.Nonempty := card_pos.1 (by omega)
  have hYne : (Xᶜ).Nonempty := card_pos.1 (by omega)
  obtain ⟨xs, hxs, hmax⟩ := exists_max_image X (fun x => F (N x)) hXne
  set a := F (N xs) with ha
  -- the first edge
  let E : Finset (W × W) := univ.filter fun e => H.Adj xs e.1 ∧ H.Adj e.1 e.2
  have hEne : E.Nonempty := by
    obtain ⟨y, hy⟩ := hYne
    obtain ⟨y', c, h1, h2, -⟩ := h3 xs hxs y (by simpa using hy)
    exact ⟨(y', c), by simp [E, h1, h2]⟩
  obtain ⟨⟨y0, x0⟩, he, hst⟩ := exists_max_image E (fun e => F {e.1} + F {e.2}) hEne
  simp only [E, mem_filter, mem_univ, true_and] at he
  obtain ⟨hy0, hx0⟩ := he
  have hst : ∀ y c, H.Adj xs y → H.Adj y c → F {y} + F {c} ≤ F {y0} + F {x0} := fun y c h1 h2 =>
    hst (y, c) (by simp [E, h1, h2])
  set s := F {y0}
  set t := F {x0}
  have hsa : ∀ y, H.Adj xs y → a ≤ F {y} := fun y hy =>
    cost_anti (v := xs) (by simpa [hN] using hy) fun z hz => ((hN _ _).1 hz).symm
  have hy0X : y0 ∉ X := (hbip _ _ hy0).1 hxs
  have hx0X : x0 ∈ X := by
    by_contra h; exact hy0X ((hbip _ _ hx0).2 h)
  have hNX : ∀ y, H.Adj xs y → y ∉ X := fun y hy => (hbip _ _ hy).1 hxs
  have hKt : F {xs} ≤ t := by have := hst y0 xs hy0 hy0.symm; linarith
  -- positivity of the weight
  let w : V → V → ℝ := fun u v => if G.Adj u v then (dg G v : ℝ) ^ p' * (dg G u : ℝ) ^ q' else 0
  have hw : ∀ u v, 0 ≤ w u v := fun u v => by dsimp only [w]; split_ifs <;> positivity
  have hadj : ∀ f ∈ Phi H G, G.Adj (f x0) (f y0) := fun f hf => by
    simp only [Phi, mem_filter, mem_univ, true_and] at hf
    exact hf _ _ hx0.symm
  have hdg : ∀ u v, G.Adj u v → (0 : ℝ) < dg G u := fun u v h => by
    unfold dg; exact_mod_cast card_pos.2 ⟨v, by simpa using h⟩
  have hwpos : ∀ f ∈ Phi H G, 0 < w (f x0) (f y0) := fun f hf => by
    have h := hadj f hf
    have := hdg _ _ h
    have := hdg _ _ h.symm
    dsimp only [w]; rw [ite_eq_left h]; positivity
  have hZ : ∑ u, ∑ v, w u v = dsum G p' q' := by
    simp only [w, dsum]; push_cast; rfl
  have hlogw : ∑ f ∈ Phi H G, log (w (f x0) (f y0)) = p' * s + q' * t := by
    simp only [s, t, F, cost_single, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun f hf => ?_
    have h := hadj f hf
    have h1 := hdg _ _ h
    have h2 := hdg _ _ h.symm
    dsimp only [w]
    rw [ite_eq_left h, log_mul (by positivity) (by positivity), log_pow, log_pow]
  have R0 := Reach.start (H := H) (G := G) hx0.ne' w hw hwpos hne
  rw [hZ, hlogw] at R0
  set c0 : ℝ := #(Phi H G) * log (dsum G p' q') - (p' * s + q' * t)
  -- (ii)
  have R1 := R0.absorb (b := s) {xs} fun v hv _ => by
    rw [mem_singleton] at hv; subst hv
    exact ⟨{y0}, by simp, by simpa using hy0.symm, le_rfl⟩
  set S1 := ({x0, y0} : Finset W) ∪ {xs}
  set e := #({xs} \ ({x0, y0} : Finset W))
  -- (iii)
  have R2 := R1.absorb (b := t) (N xs) fun v hv _ =>
    ⟨{xs}, by simp [S1], by simpa [hN] using hv, hKt⟩
  set S2 := S1 ∪ N xs
  have hS2 : ∀ z, z ∈ S2 ↔ z = x0 ∨ z = xs ∨ H.Adj xs z := by
    intro z
    simp only [S2, S1, mem_union, mem_insert, mem_singleton, hN]
    constructor
    · rintro (((h | rfl) | h) | h) <;> tauto
    · tauto
  have hNc : #(N xs \ S1) + 1 = #(N xs) := by
    have : N xs \ S1 = (N xs).erase y0 := by
      ext z
      simp only [S1, mem_sdiff, mem_union, mem_insert, mem_singleton, mem_erase, hN]
      constructor
      · tauto
      · rintro ⟨h1, h2⟩
        refine ⟨h2, ?_⟩
        rintro ((rfl | h) | rfl)
        · exact hNX _ h2 hx0X
        · exact h1 h
        · exact hNX _ h2 hxs
    rw [this]; exact card_erase_add_one ((hN _ _).2 hy0)
  have he1 : #(S2.filter (· ∈ X)) = 1 + e := by
    have h1 : S2.filter (· ∈ X) = insert x0 ({xs} \ {x0, y0}) := by
      ext z
      simp only [mem_filter, hS2, mem_insert, mem_sdiff, mem_singleton]
      constructor
      · rintro ⟨h | h | h, hz⟩
        · exact Or.inl h
        · by_cases hz0 : z = x0
          · exact Or.inl hz0
          · refine Or.inr ⟨h, ?_⟩
            rintro (h' | h')
            · exact hz0 h'
            · exact hy0X (h' ▸ hz)
        · exact absurd hz (hNX _ h)
      · rintro (h | ⟨h, -⟩)
        · exact ⟨Or.inl h, h ▸ hx0X⟩
        · exact ⟨Or.inr (Or.inl h), h ▸ hxs⟩
    rw [h1, card_insert_of_notMem (by simp), add_comm]
  have hele : e ≤ 1 := (card_le_card sdiff_subset).trans (by simp)
  set c2 := c0 + e * s + #(N xs \ S1) * t
  -- (iv)
  have step4 : ∀ T : Finset W, (∀ y ∈ T, y ∉ X ∧ ¬ H.Adj xs y) →
      ∃ S : Finset W, ∃ f o : ℕ, S2 ⊆ S ∧ (∀ y, y ∉ X → (y ∈ S ↔ H.Adj xs y ∨ y ∈ T)) ∧
        #(S.filter (· ∈ X)) = 1 + e + f ∧ f + o = #T ∧
        Reach H G S (c2 + f * (s + t) + o * (s + t - a)) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨S2, 0, 0, Subset.rfl, fun y hy => ?_, by simpa using he1, by simp, by simpa using R2⟩
      rw [hS2]
      constructor
      · rintro (h | h | h)
        · exact absurd (h ▸ hx0X) hy
        · exact absurd (h ▸ hxs) hy
        · exact Or.inl h
      · rintro (h | h)
        · exact Or.inr (Or.inr h)
        · simp at h
    | insert y T hyT ih =>
      intro hT
      obtain ⟨S, f, o, hS, hSY, hc, hfo, hR⟩ := ih fun z hz => hT z (mem_insert_of_mem hz)
      obtain ⟨hyX, hyN⟩ := hT y (mem_insert_self _ _)
      obtain ⟨y', c, h1, h2, h4⟩ := h3 xs hxs y hyX
      have hyS : y ∉ S := by rw [hSY y hyX]; tauto
      have hcX : c ∈ X := by
        by_contra h; exact (hNX _ h1) ((hbip _ _ h2).2 h)
      have hy'S : y' ∈ S := (hSY _ (hNX _ h1)).2 (Or.inl h1)
      have hsum := hst y' c h1 h2
      have hay := hsa y' h1
      by_cases hcS : c ∈ S
      · -- old
        have hR' := hR.step hyS (P := {c}) (by simpa using hcS) (by simpa using h4)
        refine ⟨insert y S, f, o + 1, hS.trans (subset_insert _ _), ?_, ?_, ?_, hR'.mono ?_⟩
        · intro z hz
          rw [mem_insert, hSY z hz, mem_insert]; tauto
        · rw [filter_insert, ite_eq_right hyX, hc]
        · rw [card_insert_of_notMem hyT]; omega
        · have : cost H G {c} ≤ s + t - a := by change F {c} ≤ _; linarith
          push_cast; linarith
      · -- fresh
        have hR' := (hR.step hcS (P := {y'}) (by simpa using hy'S) (by simpa using h2)).step
          (v := y) (P := {c}) (by
            rw [mem_insert]; rintro (h | h)
            · exact hyX (h ▸ hcX)
            · exact hyS h) (by simp) (by simpa using h4)
        refine ⟨insert y (insert c S), f + 1, o,
          hS.trans ((subset_insert _ _).trans (subset_insert _ _)), ?_, ?_, ?_, hR'.mono ?_⟩
        · intro z hz
          have : z ≠ c := fun h => hz (h ▸ hcX)
          rw [mem_insert, mem_insert, hSY z hz, mem_insert]; tauto
        · rw [filter_insert, ite_eq_right hyX, filter_insert, ite_eq_left hcX,
            card_insert_of_notMem (by simp [hcS]), hc]; ring
        · rw [card_insert_of_notMem hyT]; omega
        · have : cost H G {y'} + cost H G {c} ≤ s + t := hsum
          push_cast; linarith
  obtain ⟨S, f, o, hS, hSY, hc, hfo, hR⟩ := step4 (Xᶜ \ N xs) (by simp [hN])
  have hYS : ∀ y, y ∉ X → y ∈ S := by
    intro y hy; rw [hSY y hy]; simp only [mem_sdiff, mem_compl, hN]; tauto
  -- (v)
  have R5 := hR.absorb (b := a) X fun v hv _ =>
    ⟨N v, fun y hy => hYS y ((hbip _ _ ((hN _ _).1 hy)).1 hv),
      fun y hy => ((hN _ _).1 hy).symm, hmax v hv⟩
  have hU : S ∪ X = univ := by
    ext z; simp only [mem_union, mem_univ, iff_true]
    by_cases hz : z ∈ X
    · exact Or.inr hz
    · exact Or.inl (hYS z hz)
  rw [hU] at R5
  obtain ⟨f0, hf0⟩ := hne
  haveI : Nonempty V := ⟨f0 x0⟩
  have fin := R5.finish ⟨f0, hf0⟩
  -- arithmetic
  have n1 : #(X \ S) + (1 + e + f) = p' + 1 := by
    rw [← hc, ← hp, ← card_sdiff_add_card_inter X S]
    congr 2; ext z; simp [and_comm]
  have hNsub : N xs ⊆ Xᶜ := fun y hy => by simpa using hNX y ((hN _ _).1 hy)
  have n2 : f + o + #(N xs) = q' + 1 := by
    rw [hfo, ← hq]; exact card_sdiff_add_card_eq_card hNsub
  have n1' : ((#(X \ S) : ℕ) : ℝ) = p' - e - f := by
    have : ((#(X \ S) + (1 + e + f) : ℕ) : ℝ) = ((p' + 1 : ℕ) : ℝ) := by rw [n1]
    push_cast at this; linarith
  have n2' : ((#(N xs \ S1) : ℕ) : ℝ) = q' - f - o := by
    have : ((f + o + (#(N xs \ S1) + 1) : ℕ) : ℝ) = ((q' + 1 : ℕ) : ℝ) := by rw [hNc, n2]
    push_cast at this; linarith
  have hsa0 : 0 ≤ s - a := by have := hsa y0 hy0; linarith
  have hlast : ((o : ℝ) - #(X \ S)) * (s - a) ≤ 0 := by
    by_cases h1 : #(N xs) = 1
    · obtain ⟨z, hz⟩ := card_eq_one.1 h1
      have : y0 = z := by simpa [hz] using (hN xs y0).2 hy0
      have : a = s := by rw [ha, hz, ← this]
      rw [this]; simp
    · have : o ≤ #(X \ S) := by omega
      have : (o : ℝ) ≤ #(X \ S) := by exact_mod_cast this
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hsa0
  have hlog : #(Phi H G) * log #(Phi H G) ≤ #(Phi H G) * log (dsum G p' q') := by
    refine fin.trans ?_
    simp only [c2, c0]
    rw [n1'] at hlast ⊢
    rw [n2']
    nlinarith
  have hcpos : (0 : ℝ) < #(Phi H G) := by exact_mod_cast card_pos.2 ⟨f0, hf0⟩
  have hdpos : (0 : ℝ) < dsum G p' q' := by
    rw [← hZ]
    calc 0 < w (f0 x0) (f0 y0) := hwpos f0 hf0
      _ ≤ ∑ b, w (f0 x0) b := single_le_sum (f := fun b => w (f0 x0) b) (fun b _ => hw _ b) (mem_univ _)
      _ ≤ _ := single_le_sum (f := fun a => ∑ b, w a b) (fun a _ => sum_nonneg fun b _ => hw a b) (mem_univ _)
  have := (log_le_log_iff hcpos hdpos).1 (le_of_mul_le_mul_left hlog hcpos)
  exact_mod_cast this

end TFD4
