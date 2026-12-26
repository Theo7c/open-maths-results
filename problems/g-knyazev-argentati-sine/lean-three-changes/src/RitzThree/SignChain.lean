import Mathlib

/-!
Mod 2 cochains on lists of points, for the two-sphere theorem. No topology in this file.

`dl` is the coboundary (sum over all deletions), `cup L` the product of the sign changes of the
functions in `L`, `chain p q` the cell of dimension `p + q - 2` as a functional on cochains, and
`sdv` barycentric subdivision. `chain_cup`: the product of the sign changes has value one.
-/

namespace OMA.S_g_knyazev_argentati_sine.Endpoint.Three

noncomputable section

/-- Cochains: functions on lists of points with values in `ℤ/2`. -/
abbrev Co (P : Type*) := List P → ZMod 2

variable {P : Type*}

theorem two_zero (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a

/-! ## 1. The coboundary -/

/-- Sum over all deletions of one entry. -/
def dl : Co P → List P → ZMod 2
  | _, [] => 0
  | φ, v :: s => φ s + dl (fun t => φ (v :: t)) s

theorem dl_nil (φ : Co P) : dl φ [] = 0 := rfl

theorem dl_cons (φ : Co P) (v : P) (s : List P) :
    dl φ (v :: s) = φ s + dl (fun t => φ (v :: t)) s := rfl

theorem dl_add (φ ψ : Co P) (s : List P) :
    dl (fun t => φ t + ψ t) s = dl φ s + dl ψ s := by
  induction s generalizing φ ψ with
  | nil => simp [dl_nil]
  | cons v s ih =>
    rw [dl_cons, dl_cons, dl_cons, ih (fun t => φ (v :: t)) (fun t => ψ (v :: t))]
    abel

theorem dl_mul (a : ZMod 2) (φ : Co P) (s : List P) :
    dl (fun t => a * φ t) s = a * dl φ s := by
  induction s generalizing φ with
  | nil => simp [dl_nil]
  | cons v s ih =>
    rw [dl_cons, dl_cons, ih (fun t => φ (v :: t)), mul_add]

theorem dl_congr (φ ψ : Co P) (s : List P)
    (h : ∀ t, t ⊆ s → t.length + 1 = s.length → φ t = ψ t) : dl φ s = dl ψ s := by
  induction s generalizing φ ψ with
  | nil => rfl
  | cons v s ih =>
    rw [dl_cons, dl_cons, h s (List.subset_cons_self v s) rfl]
    congr 1
    refine ih _ _ fun t ht hl => h (v :: t) (List.cons_subset_cons v ht) ?_
    rw [List.length_cons, List.length_cons, hl]

theorem dl_map (g : P → P) (φ : Co P) (s : List P) :
    dl (fun t => φ (t.map g)) s = dl φ (s.map g) := by
  induction s generalizing φ with
  | nil => rfl
  | cons v s ih =>
    rw [List.map_cons, dl_cons, dl_cons, ← ih (fun t => φ (g v :: t))]
    rfl

theorem dl_dl (φ : Co P) (s : List P) : dl (dl φ) s = 0 := by
  induction s generalizing φ with
  | nil => rfl
  | cons v s ih =>
    have h : (fun t => dl φ (v :: t)) = fun t => φ t + dl (fun r => φ (v :: r)) t := rfl
    rw [dl_cons, h, dl_add, ih, add_zero, two_zero]

/-! ## 2. The product of sign changes -/

/-- A function of points times a cochain, at the first point. -/
def hd (s : P → ZMod 2) (φ : Co P) : Co P
  | [] => 0
  | v :: t => s v * φ (v :: t)

/-- One on lists with one point. -/
def pt : Co P
  | [_] => 1
  | _ => 0

/-- The product of the sign changes of the functions in the list. -/
def cup : List (P → ZMod 2) → Co P
  | [] => pt
  | s :: L => dl (hd s (cup L))

theorem dl_pt (t : List P) : dl (pt : Co P) t = 0 := by
  have h0 : ∀ (t : List P) (φ : Co P), (∀ r, φ r = 0) → dl φ t = 0 := by
    intro t φ h
    have h1 := dl_mul 0 φ t
    rw [zero_mul] at h1
    rw [← h1]
    exact dl_congr _ _ _ fun r _ _ => by rw [h, mul_zero]
  match t with
  | [] => rfl
  | [v] => rfl
  | [v, w] => exact two_zero 1
  | u :: v :: w :: t =>
    have h1 : dl (fun r => (pt : Co P) (u :: v :: w :: r)) t = 0 := h0 t _ fun r => rfl
    rw [dl_cons, dl_cons, dl_cons, h1]
    show (0 : ZMod 2) + (0 + (0 + 0)) = 0
    simp only [add_zero]

theorem dl_cup (L : List (P → ZMod 2)) (t : List P) : dl (cup L) t = 0 := by
  cases L with
  | nil => exact dl_pt t
  | cons s L => exact dl_dl _ t

theorem cup_nil (L : List (P → ZMod 2)) : cup L [] = 0 := by
  cases L <;> rfl

/-- The product does not change under a map that shifts every function by a constant. -/
theorem cup_map (Dom : Set P) (g : P → P) (L : List (P → ZMod 2))
    (h : ∀ s ∈ L, ∃ a : ZMod 2, ∀ v ∈ Dom, s (g v) = s v + a) (t : List P)
    (ht : ∀ v ∈ t, v ∈ Dom) : cup L (t.map g) = cup L t := by
  induction L generalizing t with
  | nil =>
    match t with
    | [] => rfl
    | [v] => rfl
    | u :: v :: t => rfl
  | cons s L ih =>
    obtain ⟨a, ha⟩ := h s List.mem_cons_self
    have h1 : dl (fun r => hd s (cup L) (r.map g)) t =
        dl (fun r => hd s (cup L) r + a * cup L r) t := by
      refine dl_congr _ _ _ fun r hr _ => ?_
      cases r with
      | nil =>
        show (0 : ZMod 2) = 0 + a * cup L []
        rw [cup_nil, mul_zero, add_zero]
      | cons v r =>
        have h2 := ih (fun s hs => h s (List.mem_cons_of_mem _ hs)) (v :: r)
          fun w hw => ht w (hr hw)
        show s (g v) * cup L ((v :: r).map g) = s v * cup L (v :: r) + a * cup L (v :: r)
        rw [h2, ha v (ht v (hr List.mem_cons_self)), add_mul]
    show dl (hd s (cup L)) (t.map g) = dl (hd s (cup L)) t
    rw [← dl_map, h1, dl_add, dl_mul, dl_cup, mul_zero, add_zero]

/-- Where the product is not zero, every function takes two values. -/
theorem cup_change (L : List (P → ZMod 2)) (t : List P) (h : cup L t ≠ 0) :
    ∀ s ∈ L, ∃ v ∈ t, ∃ w ∈ t, s v ≠ s w := by
  induction L generalizing t with
  | nil => exact fun s hs => absurd hs List.not_mem_nil
  | cons s L ih =>
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · by_contra hcon
      push Not at hcon
      apply h
      cases t with
      | nil => rfl
      | cons v t =>
        have h1 : dl (hd z (cup L)) (v :: t) = dl (fun r => z v * cup L r) (v :: t) := by
          refine dl_congr _ _ _ fun r hr _ => ?_
          cases r with
          | nil =>
            show (0 : ZMod 2) = z v * cup L []
            rw [cup_nil, mul_zero]
          | cons w r =>
            show z w * _ = _
            rw [hcon w (hr List.mem_cons_self) v List.mem_cons_self]
        show dl (hd z (cup L)) (v :: t) = 0
        rw [h1, dl_mul, dl_cup, mul_zero]
    · by_contra hcon
      apply h
      have h1 : dl (hd s (cup L)) t = dl (fun r => 0 * cup L r) t := by
        refine dl_congr _ _ _ fun r hr _ => ?_
        have h2 : cup L r = 0 := by
          by_contra h3
          obtain ⟨v, hv, w, hw, hvw⟩ := ih r h3 z hz
          exact hcon ⟨v, hr hv, w, hr hw, hvw⟩
        cases r with
        | nil => rw [zero_mul]; rfl
        | cons w r =>
          show s w * cup L (w :: r) = _
          rw [h2, mul_zero, mul_zero]
      show dl (hd s (cup L)) t = 0
      rw [h1, dl_mul, zero_mul]

/-! ## 3. The chains -/

/-- The cells, as functionals: the cone from `o p q` over the two pairs of lower cells. -/
def chain (o : ℕ → ℕ → P) (α β : P → P) : ℕ → ℕ → Co P → ZMod 2
  | 0, _, _ => 0
  | _ + 1, 0, _ => 0
  | p + 1, q + 1, φ =>
    chain o α β p (q + 1) (fun s => φ (o p q :: s)) +
      chain o α β p (q + 1) (fun s => φ (o p q :: s.map α)) +
      (chain o α β (p + 1) q (fun s => φ (o p q :: s)) +
        chain o α β (p + 1) q (fun s => φ (o p q :: s.map β))) +
      if p = 0 ∧ q = 0 then φ [o p q] else 0
termination_by p q => p + q

theorem chain_zero_left (o : ℕ → ℕ → P) (α β : P → P) (q : ℕ) (φ : Co P) :
    chain o α β 0 q φ = 0 := by rw [chain]

theorem chain_zero_right (o : ℕ → ℕ → P) (α β : P → P) (p : ℕ) (φ : Co P) :
    chain o α β p 0 φ = 0 := by cases p <;> rw [chain]

theorem chain_succ (o : ℕ → ℕ → P) (α β : P → P) (p q : ℕ) (φ : Co P) :
    chain o α β (p + 1) (q + 1) φ =
    chain o α β p (q + 1) (fun s => φ (o p q :: s)) +
      chain o α β p (q + 1) (fun s => φ (o p q :: s.map α)) +
      (chain o α β (p + 1) q (fun s => φ (o p q :: s)) +
        chain o α β (p + 1) q (fun s => φ (o p q :: s.map β))) +
      if p = 0 ∧ q = 0 then φ [o p q] else 0 := by rw [chain]

theorem chain_add (o : ℕ → ℕ → P) (α β : P → P) (N : ℕ) : ∀ p q, p + q = N → ∀ φ ψ : Co P,
    chain o α β p q (fun s => φ s + ψ s) = chain o α β p q φ + chain o α β p q ψ := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro p q hN φ ψ
    rcases p with _ | p
    · simp only [chain_zero_left, add_zero]
    rcases q with _ | q
    · simp only [chain_zero_right, add_zero]
    simp only [chain_succ]
    rw [ih (p + (q + 1)) (by omega) p (q + 1) rfl (fun s => φ (o p q :: s)),
      ih (p + (q + 1)) (by omega) p (q + 1) rfl (fun s => φ (o p q :: s.map α)),
      ih (p + 1 + q) (by omega) (p + 1) q rfl (fun s => φ (o p q :: s)),
      ih (p + 1 + q) (by omega) (p + 1) q rfl (fun s => φ (o p q :: s.map β))]
    split_ifs
    · abel
    · abel

/-- Boundary of a cell. -/
theorem chain_dl (o : ℕ → ℕ → P) (α β : P → P) (hα : ∀ v, α (α v) = v) (hβ : ∀ v, β (β v) = v)
    (hαβ : ∀ v, α (β v) = β (α v)) (N : ℕ) : ∀ p q, p + q = N → ∀ φ : Co P,
    chain o α β (p + 1) (q + 1) (dl φ) =
      (chain o α β p (q + 1) φ + chain o α β p (q + 1) fun s => φ (s.map α)) +
      (chain o α β (p + 1) q φ + chain o α β (p + 1) q fun s => φ (s.map β)) +
      if p = 0 ∧ q = 0 then φ [] else 0 := by
  have mα : ∀ s : List P, (s.map α).map α = s := fun s => by
    rw [List.map_map]
    exact (List.map_congr_left fun v _ => hα v).trans (List.map_id s)
  have mβ : ∀ s : List P, (s.map β).map β = s := fun s => by
    rw [List.map_map]
    exact (List.map_congr_left fun v _ => hβ v).trans (List.map_id s)
  have mαβ : ∀ s : List P, (s.map β).map α = (s.map α).map β := fun s => by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun v _ => hαβ v
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro p q hN φ
    obtain ⟨χ, hχ⟩ : ∃ χ : Co P, χ = fun t => φ (o p q :: t) := ⟨_, rfl⟩
    have e1 : (fun s => dl φ (o p q :: s)) = fun s => φ s + dl χ s := by rw [hχ]; rfl
    have e2 : (fun s : List P => dl φ (o p q :: s.map α)) =
        fun s => φ (s.map α) + dl (fun t => χ (t.map α)) s := by
      funext s
      rw [dl_map, hχ]
      rfl
    have e3 : (fun s : List P => dl φ (o p q :: s.map β)) =
        fun s => φ (s.map β) + dl (fun t => χ (t.map β)) s := by
      funext s
      rw [dl_map, hχ]
      rfl
    have e4 : dl φ [o p q] = φ [] := by rw [dl_cons, dl_nil, add_zero]
    -- the boundary of the base of the cone
    have key : chain o α β p (q + 1) (dl χ) + chain o α β p (q + 1) (dl fun t => χ (t.map α)) +
        (chain o α β (p + 1) q (dl χ) + chain o α β (p + 1) q (dl fun t => χ (t.map β))) = 0 := by
      have h1 : chain o α β p (q + 1) (dl χ) + chain o α β p (q + 1) (dl fun t => χ (t.map α)) =
          (chain o α β p q χ + chain o α β p q fun s => χ (s.map β)) +
          (chain o α β p q (fun s => χ (s.map α)) +
            chain o α β p q fun s => χ ((s.map α).map β)) := by
        rcases p with _ | p
        · simp only [chain_zero_left, add_zero]
        · rw [ih (p + q) (by omega) p q rfl, ih (p + q) (by omega) p q rfl]
          simp only [mα, mαβ, List.map_nil]
          generalize chain o α β p (q + 1) χ = a
          generalize chain o α β p (q + 1) (fun s => χ (s.map α)) = b
          generalize chain o α β (p + 1) q χ = a1
          generalize chain o α β (p + 1) q (fun s => χ (s.map β)) = a2
          generalize chain o α β (p + 1) q (fun s => χ (s.map α)) = a3
          generalize chain o α β (p + 1) q (fun s => χ ((s.map α).map β)) = a4
          generalize (if p = 0 ∧ q = 0 then χ [] else 0) = z
          linear_combination two_zero a + two_zero b + two_zero z
      have h2 : chain o α β (p + 1) q (dl χ) + chain o α β (p + 1) q (dl fun t => χ (t.map β)) =
          (chain o α β p q χ + chain o α β p q fun s => χ (s.map α)) +
          (chain o α β p q (fun s => χ (s.map β)) +
            chain o α β p q fun s => χ ((s.map α).map β)) := by
        rcases q with _ | q
        · simp only [chain_zero_right, add_zero]
        · rw [ih (p + q) (by omega) p q rfl, ih (p + q) (by omega) p q rfl]
          simp only [mβ, List.map_nil]
          generalize chain o α β (p + 1) q χ = a
          generalize chain o α β (p + 1) q (fun s => χ (s.map β)) = b
          generalize chain o α β p (q + 1) χ = a1
          generalize chain o α β p (q + 1) (fun s => χ (s.map β)) = a2
          generalize chain o α β p (q + 1) (fun s => χ (s.map α)) = a3
          generalize chain o α β p (q + 1) (fun s => χ ((s.map α).map β)) = a4
          generalize (if p = 0 ∧ q = 0 then χ [] else 0) = z
          linear_combination two_zero a + two_zero b + two_zero z
      rw [h1, h2]
      generalize chain o α β p q χ = a1
      generalize chain o α β p q (fun s => χ (s.map β)) = a2
      generalize chain o α β p q (fun s => χ (s.map α)) = a3
      generalize chain o α β p q (fun s => χ ((s.map α).map β)) = a4
      linear_combination two_zero a1 + two_zero a2 + two_zero a3 + two_zero a4
    rw [chain_succ, e1, e2, e3, e4, chain_add o α β _ _ _ rfl, chain_add o α β _ _ _ rfl,
      chain_add o α β _ _ _ rfl, chain_add o α β _ _ _ rfl]
    linear_combination key

/-- Which lists occur in a cell. -/
theorem chain_congr (o : ℕ → ℕ → P) (α β : P → P) (Q : ℕ → ℕ → List P → Prop)
    (h0 : Q 1 1 [o 0 0])
    (h1 : ∀ p q t, Q (p + 1) (q + 1) t → Q (p + 2) (q + 1) (o (p + 1) q :: t) ∧
      Q (p + 2) (q + 1) (o (p + 1) q :: t.map α))
    (h2 : ∀ p q t, Q (p + 1) (q + 1) t → Q (p + 1) (q + 2) (o p (q + 1) :: t) ∧
      Q (p + 1) (q + 2) (o p (q + 1) :: t.map β)) (N : ℕ) :
    ∀ p q, p + q = N → ∀ φ ψ : Co P, (∀ t, Q p q t → φ t = ψ t) →
      chain o α β p q φ = chain o α β p q ψ := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro p q hN φ ψ h
    rcases p with _ | p
    · rw [chain_zero_left, chain_zero_left]
    rcases q with _ | q
    · rw [chain_zero_right, chain_zero_right]
    have a1 : chain o α β p (q + 1) (fun s => φ (o p q :: s)) =
          chain o α β p (q + 1) (fun s => ψ (o p q :: s)) ∧
        chain o α β p (q + 1) (fun s => φ (o p q :: s.map α)) =
          chain o α β p (q + 1) (fun s => ψ (o p q :: s.map α)) := by
      rcases p with _ | p
      · simp only [chain_zero_left, and_self]
      · exact ⟨ih _ (by omega) _ _ rfl _ _ fun t ht => h _ (h1 p q t ht).1,
          ih _ (by omega) _ _ rfl _ _ fun t ht => h _ (h1 p q t ht).2⟩
    have a2 : chain o α β (p + 1) q (fun s => φ (o p q :: s)) =
          chain o α β (p + 1) q (fun s => ψ (o p q :: s)) ∧
        chain o α β (p + 1) q (fun s => φ (o p q :: s.map β)) =
          chain o α β (p + 1) q (fun s => ψ (o p q :: s.map β)) := by
      rcases q with _ | q
      · simp only [chain_zero_right, and_self]
      · exact ⟨ih _ (by omega) _ _ rfl _ _ fun t ht => h _ (h2 p q t ht).1,
          ih _ (by omega) _ _ rfl _ _ fun t ht => h _ (h2 p q t ht).2⟩
    have a3 : (if p = 0 ∧ q = 0 then φ [o p q] else 0) =
        if p = 0 ∧ q = 0 then ψ [o p q] else 0 := by
      split_ifs with hpq
      · obtain ⟨rfl, rfl⟩ := hpq
        exact h _ h0
      · rfl
    rw [chain_succ, chain_succ, a1.1, a1.2, a2.1, a2.2, a3]

/-! ## 4. Subdivision -/

/-- Subdivision of lists with `n` entries, with centre `b`. -/
def sdn (b : List P → P) : ℕ → Co P → Co P
  | 0, φ => φ
  | n + 1, φ => fun s => dl (sdn b n fun t => φ (b s :: t)) s

/-- Subdivision. -/
def sdv (b : List P → P) (φ : Co P) : Co P := fun s => sdn b s.length φ s

theorem sdn_add (b : List P → P) (n : ℕ) (φ ψ : Co P) (s : List P) :
    sdn b n (fun t => φ t + ψ t) s = sdn b n φ s + sdn b n ψ s := by
  induction n generalizing φ ψ s with
  | zero => rfl
  | succ n ih =>
    show dl (sdn b n fun t => φ (b s :: t) + ψ (b s :: t)) s = dl _ s + dl _ s
    rw [← dl_add]
    exact dl_congr _ _ _ fun t _ _ => ih _ _ t

theorem sdn_dl (b : List P → P) (n : ℕ) (φ : Co P) (s : List P) (hs : s.length = n + 1) :
    sdn b (n + 1) (dl φ) s = dl (sdn b n φ) s := by
  induction n generalizing φ s with
  | zero =>
    show dl (fun t => dl φ (b s :: t)) s = dl φ s
    refine dl_congr _ _ _ fun t _ ht => ?_
    have h0 : t = [] := List.length_eq_zero_iff.1 (by omega)
    rw [h0, dl_cons, dl_nil, add_zero]
  | succ n ih =>
    have h1 : dl (sdn b (n + 1) fun t => dl φ (b s :: t)) s =
        dl (fun t => sdn b (n + 1) φ t + dl (sdn b n fun r => φ (b s :: r)) t) s := by
      refine dl_congr _ _ _ fun t _ ht => ?_
      have h2 : (fun t => dl φ (b s :: t)) = fun t => φ t + dl (fun r => φ (b s :: r)) t := rfl
      rw [h2, sdn_add, ih _ t (by omega)]
    show dl (sdn b (n + 1) fun t => dl φ (b s :: t)) s = _
    rw [h1, dl_add, dl_dl, add_zero]

theorem sdv_dl (b : List P → P) (φ : Co P) : sdv b (dl φ) = dl (sdv b φ) := by
  funext s
  rcases s with _ | ⟨v, s⟩
  · rfl
  · show sdn b (s.length + 1) (dl φ) (v :: s) = _
    rw [sdn_dl b s.length φ (v :: s) rfl]
    refine dl_congr _ _ _ fun t _ ht => ?_
    have h : t.length = s.length := by
      rw [List.length_cons] at ht
      omega
    show _ = sdn b t.length φ t
    rw [h]

theorem sdn_map (b : List P → P) (g : P → P) (hg : ∀ s, b (s.map g) = g (b s)) (n : ℕ)
    (φ : Co P) (s : List P) : sdn b n (fun t => φ (t.map g)) s = sdn b n φ (s.map g) := by
  induction n generalizing φ s with
  | zero => rfl
  | succ n ih =>
    show dl (sdn b n fun t => φ (g (b s) :: t.map g)) s =
      dl (sdn b n fun t => φ (b (s.map g) :: t)) (s.map g)
    rw [← dl_map, hg]
    exact dl_congr _ _ _ fun t _ _ => ih (fun r => φ (g (b s) :: r)) t

theorem sdv_map (b : List P → P) (g : P → P) (hg : ∀ s, b (s.map g) = g (b s)) (φ : Co P) :
    sdv b (fun t => φ (t.map g)) = fun s => sdv b φ (s.map g) := by
  funext s
  show sdn b s.length _ s = sdn b (s.map g).length φ (s.map g)
  rw [List.length_map, sdn_map b g hg]

/-- Repeated subdivision. -/
def sdr (b : List P → P) : ℕ → Co P → Co P
  | 0, φ => φ
  | r + 1, φ => sdv b (sdr b r φ)

theorem sdr_add (b : List P → P) (r : ℕ) (φ ψ : Co P) :
    sdr b r (fun t => φ t + ψ t) = fun t => sdr b r φ t + sdr b r ψ t := by
  induction r with
  | zero => rfl
  | succ r ih =>
    show sdv b (sdr b r _) = _
    rw [ih]
    funext s
    exact sdn_add b _ _ _ s

theorem sdr_dl (b : List P → P) (r : ℕ) (φ : Co P) : sdr b r (dl φ) = dl (sdr b r φ) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    show sdv b (sdr b r _) = _
    rw [ih, sdv_dl]
    rfl

theorem sdr_map (b : List P → P) (g : P → P) (hg : ∀ s, b (s.map g) = g (b s)) (r : ℕ)
    (φ : Co P) : sdr b r (fun t => φ (t.map g)) = fun s => sdr b r φ (s.map g) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    show sdv b (sdr b r _) = _
    rw [ih, sdv_map b g hg]
    rfl

theorem sdr_nil (b : List P → P) (r : ℕ) (φ : Co P) : sdr b r φ [] = φ [] := by
  induction r with
  | zero => rfl
  | succ r ih => exact ih

theorem sdr_pt (b : List P → P) (r : ℕ) (v : P) : sdr b r pt [v] = 1 := by
  induction r generalizing v with
  | zero => rfl
  | succ r ih =>
    show dl (fun t => sdr b r pt (b [v] :: t)) [v] = 1
    rw [dl_cons, dl_nil, add_zero]
    exact ih _

/-! ## 5. The value -/

/-- The setting: two commuting involutions, an equivariant centre and a region `Dom` which carries
the cells at every level of subdivision. -/
structure Cells (o : ℕ → ℕ → P) (α β : P → P) (b : List P → P) (Dom : Set P) (n m : ℕ) : Prop where
  hα : ∀ v, α (α v) = v
  hβ : ∀ v, β (β v) = v
  hαβ : ∀ v, α (β v) = β (α v)
  bα : ∀ s, b (s.map α) = α (b s)
  bβ : ∀ s, b (s.map β) = β (b s)
  supp : ∀ r p q, p ≤ n + 1 → q ≤ m + 1 → ∀ φ ψ : Co P,
    (∀ t, (∀ v ∈ t, v ∈ Dom) → φ t = ψ t) →
    chain o α β p q (sdr b r φ) = chain o α β p q (sdr b r ψ)

variable {o : ℕ → ℕ → P} {α β : P → P} {b : List P → P} {Dom : Set P} {n m : ℕ}

theorem hd_shift (g : P → P) (L : List (P → ZMod 2)) (s : P → ZMod 2) (a : ZMod 2)
    (hs : ∀ v ∈ Dom, s (g v) = s v + a)
    (hL : ∀ s ∈ L, ∃ a : ZMod 2, ∀ v ∈ Dom, s (g v) = s v + a) (t : List P)
    (ht : ∀ v ∈ t, v ∈ Dom) :
    hd s (cup L) t + hd s (cup L) (t.map g) = a * cup L t := by
  cases t with
  | nil =>
    show (0 : ZMod 2) + 0 = a * cup L []
    rw [cup_nil, mul_zero, add_zero]
  | cons v t =>
    show s v * cup L (v :: t) + s (g v) * cup L ((v :: t).map g) = _
    rw [cup_map Dom g L hL _ ht, hs v (ht v List.mem_cons_self)]
    linear_combination two_zero (s v * cup L (v :: t))

theorem chain_zero_co (p q : ℕ) (φ : Co P) :
    chain o α β p q (fun s => φ s + φ s) = 0 := by
  rw [chain_add o α β _ p q rfl]
  exact two_zero _

/-- One step: a function that changes under `β` only lowers the second dimension, one that changes
under `α` only lowers the first. -/
theorem chain_step (h : Cells o α β b Dom n m) (r p q : ℕ) (hp : p ≤ n) (hq : q ≤ m)
    (s : P → ZMod 2) (L : List (P → ZMod 2)) (a c : ZMod 2)
    (hsα : ∀ v ∈ Dom, s (α v) = s v + a) (hsβ : ∀ v ∈ Dom, s (β v) = s v + c)
    (hLα : ∀ s ∈ L, ∃ a : ZMod 2, ∀ v ∈ Dom, s (α v) = s v + a)
    (hLβ : ∀ s ∈ L, ∃ a : ZMod 2, ∀ v ∈ Dom, s (β v) = s v + a) :
    chain o α β (p + 1) (q + 1) (sdr b r (cup (s :: L))) =
      chain o α β p (q + 1) (sdr b r fun t => a * cup L t) +
      chain o α β (p + 1) q (sdr b r fun t => c * cup L t) := by
  have h1 : sdr b r (cup (s :: L)) = dl (sdr b r (hd s (cup L))) := sdr_dl b r _
  have h2 : sdr b r (hd s (cup L)) [] = 0 := sdr_nil b r _
  rw [h1, chain_dl o α β h.hα h.hβ h.hαβ _ p q rfl, h2, ite_self, add_zero,
    ← sdr_map b α h.bα, ← sdr_map b β h.bβ, ← chain_add o α β _ _ _ rfl,
    ← chain_add o α β _ _ _ rfl, ← sdr_add, ← sdr_add]
  congr 1
  · exact h.supp r _ _ (by omega) (by omega) _ _ fun t ht => hd_shift α L s a hsα hLα t ht
  · exact h.supp r _ _ (by omega) (by omega) _ _ fun t ht => hd_shift β L s c hsβ hLβ t ht

theorem chain_null (r p q : ℕ) (L : List (P → ZMod 2)) :
    chain o α β p q (sdr b r fun t => 0 * cup L t) = 0 := by
  have h : (fun t => 0 * cup L t) = fun t => cup L t + cup L t := by
    funext t
    rw [two_zero, zero_mul]
  rw [h, sdr_add]
  exact chain_zero_co _ _ _

/-- **The product of the sign changes has value one**, at every level of subdivision. -/
theorem chain_cup (h : Cells o α β b Dom n m) (r : ℕ) (F G : List (P → ZMod 2))
    (hF : ∀ s ∈ F, ∀ v ∈ Dom, s (α v) = s v ∧ s (β v) = s v + 1)
    (hG : ∀ s ∈ G, ∀ v ∈ Dom, s (α v) = s v + 1 ∧ s (β v) = s v)
    (hn : G.length ≤ n) (hm : F.length ≤ m) :
    chain o α β (G.length + 1) (F.length + 1) (sdr b r (cup (F ++ G))) = 1 := by
  have one : ∀ L : List (P → ZMod 2), (fun t => 1 * cup L t) = cup L := fun L => by
    funext t
    rw [one_mul]
  have hGα : ∀ s ∈ G, ∃ a : ZMod 2, ∀ v ∈ Dom, s (α v) = s v + a := fun s hs =>
    ⟨1, fun v hv => (hG s hs v hv).1⟩
  have hGβ : ∀ s ∈ G, ∃ a : ZMod 2, ∀ v ∈ Dom, s (β v) = s v + a := fun s hs =>
    ⟨0, fun v hv => by rw [(hG s hs v hv).2, add_zero]⟩
  induction F with
  | nil =>
    clear hF hm
    show chain o α β (G.length + 1) 1 (sdr b r (cup G)) = 1
    induction G with
    | nil =>
      show chain o α β (0 + 1) (0 + 1) (sdr b r pt) = 1
      rw [chain_succ, chain_zero_left, chain_zero_left, chain_zero_right, chain_zero_right,
        if_pos ⟨rfl, rfl⟩, sdr_pt]
      rfl
    | cons s G ih =>
      have hs := hG s List.mem_cons_self
      rw [List.length_cons] at hn ⊢
      rw [chain_step h r _ 0 hn (Nat.zero_le _) s G 1 0 (fun v hv => (hs v hv).1)
        (fun v hv => by rw [(hs v hv).2, add_zero])
        (fun z hz => hGα z (List.mem_cons_of_mem _ hz))
        (fun z hz => hGβ z (List.mem_cons_of_mem _ hz)), chain_zero_right, add_zero, one]
      exact ih (fun z hz => hG z (List.mem_cons_of_mem _ hz)) (by omega)
        (fun z hz => hGα z (List.mem_cons_of_mem _ hz))
        (fun z hz => hGβ z (List.mem_cons_of_mem _ hz))
  | cons s F ih =>
    have hs := hF s List.mem_cons_self
    have hFα : ∀ z ∈ F ++ G, ∃ a : ZMod 2, ∀ v ∈ Dom, z (α v) = z v + a := fun z hz =>
      (List.mem_append.1 hz).elim (fun h1 => ⟨0, fun v hv => by
        rw [(hF z (List.mem_cons_of_mem _ h1) v hv).1, add_zero]⟩) (hGα z)
    have hFβ : ∀ z ∈ F ++ G, ∃ a : ZMod 2, ∀ v ∈ Dom, z (β v) = z v + a := fun z hz =>
      (List.mem_append.1 hz).elim (fun h1 => ⟨1, fun v hv =>
        (hF z (List.mem_cons_of_mem _ h1) v hv).2⟩) (hGβ z)
    rw [List.length_cons] at hm ⊢
    rw [List.cons_append, chain_step h r _ _ hn hm s (F ++ G) 0 1
      (fun v hv => by rw [(hs v hv).1, add_zero]) (fun v hv => (hs v hv).2) hFα hFβ, chain_null,
      zero_add, one]
    exact ih (fun z hz => hF z (List.mem_cons_of_mem _ hz)) (by omega)

end

end OMA.S_g_knyazev_argentati_sine.Endpoint.Three

#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.chain_cup
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.cup_change
