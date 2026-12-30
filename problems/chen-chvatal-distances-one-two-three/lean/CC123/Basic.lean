import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Dedup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Lines in finite spaces with integer distances 1, 2, 3; traces of lines on a list of points. -/

set_option linter.unusedSectionVars false
namespace CC123
open Finset

/-- `x, y, z` are the three distances of a collinear triple. -/
def col (x y z : ℕ) : Bool := Nat.beq (x + y) z || Nat.beq (x + z) y || Nat.beq (y + z) x
/-- triangle inequality for three distances -/
def ok (x y z : ℕ) : Bool := Nat.ble z (x + y) && Nat.ble y (x + z) && Nat.ble x (y + z)

theorem col_iff {x y z : ℕ} : col x y z = true ↔ (x + y = z ∨ x + z = y ∨ y + z = x) := by
  simp [col, or_assoc]

variable {V : Type*} [DecidableEq V]

structure IsD (d : V → V → ℕ) : Prop where
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  rng : ∀ x y, x ≠ y → d x y = 1 ∨ d x y = 2 ∨ d x y = 3
  tri : ∀ x y z, d x z ≤ d x y + d y z

theorem IsD.ok {d : V → V → ℕ} (h : IsD d) (x y z : V) : ok (d x y) (d x z) (d y z) = true := by
  have h1 := h.tri x y z
  have h2 := h.tri x z y
  have h3 := h.tri y x z
  rw [h.symm z y] at h2
  rw [h.symm y x] at h3
  simp only [CC123.ok, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- the line of `a, b` inside `S` -/
def ln (d : V → V → ℕ) (S : Finset V) (a b : V) : Finset V :=
  S.filter fun x => col (d a b) (d a x) (d b x) = true
def lines (d : V → V → ℕ) (S : Finset V) : Finset (Finset V) :=
  S.offDiag.image fun p => ln d S p.1 p.2
/-- number of lines -/
def L (d : V → V → ℕ) (S : Finset V) : ℕ := (lines d S).card

theorem mem_ln {d : V → V → ℕ} {S : Finset V} {a b x : V} :
    x ∈ ln d S a b ↔ x ∈ S ∧ (d a b + d a x = d b x ∨ d a b + d b x = d a x ∨ d a x + d b x = d a b) := by
  simp [ln, col_iff]

theorem ln_symm {d : V → V → ℕ} (h : IsD d) (S : Finset V) (a b : V) : ln d S a b = ln d S b a := by
  ext x; rw [mem_ln, mem_ln, h.symm a b]; constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;> omega

theorem left_mem_ln {d : V → V → ℕ} (h : IsD d) {S : Finset V} {a b : V} (ha : a ∈ S) : a ∈ ln d S a b := by
  rw [mem_ln, h.self, h.symm b a]; exact ⟨ha, by omega⟩
theorem right_mem_ln {d : V → V → ℕ} (h : IsD d) {S : Finset V} {a b : V} (hb : b ∈ S) : b ∈ ln d S a b := by
  rw [mem_ln, h.self]; exact ⟨hb, by omega⟩

theorem ln_mem_lines {d : V → V → ℕ} {S : Finset V} {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    ln d S a b ∈ lines d S :=
  mem_image.2 ⟨(a, b), by simp [ha, hb, hab], rfl⟩

/-- Lines of a subspace are traces of lines generated inside it. -/
theorem L_le_gen (d : V → V → ℕ) {A S : Finset V} (hA : A ⊆ S) :
    L d A ≤ (A.offDiag.image fun p => ln d S p.1 p.2).card := by
  have : lines d A = (A.offDiag.image fun p => ln d S p.1 p.2).image (fun M => A.filter (· ∈ M)) := by
    rw [lines, image_image]
    apply image_congr
    intro p _
    ext x
    simp only [ln, mem_filter, Function.comp]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, hA h1, h2⟩
    · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
  rw [L, this]
  exact card_image_le

theorem L_mono (d : V → V → ℕ) {A S : Finset V} (hA : A ⊆ S) : L d A ≤ L d S :=
  (L_le_gen d hA).trans (card_le_card (image_subset_image (offDiag_mono hA)))

/-! ### Codes of traces -/

/-- bit code of the trace of a line of length `e` from the two distance vectors -/
def code (e : ℕ) : List ℕ → List ℕ → ℕ
  | x :: xs, y :: ys => 2 * code e xs ys + bif col e x y then 1 else 0
  | _, _ => 0

/-- bit code of membership -/
def memc (M : Finset V) : List V → ℕ
  | [] => 0
  | w :: ws => 2 * memc M ws + if w ∈ M then 1 else 0

theorem code_eq (d : V → V → ℕ) {S : Finset V} (a b : V) :
    ∀ ws : List V, (∀ w ∈ ws, w ∈ S) → code (d a b) (ws.map (d a)) (ws.map (d b)) = memc (ln d S a b) ws
  | [], _ => rfl
  | w :: ws, h => by
    have ih := code_eq d a b ws (fun x hx => h x (by simp [hx]))
    have hw : w ∈ S := h w (by simp)
    simp only [List.map_cons, code, memc, ih]
    by_cases hc : col (d a b) (d a w) (d b w) = true
    · simp [ln, hc, hw]
    · simp [ln, hc]

def allOnes : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * allOnes n + 1

theorem memc_full (M : Finset V) : ∀ ws : List V, (∀ w ∈ ws, w ∈ M) → memc M ws = allOnes ws.length
  | [], _ => rfl
  | w :: ws, h => by
    simp [memc, allOnes, memc_full M ws (fun x hx => h x (by simp [hx])), h w (by simp)]

theorem memc_lt (M : Finset V) : ∀ ws : List V, memc M ws ≤ allOnes ws.length
  | [] => le_rfl
  | w :: ws => by
    have := memc_lt M ws
    simp only [memc, allOnes, List.length_cons]
    split_ifs <;> omega

theorem of_memc_full (M : Finset V) : ∀ ws : List V, memc M ws = allOnes ws.length → ∀ w ∈ ws, w ∈ M
  | [], _ => by simp
  | w :: ws, h => by
    have h1 := memc_lt M ws
    simp only [memc, allOnes, List.length_cons] at h
    split_ifs at h with hw
    · have := of_memc_full M ws (by omega)
      simpa [hw] using this
    · omega

/-! ### Triangular distance tables. Head = newest point. -/

def tri (d : V → V → ℕ) : List V → List (List ℕ)
  | [] => []
  | w :: ws => ws.map (d w) :: tri d ws

/-- full matrix from a triangular table -/
def full : List (List ℕ) → List (List ℕ)
  | [] => []
  | t :: T => (0 :: t) :: List.zipWith List.cons t (full T)

theorem full_tri {d : V → V → ℕ} (h : IsD d) : ∀ ws : List V,
    full (tri d ws) = ws.map fun w => ws.map (d w)
  | [] => rfl
  | w :: ws => by
    rw [tri, full, full_tri h ws]
    simp only [List.map_cons, h.self, List.cons.injEq, true_and]
    rw [List.zipWith_map, List.zipWith_self]
    apply List.map_congr_left
    intro x _
    rw [h.symm w x]

theorem tri_length (d : V → V → ℕ) : ∀ ws : List V, (tri d ws).length = ws.length
  | [] => rfl
  | _ :: ws => by simp [tri, tri_length d ws]

/-- codes of all pairs, from the full matrix -/
def pc : ℕ → List (List ℕ) → List ℕ
  | _, [] => []
  | i, r :: rs => rs.map (fun s => code (s.getD i 0) s r) ++ pc (i + 1) rs

theorem mem_pc (d : V → V → ℕ) (all : List V) : ∀ (pre ws : List V), all = pre ++ ws → all.Nodup →
    ∀ c ∈ pc pre.length (ws.map fun w => all.map (d w)),
      ∃ a ∈ all, ∃ b ∈ all, a ≠ b ∧ c = code (d a b) (all.map (d a)) (all.map (d b))
  | _, [], _, _ => by simp [pc]
  | pre, w :: ws, h, hn => by
    intro c hc
    simp only [List.map_cons, pc, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨r, ⟨b, hb, rfl⟩, rfl⟩ | hc
    · refine ⟨b, by simp [h, hb], w, by simp [h], ?_, ?_⟩
      · rintro rfl
        rw [h] at hn
        have := (List.nodup_append.1 hn).2.1
        exact (List.nodup_cons.1 this).1 hb
      · congr 1
        rw [h]; simp
    · have := mem_pc d all (pre ++ [w]) ws (by simp [h]) hn c (by simpa using hc)
      exact this

/-! Fast line count with bit masks. The definitions use recursors directly because the kernel evaluates them faster. -/
abbrev Row := ℕ × ℕ × ℕ × ℕ

def bitv (b : Bool) : ℕ := Bool.rec 0 1 b

/-- the four masks of a row: positions at distance 1, 2, 3 and 0 -/
noncomputable def mk (e : ℕ) (t : List ℕ) : ℕ :=
  List.rec 0 (fun x _ r => Nat.add (Nat.mul 2 r) (bitv (Nat.beq x e))) t

noncomputable def extR (e : ℕ) (r : Row) : Row :=
  (Nat.add (Nat.mul 2 r.1) (bitv (Nat.beq e 1)), Nat.add (Nat.mul 2 r.2.1) (bitv (Nat.beq e 2)),
    Nat.add (Nat.mul 2 r.2.2.1) (bitv (Nat.beq e 3)), Nat.mul 2 r.2.2.2)

noncomputable def zipR (t : List ℕ) : List Row → List Row :=
  List.rec (fun _ => []) (fun e _ ih l => List.rec [] (fun r l' _ => extR e r :: ih l') l) t

noncomputable def rows (T : List (List ℕ)) : List Row :=
  List.rec [] (fun t _ R => (Nat.mul 2 (mk 1 t), Nat.mul 2 (mk 2 t), Nat.mul 2 (mk 3 t), 1) :: zipR t R) T

/-- code of the line of two rows at distance `e` -/
noncomputable def lc (e : ℕ) (r q : Row) : ℕ :=
  Nat.lor (Nat.lor r.2.2.2 q.2.2.2)
    (Bool.rec (Bool.rec
        (Nat.lor (Nat.land r.1 q.2.1) (Nat.land r.2.1 q.1))
        (Nat.lor (Nat.land r.1 (Nat.lor q.1 q.2.2.1)) (Nat.land r.2.2.1 q.1)) (Nat.beq e 2))
      (Nat.lor (Nat.land r.2.1 (Nat.lor q.1 q.2.2.1)) (Nat.land q.2.1 (Nat.lor r.1 r.2.2.1))) (Nat.beq e 1))

def tst (s c : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight s c) 1) 1

/-- count codes not seen yet; `k` is the continuation -/
noncomputable def go1 (r : Row) (k : ℕ → ℕ → ℕ) (t : List ℕ) : List Row → ℕ → ℕ → ℕ :=
  List.rec (fun _ => k) (fun e _ ih l => List.rec k (fun q l' _ s n =>
    Bool.rec (ih l' (Nat.lor s (Nat.shiftLeft 1 (lc e r q))) (Nat.succ n)) (ih l' s n) (tst s (lc e r q))) l) t

noncomputable def go2 (T : List (List ℕ)) : List Row → ℕ → ℕ → ℕ :=
  List.rec (fun _ _ n => n) (fun t _ ih l => List.rec (fun _ n => n) (fun r l' _ => go1 r (ih l') t l') l) T


/-- lower bound for the number of different traces -/
noncomputable def nl (T : List (List ℕ)) : ℕ := go2 T (rows T) 0 0

theorem testBit_memc (M : Finset V) : ∀ (ws : List V) (i : ℕ), (memc M ws).testBit i =
    match ws[i]? with
    | some w => decide (w ∈ M)
    | none => false
  | [], i => by simp [memc]
  | w :: ws, 0 => by
    simp only [memc, Nat.testBit_zero, List.getElem?_cons_zero]
    by_cases h : w ∈ M <;> simp [h]
  | w :: ws, i + 1 => by
    rw [Nat.testBit_succ, List.getElem?_cons_succ, ← testBit_memc M ws i]
    congr 1
    simp only [memc]; split_ifs <;> omega

/-- points of `S` at distance `e` from `w` -/
def sph (d : V → V → ℕ) (S : Finset V) (e : ℕ) (w : V) : Finset V := S.filter fun x => d w x = e

def Rw (d : V → V → ℕ) (S : Finset V) (all : List V) (w : V) : Row :=
  (memc (sph d S 1 w) all, memc (sph d S 2 w) all, memc (sph d S 3 w) all, memc (sph d S 0 w) all)

theorem bitv_beq (x e : ℕ) : bitv (Nat.beq x e) = if x = e then 1 else 0 := by
  by_cases h : x = e
  · subst h; simp [bitv]
  · have : Nat.beq x e = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h
    simp [bitv, h, this]

theorem mk_eq (d : V → V → ℕ) {S : Finset V} (e : ℕ) (w : V) : ∀ ws : List V, (∀ x ∈ ws, x ∈ S) →
    mk e (ws.map (d w)) = memc (sph d S e w) ws
  | [], _ => rfl
  | x :: ws, h => by
    have ih := mk_eq d (S := S) e w ws (fun y hy => h y (by simp [hy]))
    have hx : x ∈ S := h x (by simp)
    change Nat.add (Nat.mul 2 (mk e (ws.map (d w)))) (bitv (Nat.beq (d w x) e)) = _
    rw [ih, bitv_beq]
    simp [memc, sph, hx]

theorem zipR_eq (t : V → ℕ) (g : V → Row) : ∀ ws : List V,
    zipR (ws.map t) (ws.map g) = ws.map fun x => extR (t x) (g x)
  | [] => rfl
  | x :: ws => by
    change extR (t x) (g x) :: zipR (ws.map t) (ws.map g) = _
    rw [zipR_eq t g ws]; rfl

theorem rows_eq {d : V → V → ℕ} (h : IsD d) {S : Finset V} : ∀ ws : List V, ws.Nodup → (∀ w ∈ ws, w ∈ S) →
    rows (tri d ws) = ws.map (Rw d S ws)
  | [], _, _ => rfl
  | w :: ws, hn, hS => by
    obtain ⟨hw, hn'⟩ := List.nodup_cons.1 hn
    have hS' : ∀ x ∈ ws, x ∈ S := fun x hx => hS x (by simp [hx])
    have hwS : w ∈ S := hS w (by simp)
    have h0 : memc (sph d S 0 w) ws = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [testBit_memc, Nat.zero_testBit]
      split
      · rename_i x hx
        have hx := List.mem_of_getElem? hx
        have hne : w ≠ x := by rintro rfl; exact hw hx
        have := h.rng w x hne
        simp only [sph, mem_filter, decide_eq_false_iff_not]
        omega
      · rfl
    change (Nat.mul 2 (mk 1 (ws.map (d w))), Nat.mul 2 (mk 2 (ws.map (d w))), Nat.mul 2 (mk 3 (ws.map (d w))), 1) ::
      zipR (ws.map (d w)) (rows (tri d ws)) = _
    rw [rows_eq h ws hn' hS', zipR_eq, List.map_cons, mk_eq d _ w ws hS', mk_eq d _ w ws hS', mk_eq d _ w ws hS']
    congr 1
    · simp only [sph] at h0
      simp [Rw, memc, h0, sph, h.self, hwS]
    · refine List.map_congr_left fun x hx => ?_
      have hne : w ≠ x := by rintro rfl; exact hw hx
      have hr := h.rng w x hne
      have h4 : ¬ d w x = 0 := by omega
      simp only [Rw, extR, bitv_beq, memc, sph, mem_filter, hwS, true_and, h.symm x w, h4, ite_false]
      rfl

theorem beq21 : Nat.beq 2 1 = false := rfl
theorem beq31 : Nat.beq 3 1 = false := rfl
theorem beq32 : Nat.beq 3 2 = false := rfl

theorem lc_eq {d : V → V → ℕ} (h : IsD d) {S : Finset V} {all : List V} (hS : ∀ w ∈ all, w ∈ S) {a b : V}
    (hab : a ≠ b) : lc (d a b) (Rw d S all a) (Rw d S all b) = memc (ln d S a b) all := by
  have r0 : ∀ x y : V, d x y = 0 ∨ d x y = 1 ∨ d x y = 2 ∨ d x y = 3 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; exact Or.inl (h.self x)
    · exact Or.inr (h.rng x y hxy)
  have z0 : ∀ x y : V, d x y = 0 → x = y := by
    intro x y hxy
    by_contra hne
    have := h.rng x y hne
    omega
  apply Nat.eq_of_testBit_eq
  intro i
  have key : ∀ w ∈ S, (w ∈ ln d S a b ↔ (d a b + d a w = d b w ∨ d a b + d b w = d a w ∨ d a w + d b w = d a b)) := by
    intro w hw; rw [mem_ln]; simp only [hw, true_and]
  rcases hi : all[i]? with _ | w
  · rcases h.rng a b hab with e | e | e <;> rw [e] <;>
      simp [lc, Rw, testBit_memc, hi, beq21, beq31, beq32]
  · have hw := hS w (List.mem_of_getElem? hi)
    have k := key w hw
    have s1 : ∀ e x, (w ∈ sph d S e x) = (d x w = e) := by intro e x; simp [sph, hw]
    rcases h.rng a b hab with e | e | e <;> rw [e] at k ⊢ <;>
      rcases r0 a w with p | p | p | p <;> rcases r0 b w with q | q | q | q <;>
      first
      | (exfalso; have := z0 _ _ p; have := z0 _ _ q; subst_vars; exact hab rfl)
      | (exfalso; obtain rfl := z0 _ _ p; rw [h.symm] at q; omega)
      | (exfalso; obtain rfl := z0 _ _ q; omega)
      | (rw [p, q] at k; simp [lc, Rw, testBit_memc, hi, s1, p, q, k, beq21, beq31, beq32])

/-- the set of codes found so far -/
def Inv (U : Finset ℕ) (s n : ℕ) : Prop := ∃ F ⊆ U, F.card = n ∧ ∀ c ∈ F, tst s c = true

theorem tst_eq (s c : ℕ) : tst s c = s.testBit c := by
  have h1 : Nat.land (Nat.shiftRight s c) 1 = (s >>> c) % 2 := by
    change (s >>> c) &&& 1 = _
    exact Nat.and_one_is_mod _
  rw [tst, h1, Bool.eq_iff_iff, Nat.beq_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, decide_eq_true_iff]

theorem Inv.step {U : Finset ℕ} {s n c : ℕ} (hc : c ∈ U) (hi : Inv U s n) (ht : tst s c = false) :
    Inv U (Nat.lor s (Nat.shiftLeft 1 c)) (Nat.succ n) := by
  obtain ⟨F, hF, hn, hm⟩ := hi
  have hcF : c ∉ F := fun hcF => by rw [hm c hcF] at ht; exact absurd ht (by simp)
  refine ⟨insert c F, insert_subset hc hF, by rw [card_insert_of_notMem hcF, hn], fun x hx => ?_⟩
  rw [tst_eq]
  change (s ||| 1 <<< c).testBit x = true
  rw [Nat.testBit_or, Bool.or_eq_true]
  rcases mem_insert.1 hx with rfl | hx
  · right; simp [Nat.testBit_shiftLeft]
  · left; rw [← tst_eq]; exact hm x hx

theorem go1_le {U : Finset ℕ} {B : ℕ} (r : Row) (k : ℕ → ℕ → ℕ) (hk : ∀ s n, Inv U s n → k s n ≤ B)
    (t : V → ℕ) (g : V → Row) : ∀ (l : List V), (∀ x ∈ l, lc (t x) r (g x) ∈ U) →
    ∀ s n, Inv U s n → go1 r k (l.map t) (l.map g) s n ≤ B
  | [], _, s, n, hi => hk s n hi
  | x :: l, hl, s, n, hi => by
    have ih := go1_le r k hk t g l (fun y hy => hl y (by simp [hy]))
    change (Bool.rec (go1 r k (l.map t) (l.map g) (Nat.lor s (Nat.shiftLeft 1 (lc (t x) r (g x)))) (Nat.succ n))
      (go1 r k (l.map t) (l.map g) s n) (tst s (lc (t x) r (g x))) : ℕ) ≤ B
    cases ht : tst s (lc (t x) r (g x))
    · exact ih _ _ (hi.step (hl x (by simp)) ht)
    · exact ih _ _ hi

theorem go2_le {d : V → V → ℕ} {U : Finset ℕ} (g : V → Row) : ∀ (l : List V), l.Nodup →
    (∀ x ∈ l, ∀ y ∈ l, x ≠ y → lc (d x y) (g x) (g y) ∈ U) →
    ∀ s n, Inv U s n → go2 (tri d l) (l.map g) s n ≤ U.card
  | [], _, _, s, n, ⟨F, hF, hn, _⟩ => by
    change n ≤ _
    rw [← hn]; exact card_le_card hF
  | w :: l, hn, hl, s, n, hi => by
    obtain ⟨hw, hn'⟩ := List.nodup_cons.1 hn
    have ih := go2_le (d := d) g l hn' (fun x hx y hy => hl x (by simp [hx]) y (by simp [hy]))
    exact go1_le (g w) _ ih (d w) g l
      (fun x hx => hl w (by simp) x (by simp [hx]) (by rintro rfl; exact hw hx)) s n hi

theorem nl_le {d : V → V → ℕ} (h : IsD d) {S : Finset V} {ws : List V} (hn : ws.Nodup)
    (hS : ∀ w ∈ ws, w ∈ S) : nl (tri d ws) ≤ L d S := by
  rw [nl, rows_eq h ws hn hS]
  refine (go2_le (d := d) (U := (lines d S).image (fun M => memc M ws)) (Rw d S ws) ws hn ?_ 0 0
    ⟨∅, by simp, rfl, by simp⟩).trans card_image_le
  intro x hx y hy hxy
  rw [lc_eq h hS hxy]
  exact mem_image.2 ⟨_, ln_mem_lines (hS x hx) (hS y hy) hxy, rfl⟩

/-! ### Types of outside points -/

def okrow (e : ℕ) : List ℕ → List ℕ → Bool
  | r :: rs, t :: ts => ok r e t && okrow e rs ts
  | _, _ => true

theorem okrow_true {d : V → V → ℕ} (h : IsD d) (y w : V) : ∀ ws : List V,
    okrow (d y w) (ws.map (d w)) (ws.map (d y)) = true
  | [] => rfl
  | x :: ws => by
    simp only [List.map_cons, okrow, okrow_true h y w ws, Bool.and_true]
    have := h.ok w x y
    rw [h.symm w y, h.symm x y] at this
    exact this

/-- all distance vectors to the points of a table -/
def allT : List (List ℕ) → List (List ℕ)
  | [] => [[]]
  | r :: rs => (allT rs).flatMap fun t => ([1, 2, 3].filter fun e => okrow e r t).map (· :: t)

theorem mem123 {d : V → V → ℕ} (h : IsD d) {x y : V} (hxy : x ≠ y) : d x y ∈ [1, 2, 3] := by
  rcases h.rng x y hxy with h | h | h <;> simp [h]

theorem mem_allT {d : V → V → ℕ} (h : IsD d) (y : V) : ∀ ws : List V, y ∉ ws → ws.map (d y) ∈ allT (tri d ws)
  | [], _ => by simp [allT, tri]
  | w :: ws, hy => by
    simp only [List.mem_cons, not_or] at hy
    simp only [tri, allT, List.mem_flatMap, List.map_cons, List.mem_map, List.mem_filter]
    exact ⟨_, mem_allT h y ws hy.2, d y w, ⟨mem123 h hy.1, okrow_true h y w ws⟩, rfl⟩

/-! ### Exhaustive one-point extension -/

noncomputable def cands (K : ℕ) (T : List (List ℕ)) (t : List ℕ) (C : List (List ℕ)) : List (List ℕ) :=
  C.flatMap fun u => ([1, 2, 3].filter fun e => okrow e t u && Nat.ble (nl ((e :: u) :: T)) K).map (· :: u)

noncomputable def loop (rec : List (List ℕ) → List (List ℕ) → Bool) (K : ℕ) (T : List (List ℕ)) : List (List ℕ) → Bool
  | [] => true
  | t :: C => rec (t :: T) (cands K (t :: T) t (t :: C)) && loop rec K T C

noncomputable def srch (leaf : List (List ℕ) → Bool) (K : ℕ) : ℕ → List (List ℕ) → List (List ℕ) → Bool
  | 0, T, _ => leaf T
  | f + 1, T, C => loop (srch leaf K f) K T C

theorem srch_sound {d : V → V → ℕ} (h : IsD d) {S : Finset V} {K : ℕ} (hK : L d S ≤ K)
    (leaf : List (List ℕ) → Bool) : ∀ (f : ℕ) (ws : List V) (C : List (List ℕ)), ws.Nodup →
    (∀ w ∈ ws, w ∈ S) → ws.length + f = S.card → (∀ y ∈ S, y ∉ ws → ws.map (d y) ∈ C) →
    srch leaf K f (tri d ws) C = true →
    ∃ ws' : List V, ws'.Nodup ∧ (∀ w ∈ ws', w ∈ S) ∧ ws'.length = S.card ∧ leaf (tri d ws') = true
  | 0, ws, C, hn, hS, hl, _, hs => ⟨ws, hn, hS, hl, hs⟩
  | f + 1, ws, C, hn, hS, hl, hC, hs => by
    obtain ⟨y0, hy0, hy0'⟩ : ∃ y ∈ S, y ∉ ws := by
      by_contra hcon
      push Not at hcon
      have : S.card ≤ ws.toFinset.card := card_le_card fun y hy => by simpa using hcon y hy
      have := ws.toFinset_card_le
      omega
    rw [srch] at hs
    -- walk along the candidate list to the first type that occurs
    induction C with
    | nil => exact absurd (hC y0 hy0 hy0') (by simp)
    | cons t C ihC =>
      rw [loop, Bool.and_eq_true] at hs
      by_cases ht : ∃ y ∈ S, y ∉ ws ∧ ws.map (d y) = t
      · obtain ⟨y, hy, hyw, rfl⟩ := ht
        have hn' : (y :: ws).Nodup := List.nodup_cons.2 ⟨hyw, hn⟩
        have hS' : ∀ w ∈ y :: ws, w ∈ S := by simpa [hy] using hS
        refine srch_sound h hK leaf f (y :: ws) _ hn' hS' (by simp; omega) ?_ hs.1
        intro z hz hzw
        simp only [List.mem_cons, not_or] at hzw
        simp only [cands, List.mem_flatMap, List.map_cons, List.mem_map, List.mem_filter, Bool.and_eq_true]
        refine ⟨_, hC z hz hzw.2, d z y, ⟨mem123 h hzw.1, okrow_true h z y ws, ?_⟩, rfl⟩
        have := nl_le h (S := S) (ws := z :: y :: ws)
          (List.nodup_cons.2 ⟨by simp [hzw.1, hzw.2], hn'⟩) (by simpa [hz, hy] using hS)
        rw [Nat.ble_eq]
        exact this.trans hK
      · refine ihC ?_ hs.2
        intro y hy hyw
        rcases List.mem_cons.1 (hC y hy hyw) with h1 | h1
        · exact absurd ⟨y, hy, hyw, h1⟩ ht
        · exact h1

end CC123
