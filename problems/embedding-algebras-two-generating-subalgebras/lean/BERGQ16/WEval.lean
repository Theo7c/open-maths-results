import BERGQ16.WAct

/-! # Values of words at the new level -/
namespace BERGQ16.W
open Finsupp
open scoped Classical
universe u
variable {k M B X K J Λ : Type u} [Field k] [AddCommGroup M] [Module k M] [Ring B] [Algebra k B]

/-- Vectors living on the levels below `n`. -/
def Lv (k M X K : Type u) [Field k] [AddCommGroup M] [Module k M] (n : ℕ) : Submodule k (Big M X K) where
  carrier := {v | ∀ i, n ≤ i.1 → v i = 0}
  add_mem' := fun ha hb i h => by rw [Finsupp.add_apply, ha i h, hb i h, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c v hv i h => by rw [Finsupp.smul_apply, hv i h, smul_zero]

theorem mem_Lv {n : ℕ} {v : Big M X K} : v ∈ Lv k M X K n ↔ ∀ i, n ≤ i.1 → v i = 0 := Iff.rfl
theorem Lv_mono {m n : ℕ} (h : m ≤ n) : Lv k M X K m ≤ Lv k M X K n := fun _ hv i hi => hv i (h.trans hi)
theorem LL_mem_Lv {n : ℕ} (f : Module.End k M) {v : Big M X K} (hv : v ∈ Lv k M X K n) :
    LL f v ∈ Lv k M X K n := fun i hi => by rw [LL_apply, hv i hi, map_zero]
theorem single_mem_Lv {n : ℕ} {i : ℕ × List Bool × X × K} (hi : i.1 < n) (m : M) :
    single i m ∈ Lv k M X K n := fun i' hi' => by
  rw [Finsupp.single_apply, ite_eq_right]; rintro rfl; omega

/-- The operator of a word: `letter · x · letter · x ⋯`. -/
noncomputable def ev (lt : Bool → Module.End k M) (βx : Module.End k (Big M X K)) :
    List Bool → Module.End k (Big M X K)
  | [] => 1
  | a :: u => LL (lt a) * βx * ev lt βx u

theorem ev_cons (lt : Bool → Module.End k M) (βx : Module.End k (Big M X K)) (a u v) :
    ev lt βx (a :: u) v = LL (lt a) (βx (ev lt βx u v)) := rfl

theorem ev_run (lt : Bool → Module.End k M) (βx : Module.End k (Big M X K)) (i v) :
    ev lt βx (List.replicate i false) v = (fun y => LL (lt false) (βx y))^[i] v := by
  induction i with
  | zero => rfl
  | succ i ih => rw [List.replicate_succ, ev_cons, ih, Function.iterate_succ_apply']

theorem ev_mem {lt : Bool → Module.End k M} {βx : Module.End k (Big M X K)} {n : ℕ}
    (h : ∀ v ∈ Lv k M X K n, βx v ∈ Lv k M X K n) (u : List Bool) {v} (hv : v ∈ Lv k M X K n) :
    ev lt βx u v ∈ Lv k M X K n := by
  induction u with
  | nil => exact hv
  | cons a u ih => exact LL_mem_Lv _ (h _ ih)

/-- Words computed inside `H` do not see the difference between two actions that agree on `H`. -/
theorem ev_congr {lt : Bool → Module.End k M} {β₁ β₂ : Module.End k (Big M X K)}
    {H : Submodule k (Big M X K)} (h : ∀ v ∈ H, β₁ v = β₂ v) (u : List Bool) {v}
    (hv : ∀ u', u' <:+ u → ev lt β₁ u' v ∈ H) : ev lt β₂ u v = ev lt β₁ u v := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [ev_cons, ev_cons, ih fun u' hu' => hv u' (hu'.trans (List.suffix_cons _ _)),
      h _ (hv u (List.suffix_cons _ _))]

namespace Lay
variable {L : Lay k M B X K J Λ} {l : ℕ}

/-- What the extension step provides. -/
structure Ext (L : Lay k M B X K J Λ) (l : ℕ) (H : Submodule k (Big M X K))
    (β β' : B →ₗ[k] Module.End k (Big M X K)) (Pj : Module.End k (Big M X K))
    (γ : Big M X K →ₗ[k] (J →₀ k)) : Prop where
  h1 : L.bB none = 1
  act : ∀ b, ∀ h ∈ H, ∀ φ, L.Sup l φ → β' b (h + L.Φ φ) = β b h + L.Φ (L.mu b φ)
  P : ∀ v, Pj v ∈ H
  dec : ∀ v ∈ Lv k M X K L.n, v = Pj v + linearCombination k L.c (γ v)
  le : H ≤ Lv k M X K L.n
  mem : ∀ b, ∀ h ∈ H, β b h ∈ H

variable {H : Submodule k (Big M X K)} {β β' : B →ₗ[k] Module.End k (Big M X K)}
  {Pj : Module.End k (Big M X K)} {γ : Big M X K →ₗ[k] (J →₀ k)} (X' : L.Ext l H β β' Pj γ)
include X'

theorem Ext.act_old (b : B) {h} (hh : h ∈ H) : β' b h = β b h := by
  have := X'.act b h hh 0 fun _ _ _ => rfl
  simpa using this

variable (L β Pj) in
omit X' in
/-- Words computed at the old level, through the projection to `H`. -/
noncomputable def old (u : List Bool) : Module.End k (Big M X K) :=
  ev L.lt (β (L.bB (some L.x₀)) * Pj) u

theorem Ext.old_mem (u : List Bool) {w} (hw : w ∈ Lv k M X K L.n) : old L β Pj u w ∈ Lv k M X K L.n :=
  ev_mem (βx := β (L.bB (some L.x₀)) * Pj) (fun v _ => X'.le (X'.mem _ (Pj v) (X'.P v))) u hw

/-- Value of a word before the last letter of `B`, in terms of arguments. -/
theorem Ext.sum_form {u : List Bool} {w} (hw : w ∈ Lv k M X K L.n)
    (h : ev L.lt (β' (L.bB (some L.x₀))) u w = old L β Pj u w +
      ∑ i ∈ Finset.range u.length, linearCombination k (L.arg (u.take (i + 1))) (γ (old L β Pj (u.drop (i + 1)) w))) :
    ev L.lt (β' (L.bB (some L.x₀))) u w = Pj (old L β Pj u w) +
      ∑ i ∈ Finset.range (u.length + 1), linearCombination k (L.arg (u.take i)) (γ (old L β Pj (u.drop i) w)) := by
  rw [h, Finset.sum_range_succ', add_comm (∑ i ∈ _, _), ← add_assoc]
  congr 1
  exact X'.dec _ (X'.old_mem u hw)

theorem Ext.act_sum {u : List Bool} (hu : ∀ i, InT (code2 L.code) l (u.take i)) {w}
    (hw : w ∈ Lv k M X K L.n)
    (h : ev L.lt (β' (L.bB (some L.x₀))) u w = old L β Pj u w +
      ∑ i ∈ Finset.range u.length, linearCombination k (L.arg (u.take (i + 1))) (γ (old L β Pj (u.drop (i + 1)) w)))
    (b : X) : β' (L.bB (some b)) (ev L.lt (β' (L.bB (some L.x₀))) u w) =
      β (L.bB (some b)) (Pj (old L β Pj u w)) +
      ∑ i ∈ Finset.range (u.length + 1),
        linearCombination k (fun j => L.out (u.take i) b j) (γ (old L β Pj (u.drop i) w)) := by
  rw [X'.sum_form hw h, map_add, X'.act_old _ (X'.P _), map_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => act_arg X'.h1 X'.act (hu i) _ b

theorem Ext.ev_eq (L_hl : ∀ x, (code2 L.code x).length = l) {x : Λ × Bool} (u : List Bool) (hu : u <:+ leaf (code2 L.code) x (l + 2)) {w}
    (hw : w ∈ Lv k M X K L.n) :
    ev L.lt (β' (L.bB (some L.x₀))) u w = old L β Pj u w +
      ∑ i ∈ Finset.range u.length,
        linearCombination k (L.arg (u.take (i + 1))) (γ (old L β Pj (u.drop (i + 1)) w)) := by
  induction u with
  | nil => simp [old, ev]
  | cons a u ih =>
    have hu' := (List.suffix_cons a u).trans hu
    rw [ev_cons, X'.act_sum (inT_take hu') hw (ih hu') L.x₀, map_add, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hn : ¬ IsL L.code false (u.take i) := by
      rintro ⟨y, r, h⟩
      exact take_ne_leaf L_hl hu i _ _ h
    rw [Finsupp.apply_linearCombination]
    refine congrArg (fun f => linearCombination k f _) (funext fun j => ?_)
    simp [out, hn, node, arg]

theorem Ext.ev_dom (L_hl : ∀ x, (code2 L.code x).length = l) {x : Λ × Bool} (u : List Bool) (hu : u <:+ leaf (code2 L.code) x (l + 2)) {w}
    (hw : w ∈ Lv k M X K L.n) : ev L.lt (β' (L.bB (some L.x₀))) u w ∈ L.domS l H := by
  rw [X'.sum_form hw (X'.ev_eq L_hl u hu hw)]
  exact add_mem (Submodule.mem_sup_left (X'.P _)) (Submodule.sum_mem _ fun i _ =>
    lc_arg_mem (inT_take hu i) _)

end Lay
end BERGQ16.W
