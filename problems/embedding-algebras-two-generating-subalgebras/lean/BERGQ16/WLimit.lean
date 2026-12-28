import BERGQ16.WStep

/-! # The union of all steps -/
namespace BERGQ16.W
open Finsupp Cardinal
open scoped Classical
universe u
variable {k M B X K E R : Type u} [Field k] [AddCommGroup M] [Module k M] [Ring B] [Algebra k B] [Fintype E]

namespace Par
variable (P : Par k M B X E R)

/-- The core theorem: `B` acts faithfully on the big space so that each `G b r` is the value of its word. -/
theorem core (ok : P.Ok) [Nonempty K] (hK : Module.rank k (Big M X K) ≤ #K) :
    ∃ β : B →ₐ[k] Module.End k (Big M X K), Function.Injective β ∧
      ∀ b r, P.wd β.toLinearMap b r = LL (P.G b r) := by
  let S : ℕ → Type u := fun n =>
    {p : Submodule k (Big M X K) × (B →ₗ[k] Module.End k (Big M X K)) // P.St n p.1 p.2}
  have hs := fun n (p : S n) => P.step ok hK p.2
  choose nH nβ hst hle hag hLv hfr using hs
  let q : ∀ n, S n := fun n => Nat.rec ⟨(⊥, 0), P.st_zero ok⟩ (fun n p => ⟨(nH n p, nβ n p), hst n p⟩) n
  let H := fun n => (q n).1.1
  let β := fun n => (q n).1.2
  have st : ∀ n, P.St n (H n) (β n) := fun n => (q n).2
  have hH : ∀ n, H n ≤ H (n + 1) := fun n => hle n (q n)
  have hmono : Monotone H := monotone_nat_of_le_succ hH
  have hβ1 : ∀ n b, ∀ h ∈ H n, β (n + 1) b h = β n b h := fun n => hag n (q n)
  have hβ : ∀ m n, n ≤ m → ∀ b, ∀ h ∈ H n, β m b h = β n b h := by
    intro m n hnm b h hh
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hnm ih => rw [hβ1 m b h (hmono hnm hh), ih]
  have hex : ∀ v, ∃ n, v ∈ Lv k M X K n := by
    intro v
    refine ⟨(v.support.sup fun i => i.1) + 1, fun i hi => ?_⟩
    by_contra h0
    have := Finset.le_sup (f := fun i : ℕ × List Bool × X × K => i.1) (Finsupp.mem_support_iff.2 h0)
    omega
  have hexH : ∀ v, ∃ n, v ∈ H n := fun v => by
    obtain ⟨n, hn⟩ := hex v
    exact ⟨n + 1, hLv n (q n) (Lv_mono (Nat.le_succ n) hn)⟩
  choose N hN using hexH
  have key : ∀ n b, ∀ v ∈ H n, β (N v) b v = β n b v := by
    intro n b v hv
    rw [← hβ (max n (N v)) n (le_max_left _ _) b v hv, ← hβ (max n (N v)) (N v) (le_max_right _ _) b v (hN v)]
  let βi : B → Module.End k (Big M X K) := fun b =>
    { toFun := fun v => β (N v) b v
      map_add' := fun v w => by
        have h1 := hmono (le_max_left (N v) (N w)) (hN v)
        have h2 := hmono (le_max_right (N v) (N w)) (hN w)
        rw [key _ b _ (add_mem h1 h2), key _ b _ h1, key _ b _ h2, map_add]
      map_smul' := fun c v => by
        rw [key _ b _ (Submodule.smul_mem _ c (hN v)), map_smul]; rfl }
  have hβi : ∀ n b, ∀ v ∈ H n, βi b v = β n b v := key
  let βl : B →ₗ[k] Module.End k (Big M X K) :=
    { toFun := βi
      map_add' := fun b b' => LinearMap.ext fun v => by
        change β (N v) (b + b') v = β (N v) b v + β (N v) b' v
        rw [map_add]; rfl
      map_smul' := fun c b => LinearMap.ext fun v => by
        change β (N v) (c • b) v = c • β (N v) b v
        rw [map_smul]; rfl }
  let βa : B →ₐ[k] Module.End k (Big M X K) := AlgHom.ofLinearMap βl
    (LinearMap.ext fun v => (st (N v)).one v (hN v))
    (fun b b' => LinearMap.ext fun v => by
      change β (N v) (b * b') v = βi b (β (N v) b' v)
      rw [hβi (N v) b _ ((st (N v)).mem b' v (hN v)), (st (N v)).mul b b' v (hN v)])
  refine ⟨βa, ?_, fun b r => LinearMap.ext fun v => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨κ⟩ := ‹Nonempty K›
    let v : Big M X K := single (0, [], P.x₀, κ) P.m₀
    have hm : P.m₀ ≠ 0 := fun h => one_ne_zero (ok.li 1 0 0 (by simp [h])).1
    have hv : v ∈ Lv k M X K (0 + 1) := single_mem_Lv (by simp) _
    have hv0 : v ∉ H 0 := fun h => hm (Finsupp.single_eq_zero.1 ((Submodule.mem_bot k).1 h))
    refine hfr 0 (q 0) v hv hv0 b ?_
    have h1 : βi b v = 0 := LinearMap.congr_fun hb v
    rw [hβi 1 b v (hLv 0 (q 0) hv)] at h1
    exact h1
  · obtain ⟨n, hn⟩ := hex v
    rw [← (st n).rel v hn b r]
    have h1 : ∀ m i, βl (P.bB (some b)) (P.evl βl (P.word (m, r) i) (LL (P.e m) v)) =
        β n (P.bB (some b)) (P.evl (β n) (P.word (m, r) i) (LL (P.e m) v)) := by
      intro m i
      have hd := fun u hu => (st n).dom v hn (m, r) i u hu m
      have h2 : P.evl βl (P.word (m, r) i) (LL (P.e m) v) = P.evl (β n) (P.word (m, r) i) (LL (P.e m) v) :=
        ev_congr (H := H n) (fun w hw => (hβi n _ w hw).symm) _ hd
      rw [h2]
      exact hβi n _ _ (hd _ List.suffix_rfl)
    change P.wd βl b r v = _
    simp only [wd, LinearMap.add_apply, LinearMap.sum_apply, Module.End.mul_apply, h1]

end Par
end BERGQ16.W
