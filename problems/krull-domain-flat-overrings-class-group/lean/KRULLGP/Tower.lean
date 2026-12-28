import KRULLGP.Factorial
import KRULLGP.Stage

/-! Factorial graded stages, and the step that splits every bad prime. -/

universe u

namespace KRULLGP
open Adj

/-- A factorial domain with the graded data. -/
structure Stg (k : Type u) [Field k] where
  T : Type u
  [cr : CommRing T]
  [dom : IsDomain T]
  [ufm : UniqueFactorizationMonoid T]
  G : GS k T

attribute [instance] Stg.cr Stg.dom Stg.ufm

variable {k : Type u} [Field k]

/-- Homogeneous primes. -/
def Stg.HPr (X : Stg k) (p : X.T) : Prop := Prime p ∧ ∃ n, X.G.Hm n p
/-- Bad primes: in `N` and in `P`. -/
def Stg.Bad (X : Stg k) (p : X.T) : Prop := X.HPr p ∧ p ∈ X.G.N ∧ p ∈ X.G.P
/-- Good primes. -/
def Stg.Good (X : Stg k) (p : X.T) : Prop := X.HPr p ∧ ¬ (p ∈ X.G.N ∧ p ∈ X.G.P)

/-- Bad primes up to associates. -/
def Stg.Idx (X : Stg k) : Type u := {c : Associates X.T // ∃ p, X.Bad p ∧ Associates.mk p = c}

namespace Stg
variable (X : Stg k)

noncomputable def rep (i : X.Idx) : X.T := i.2.choose
theorem rep_bad (i : X.Idx) : X.Bad (X.rep i) := i.2.choose_spec.1
theorem rep_mk (i : X.Idx) : Associates.mk (X.rep i) = i.1 := i.2.choose_spec.2
theorem rep_prime (i : X.Idx) : Prime (X.rep i) := (X.rep_bad i).1.1
noncomputable def drep (i : X.Idx) : ℤ := (X.rep_bad i).1.2.choose
theorem drep_spec (i : X.Idx) : X.G.Hm (X.drep i) (X.rep i) := (X.rep_bad i).1.2.choose_spec

theorem rep_ne (i j : X.Idx) (h : i ≠ j) : ¬ X.rep i ∣ X.rep j := fun hd => h <| Subtype.ext <| by
  rw [← X.rep_mk i, ← X.rep_mk j]
  exact Associates.mk_eq_mk_iff_associated.2 ((X.rep_prime i).associated_of_dvd (X.rep_prime j) hd)

/-- Split all bad primes `u` as `x_u y_u`. -/
noncomputable def next : Stg k :=
  { T := Adj X.rep
    dom := isDomain X.rep fun i => (X.rep_prime i).ne_zero
    ufm := by
      have := isDomain X.rep fun i => (X.rep_prime i).ne_zero
      exact factorial X.rep X.rep_prime X.rep_ne
    G := X.G.step X.rep X.drep X.drep_spec (fun i => (X.rep_bad i).2.1) (fun i => (X.rep_bad i).2.2) }

noncomputable def nx : X.T →+* X.next.T := c X.rep

/-- Maps between stages that keep all relevant structure. -/
structure Nice {X Y : Stg k} (f : X.T →+* Y.T) : Prop where
  hm : ∀ n t, Y.G.Hm n (f t) ↔ X.G.Hm n t
  hN : ∀ t, f t ∈ Y.G.N ↔ t ∈ X.G.N
  hP : ∀ t, f t ∈ Y.G.P ↔ t ∈ X.G.P
  al : ∀ a, f (X.G.al a) = Y.G.al a
  dvd : ∀ a b, f a ∣ f b → a ∣ b
  good : ∀ p, X.Good p → Prime (f p)

theorem Nice.inj {X Y : Stg k} {f : X.T →+* Y.T} (h : Nice f) : Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  exact zero_dvd_iff.1 (h.dvd _ _ (by rw [ht]; exact dvd_zero _))

theorem Nice.good' {X Y : Stg k} {f : X.T →+* Y.T} (h : Nice f) {p : X.T} (hp : X.Good p) :
    Y.Good (f p) := by
  obtain ⟨⟨h1, n, hn⟩, h2⟩ := id hp
  exact ⟨⟨h.good p hp, n, (h.hm n p).2 hn⟩, by rwa [h.hN, h.hP]⟩

theorem Nice.id (X : Stg k) : Nice (RingHom.id X.T) :=
  ⟨fun _ _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => rfl, fun _ _ h => h, fun _ h => h.1.1⟩

theorem Nice.comp {X Y Z : Stg k} {f : X.T →+* Y.T} {g : Y.T →+* Z.T} (hg : Nice g) (hf : Nice f) :
    Nice (g.comp f) where
  hm n t := (hg.hm n _).trans (hf.hm n t)
  hN t := (hg.hN _).trans (hf.hN t)
  hP t := (hg.hP _).trans (hf.hP t)
  al a := by rw [RingHom.comp_apply, hf.al, hg.al]
  dvd a b h := hf.dvd _ _ (hg.dvd _ _ h)
  good p h := hg.good _ (hf.good' h)

theorem nx_nice : Nice X.nx where
  hm n t := X.G.step_c X.rep X.drep X.drep_spec _ _ n t
  hN t := X.G.c_mem_kerN X.rep _ t
  hP t := X.G.c_mem_kerP X.rep _ t
  al _ := rfl
  dvd _ _ h := dvd_of_c_dvd X.rep h
  good p h := by
    refine prime_c X.rep (fun i => (X.rep_prime i).ne_zero) h.1.1 fun i hd => h.2 ?_
    obtain ⟨v, hv⟩ := ((h.1.1).associated_of_dvd (X.rep_prime i) hd).symm
    rw [← hv]
    exact ⟨X.G.N.mul_mem_right _ (X.rep_bad i).2.1, X.G.P.mul_mem_right _ (X.rep_bad i).2.2⟩

/-- A bad prime splits into two good ones. -/
theorem bad_split {p : X.T} (hp : X.Bad p) : ∃ a b : X.next.T, X.next.Good a ∧ X.next.Good b ∧
    a ∈ X.next.G.N ∧ b ∈ X.next.G.P ∧ Associated (a * b) (X.nx p) := by
  let i : X.Idx := ⟨Associates.mk p, p, hp, rfl⟩
  have hN := fun i => (X.rep_bad i).2.1
  have hP := fun i => (X.rep_bad i).2.2
  refine ⟨x X.rep i, y X.rep i, ⟨⟨prime_x X.rep X.rep_prime X.rep_ne i, _,
      X.G.step_x X.rep X.drep X.drep_spec hN hP i⟩, fun h => X.G.x_notMemP X.rep hP i h.2⟩,
    ⟨⟨prime_y X.rep X.rep_prime X.rep_ne i, _,
      X.G.step_y X.rep X.drep X.drep_spec hN hP i⟩, fun h => X.G.y_notMemN X.rep hN i h.1⟩,
    X.G.x_memN X.rep hN i, X.G.y_memP X.rep hP i, ?_⟩
  change Associated (x X.rep i * y X.rep i) _
  rw [xy]
  exact (Associates.mk_eq_mk_iff_associated.1 (X.rep_mk i)).map (c X.rep)

/-- The tower of stages. -/
noncomputable def seq : ℕ → Stg k
  | 0 => X
  | n + 1 => (seq n).next

/-- Transition maps. -/
noncomputable def F (m n : ℕ) (h : m ≤ n) : (X.seq m).T →+* (X.seq n).T :=
  Nat.leRecOn (C := fun n => (X.seq m).T →+* (X.seq n).T) h (fun {n} g => (X.seq n).nx.comp g) (RingHom.id _)

theorem F_self (m : ℕ) : X.F m m le_rfl = RingHom.id _ := Nat.leRecOn_self _
theorem F_succ (m n : ℕ) (h : m ≤ n) : X.F m (n + 1) (h.trans n.le_succ) = (X.seq n).nx.comp (X.F m n h) :=
  Nat.leRecOn_succ h _

theorem F_nice (m n : ℕ) (h : m ≤ n) : Nice (X.F m n h) := by
  induction n, h using Nat.le_induction with
  | base => rw [F_self]; exact Nice.id _
  | succ n h ih => rw [F_succ X m n h]; exact (nx_nice _).comp ih

theorem F_comp (l m n : ℕ) (h : l ≤ m) (h' : m ≤ n) :
    (X.F m n h').comp (X.F l m h) = X.F l n (h.trans h') := by
  induction n, h' using Nat.le_induction with
  | base => rw [F_self, RingHom.id_comp]
  | succ n h' ih => rw [F_succ X m n h', F_succ X l n (h.trans h'), ← ih]; rfl

end Stg
end KRULLGP
