import KRULLGP.Prime

/-! Graded domains with two ideals `N`, `P`, and how these data pass from `T` to `Adj u`.
The grading is recorded by the ring homomorphism `δ : T → T[z, z⁻¹]`, `t ↦ t z^n` for `t` of degree `n`. -/

universe u

namespace KRULLGP
open LaurentPolynomial

/-- Coefficients of negative degree lie in `N`, those of positive degree in `P`, and the one of degree
zero is a constant modulo `N` and modulo `P`, the same constant for both. -/
def GP {k T : Type u} [Field k] [CommRing T] (al : k →+* T) (N P : Ideal T) (g : T[T;T⁻¹]) : Prop :=
  (∀ n < 0, g.coeff n ∈ N) ∧ (∀ n > 0, g.coeff n ∈ P) ∧ ∃ a, g.coeff 0 - al a ∈ N ∧ g.coeff 0 - al a ∈ P

theorem coeff_mul_single' {T : Type u} [CommRing T] (g : T[T;T⁻¹]) (m n : ℤ) (x : T) :
    (g * .single m x : T[T;T⁻¹]).coeff n = g.coeff (n - m) * x :=
  AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul (n - m) fun m' _ => by omega

section GP
variable {k T : Type u} [Field k] [CommRing T] {al : k →+* T} {N P : Ideal T} {g h : T[T;T⁻¹]}

theorem GP.add (hg : GP al N P g) (hh : GP al N P h) : GP al N P (g + h) := by
  obtain ⟨a, b, c, d, e⟩ := hg
  obtain ⟨a', b', c', d', e'⟩ := hh
  refine ⟨fun n hn => add_mem (a n hn) (a' n hn), fun n hn => add_mem (b n hn) (b' n hn), c + c', ?_, ?_⟩
  · have := add_mem d d'
    rw [map_add]; convert this using 1
    change (g.coeff 0 + h.coeff 0) - _ = _; ring
  · have := add_mem e e'
    rw [map_add]; convert this using 1
    change (g.coeff 0 + h.coeff 0) - _ = _; ring

theorem GP.mul_neg (hg : GP al N P g) {x : T} (hx : x ∈ N) {m : ℤ} (hm : m < 0) :
    GP al N P (g * .single m x) := by
  have hP : ∀ n ≥ 0, (g * .single m x : T[T;T⁻¹]).coeff n ∈ P := fun n hn => by
    rw [coeff_mul_single']; exact P.mul_mem_right _ (hg.2.1 _ (by omega))
  have hN : ∀ n, (g * .single m x : T[T;T⁻¹]).coeff n ∈ N := fun n => by
    rw [coeff_mul_single']; exact N.mul_mem_left _ hx
  exact ⟨fun n _ => hN n, fun n hn => hP n hn.le, 0, by simpa using hN 0, by simpa using hP 0 le_rfl⟩

theorem GP.mul_pos (hg : GP al N P g) {x : T} (hx : x ∈ P) {m : ℤ} (hm : 0 < m) :
    GP al N P (g * .single m x) := by
  have hN : ∀ n ≤ 0, (g * .single m x : T[T;T⁻¹]).coeff n ∈ N := fun n hn => by
    rw [coeff_mul_single']; exact N.mul_mem_right _ (hg.1 _ (by omega))
  have hP : ∀ n, (g * .single m x : T[T;T⁻¹]).coeff n ∈ P := fun n => by
    rw [coeff_mul_single']; exact P.mul_mem_left _ hx
  exact ⟨fun n hn => hN n hn.le, fun n _ => hP n, 0, by simpa using hN 0 le_rfl, by simpa using hP 0⟩

end GP

/-- Setting `z = 1`. -/
noncomputable def ev (T : Type u) [CommRing T] : T[T;T⁻¹] →+* T := eval₂ (RingHom.id T) 1

theorem ev_single {T : Type u} [CommRing T] (n : ℤ) (t : T) : ev T (.single n t) = t := by
  rw [ev, single_eq_C_mul_T, eval₂_C_mul_T]; simp

structure GS (k T : Type u) [Field k] [CommRing T] where
  al : k →+* T
  δ : T →+* T[T;T⁻¹]
  ε : ∀ t, ev T (δ t) = t
  N : Ideal T
  P : Ideal T
  hN : N.IsPrime
  hP : P.IsPrime
  δ_al : ∀ a, δ (al a) = .single 0 (al a)
  gp : ∀ t, GP al N P (δ t)

namespace GS
variable {k T : Type u} [Field k] [CommRing T] (G : GS k T)

/-- `t` is homogeneous of degree `n`. -/
def Hm (n : ℤ) (t : T) : Prop := G.δ t = .single n t

theorem Hm.mul {G : GS k T} {m n : ℤ} {a b : T} (ha : G.Hm m a) (hb : G.Hm n b) : G.Hm (m + n) (a * b) := by
  unfold Hm at *
  rw [map_mul, ha, hb, AddMonoidAlgebra.single_mul_single]

theorem Hm.add {G : GS k T} {n : ℤ} {a b : T} (ha : G.Hm n a) (hb : G.Hm n b) : G.Hm n (a + b) := by
  unfold Hm at *
  rw [map_add, ha, hb, AddMonoidAlgebra.single_add]

theorem Hm.neg {G : GS k T} {n : ℤ} {a : T} (ha : G.Hm n a) : G.Hm n (-a) := by
  unfold Hm at *
  rw [map_neg, ha, AddMonoidAlgebra.single_neg]

theorem Hm.zero (n : ℤ) : G.Hm n 0 := by unfold Hm; simp

theorem Hm.coeff {G : GS k T} {n : ℤ} {a : T} (ha : G.Hm n a) : (G.δ a).coeff n = a := by
  rw [ha, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

theorem Hm.unique {G : GS k T} {m n : ℤ} {a : T} (ha : G.Hm m a) (hb : G.Hm n a) (h : a ≠ 0) : m = n := by
  by_contra hne
  have h1 := ha.coeff
  rw [hb, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (Ne.symm hne)] at h1
  exact h h1.symm

theorem Hm.memN {G : GS k T} {n : ℤ} {a : T} (ha : G.Hm n a) (h : n < 0) : a ∈ G.N :=
  ha.coeff ▸ (G.gp a).1 n h
theorem Hm.memP {G : GS k T} {n : ℤ} {a : T} (ha : G.Hm n a) (h : 0 < n) : a ∈ G.P :=
  ha.coeff ▸ (G.gp a).2.1 n h

theorem al_eq_zero {I : Ideal T} (hI : I.IsPrime) {a : k} (h : G.al a ∈ I) : a = 0 := by
  by_contra h0
  exact hI.ne_top (Ideal.eq_top_of_isUnit_mem _ h ((IsUnit.mk0 a h0).map G.al))

theorem Hm.zero_iff {G : GS k T} {a : T} (ha : G.Hm 0 a) : a ∈ G.N ↔ a ∈ G.P := by
  obtain ⟨c, h1, h2⟩ := (G.gp a).2.2
  rw [ha.coeff] at h1 h2
  constructor
  · intro h
    have := G.al_eq_zero G.hN (a := c) (by have := sub_mem h h1; rwa [sub_sub_cancel] at this)
    rwa [this, map_zero, sub_zero] at h2
  · intro h
    have := G.al_eq_zero G.hP (a := c) (by have := sub_mem h h2; rwa [sub_sub_cancel] at this)
    rwa [this, map_zero, sub_zero] at h1

/-- A factorization of a nonzero monomial consists of monomials. -/
theorem monomial_factor [IsDomain T] {f g : T[T;T⁻¹]} {n : ℤ} {c : T} (hc : c ≠ 0)
    (h : f * g = .single n c) : ∃ m a, f = .single m a := by
  have hs : (.single n c : T[T;T⁻¹]) ≠ 0 := by rwa [Ne, AddMonoidAlgebra.single_eq_zero]
  have hf : f.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]; intro h0
    apply hs; rw [← h, AddMonoidAlgebra.coeff_eq_zero.1 h0, zero_mul]
  have hg : g.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]; intro h0
    apply hs; rw [← h, AddMonoidAlgebra.coeff_eq_zero.1 h0, mul_zero]
  have key : ∀ a ∈ f.coeff.support, ∀ b ∈ g.coeff.support,
      UniqueAdd f.coeff.support g.coeff.support a b → a + b = n := by
    intro a ha b hb hu
    by_contra hne
    have h1 := AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd (f := f) (g := g) hu
    rw [h, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (Ne.symm hne)] at h1
    exact mul_ne_zero (Finsupp.mem_support_iff.1 ha) (Finsupp.mem_support_iff.1 hb) h1.symm
  have h1 := key _ (Finset.max'_mem _ hf) _ (Finset.max'_mem _ hg) (fun a b ha hb e => by
    have := Finset.le_max' _ a ha
    have := Finset.le_max' _ b hb
    constructor <;> omega)
  have h2 := key _ (Finset.min'_mem _ hf) _ (Finset.min'_mem _ hg) (fun a b ha hb e => by
    have := Finset.min'_le _ a ha
    have := Finset.min'_le _ b hb
    constructor <;> omega)
  have h3 := Finset.min'_le _ _ (Finset.max'_mem _ hf)
  have h4 := Finset.min'_le _ _ (Finset.max'_mem _ hg)
  refine ⟨f.coeff.support.max' hf, f.coeff (f.coeff.support.max' hf), ?_⟩
  ext i
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with hi
  · rw [hi]
  · by_contra h0
    have hm := Finsupp.mem_support_iff.2 h0
    have := Finset.le_max' _ i hm
    have := Finset.min'_le _ i hm
    omega

theorem Hm.factor [IsDomain T] {G : GS k T} {n : ℤ} {a b : T} (h : G.Hm n (a * b)) (h0 : a * b ≠ 0) :
    ∃ m, G.Hm m a := by
  unfold Hm at h
  rw [map_mul] at h
  obtain ⟨m, c, hc⟩ := monomial_factor h0 h
  have := G.ε a
  rw [hc, ev_single] at this
  exact ⟨m, by unfold Hm; rw [hc, this]⟩

section step
variable [IsDomain T] {I : Type u} (u : I → T) (d : I → ℤ) (hd : ∀ i, G.Hm (d i) (u i))
  (huN : ∀ i, u i ∈ G.N) (huP : ∀ i, u i ∈ G.P)
open Adj

/-- `δ` on `Adj u`: `deg x_i = -(|d_i|+1) < 0 < deg y_i = d_i + |d_i| + 1`. -/
noncomputable def δ' : Adj u →+* (Adj u)[T;T⁻¹] :=
  lift u ((AddMonoidAlgebra.mapRingHom ℤ (c u)).comp G.δ)
    (fun i => .single (-(|d i| + 1)) (x u i)) (fun i => .single (d i + |d i| + 1) (y u i)) (fun i => by
      rw [RingHom.comp_apply, hd i, AddMonoidAlgebra.mapRingHom_single,
        AddMonoidAlgebra.single_mul_single, xy]
      congr 1; ring)

/-- Reduction modulo `N` and all `x_i`. -/
noncomputable def φN : Adj u →+* MvPolynomial I (T ⧸ G.N) :=
  lift u (MvPolynomial.C.comp (Ideal.Quotient.mk G.N)) (fun _ => 0) MvPolynomial.X (fun i => by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (huN i), map_zero, zero_mul])

/-- Reduction modulo `P` and all `y_i`. -/
noncomputable def φP : Adj u →+* MvPolynomial I (T ⧸ G.P) :=
  lift u (MvPolynomial.C.comp (Ideal.Quotient.mk G.P)) MvPolynomial.X (fun _ => 0) (fun i => by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (huP i), map_zero, mul_zero])

omit [IsDomain T] in
theorem c_mem_kerN (t : T) : c u t ∈ RingHom.ker (G.φN u huN) ↔ t ∈ G.N := by
  rw [RingHom.mem_ker, φN, lift_c, RingHom.comp_apply, MvPolynomial.C_eq_zero,
    Ideal.Quotient.eq_zero_iff_mem]
omit [IsDomain T] in
theorem c_mem_kerP (t : T) : c u t ∈ RingHom.ker (G.φP u huP) ↔ t ∈ G.P := by
  rw [RingHom.mem_ker, φP, lift_c, RingHom.comp_apply, MvPolynomial.C_eq_zero,
    Ideal.Quotient.eq_zero_iff_mem]

omit [IsDomain T] in
theorem x_memN (i : I) : x u i ∈ RingHom.ker (G.φN u huN) := by rw [RingHom.mem_ker, φN, lift_x]
omit [IsDomain T] in
theorem y_memP (i : I) : y u i ∈ RingHom.ker (G.φP u huP) := by rw [RingHom.mem_ker, φP, lift_y]

omit [IsDomain T] in
theorem y_notMemN (i : I) : y u i ∉ RingHom.ker (G.φN u huN) := by
  have := G.hN
  rw [RingHom.mem_ker, φN, lift_y]; exact MvPolynomial.X_ne_zero i
omit [IsDomain T] in
theorem x_notMemP (i : I) : x u i ∉ RingHom.ker (G.φP u huP) := by
  have := G.hP
  rw [RingHom.mem_ker, φP, lift_x]; exact MvPolynomial.X_ne_zero i

/-- The graded structure on `Adj u`. -/
noncomputable def step : GS k (Adj u) where
  al := (c u).comp G.al
  δ := G.δ' u d hd
  ε t := by
    have : (ev (Adj u)).comp (G.δ' u d hd) = RingHom.id _ := by
      refine hom_ext (fun t => ?_) (fun i => ?_) (fun i => ?_)
      · have h2 : ∀ g : T[T;T⁻¹], ev (Adj u) (AddMonoidAlgebra.mapRingHom ℤ (c u) g) = c u (ev T g) := by
          intro g
          induction g using LaurentPolynomial.induction_on' with
          | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
          | C_mul_T n a =>
            rw [← single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single, ev_single, ev_single]
        rw [RingHom.comp_apply, δ', lift_c, RingHom.comp_apply, h2, G.ε]; rfl
      · rw [RingHom.comp_apply, δ', lift_x, ev_single]; rfl
      · rw [RingHom.comp_apply, δ', lift_y, ev_single]; rfl
    exact DFunLike.congr_fun this t
  N := RingHom.ker (G.φN u huN)
  P := RingHom.ker (G.φP u huP)
  hN := by have := G.hN; exact RingHom.ker_isPrime _
  hP := by have := G.hP; exact RingHom.ker_isPrime _
  δ_al a := by
    rw [RingHom.comp_apply, δ', lift_c, RingHom.comp_apply, G.δ_al, AddMonoidAlgebra.mapRingHom_single]
  gp t := by
    induction t using Adj.induction with
    | hc t =>
      obtain ⟨h1, h2, a, h3, h4⟩ := G.gp t
      rw [δ', lift_c, RingHom.comp_apply]
      refine ⟨fun n hn => ?_, fun n hn => ?_, a, ?_, ?_⟩
      · rw [AddMonoidAlgebra.coeff_mapRingHom, c_mem_kerN]; exact h1 n hn
      · rw [AddMonoidAlgebra.coeff_mapRingHom, c_mem_kerP]; exact h2 n hn
      · rw [AddMonoidAlgebra.coeff_mapRingHom, RingHom.comp_apply, ← map_sub, c_mem_kerN]; exact h3
      · rw [AddMonoidAlgebra.coeff_mapRingHom, RingHom.comp_apply, ← map_sub, c_mem_kerP]; exact h4
    | ha f g hf hg => rw [map_add]; exact hf.add hg
    | hx f i hf =>
      rw [map_mul, show G.δ' u d hd (x u i) = _ from lift_x _ _ _ _ i]
      exact hf.mul_neg (G.x_memN u huN i) (by have := abs_nonneg (d i); omega)
    | hy f i hf =>
      rw [map_mul, show G.δ' u d hd (y u i) = _ from lift_y _ _ _ _ i]
      exact hf.mul_pos (G.y_memP u huP i) (by have := neg_abs_le (d i); omega)

theorem step_x (i : I) : (G.step u d hd huN huP).Hm (-(|d i| + 1)) (x u i) := by
  change G.δ' u d hd (x u i) = _; rw [δ', lift_x]
theorem step_y (i : I) : (G.step u d hd huN huP).Hm (d i + |d i| + 1) (y u i) := by
  change G.δ' u d hd (y u i) = _; rw [δ', lift_y]

theorem c_injective : Function.Injective (c u) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  exact zero_dvd_iff.1 (dvd_of_c_dvd u (by rw [ht]; exact dvd_zero _))

theorem step_c (n : ℤ) (t : T) : (G.step u d hd huN huP).Hm n (c u t) ↔ G.Hm n t := by
  have e : (G.step u d hd huN huP).δ (c u t) = AddMonoidAlgebra.mapRingHom ℤ (c u) (G.δ t) := by
    change G.δ' u d hd (c u t) = _
    rw [δ', lift_c]; rfl
  unfold Hm
  rw [e]
  constructor
  · intro h
    ext i
    have := DFunLike.congr_fun (congrArg AddMonoidAlgebra.coeff h) i
    rw [AddMonoidAlgebra.coeff_mapRingHom, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at this
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    apply c_injective u
    rw [this]; split_ifs <;> simp
  · intro h
    rw [h, AddMonoidAlgebra.mapRingHom_single]

end step
end GS
end KRULLGP
