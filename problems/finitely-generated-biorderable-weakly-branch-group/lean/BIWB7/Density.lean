import BIWB7.Interfaces

/-! Density half of Lemma 1: the ray-by-ray construction. -/
namespace BIWB7
namespace Dens

variable {d : ℕ → ℕ}

/-! ### Topology of the space of rays -/

theorem isOpen_cyl (k : ℕ) (x : X d) : IsOpen {y : X d | Pref k x y} := by
  have : {y : X d | Pref k x y} = ⋂ i ∈ Finset.range k, {y : X d | x i = y i} := by
    ext y; simp [Pref]
  rw [this]
  refine isOpen_biInter_finset fun i _ => ?_
  exact (isOpen_discrete {t : Fin (d i) | x i = t}).preimage (continuous_apply i)

theorem exists_cyl {U : Set (X d)} (hU : IsOpen U) {x : X d} (hx : x ∈ U) :
    ∃ k, ∀ y, Pref k x y → y ∈ U := by
  obtain ⟨I, u, hu, hs⟩ := isOpen_pi_iff.1 hU x hx
  refine ⟨I.sup id + 1, fun y hy => hs ?_⟩
  intro i hi
  have : i ≤ I.sup id := Finset.le_sup (f := id) hi
  rw [← hy i (by omega)]
  exact (hu i hi).2

theorem isOpen_of_cyl {U : Set (X d)} (h : ∀ x ∈ U, ∃ k, ∀ y, Pref k x y → y ∈ U) : IsOpen U := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨k, hk⟩ := h x hx
  exact ⟨_, fun y hy => hk y hy, isOpen_cyl k x, Pref.refl k x⟩

/-- Every subtree has a second ray. -/
theorem exists_ne (hd : ∀ n, 2 ≤ d n) (k : ℕ) (x : X d) : ∃ y, Pref k x y ∧ y ≠ x := by
  classical
  have : Nontrivial (Fin (d k)) := Fin.nontrivial_iff_two_le.2 (hd k)
  obtain ⟨t, ht⟩ := _root_.exists_ne (x k)
  refine ⟨Function.update x k t, fun i hi => ?_, fun h => ht ?_⟩
  · rw [Function.update_of_ne (by omega)]
  · have := congrFun h k
    simpa using this

theorem free_ray (hd : ∀ n, 2 ≤ d n) {n : ℕ} {v : X d} {P : Subgroup (A d)} (hP : Countable P)
    (hT : TF P n v) {S : Set (X d)} (hS : S.Countable) {k : ℕ} {z : X d} (hk : n ≤ k)
    (hz : Pref n v z) : ∃ x, Pref k z x ∧ x ∉ S ∧ ∀ p ∈ P, p x = x → p = 1 := by
  have h1 : ∀ᶠ x in residual (X d), ∀ p : P, p ≠ 1 → Pref n v x → (p : A d) x ≠ x := by
    rw [eventually_countable_forall]
    intro p
    by_cases hp : p = 1
    · exact Filter.Eventually.of_forall fun x h => absurd hp h
    have hO : IsOpen {x : X d | Pref n v x → (p : A d) x ≠ x} := by
      refine isOpen_of_cyl fun x hx => ?_
      by_cases hvx : Pref n v x
      · have hne : ∃ i, (p : A d) x i ≠ x i := by
          by_contra hcon
          push Not at hcon
          exact hx hvx (funext hcon)
        obtain ⟨i, hi⟩ := hne
        refine ⟨i + 1, fun y hy _ hf => hi ?_⟩
        have h2 := (app_pref (p : A d)).2 hy i (by omega)
        rw [h2, hy i (by omega), hf]
      · exact ⟨n, fun y hy hvy => absurd (hvy.trans hy.symm) hvx⟩
    have hD : Dense {x : X d | Pref n v x → (p : A d) x ≠ x} := by
      rw [dense_iff_inter_open]
      rintro U hU ⟨x, hx⟩
      by_cases hvx : Pref n v x
      · obtain ⟨j, hj⟩ := exists_cyl hU hx
        by_contra hcon
        refine hp (Subtype.ext (hT p p.2 (max n j) x (le_max_left _ _) hvx fun y hy => ?_))
        by_contra hy'
        exact hcon ⟨y, hj y (hy.mono (le_max_right _ _)), fun _ => hy'⟩
      · exact ⟨x, hx, fun h => absurd h hvx⟩
    exact Filter.mem_of_superset (residual_of_dense_open hO hD) fun x hx _ => hx
  have h2 : ∀ᶠ x in residual (X d), ∀ s ∈ S, x ≠ s := by
    rw [eventually_countable_ball hS]
    intro s _
    have hO : IsOpen {x : X d | x ≠ s} := isOpen_ne
    refine residual_of_dense_open hO ?_
    rw [dense_iff_inter_open]
    rintro U hU ⟨x, hx⟩
    by_cases hxs : x = s
    · obtain ⟨j, hj⟩ := exists_cyl hU hx
      obtain ⟨y, hy, hyx⟩ := exists_ne hd j x
      exact ⟨y, hj y hy, fun h => hyx (h.trans hxs.symm)⟩
    · exact ⟨x, hx, hxs⟩
  obtain ⟨x, hx, hx1, hx2⟩ := (dense_of_mem_residual (h1.and h2)).inter_open_nonempty _
    (isOpen_cyl k z) ⟨z, Pref.refl k z⟩
  refine ⟨x, hx, fun h => hx2 x h rfl, fun p hp hpx => ?_⟩
  by_contra hne
  exact hx1 ⟨p, hp⟩ (fun h => hne (congrArg Subtype.val h)) (hz.trans (hx.mono hk)) hpx

/-! ### Moving a ray inside a subtree -/

open Classical in
noncomputable def swp (k : ℕ) (x y z : X d) : X d :=
  if Pref k x z then fun i => Equiv.swap (x i) (y i) (z i) else z

theorem swp_in {k : ℕ} {x y z : X d} (h : Pref k x z) (i : ℕ) :
    swp k x y z i = Equiv.swap (x i) (y i) (z i) := by simp [swp, h]
theorem swp_out {k : ℕ} {x y z : X d} (h : ¬ Pref k x z) : swp k x y z = z := by simp [swp, h]

theorem swp_pref {k : ℕ} {x y : X d} (h : Pref k x y) (z : X d) : Pref k z (swp k x y z) := by
  intro i hi
  by_cases hz : Pref k x z
  · rw [swp_in hz, ← h i hi]; simp
  · rw [swp_out hz]

theorem swp_swp {k : ℕ} {x y : X d} (h : Pref k x y) (z : X d) :
    swp k x y (swp k x y z) = z := by
  by_cases hz : Pref k x z
  · funext i
    rw [swp_in (hz.trans (swp_pref h z)), swp_in hz]; simp
  · rw [swp_out hz, swp_out hz]

theorem swp_mono {k : ℕ} {x y : X d} (h : Pref k x y) {m : ℕ} {z z' : X d} (hz : Pref m z z') :
    Pref m (swp k x y z) (swp k x y z') := by
  rcases le_total m k with hm | hm
  · exact (((swp_pref h z).mono hm).symm.trans hz).trans ((swp_pref h z').mono hm)
  · by_cases h1 : Pref k x z
    · intro i hi
      rw [swp_in h1, swp_in (h1.trans (hz.mono hm)), hz i hi]
    · rw [swp_out h1, swp_out fun h2 => h1 (h2.trans (hz.mono hm).symm)]
      exact hz

theorem exists_move {k : ℕ} {x y : X d} (h : Pref k x y) :
    ∃ g : A d, g x = y ∧ Supp g k x ∧ ∀ z, Pref k z (g z) := by
  refine ⟨⟨⟨swp k x y, swp k x y, swp_swp h, swp_swp h⟩, fun m z z' => ⟨fun hz => ?_, swp_mono h⟩⟩,
    ?_, fun z hz => swp_out hz, swp_pref h⟩
  · have := swp_mono h hz
    simpa [swp_swp h] using this
  · funext i
    exact (swp_in (Pref.refl k x) i).trans (by simp)

theorem exists_level (ξ : X d) (E : Finset (X d)) (h : ξ ∉ E) (N : ℕ) :
    ∃ k, N ≤ k ∧ ∀ e ∈ E, ¬ Pref k ξ e := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨N, le_rfl, by simp⟩
  | insert e E he ih =>
    simp only [Finset.mem_insert, not_or] at h
    obtain ⟨k, hk, hE⟩ := ih h.2
    have : ∃ j, ¬ Pref j ξ e := by
      by_contra hcon
      push Not at hcon
      exact h.1 (Pref.eq hcon)
    obtain ⟨j, hj⟩ := this
    refine ⟨max k j, hk.trans (le_max_left _ _), ?_⟩
    intro e' he'
    rcases Finset.mem_insert.1 he' with rfl | he'
    · exact fun hh => hj (hh.mono (le_max_right _ _))
    · exact fun hh => hE e' he' (hh.mono (le_max_left _ _))

/-! ### Reduced words -/

variable {P : Subgroup (A d)}

/-- Letters: an element of `P`, or `x` (`true`), or `x⁻¹` (`false`). -/
abbrev Letter (P : Subgroup (A d)) : Type := P ⊕ Bool

noncomputable def xgen (P : Subgroup (A d)) : Monoid.Coprod P (Multiplicative ℤ) :=
  Monoid.Coprod.inr (Multiplicative.ofAdd 1)

noncomputable def toW : Letter P → Monoid.Coprod P (Multiplicative ℤ)
  | .inl p => Monoid.Coprod.inl p
  | .inr true => xgen P
  | .inr false => (xgen P)⁻¹

/-- `s` may be written to the left of `t`. -/
def Adj : Letter P → List (Letter P) → Prop
  | .inl _, .inl _ :: _ => False
  | .inl p, _ => p ≠ 1
  | .inr b, .inr c :: _ => b = c
  | .inr _, _ => True

def Red : List (Letter P) → Prop
  | [] => True
  | s :: t => Adj s t ∧ Red t

noncomputable def val (l : List (Letter P)) : Monoid.Coprod P (Multiplicative ℤ) := (l.map toW).prod

theorem val_nil : val ([] : List (Letter P)) = 1 := rfl
theorem val_cons (s : Letter P) (t : List (Letter P)) : val (s :: t) = toW s * val t := by
  simp [val]

theorem red_inl (p : P) (w : Monoid.Coprod P (Multiplicative ℤ)) (h : ∃ l, Red l ∧ val l = w) :
    ∃ l, Red l ∧ val l = Monoid.Coprod.inl p * w := by
  obtain ⟨l, hl, rfl⟩ := h
  by_cases hp : p = 1
  · exact ⟨l, hl, by simp [hp]⟩
  match l, hl with
  | [], hl => exact ⟨[.inl p], ⟨hp, trivial⟩, by simp [val_cons, val_nil, toW]⟩
  | .inr b :: t, hl => exact ⟨.inl p :: .inr b :: t, ⟨hp, hl⟩, by rw [val_cons]; rfl⟩
  | .inl q :: t, hl =>
    by_cases hpq : p * q = 1
    · exact ⟨t, hl.2, by rw [val_cons, ← mul_assoc]; simp [toW, ← map_mul, hpq]⟩
    · refine ⟨.inl (p * q) :: t, ⟨?_, hl.2⟩, by simp [val_cons, toW, mul_assoc]⟩
      match t, hl with
      | [], _ => exact hpq
      | .inr _ :: _, _ => exact hpq
      | .inl _ :: _, hl => exact hl.1.elim

theorem red_inr (b : Bool) (w : Monoid.Coprod P (Multiplicative ℤ)) (h : ∃ l, Red l ∧ val l = w) :
    ∃ l, Red l ∧ val l = toW (.inr b) * w := by
  obtain ⟨l, hl, rfl⟩ := h
  match l, hl with
  | [], hl => exact ⟨[.inr b], ⟨trivial, trivial⟩, by rw [val_cons]⟩
  | .inl q :: t, hl => exact ⟨.inr b :: .inl q :: t, ⟨trivial, hl⟩, by rw [val_cons]⟩
  | .inr c :: t, hl =>
    by_cases hbc : b = c
    · exact ⟨.inr b :: .inr c :: t, ⟨hbc, hl⟩, by rw [val_cons]⟩
    · refine ⟨t, hl.2, ?_⟩
      rw [val_cons]
      cases b <;> cases c <;> simp_all [toW]

theorem exists_red (w : Monoid.Coprod P (Multiplicative ℤ)) : ∃ l, Red l ∧ val l = w := by
  induction w using Monoid.Coprod.induction_on' with
  | one => exact ⟨[], trivial, rfl⟩
  | inl_mul p w ih => exact red_inl p w ih
  | inr_mul k w ih =>
    have key : ∀ k : ℤ, ∃ l, Red l ∧ val l = xgen P ^ k * w := by
      intro k
      induction k using Int.induction_on with
      | zero => simpa using ih
      | succ i hi =>
        have := red_inr true _ hi
        rwa [← mul_assoc, show toW (.inr true) = xgen P from rfl, ← zpow_one_add, add_comm] at this
      | pred i hi =>
        have := red_inr false _ hi
        rwa [← mul_assoc, show toW (.inr false) = (xgen P)⁻¹ from rfl, ← zpow_neg_one,
          ← zpow_add, add_comm, ← sub_eq_add_neg] at this
    have h := key (Multiplicative.toAdd k)
    have e : xgen P ^ (Multiplicative.toAdd k) = Monoid.Coprod.inr k := by
      rw [xgen, ← map_zpow]; congr 1
      rw [← ofAdd_zsmul]; simp
    rwa [e] at h

theorem ev_inl (a : A d) (p : P) : evalAt P a (toW (.inl p)) = p := by simp [evalAt, toW]
theorem ev_x (a : A d) : evalAt P a (toW (.inr true)) = a := by simp [evalAt, toW, xgen]
theorem ev_x' (a : A d) : evalAt P a (toW (.inr false)) = a⁻¹ := by simp [evalAt, toW, xgen]

/-! ### The induction along a reduced word -/

/-- After reading `l` from the ray `o`: `ξ` is the current ray, `W` the earlier ones,
`E` the sources on which `a` is pinned. -/
structure Inv (P : Subgroup (A d)) (n : ℕ) (v o : X d) (l : List (Letter P)) (a : A d) (ξ : X d)
    (W E : Finset (X d)) : Prop where
  pin : ∀ a' : A d, (∀ e ∈ E, a' e = a e) → evalAt P a' (val l) o = ξ
  sub : Pref n v ξ
  new : ξ ∉ W
  free : (∀ p t, l ≠ .inl p :: t) → ∀ p ∈ P, (p ξ = ξ → p = 1) ∧ p ξ ∉ W
  src : ∀ e ∈ E, (e = ξ ∨ e ∈ W) ∧ (a e = ξ ∨ a e ∈ W)
  srcξ : ξ ∈ E → ∃ t, l = .inr false :: t
  tgtξ : ∀ e ∈ E, a e = ξ → ∃ t, l = .inr true :: t
  start : l ≠ [] → o ∈ W

theorem agree_trans {M : ℕ} {a b c : A d} (h : AgreeTo M a b) (h' : AgreeTo M b c) :
    AgreeTo M a c := fun x => (h x).trans (h' x)

theorem main (hd : ∀ n, 2 ≤ d n) {n : ℕ} {v : X d} (hP : Countable P) (hPH : P ≤ H n v)
    (hT : TF P n v) {o : X d} (ho : Pref n v o) (hof : ∀ p ∈ P, p o = o → p = 1)
    {a₀ : A d} (ha₀ : a₀ ∈ H n v) (M : ℕ) (l : List (Letter P)) (hl : Red l) :
    ∃ a ∈ H n v, AgreeTo M a₀ a ∧ ∃ ξ W E, Inv P n v o l a ξ W E := by
  classical
  induction l with
  | nil =>
    refine ⟨a₀, ha₀, fun x => Pref.refl _ _, o, ∅, ∅, ?_⟩
    exact
      { pin := fun a' _ => by simp [val_nil]
        sub := ho
        new := by simp
        free := fun _ p hp => ⟨hof p hp, by simp⟩
        src := by simp
        srcξ := by simp
        tgtξ := by simp
        start := fun h => absurd rfl h }
  | cons s t ih =>
    obtain ⟨a, haH, haM, ξ, W, E, I⟩ := ih hl.2
    have hcnt : {y : X d | ∃ p : P, (p : A d) y ∈ insert ξ W}.Countable := by
      rw [Set.ofPred_exists]
      refine Set.countable_iUnion fun p => ?_
      exact ((insert ξ W).countable_toSet).preimage (p : A d).1.injective
    have hstart : o ∈ insert ξ W := by
      by_cases ht : t = []
      · subst ht
        have := I.pin a fun _ _ => rfl
        simp [val_nil] at this
        simp [this]
      · exact Finset.mem_insert_of_mem (I.start ht)
    have hE : ∀ e ∈ E, e ∈ insert ξ W ∧ a e ∈ insert ξ W := fun e he => by
      simpa using I.src e he
    match s, hl with
    | .inl p, hl =>
      have hnp : (∀ q t', t ≠ .inl q :: t') := by
        rintro q t' rfl; exact hl.1
      have hp1 : p ≠ 1 := by
        match t, hl with
        | [], hl => exact hl.1
        | .inr _ :: _, hl => exact hl.1
        | .inl _ :: _, hl => exact hl.1.elim
      have hf := I.free hnp p p.2
      have hnew : (p : A d) ξ ∉ insert ξ W := by
        rw [Finset.mem_insert, not_or]
        exact ⟨fun h => hp1 (Subtype.ext (hf.1 h)), hf.2⟩
      refine ⟨a, haH, haM, (p : A d) ξ, insert ξ W, E, ?_⟩
      exact
        { pin := fun a' h => by rw [val_cons, map_mul, mul_app, I.pin a' h, ev_inl]
          sub := by
            by_contra hcon
            have h1 := hPH p.2 _ hcon
            rw [app_inj] at h1
            rw [h1] at hcon
            exact hcon I.sub
          new := hnew
          free := fun h => absurd rfl (h p t)
          src := fun e he => ⟨.inr (hE e he).1, .inr (hE e he).2⟩
          srcξ := fun h => absurd (hE _ h).1 hnew
          tgtξ := fun e he h => absurd (h ▸ (hE e he).2) hnew
          start := fun _ => hstart }
    | .inr true, hl =>
      have hξE : ξ ∉ E := fun h => by
        obtain ⟨t', rfl⟩ := I.srcξ h
        exact Bool.noConfusion hl.1
      obtain ⟨k, hk, hkE⟩ := exists_level ξ E hξE (max n M)
      have hsub : Pref n v (a ξ) := by
        by_contra hcon
        have h1 := haH _ hcon
        rw [app_inj] at h1
        rw [h1] at hcon
        exact hcon I.sub
      obtain ⟨η, hη, hηS, hηf⟩ := free_ray hd hP hT hcnt ((le_max_left _ _).trans hk) hsub
      obtain ⟨h, hh, hs, hpr⟩ := exists_move hη
      have hηS' : ∀ p ∈ P, p η ∉ insert ξ W := fun p hp hc => hηS ⟨⟨p, hp⟩, hc⟩
      have hnew : η ∉ insert ξ W := hηS' 1 P.one_mem
      have hold : ∀ e ∈ E, (h * a) e = a e := fun e he =>
        hs _ fun hc => hkE e he ((app_pref a).1 hc)
      have hξ : (h * a) ξ = η := hh
      refine ⟨h * a, (H n v).mul_mem (fun x hx => hs x fun hc => hx ?_) haH,
        agree_trans haM fun x => (hpr (a x)).mono ((le_max_right _ _).trans hk),
        η, insert ξ W, insert ξ E, ?_⟩
      · exact hsub.trans (hc.mono ((le_max_left _ _).trans hk))
      exact
        { pin := fun a' h' => by
            rw [val_cons, map_mul, mul_app, I.pin a' fun e he => ?_, ev_x,
              h' ξ (Finset.mem_insert_self _ _), hξ]
            rw [h' e (Finset.mem_insert_of_mem he), hold e he]
          sub := hsub.trans (hη.mono ((le_max_left _ _).trans hk))
          new := hnew
          free := fun _ p hp => ⟨hηf p hp, hηS' p hp⟩
          src := fun e he => by
            rcases Finset.mem_insert.1 he with rfl | he
            · exact ⟨.inr (Finset.mem_insert_self _ _), .inl hξ⟩
            · rw [hold e he]; exact ⟨.inr (hE e he).1, .inr (hE e he).2⟩
          srcξ := fun hc => by
            rcases Finset.mem_insert.1 hc with hc | hc
            · exact absurd (hc ▸ Finset.mem_insert_self _ _) hnew
            · exact absurd (hE _ hc).1 hnew
          tgtξ := fun _ _ _ => ⟨t, rfl⟩
          start := fun _ => hstart }
    | .inr false, hl =>
      have hξE : a⁻¹ ξ ∉ E := fun h => by
        obtain ⟨t', rfl⟩ := I.tgtξ _ h (app_inv_self a ξ)
        exact Bool.noConfusion hl.1
      obtain ⟨k, hk, hkE⟩ := exists_level (a⁻¹ ξ) E hξE (max n M)
      have hsub : Pref n v (a⁻¹ ξ) := by
        by_contra hcon
        have h1 := haH _ hcon
        rw [app_inv_self] at h1
        rw [← h1] at hcon
        exact hcon I.sub
      obtain ⟨η, hη, hηS, hηf⟩ := free_ray hd hP hT hcnt ((le_max_left _ _).trans hk) hsub
      obtain ⟨h, hh, hs, hpr⟩ := exists_move hη.symm
      have hηS' : ∀ p ∈ P, p η ∉ insert ξ W := fun p hp hc => hηS ⟨⟨p, hp⟩, hc⟩
      have hnew : η ∉ insert ξ W := hηS' 1 P.one_mem
      have hold : ∀ e ∈ E, (a * h) e = a e := fun e he => by
        rw [mul_app, hs e fun hc => hkE e he (hη.trans hc)]
      have hξ : (a * h) η = ξ := by rw [mul_app, hh, app_inv_self]
      refine ⟨a * h, (H n v).mul_mem haH (fun x hx => hs x fun hc => hx ?_),
        agree_trans haM fun x => (app_pref a).2 ((hpr x).mono ((le_max_right _ _).trans hk)),
        η, insert ξ W, insert η E, ?_⟩
      · exact hsub.trans ((hη.trans hc).mono ((le_max_left _ _).trans hk))
      exact
        { pin := fun a' h' => by
            rw [val_cons, map_mul, mul_app, I.pin a' fun e he => ?_, ev_x', inv_app_eq,
              h' η (Finset.mem_insert_self _ _), hξ]
            rw [h' e (Finset.mem_insert_of_mem he), hold e he]
          sub := hsub.trans (hη.mono ((le_max_left _ _).trans hk))
          new := hnew
          free := fun _ p hp => ⟨hηf p hp, hηS' p hp⟩
          src := fun e he => by
            rcases Finset.mem_insert.1 he with rfl | he
            · rw [hξ]; exact ⟨.inl rfl, .inr (Finset.mem_insert_self _ _)⟩
            · rw [hold e he]; exact ⟨.inr (hE e he).1, .inr (hE e he).2⟩
          srcξ := fun _ => ⟨t, rfl⟩
          tgtξ := fun e he hc => by
            rcases Finset.mem_insert.1 he with rfl | he
            · rw [hξ] at hc
              exact absurd (hc ▸ Finset.mem_insert_self _ _) hnew
            · rw [hold e he] at hc
              exact absurd (hc ▸ (hE e he).2) hnew
          start := fun _ => hstart }

end Dens

theorem density : Density := by
  intro d hd n v P hP hPH hT w hw m z hm hz a ha M
  obtain ⟨l, hl, rfl⟩ := Dens.exists_red w
  obtain ⟨o, ho, -, hof⟩ := Dens.free_ray hd hP hT Set.countable_empty hm hz
  obtain ⟨a', ha', hM, ξ, W, E, I⟩ :=
    Dens.main hd hP hPH hT (hz.trans (ho.mono hm)) hof ha M l hl
  refine ⟨a', ha', hM, fun hF => I.new ?_⟩
  have h1 := I.pin a' fun _ _ => rfl
  rw [hF o ho] at h1
  exact h1 ▸ I.start fun h => hw (by rw [h]; rfl)

end BIWB7

#print axioms BIWB7.density
