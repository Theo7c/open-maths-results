import CRIT.ExSix
import CRIT.X2

/-! Example E6, continued: the canonical module, the trace ideal and the answer to part (1). -/

open IsLocalRing Pointwise RingTheory.Sequence MvPowerSeries

universe u

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace TRACE216
namespace E6

variable (k : Type u) [Field k]

/-! ### the functional -/
noncomputable def e1 : Ex 7 := x7 0 3 1 0 0 0 0
noncomputable def e3 : Ex 7 := x7 2 1 0 0 1 0 0
noncomputable def e4 : Ex 7 := x7 3 0 0 0 0 1 0

/-- `coeff t³y₁ - coeff st²y₂ + coeff s²ty₃ - coeff s³y₄` -/
noncomputable def lam0 : PS k 7 →ₗ[k] k := coeff e1 - coeff top + coeff e3 - coeff e4

lemma lam0_apply (f : PS k 7) : lam0 k f = coeff e1 f - coeff top f + coeff e3 f - coeff e4 f := rfl

variable {k}
lemma cm {v e : Ex 7} (f : Ex 7) (h : v + f = e) (x : PS k 7) :
    coeff e (monomial v 1 * x) = coeff f x := by
  rw [← h, coeff_add_monomial_mul, one_mul]
lemma cm0 {v e : Ex 7} (h : ¬ v ≤ e) (x : PS k 7) : coeff e (monomial v 1 * x) = 0 := by
  classical rw [coeff_monomial_mul, ite_eq_right h]

macro "xx" : tactic => `(tactic| (
  simp [ext7, le7, e1, e3, e4, top, ss, st, tt, sy1, sy2, sy3, sy4, ty1, ty2, ty3, ty4, uu]))

lemma lam_ty4 (x : PS k 7) : lam0 k (monomial ty4 1 * x) = 0 := by
  rw [lam0_apply, cm0 (by xx), cm0 (by xx), cm0 (by xx), cm0 (by xx)]; ring
lemma lam_sy1 (x : PS k 7) : lam0 k (monomial sy1 1 * x) = 0 := by
  rw [lam0_apply, cm0 (by xx), cm0 (by xx), cm0 (by xx), cm0 (by xx)]; ring
lemma lam_uu (x : PS k 7) : lam0 k (monomial uu 1 * x) = 0 := by
  rw [lam0_apply, cm0 (by xx), cm0 (by xx), cm0 (by xx), cm0 (by xx)]; ring
lemma lam_c1 (x : PS k 7) : lam0 k (c1 k * x) = 0 := by
  rw [c1, add_mul, map_add, lam0_apply, lam0_apply, cm0 (v := sy2) (e := e1) (by xx),
    cm (v := sy2) (e := top) tt (by xx), cm0 (v := sy2) (e := e3) (by xx), cm0 (v := sy2) (e := e4) (by xx),
    cm (v := ty1) (e := e1) tt (by xx), cm0 (v := ty1) (e := top) (by xx), cm0 (v := ty1) (e := e3) (by xx),
    cm0 (v := ty1) (e := e4) (by xx)]; ring
lemma lam_c2 (x : PS k 7) : lam0 k (c2 k * x) = 0 := by
  rw [c2, add_mul, map_add, lam0_apply, lam0_apply, cm0 (v := sy3) (e := e1) (by xx),
    cm0 (v := sy3) (e := top) (by xx), cm (v := sy3) (e := e3) st (by xx), cm0 (v := sy3) (e := e4) (by xx),
    cm0 (v := ty2) (e := e1) (by xx), cm (v := ty2) (e := top) st (by xx), cm0 (v := ty2) (e := e3) (by xx),
    cm0 (v := ty2) (e := e4) (by xx)]; ring
lemma lam_c3 (x : PS k 7) : lam0 k (c3 k * x) = 0 := by
  rw [c3, add_mul, map_add, lam0_apply, lam0_apply, cm0 (v := sy4) (e := e1) (by xx),
    cm0 (v := sy4) (e := top) (by xx), cm0 (v := sy4) (e := e3) (by xx), cm (v := sy4) (e := e4) ss (by xx),
    cm0 (v := ty3) (e := e1) (by xx), cm0 (v := ty3) (e := top) (by xx), cm (v := ty3) (e := e3) ss (by xx),
    cm0 (v := ty3) (e := e4) (by xx)]; ring

lemma lam_θ : ∀ r ∈ θ k, ∀ x : PS k 7, lam0 k ((r : PS k 7) * x) = 0 := by
  intro r hr x
  have h : (r : PS k 7) ∈ (θ k).map Subtype.val := List.mem_map_of_mem hr
  rw [θ_val] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h <;> rw [h]
  · exact lam_ty4 x
  · exact lam_c3 x
  · exact lam_c2 x
  · exact lam_c1 x
  · exact lam_sy1 x
  · exact lam_uu x

/-! ### the bases -/
noncomputable def bb : Fin 4 → Ex 7 := ![0, sy2, sy3, sy4]
noncomputable def ww : Fin 4 → Ex 7 := ![top, tt, st, ss]
def sg : Fin 4 → k := ![-1, -1, 1, -1]
lemma sg_sq (i : Fin 4) : (sg i : k) * sg i = 1 := by fin_cases i <;> simp [sg]
lemma bS (i : Fin 4) : bb i ∈ S := by fin_cases i <;> simp [bb, mS, sy2, sy3, sy4]
lemma wA (i : Fin 4) : ww i ∈ A := by fin_cases i <;> simp [ww, mA, top, tt, st, ss]
lemma bi : Function.Injective bb := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; simp [bb, ext7, sy2, sy3, sy4])
lemma wi : Function.Injective ww := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; simp [ww, ext7, top, tt, st, ss])

/-- a series supported on four exponents -/
lemma four (v : Fin 4 → Ex 7) (hv : Function.Injective v) {f : PS k 7}
    (h : ∀ e, coeff e f ≠ 0 → ∃ i, e = v i) : f = ∑ i, coeff (v i) f • (monomial (v i) 1 : PS k 7) := by
  classical
  ext e
  rw [map_sum]
  by_cases he : ∃ i, e = v i
  · obtain ⟨i, rfl⟩ := he
    rw [Finset.sum_eq_single i]
    · rw [map_smul, coeff_monomial_same, smul_eq_mul, mul_one]
    · intro j _ hj
      rw [map_smul, coeff_monomial_ne fun h => hj (hv h).symm, smul_zero]
    · exact fun h => absurd (Finset.mem_univ i) h
  · rw [not_not.1 (mt (h e) he), Finset.sum_eq_zero]
    intro i _
    rw [map_smul, coeff_monomial_ne fun h => he ⟨i, h⟩, smul_zero]

variable (k)

lemma θ_max : ∀ t ∈ θ k, t ∈ maximalIdeal (R k) := by
  have h : ∀ v ∈ S, v ≠ 0 → mon k S v ∈ maximalIdeal (R k) := fun v hv h0 => by
    rw [mem_max, mon_coe hv, coeff_monomial_ne h0.symm]
  intro t ht
  simp only [θ, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h _ rfl (by xx)
  · exact Ideal.add_mem _ (h _ rfl (by xx)) (h _ rfl (by xx))
  · exact Ideal.add_mem _ (h _ rfl (by xx)) (h _ rfl (by xx))
  · exact Ideal.add_mem _ (h _ rfl (by xx)) (h _ rfl (by xx))
  · exact h _ rfl (by xx)
  · exact h _ rfl (by xx)

/-- the ring as a module of series -/
def iot : R k ≃ₗ[R k] VA k (stab_self S) :=
  { toFun := fun r => ⟨r, r.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
    invFun := fun r => ⟨r, r.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }

lemma dual_calc (i j : Fin 4) : lam0 k (monomial (bb i + ww j) 1) = if i = j then sg j else 0 := by
  classical
  rw [lam0_apply, coeff_monomial, coeff_monomial, coeff_monomial, coeff_monomial]
  fin_cases i <;> fin_cases j <;>
    simp [bb, ww, sg, ext7, e1, e3, e4, top, ss, st, tt, sy2, sy3, sy4]

lemma spanR (r : R k) : ∃ c : Fin 4 → k, r - ∑ i, c i • mon k S (bb i) ∈ Ideal.ofList (θ k) := by
    obtain ⟨f, hf, hx⟩ := (Good.module (hA := stab_self S) (goodS k)).2 (iot k r)
    refine ⟨fun i => coeff (bb i) (f : PS k 7), ?_⟩
    have h1 : r - ∑ i, coeff (bb i) (f : PS k 7) • mon k S (bb i) = (iot k).symm (iot k r - f) := by
      refine Subtype.ext ?_
      change (r : PS k 7) - ((∑ i, coeff (bb i) (f : PS k 7) • mon k S (bb i) : R k) : PS k 7) =
        (r : PS k 7) - (f : PS k 7)
      have h2 := four bb bi (f := (f : PS k 7)) fun e he => by
        rcases hf e he with h | h | h | h
        exacts [⟨0, h⟩, ⟨3, h⟩, ⟨2, h⟩, ⟨1, h⟩]
      congr 1
      refine Eq.trans ?_ h2.symm
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mon_coe (bS i)]; rfl
    rw [h1]
    have := Submodule.mem_map_of_mem (f := (iot k).symm.toLinearMap) hx
    rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range, smul_eq_mul, Ideal.mul_top] at this
    exact this

/-- the dual basis -/
noncomputable def wb (i : Fin 4) : W k := (sg i : k) • monA hA (ww i)

lemma wb_coe (i : Fin 4) : ((wb k i : W k) : PS k 7) = (sg i : k) • monomial (ww i) (1 : k) := by
  rw [← monA_coe (k := k) (hA := hA) (wA i)]; rfl

lemma spanW (x : W k) : ∃ c : Fin 4 → k,
    x - ∑ i, c i • wb k i ∈ (Ideal.ofList (θ k) • ⊤ : Submodule (R k) (W k)) := by
    obtain ⟨f, hf, hx⟩ := (Good.module (hA := hA) (goodA k)).2 x
    refine ⟨fun i => coeff (ww i) (f : PS k 7) * sg i, ?_⟩
    have h1 : ∑ i, (coeff (ww i) (f : PS k 7) * sg i) • wb k i = f := by
      refine Subtype.ext ?_
      have h2 := four ww wi (f := (f : PS k 7)) fun e he => by
        rcases hf e he with h | h | h | h
        exacts [⟨3, h⟩, ⟨2, h⟩, ⟨1, h⟩, ⟨0, h⟩]
      refine Eq.trans ?_ h2.symm
      rw [Submodule.coe_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (coeff (ww i) (f : PS k 7) * sg i) • ((wb k i : W k) : PS k 7) = _
      rw [wb_coe, smul_smul, mul_assoc, sg_sq, mul_one]
    rw [h1]; exact hx

/-- the functional on the module -/
noncomputable def lam : W k →ₗ[k] k where
  toFun f := lam0 k (f : PS k 7)
  map_add' f g := map_add (lam0 k) _ _
  map_smul' c f := map_smul (lam0 k) c (f : PS k 7)

lemma lam_zero (x : W k) (hx : x ∈ (Ideal.ofList (θ k) • ⊤ : Submodule (R k) (W k))) : lam k x = 0 := by
  have key : ∀ r ∈ Ideal.ofList (θ k), ∀ y : W k, lam k (r • y) = 0 := by
    intro r hr y
    let J : Ideal (R k) :=
      { carrier := {r | ∀ y : PS k 7, lam0 k ((r : PS k 7) * y) = 0}
        zero_mem' := fun y => by
          change lam0 k ((0 : PS k 7) * y) = 0
          rw [zero_mul, map_zero]
        add_mem' := fun {a b} ha hb y => by
          change lam0 k (((a : PS k 7) + (b : PS k 7)) * y) = 0
          rw [add_mul, map_add, ha y, hb y, add_zero]
        smul_mem' := fun c a ha y => by
          change lam0 k (((c : PS k 7) * (a : PS k 7)) * y) = 0
          rw [mul_comm (c : PS k 7), mul_assoc]; exact ha _ }
    have hJ : Ideal.ofList (θ k) ≤ J := Ideal.span_le.2 fun r hr => lam_θ r hr
    exact hJ hr y
  refine Submodule.smul_induction_on hx (fun r hr n _ => key r hr n) fun a b ha hb => ?_
  rw [map_add, ha, hb, add_zero]

lemma dual (i j : Fin 4) : lam k (mon k S (bb i) • wb k j) = if i = j then 1 else 0 := by
    change lam0 k ((mon k S (bb i) : PS k 7) * ((wb k j : W k) : PS k 7)) = _
    rw [mon_coe (bS i), wb_coe, mul_smul_comm, monomial_mul_monomial, one_mul, map_smul, dual_calc]
    split_ifs with h
    · rw [smul_eq_mul, sg_sq]
    · rw [smul_zero]

/-- the duality data for the ring and the module of weight 2 -/
noncomputable def data : DualData k (R k) (W k) (θ k) 4 where
  mem := θ_max k
  regR := (LinearEquiv.isWeaklyRegular_congr (iot k) _).2 (Good.module (hA := stab_self S) (goodS k)).1
  regW := (Good.module (hA := hA) (goodA k)).1
  coef := coef_max
  b := fun i => mon k S (bb i)
  w := wb k
  spanR := spanR k
  spanW := spanW k
  lam := lam k
  lam_zero := lam_zero k
  dual := dual k
  pos := by norm_num

theorem canonical : ringKrullDim (R k) = (6 : ℕ) ∧ IsCM (R k) ∧ IsCanonical (R k) 6 (W k) := (data k).main

/-! ### the trace ideal, and the first syzygy -/
lemma hF : Face S {e | e 2 + e 3 + e 4 + e 5 ≤ 1} := by
  intro a ha b hb h; simp only [Set.mem_ofPred_eq, Finsupp.add_apply] at *; omega
lemma hP : Face S {e | e 2 + e 3 + e 4 + e 5 = 0} := by
  intro a ha b hb h; simp only [Set.mem_ofPred_eq, Finsupp.add_apply] at *; omega

lemma trace_le : traceIdeal (R k) (W k) ≤ mI k hF := by
  refine trace_le_mI hA hF (x7 0 0 2 0 0 0 0) ?_ (n := 1) ![ss, tt] ?_ ?_
  · intro a ha; simp [mS, mA] at *; omega
  · intro i; fin_cases i <;> simp [mA, ss, tt]
  · intro u hu c hc h e he
    have h1 := (h 1).1
    simp [le7, ss, tt] at h1
    simp [mS, mA, ext7, ss] at hu hc he ⊢
    omega

instance pP : (mI k hP).IsPrime := mI_prime (fun a ha b hb => by simp at *; omega) rfl

lemma ne_max : mI k hP ≠ maximalIdeal (R k) := fun h => by
  have h1 : mon k S uu ∈ maximalIdeal (R k) := by
    rw [mem_max, mon_coe rfl, coeff_monomial_ne (by xx)]
  rw [← h, mon_mem_mI rfl] at h1
  exact h1 rfl

/-- the generators `s², st, t²` -/
noncomputable def gen : (Fin 3 → R k) →ₗ[R k] W k :=
  Fintype.linearCombination (R k) ![monA hA ss, monA hA st, monA hA tt]

lemma gen_coe (v : Fin 3 → R k) : ((gen k v : W k) : PS k 7) =
    (v 0 : PS k 7) * monomial ss 1 + (v 1 : PS k 7) * monomial st 1 + (v 2 : PS k 7) * monomial tt 1 := by
  rw [← monA_coe (k := k) (hA := hA) (m := ss) rfl, ← monA_coe (k := k) (hA := hA) (m := st) rfl,
    ← monA_coe (k := k) (hA := hA) (m := tt) rfl]
  rw [gen, Fintype.linearCombination_apply, Fin.sum_univ_three]
  rfl

lemma gen_surj : Function.Surjective (gen k) := by
  intro w
  obtain ⟨r, hr, h⟩ := decomp (k := k) (ι := Fin 3) ![ss, st, tt] (C := (S : Set (Ex 7)))
    (f := (w : PS k 7)) fun e he => by
      have := w.2 e he
      rw [mA] at this
      by_cases h0 : 2 ≤ e 0
      · exact ⟨0, by simp [le7, ss]; omega, by simp [mS, ss]; omega⟩
      by_cases h1 : 1 ≤ e 0
      · exact ⟨1, by simp [le7, st]; omega, by simp [mS, st]; omega⟩
      · exact ⟨2, by simp [le7, tt]; omega, by simp [mS, tt]; omega⟩
  refine ⟨fun i => ⟨r i, hr i⟩, Subtype.ext ?_⟩
  rw [gen_coe, h, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- the first syzygy of the canonical module -/
abbrev Y : Type u := LinearMap.ker (gen k)
noncomputable instance : AddCommGroup (Y k) := (LinearMap.ker (gen k)).addCommGroup
noncomputable instance : Module (R k) (Y k) := (LinearMap.ker (gen k)).module

lemma syz : IsSyzygy (R k) 1 (W k) (Y k) :=
  ⟨W k, inferInstance, inferInstance, ⟨LinearEquiv.refl _ _⟩, 3, (LinearMap.ker (gen k)).subtype, gen k,
    Subtype.val_injective, fun x => by
      constructor
      · intro h; exact ⟨⟨x, h⟩, rfl⟩
      · rintro ⟨y, rfl⟩; exact y.2, gen_surj k⟩

/-- the variable `s`, `t` and `y₁` as series -/
noncomputable def vs : PS k 7 := monomial (x7 1 0 0 0 0 0 0) 1
noncomputable def vt : PS k 7 := monomial (x7 0 1 0 0 0 0 0) 1
noncomputable def vy : PS k 7 := monomial (x7 0 0 1 0 0 0 0) 1

lemma mm (a b c : Ex 7) (h : a + b = c) : (monomial c 1 : PS k 7) = monomial a 1 * monomial b 1 := by
  rw [monomial_mul_monomial, one_mul, h]
lemma ess : (monomial ss 1 : PS k 7) = vs k * vs k := mm k _ _ _ (by simp [ext7, ss])
lemma est : (monomial st 1 : PS k 7) = vs k * vt k := mm k _ _ _ (by simp [ext7, st])
lemma ett : (monomial tt 1 : PS k 7) = vt k * vt k := mm k _ _ _ (by simp [ext7, tt])
lemma esy : (mon k S sy1 : PS k 7) = vs k * vy k := by
  rw [mon_coe rfl]; exact mm k _ _ _ (by simp [ext7, sy1])
lemma ety : (mon k S ty1 : PS k 7) = vt k * vy k := by
  rw [mon_coe rfl]; exact mm k _ _ _ (by simp [ext7, ty1])

lemma vt_ne : vt k ≠ 0 := fun h => by
  have := congrArg (coeff (x7 0 1 0 0 0 0 0)) h
  rw [vt, coeff_monomial_same, map_zero] at this
  exact one_ne_zero this

lemma rel (y : Y k) : (y.1 0 : PS k 7) * (vs k * vs k) + (y.1 1 : PS k 7) * (vs k * vt k) +
    (y.1 2 : PS k 7) * (vt k * vt k) = 0 := by
  have := congrArg Subtype.val (LinearMap.mem_ker.1 y.2)
  rw [gen_coe, ess, est, ett] at this
  exact this

/-- the first coordinate divided by `t` -/
noncomputable def al (y : Y k) : PS k 7 := shiftDown (x7 0 1 0 0 0 0 0) (y.1 0 : PS k 7)

lemma al_mul (y : Y k) : vt k * al k y = (y.1 0 : PS k 7) := by
  classical
  refine mul_shiftDown fun e he => ?_
  by_contra hne
  have h0 : e 1 = 0 := by
    simp [le7] at hne; omega
  have h1 := congrArg (coeff (e + ss)) (LinearMap.mem_ker.1 y.2 ▸ gen_coe k y.1 :
    ((0 : W k) : PS k 7) = _)
  rw [map_add, map_add, coeff_add_mul_monomial, mul_one, coeff_mul_monomial, coeff_mul_monomial,
    ite_eq_right (by simp [le7, st, ss, h0]), ite_eq_right (by simp [le7, tt, ss, h0]), add_zero, add_zero] at h1
  exact he (h1.symm.trans (map_zero _))

lemma al_eq (y : Y k) (a : PS k 7) (h : vt k * a = (y.1 0 : PS k 7)) : al k y = a :=
  mul_left_cancel₀ (vt_ne k) ((al_mul k y).trans h.symm)

lemma sal_mem (y : Y k) : ∀ e, coeff e (vs k * al k y) ≠ 0 → e ∈ S := by
  classical
  intro e he
  rw [vs, coeff_monomial_mul, one_mul] at he
  split_ifs at he with h
  · have := (y.1 0).2 _ he
    simp [mS, le7] at this h ⊢; omega
  · exact absurd rfl he

/-- `s` times the quotient, in the ring -/
noncomputable def sal (y : Y k) : R k := ⟨vs k * al k y, sal_mem k y⟩

lemma third (y : Y k) : (y.1 2 : PS k 7) * vt k = vs k * (-(y.1 1 : PS k 7) - vs k * al k y) := by
  refine mul_left_cancel₀ (vt_ne k) ?_
  linear_combination rel k y - (vs k * vs k) * (- al_mul k y)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma key : mon k S ty1 ∈ stAnn (R k) (Y k) := by
  refine mem_stAnn.2 ⟨2,
    { toFun := fun (y : Y k) => ![y.1 0, -(y.1 1) - sal k y]
      map_add' := fun a b => ?_
      map_smul' := fun r a => ?_ },
    { toFun := fun (u : Fin 2 → R k) => (⟨![mon k S ty1 * u 0, -(mon k S sy1 * u 0) - mon k S ty1 * u 1,
        mon k S sy1 * u 1], ?_⟩ : Y k)
      map_add' := fun a b => ?_
      map_smul' := fun r a => ?_ }, ?_⟩
  · refine funext (all2.2 ⟨rfl, Subtype.ext ?_⟩)
    change -((a.1 1 : PS k 7) + (b.1 1 : PS k 7)) - vs k * al k (a + b) =
      (-(a.1 1 : PS k 7) - vs k * al k a) + (-(b.1 1 : PS k 7) - vs k * al k b)
    rw [al_eq k (a + b) (al k a + al k b) (by rw [mul_add, al_mul, al_mul]; rfl)]
    ring
  · refine funext (all2.2 ⟨rfl, Subtype.ext ?_⟩)
    change -((r : PS k 7) * (a.1 1 : PS k 7)) - vs k * al k (r • a) =
      (r : PS k 7) * (-(a.1 1 : PS k 7) - vs k * al k a)
    rw [al_eq k (r • a) ((r : PS k 7) * al k a) (by rw [mul_left_comm, al_mul]; rfl)]
    ring
  · refine LinearMap.mem_ker.2 (Subtype.ext ?_)
    rw [gen_coe]
    change ((mon k S ty1 : PS k 7) * ((u 0 : R k) : PS k 7)) * monomial ss 1 +
      (-((mon k S sy1 : PS k 7) * ((u 0 : R k) : PS k 7)) - (mon k S ty1 : PS k 7) * ((u 1 : R k) : PS k 7)) *
        monomial st 1 + ((mon k S sy1 : PS k 7) * ((u 1 : R k) : PS k 7)) * monomial tt 1 = 0
    rw [esy, ety, ess, est, ett]; ring
  · refine Subtype.ext (funext fun i => ?_)
    fin_cases i <;> simp <;> ring
  · refine Subtype.ext (funext fun i => ?_)
    fin_cases i <;> simp <;> ring
  · refine LinearMap.ext fun y => Subtype.ext ?_
    refine funext (all3.2 ⟨rfl, Subtype.ext ?_, Subtype.ext ?_⟩)
    · change -((mon k S sy1 : PS k 7) * (y.1 0 : PS k 7)) -
        (mon k S ty1 : PS k 7) * (-(y.1 1 : PS k 7) - vs k * al k y) = (mon k S ty1 : PS k 7) * (y.1 1 : PS k 7)
      rw [esy, ety, ← al_mul]; ring
    · change (mon k S sy1 : PS k 7) * (-(y.1 1 : PS k 7) - vs k * al k y) =
        (mon k S ty1 : PS k 7) * (y.1 2 : PS k 7)
      rw [esy, ety]
      linear_combination (-(vy k)) * third k y

/-- **Example E6.** A six-dimensional normal Cohen-Macaulay local domain where part (1) of the question
has the answer no. -/
theorem main : IsDomain (R k) ∧ IsIntegrallyClosed (R k) ∧ ringKrullDim (R k) = (6 : ℕ) ∧ IsCM (R k) ∧
    IsCanonical (R k) 6 (W k) ∧
    ¬ ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module (R k) M),
      Module.Finite (R k) M ∧ traceIdeal (R k) (W k) = annExt (R k) M (R k) (6 + 1) := by
  obtain ⟨hd, hCM, hW⟩ := canonical k
  refine ⟨inferInstance, inferInstance, hd, hCM, hW, no1_of hd hCM hW (syz k) (mI k hP) (ne_max k) (key k)
    fun s hs => ?_⟩
  exact (mI_colon (hF := hF) (hG := hP) (m := ty1) rfl (fun e he => by simp [ty1]; omega) s).2 (trace_le k hs)

end E6
end TRACE216
