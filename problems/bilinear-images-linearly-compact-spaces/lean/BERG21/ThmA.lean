import BERG21.Bilin
import BERG21.ThmB

/-! Theorem A. -/

open Cardinal MvPolynomial Topology

universe u

namespace BERG21

variable {k : Type u} [Field k] [TopologicalSpace k] [DiscreteTopology k] {κ : Cardinal.{u}}

/-- By Lemma 1, `f(a,b) = c` is a polynomial equation in the coordinates. -/
theorem exists_poly {I I' : Type u} (g : (I → k) →ₗ[k] (I' → k) →ₗ[k] k)
    (h1 : ∀ a, Continuous fun b => g a b) (h2 : ∀ b, Continuous fun a => g a b) (c : k) :
    ∃ p : MvPolynomial (I ⊕ I') k, ∀ x : I ⊕ I' → k,
      eval x p = g (fun i => x (.inl i)) (fun i => x (.inr i)) - c := by
  classical
  obtain ⟨F, F', hF⟩ := lemma1 g h1 h2
  refine ⟨(∑ i' ∈ F', ∑ i ∈ F, C (g (Pi.single i 1) (Pi.single i' 1)) * X (.inl i) * X (.inr i'))
      - C c, fun x => ?_⟩
  rw [hF (fun i => x (.inl i)) (fun i => x (.inr i))]
  simp only [map_sub, map_sum, map_mul, eval_C, eval_X]

theorem closed_pi (h : HasC κ k) {I I' J : Type u} (hJ : #J ≤ κ)
    (f : (I → k) →ₗ[k] (I' → k) →ₗ[k] (J → k)) (hf : SeparatelyCont f) : IsClosed (image f) := by
  refine isClosed_of_closure_subset fun c hc => ?_
  have hq : ∀ j, ∃ p : MvPolynomial (I ⊕ I') k, ∀ x : I ⊕ I' → k,
      eval x p = f (fun i => x (.inl i)) (fun i => x (.inr i)) j - c j := fun j =>
    exists_poly (f.compr₂ (LinearMap.proj j)) (fun a => (continuous_apply j).comp (hf.1 a))
      (fun b => (continuous_apply j).comp (hf.2 b)) (c j)
  choose p hp using hq
  obtain ⟨x, hx⟩ := h.family p (mk_range_le.trans hJ) (by
    intro s
    obtain ⟨_, h1, ⟨⟨a, b⟩, rfl⟩⟩ := mem_closure_iff_nhds.1 hc
      {y | ∀ i ∈ s, y i = c i} (mem_nhds_pi_iff.2 ⟨s, fun y hy => hy⟩)
    exact ⟨Sum.elim a b, fun i hi => (hp i _).trans (sub_eq_zero.2 (h1 i hi))⟩)
  exact ⟨(fun i => x (.inl i), fun i => x (.inr i)),
    funext fun j => sub_eq_zero.1 ((hp j x).symm.trans (hx j))⟩

theorem closedSep_of_hasC (h : HasC κ k) : ClosedImagesSep κ k := by
  intro A B C _ _ _ _ _ _ _ _ _ hA hB hC hw f hf
  obtain ⟨I, -, ⟨eA⟩⟩ := hA.exists_equiv
  obtain ⟨I', -, ⟨eB⟩⟩ := hB.exists_equiv
  obtain ⟨J, hJ, ⟨eC⟩⟩ := hC.exists_equiv
  rw [image_eq_preimage eA eB eC f]
  exact (closed_pi h (hJ.trans_le hw) _ (transport_sep eA eB eC f hf)).preimage eC.continuous

theorem closed_of_sep (h : ClosedImagesSep κ k) : ClosedImages κ k :=
  fun A B C _ _ _ _ _ _ _ _ _ hA hB hC hw f hf => h A B C hA hB hC hw f hf.separately

/-! ### From closed images to `(C_κ)`
Coordinates of the target: `a_0 b_0`, then `a_{m+n} b_0 - a_m b_n` for monomials `m, n`,
then the linearised polynomials. -/

section
variable {X : Type u} (S : Set (MvPolynomial X k))

abbrev Idx : Type u := Option (((X →₀ ℕ) × (X →₀ ℕ)) ⊕ S)

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- The bilinear map encoding the system `S`. -/
noncomputable def enc : ((X →₀ ℕ) → k) →ₗ[k] ((X →₀ ℕ) → k) →ₗ[k] (Idx S → k) :=
  LinearMap.mk₂ k
    (fun a b j => match j with
      | none => a 0 * b 0
      | some (.inl (m, n)) => a (m + n) * b 0 - a m * b n
      | some (.inr p) => ∑ m ∈ p.1.support, p.1.coeff m * (a m * b 0))
    (by
      intro a a' b; ext (_ | ⟨m, n⟩ | p)
      · simp; ring
      · simp; ring
      · simp [add_mul, mul_add, Finset.sum_add_distrib])
    (by
      intro c a b; ext (_ | ⟨m, n⟩ | p)
      · simp; ring
      · simp; ring
      · simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring)
    (by
      intro a b b'; ext (_ | ⟨m, n⟩ | p)
      · simp; ring
      · simp; ring
      · simp [mul_add, Finset.sum_add_distrib])
    (by
      intro c a b; ext (_ | ⟨m, n⟩ | p)
      · simp; ring
      · simp; ring
      · simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring)

theorem enc_cont : JointlyCont (enc S) := by
  refine continuous_pi fun j => ?_
  rcases j with _ | ⟨m, n⟩ | p
  · change Continuous fun q : ((X →₀ ℕ) → k) × ((X →₀ ℕ) → k) => q.1 0 * q.2 0
    fun_prop
  · change Continuous fun q : ((X →₀ ℕ) → k) × ((X →₀ ℕ) → k) =>
      q.1 (m + n) * q.2 0 - q.1 m * q.2 n
    fun_prop
  · change Continuous fun q : ((X →₀ ℕ) → k) × ((X →₀ ℕ) → k) =>
      ∑ m ∈ p.1.support, p.1.coeff m * (q.1 m * q.2 0)
    fun_prop

/-- The target vector `(1, 0, 0)`. -/
def tgt : Idx S → k := fun j => j.elim 1 fun _ => 0

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- A multiplicative family indexed by monomials is evaluation of monomials at a point. -/
theorem mult_eq_prod (t : (X →₀ ℕ) → k) (h0 : t 0 = 1) (ht : ∀ m n, t (m + n) = t m * t n)
    (m : X →₀ ℕ) : t m = m.prod fun i e => t (Finsupp.single i 1) ^ e := by
  classical
  induction m using Finsupp.induction_linear with
  | zero => simp [h0]
  | add m n hm hn =>
    rw [ht, hm, hn, Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add])]
  | single i e =>
    rw [Finsupp.prod_single_index (by simp)]
    induction e with
    | zero => simp [h0]
    | succ e ih => rw [Finsupp.single_add, ht, ih, pow_succ]

theorem tgt_mem_closure
    (hf : ∀ T : Finset (MvPolynomial X k), ↑T ⊆ S → ∃ x : X → k, ∀ p ∈ T, eval x p = 0) :
    tgt S ∈ closure (image (enc S)) := by
  classical
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨G, hG⟩ := mem_nhds_pi_iff.1 hU
  have hinj : Function.Injective fun p : S => (some (.inr p) : Idx S) := fun p q h => by
    simpa using h
  obtain ⟨x, hx⟩ := hf ((G.preimage _ hinj.injOn).image Subtype.val) (by
    intro p hp; simp only [Finset.coe_image, Set.mem_image] at hp
    obtain ⟨q, -, rfl⟩ := hp; exact q.2)
  let a : (X →₀ ℕ) → k := fun m => m.prod fun i e => x i ^ e
  have a0 : a 0 = 1 := Finsupp.prod_zero_index
  have am : ∀ m n, a (m + n) = a m * a n := fun m n =>
    Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add])
  refine ⟨enc S a a, hG _ ?_, ⟨(a, a), rfl⟩⟩
  rintro (_ | ⟨m, n⟩ | p) hj
  · change a 0 * a 0 = 1
    rw [a0, one_mul]
  · change a (m + n) * a 0 - a m * a n = 0
    rw [a0, am, mul_one, sub_self]
  · change ∑ m ∈ p.1.support, p.1.coeff m * (a m * a 0) = 0
    have := hx p.1 (Finset.mem_image_of_mem _ (Finset.mem_preimage.2 hj))
    rw [eval_eq] at this
    simpa [a0, a, Finsupp.prod] using this

omit [TopologicalSpace k] [DiscreteTopology k] in
theorem solution_of_mem (h : tgt S ∈ image (enc S)) : ∃ x : X → k, ∀ p ∈ S, eval x p = 0 := by
  obtain ⟨⟨a, b⟩, h⟩ := h
  have h0 : a 0 * b 0 = 1 := congrFun h none
  have h1 : ∀ m n, a (m + n) * b 0 - a m * b n = 0 := fun m n => congrFun h (some (.inl (m, n)))
  have h2 : ∀ p : S, ∑ m ∈ p.1.support, p.1.coeff m * (a m * b 0) = 0 :=
    fun p => congrFun h (some (.inr p))
  have ht : ∀ m n, a (m + n) * b 0 = (a m * b 0) * (a n * b 0) := by
    intro m n
    have e1 := h1 m n
    have e2 := h1 0 n
    rw [zero_add] at e2
    linear_combination e1 - a m * b 0 * e2 - a m * b n * h0
  refine ⟨fun i => a (Finsupp.single i 1) * b 0, fun p hp => ?_⟩
  rw [eval_eq, ← h2 ⟨p, hp⟩]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mult_eq_prod (fun m => a m * b 0) h0 ht m]
  rfl
end

theorem hasC_of_closed (hκ : ℵ₀ ≤ κ) (h : ClosedImages κ k) : HasC κ k := by
  refine hasC_of_small hκ fun X S hX hS hf => solution_of_mem S ?_
  have hmon : #(X →₀ ℕ) ≤ κ := by
    rcases isEmpty_or_nonempty X with hE | hN
    · exact (Cardinal.lt_aleph0_of_finite _).le.trans hκ
    · rw [mk_finsupp_nat]; exact max_le hX hκ
  have hJ : #(Idx S) ≤ κ := by
    rw [mk_option, mk_sum, mk_prod]
    simp only [lift_id]
    exact add_le_of_le hκ (add_le_of_le hκ (mul_le_of_le hκ hmon hmon) hS)
      (one_le_aleph0.trans hκ)
  have := h _ _ _ isLinearlyCompact_pi isLinearlyCompact_pi isLinearlyCompact_pi
    ((weight_pi_le _).trans hJ) (enc S) (enc_cont S)
  rw [← this.closure_eq]
  exact tgt_mem_closure S hf

theorem theoremA : TheoremA.{u} := fun _ _ _ _ _ hκ =>
  ⟨⟨hasC_of_closed hκ, fun h => closed_of_sep (closedSep_of_hasC h)⟩,
    ⟨fun h => hasC_of_closed hκ (closed_of_sep h), closedSep_of_hasC⟩⟩

end BERG21
