import WidomTree.Cover

/-! The exterior data of a polynomial whose critical values lie in `[-2, 2]`. -/

open Set Filter Topology Polynomial Metric

namespace WidomTree

/-- Every critical value has the form `κ + κ⁻¹` with `|κ| = 1`, that is, lies in `[-2, 2]`. -/
def Crit (P : ℂ[X]) : Prop :=
  ∀ c : ℂ, P.derivative.eval c = 0 → ∃ κ : ℂ, ‖κ‖ = 1 ∧ P.eval c = κ + κ⁻¹

lemma norm_pow_sub_le {B : ℝ} (hB : 1 ≤ B) {x y : ℂ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (i : ℕ) :
    ‖x ^ i - y ^ i‖ ≤ i * B ^ i * ‖x - y‖ := by
  have hB0 : 0 ≤ B := by linarith
  induction i with
  | zero => simp
  | succ i ih =>
    have e : x ^ (i + 1) - y ^ (i + 1) = x * (x ^ i - y ^ i) + (x - y) * y ^ i := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h1 := mul_le_mul hx ih (norm_nonneg _) hB0
    have h2 : ‖y‖ ^ i ≤ B ^ (i + 1) :=
      (pow_le_pow_left₀ (norm_nonneg _) hy i).trans (pow_le_pow_right₀ hB (by omega))
    have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (x - y))
    push_cast
    calc _ ≤ B * (i * B ^ i * ‖x - y‖) + ‖x - y‖ * B ^ (i + 1) := add_le_add h1 h3
      _ = _ := by ring

lemma hom_lip (P : ℂ[X]) {B : ℝ} (hB : 1 ≤ B) : ∃ K : ℝ, 0 < K ∧ ∀ v x y : ℂ, ‖v‖ ≤ 1 → ‖x‖ ≤ B →
    ‖y‖ ≤ B → ‖hom P v x - hom P v y‖ ≤ K * ‖x - y‖ := by
  refine ⟨1 + ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * (i * B ^ i), ?_, ?_⟩
  · have : 0 ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * (i * B ^ i) :=
      Finset.sum_nonneg fun i _ => by positivity
    linarith
  · intro v x y hv hx hy
    rw [hom_eq_sum, hom_eq_sum, ← Finset.sum_sub_distrib, add_mul, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_sub, norm_mul, norm_mul, norm_pow]
    have h1 : ‖v‖ ^ (P.natDegree - i) ≤ 1 := pow_le_one₀ (norm_nonneg _) hv
    calc _ ≤ ‖P.coeff i‖ * 1 * (i * B ^ i * ‖x - y‖) := by
          gcongr; exact norm_pow_sub_le hB hx hy i
      _ = _ := by ring

/-- The derivative in `X` is bounded below by explicit factors that vanish only on the circle. -/
lemma homD_lower {P : ℂ[X]} (hP : P.Monic) (hN : 1 ≤ P.natDegree) (hc : Crit P) :
    ∃ (n : ℕ) (κ : Fin n → ℂ) (c : ℝ), 1 ≤ n ∧ (∀ j, ‖κ j‖ = 1) ∧ 0 < c ∧
      ∀ v x : ℂ, ‖v‖ ≤ 1 → Sol P v x →
        c * ∏ j, ‖1 - κ j * v ^ P.natDegree‖ ≤ ‖homD P v x‖ := by
  classical
  obtain ⟨B, hB1, hB⟩ := root_bound hP hN (V := 1) (Y := 2) le_rfl
  have hSB : ∀ v x : ℂ, ‖v‖ ≤ 1 → Sol P v x → ‖x‖ ≤ B := fun v x hv hx => by
    refine hB v x hv ?_
    rw [hx]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_pow]
    linarith [pow_le_one₀ (n := 2 * P.natDegree) (norm_nonneg _) hv]
  have key : ∀ m : Multiset ℂ, (∀ c ∈ m, P.derivative.eval c = 0) →
      ∃ (n : ℕ) (κ : Fin n → ℂ) (c : ℝ), 1 ≤ n ∧ (∀ j, ‖κ j‖ = 1) ∧ 0 < c ∧
        ∀ v x : ℂ, ‖v‖ ≤ 1 → Sol P v x →
          c * ∏ j, ‖1 - κ j * v ^ P.natDegree‖ ≤ ‖(m.map fun a => x - a * v).prod‖ := by
    intro m
    induction m using Multiset.induction_on with
    | empty =>
      intro _
      refine ⟨1, fun _ => 1, 1 / 2, le_rfl, fun _ => norm_one, by norm_num, fun v x hv _ => ?_⟩
      have h1 : ‖1 - v ^ P.natDegree‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_pow]; linarith [pow_le_one₀ (n := P.natDegree) (norm_nonneg _) hv]
      simp; linarith
    | cons a m ih =>
      intro hm
      obtain ⟨n, κ, c, hn, hκ, hc0, hlow⟩ := ih fun b hb => hm b (Multiset.mem_cons_of_mem hb)
      obtain ⟨k, hk, hka⟩ := hc a (hm a (Multiset.mem_cons_self _ _))
      obtain ⟨K, hK0, hK⟩ := hom_lip P (B := max B ‖a‖) (hB1.trans (le_max_left _ _))
      have hk0 : k ≠ 0 := fun h => by rw [h, norm_zero] at hk; norm_num at hk
      refine ⟨n + 2, Fin.cons k (Fin.cons k⁻¹ κ), c / K, by omega, ?_, by positivity, ?_⟩
      · intro j
        refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
        · simpa using hk
        · simp [hk]
        · simpa using hκ j
      · intro v x hv hx
        have h1 := hlow v x hv hx
        have h2 := hK v x (a * v) hv ((hSB v x hv hx).trans (le_max_left _ _))
          (by rw [norm_mul]
              exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans (le_max_right _ _))
        have e : hom P v x - hom P v (a * v)
            = (1 - k * v ^ P.natDegree) * (1 - k⁻¹ * v ^ P.natDegree) := by
          rw [hx, hom_mul, hka]; field_simp; ring
        rw [e, norm_mul] at h2
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Multiset.map_cons, Multiset.prod_cons, norm_mul]
        simp only [Fin.cons_zero, Fin.cons_succ]
        set A := ‖1 - k * v ^ P.natDegree‖ * ‖1 - k⁻¹ * v ^ P.natDegree‖ with hA
        set G := ∏ j, ‖1 - κ j * v ^ P.natDegree‖
        have h3 : A / K ≤ ‖x - a * v‖ := by rw [div_le_iff₀ hK0]; linarith
        calc _ = (A / K) * (c * G) := by rw [hA]; ring
          _ ≤ _ := mul_le_mul h3 h1 (by positivity) (norm_nonneg _)
  obtain ⟨n, κ, c, hn, hκ, hc0, h⟩ := key P.derivative.roots fun a ha => (mem_roots'.1 ha).2
  refine ⟨n, κ, c, hn, hκ, hc0, fun v x hv hx => (h v x hv hx).trans ?_⟩
  rw [homD_eq hP hN, norm_mul, Complex.norm_natCast]
  exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hN)

/-- The exterior data: `χ v = v ψ(1/v)`. -/
structure Dat (P : ℂ[X]) where
  monic : P.Monic
  one_le : 1 ≤ P.natDegree
  n : ℕ
  κ : Fin n → ℂ
  c : ℝ
  hn : 1 ≤ n
  hκ : ∀ j, ‖κ j‖ = 1
  hc : 0 < c
  low : ∀ v x : ℂ, ‖v‖ ≤ 1 → Sol P v x →
    c * ∏ j, ‖1 - κ j * v ^ P.natDegree‖ ≤ ‖homD P v x‖
  χ : ℂ → ℂ
  cont : ContinuousOn χ {v | ‖v‖ ≤ 1 ∧ ∀ j, κ j * v ^ P.natDegree ≠ 1}
  zero : χ 0 = 1
  sol : ∀ v, ‖v‖ ≤ 1 → (∀ j, κ j * v ^ P.natDegree ≠ 1) → Sol P v (χ v)

/-- The closed disc without finitely many points of the circle. -/
def Dat.dom {P : ℂ[X]} (D : Dat P) : Set ℂ := {v | ‖v‖ ≤ 1 ∧ ∀ j, D.κ j * v ^ P.natDegree ≠ 1}

theorem exists_dat {P : ℂ[X]} (hP : P.Monic) (hN : 1 ≤ P.natDegree) (hc : Crit P) :
    Nonempty (Dat P) := by
  obtain ⟨n, κ, c, hn, hκ, hc0, low⟩ := homD_lower hP hN hc
  have hg : {v : ℂ | ‖v‖ ≤ 1 ∧ ∀ j, κ j * v ^ P.natDegree ≠ 1} ⊆ good P := fun v hv => by
    refine ⟨hv.1, fun x hx h0 => ?_⟩
    have h1 := low v x hv.1 hx
    change homD P v x = 0 at h0
    rw [h0, norm_zero] at h1
    have : 0 < c * ∏ j, ‖1 - κ j * v ^ P.natDegree‖ := mul_pos hc0
      (Finset.prod_pos fun j _ => norm_pos_iff.2 (sub_ne_zero.2 (hv.2 j).symm))
    linarith
  obtain ⟨χ, h1, h2, h3⟩ := exists_sol hP hN hg fun v hv t ht0 ht1 => by
    have hn1 : ‖(t : ℂ) * v‖ = t * ‖v‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
    refine ⟨by rw [hn1]; exact mul_le_one₀ ht1 (norm_nonneg _) hv.1, fun j hj => ?_⟩
    rcases ht1.lt_or_eq with h | h
    · have h4 := congrArg norm hj
      rw [norm_mul, hκ, one_mul, norm_pow, norm_one, hn1] at h4
      have h5 : t * ‖v‖ < 1 := by nlinarith [norm_nonneg v, hv.1]
      exact (pow_lt_one₀ (by positivity) h5 (by omega : P.natDegree ≠ 0)).ne h4
    · rw [h, Complex.ofReal_one, one_mul] at hj; exact hv.2 j hj
  exact ⟨⟨hP, hN, n, κ, c, hn, hκ, hc0, low, χ, h1, h2, fun v hv hv' => h3 v ⟨hv, hv'⟩⟩⟩

namespace Dat
variable {P : ℂ[X]} (D : Dat P)

include D in
lemma ne0 : P.natDegree ≠ 0 := by have := D.one_le; omega

lemma ball_sub : ball (0 : ℂ) 1 ⊆ D.dom := fun v hv => by
  rw [mem_ball_zero_iff] at hv
  refine ⟨hv.le, fun j hj => ?_⟩
  have h := congrArg norm hj
  rw [norm_mul, D.hκ, one_mul, norm_pow, norm_one] at h
  exact (pow_lt_one₀ (norm_nonneg _) hv D.ne0).ne h

lemma dom_pos {v : ℂ} (hv : v ∈ D.dom) : 0 < ∏ j, ‖1 - D.κ j * v ^ P.natDegree‖ :=
  Finset.prod_pos fun j _ => norm_pos_iff.2 (sub_ne_zero.2 (hv.2 j).symm)

lemma dom_good : D.dom ⊆ good P := fun v hv => by
  refine ⟨hv.1, fun x hx h0 => ?_⟩
  have h1 := D.low v x hv.1 hx
  change homD P v x = 0 at h0
  rw [h0, norm_zero] at h1
  linarith [mul_pos D.hc (D.dom_pos hv)]

lemma zero_mem : (0 : ℂ) ∈ D.dom := D.ball_sub (mem_ball_self one_pos)

lemma dom_star {v : ℂ} (hv : v ∈ D.dom) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (t : ℂ) * v ∈ D.dom := by
  rcases ht1.lt_or_eq with h | h
  · refine D.ball_sub (mem_ball_zero_iff.2 ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
    nlinarith [norm_nonneg v, hv.1]
  · rw [h, Complex.ofReal_one, one_mul]; exact hv

lemma dom_preconnected : IsPreconnected D.dom := by
  have h : StarConvex ℝ 0 D.dom := starConvex_zero_iff.2 fun v hv t h0 h1 => by
    rw [Complex.real_smul]; exact D.dom_star hv h0 h1
  exact (h.isPathConnected D.zero_mem).isConnected.isPreconnected

include D in
lemma norm_root {ω : ℂ} (hω : ω ^ P.natDegree = 1) : ‖ω‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one hω D.ne0

lemma dom_rot {ω v : ℂ} (hω : ω ^ P.natDegree = 1) (hv : v ∈ D.dom) : ω * v ∈ D.dom :=
  ⟨by rw [norm_mul, D.norm_root hω, one_mul]; exact hv.1,
    fun j => by rw [mul_pow, hω, one_mul]; exact hv.2 j⟩

include D in
lemma root_ne {ω : ℂ} (hω : ω ^ P.natDegree = 1) : ω ≠ 0 := fun h => by
  have := D.norm_root hω; rw [h, norm_zero] at this; norm_num at this

/-- The `N` solutions over `v`, indexed by the `N`-th roots of unity. -/
noncomputable def x (ω v : ℂ) : ℂ := ω⁻¹ * D.χ (ω * v)

lemma x_sol {ω v : ℂ} (hω : ω ^ P.natDegree = 1) (hv : v ∈ D.dom) : Sol P v (D.x ω v) := by
  have h := D.sol _ (D.dom_rot hω hv).1 (D.dom_rot hω hv).2
  rw [Sol] at h ⊢
  rw [x, ← hom_smul P hω, mul_inv_cancel_left₀ (D.root_ne hω), h, mul_pow, pow_mul', hω]; simp

lemma x_cont {ω : ℂ} (hω : ω ^ P.natDegree = 1) : ContinuousOn (D.x ω) D.dom :=
  continuousOn_const.mul (D.cont.comp (by fun_prop) fun _ hv => D.dom_rot hω hv)

lemma x_diff {ω : ℂ} (hω : ω ^ P.natDegree = 1) : DifferentiableOn ℂ (D.x ω) (ball 0 1) :=
  sol_diff isOpen_ball (D.ball_sub.trans D.dom_good) ((D.x_cont hω).mono D.ball_sub)
    fun _ hv => D.x_sol hω (D.ball_sub hv)

lemma x_inj {ω ω' v : ℂ} (hω : ω ^ P.natDegree = 1) (hω' : ω' ^ P.natDegree = 1) (hv : v ∈ D.dom)
    (h : D.x ω v = D.x ω' v) : ω = ω' := by
  have := sol_unique D.monic D.one_le D.dom_preconnected D.dom_good (D.x_cont hω) (D.x_cont hω')
    (fun v hv => D.x_sol hω hv) (fun v hv => D.x_sol hω' hv) hv h D.zero_mem
  simpa [x, D.zero] using this

/-- The `N`-th roots of unity. -/
noncomputable def U (P : ℂ[X]) : Finset ℂ := nthRootsFinset P.natDegree 1

include D in
lemma mem_U {ω : ℂ} : ω ∈ U P ↔ ω ^ P.natDegree = 1 :=
  mem_nthRootsFinset (by have := D.one_le; omega) _

include D in
lemma card_U : (U P).card = P.natDegree :=
  (Complex.isPrimitiveRoot_exp _ D.ne0).card_nthRootsFinset

lemma x_injOn {v : ℂ} (hv : v ∈ D.dom) : InjOn (fun ω => D.x ω v) (U P : Set ℂ) :=
  fun _ h _ h' he => D.x_inj (D.mem_U.1 h) (D.mem_U.1 h') hv he

/-- The equation splits into the known solutions. -/
lemma nodal_eq {v : ℂ} (hv : v ∈ D.dom) :
    P.scaleRoots v - C (1 + v ^ (2 * P.natDegree)) = Lagrange.nodal (U P) fun ω => D.x ω v := by
  have hd0 : (P.scaleRoots v).natDegree = P.natDegree := natDegree_scaleRoots _ _
  have hm : (P.scaleRoots v).Monic := (monic_scaleRoots_iff v).2 D.monic
  have hdeg : (P.scaleRoots v).degree = P.natDegree := by
    rw [degree_eq_natDegree hm.ne_zero, hd0]
  have hlt : (C (1 + v ^ (2 * P.natDegree))).degree < (P.scaleRoots v).degree := by
    rw [hdeg]; exact degree_C_le.trans_lt (by exact_mod_cast D.one_le)
  refine Polynomial.eq_of_degree_sub_lt_of_eval_index_eq (U P) (D.x_injOn hv) ?_ fun ω hω => ?_
  · rw [D.card_U, ← hdeg, ← degree_sub_eq_left_of_degree_lt hlt]
    refine degree_sub_lt_left ?_ ?_ ?_
    · rw [degree_sub_eq_left_of_degree_lt hlt, hdeg, Lagrange.degree_nodal, D.card_U]
    · intro h0
      have := degree_sub_eq_left_of_degree_lt hlt
      rw [h0, hdeg, degree_zero] at this; exact absurd this (by simp)
    · rw [leadingCoeff_sub_of_degree_lt hlt, hm.leadingCoeff, Lagrange.nodal_monic.leadingCoeff]
  · rw [Lagrange.eval_nodal_at_node (v := fun ω => D.x ω v) hω, eval_sub, eval_C]
    exact sub_eq_zero.2 (D.x_sol (D.mem_U.1 hω) hv)

lemma hom_factor {v : ℂ} (hv : v ∈ D.dom) (y : ℂ) :
    hom P v y - (1 + v ^ (2 * P.natDegree)) = ∏ ω ∈ U P, (y - D.x ω v) := by
  rw [← Lagrange.eval_nodal, ← D.nodal_eq hv, eval_sub, eval_C, hom]

lemma homD_node {v : ℂ} (hv : v ∈ D.dom) {ω : ℂ} (hω : ω ∈ U P) :
    homD P v (D.x ω v) = ∏ ω' ∈ (U P).erase ω, (D.x ω v - D.x ω' v) := by
  have h := congrArg derivative (D.nodal_eq hv)
  rw [derivative_sub, derivative_C, sub_zero] at h
  rw [homD, h, Lagrange.eval_nodal_derivative_eval_node_eq (v := fun ω => D.x ω v) hω, Lagrange.eval_nodal]

include D in
/-- Uniform bound for all solutions over the disc. -/
lemma exists_bound : ∃ B : ℝ, 1 ≤ B ∧ ∀ v y : ℂ, ‖v‖ ≤ 1 → Sol P v y → ‖y‖ ≤ B := by
  obtain ⟨B, hB1, hB⟩ := root_bound D.monic D.one_le (V := 1) (Y := 2) le_rfl
  refine ⟨B, hB1, fun v y hv hy => hB v y hv ?_⟩
  rw [hy]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_pow]
  linarith [pow_le_one₀ (n := 2 * P.natDegree) (norm_nonneg _) hv]

end Dat

end WidomTree
