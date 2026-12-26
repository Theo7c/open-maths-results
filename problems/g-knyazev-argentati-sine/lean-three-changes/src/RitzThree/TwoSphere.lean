import RitzThree.SignChain

/-!
**Two-sphere theorem.** Continuous `F` (even in the first variable, odd in the second; `m` of them)
and `G` (odd in the first, even in the second; `n` of them) on `ℝⁿ⁺¹ × ℝᵐ⁺¹` have a common zero at
which neither variable is zero. Proof: `chain_cup`, small subdivisions, compactness.
-/

namespace OMA.S_g_knyazev_argentati_sine.Endpoint.Three

noncomputable section

/-! ## 1. Averages and small lists -/

section Mesh

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The average of a list. -/
def mean (s : List E) : E := (s.length : ℝ)⁻¹ • s.sum

/-- All entries are within `δ` of each other. -/
def Near (δ : ℝ) (s : List E) : Prop := ∀ v ∈ s, ∀ w ∈ s, ‖v - w‖ ≤ δ

theorem mean_map (g : E →ₗ[ℝ] E) (s : List E) : mean (s.map g) = g (mean s) := by
  have h : (s.map g).sum = g s.sum := by
    induction s with
    | nil => exact (map_zero g).symm
    | cons v s ih => rw [List.map_cons, List.sum_cons, List.sum_cons, ih, map_add]
  unfold mean
  rw [List.length_map, h, map_smul]

theorem mean_mem (K : Set E) (hK : Convex ℝ K) (s : List E) (h0 : s ≠ []) (hs : ∀ v ∈ s, v ∈ K) :
    mean s ∈ K := by
  induction s with
  | nil => exact absurd rfl h0
  | cons v s ih =>
    by_cases hs0 : s = []
    · subst hs0
      have h : mean [v] = v := by simp [mean]
      rw [h]
      exact hs v List.mem_cons_self
    · have h1 := ih hs0 fun w hw => hs w (List.mem_cons_of_mem _ hw)
      have hL : (0 : ℝ) < s.length := Nat.cast_pos.2 (List.length_pos_iff.2 hs0)
      have h2 : mean (v :: s) = ((s.length : ℝ) + 1)⁻¹ • v +
          (((s.length : ℝ) + 1)⁻¹ * s.length) • mean s := by
        unfold mean
        rw [List.length_cons, List.sum_cons, smul_add, smul_smul, mul_assoc,
          mul_inv_cancel₀ hL.ne', mul_one, Nat.cast_add, Nat.cast_one]
      rw [h2]
      refine hK (hs v List.mem_cons_self) h1 (by positivity) (by positivity) ?_
      field_simp
      ring

theorem mean_dist (s : List E) (δ : ℝ) (hδ : 0 ≤ δ) (hs : Near δ s) (v : E) (hv : v ∈ s) (M : ℕ)
    (hM : s.length ≤ M) : ‖v - mean s‖ ≤ (1 - (M : ℝ)⁻¹) * δ := by
  classical
  have h1 : ∀ t : List E, (∀ w ∈ t, ‖w - v‖ ≤ δ) →
      ‖t.sum - (t.length : ℝ) • v‖ ≤ t.length * δ := by
    intro t
    induction t with
    | nil => intro _; simp
    | cons w t ih =>
      intro ht
      have h2 := ih fun z hz => ht z (List.mem_cons_of_mem _ hz)
      have h3 : (w :: t).sum - ((w :: t).length : ℝ) • v =
          (w - v) + (t.sum - (t.length : ℝ) • v) := by
        rw [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        abel
      rw [h3, List.length_cons, Nat.cast_add, Nat.cast_one]
      have h4 := norm_add_le (w - v) (t.sum - (t.length : ℝ) • v)
      have h5 := ht w List.mem_cons_self
      linarith
  have hp := List.perm_cons_erase hv
  have hsum : s.sum = v + (s.erase v).sum := by rw [hp.sum_eq, List.sum_cons]
  have hlen : (s.length : ℝ) = (s.erase v).length + 1 := by
    rw [hp.length_eq, List.length_cons, Nat.cast_add, Nat.cast_one]
  have h2 := h1 (s.erase v) fun w hw => hs w (List.mem_of_mem_erase hw) v hv
  have hL : (0 : ℝ) < s.length := by rw [hlen]; positivity
  have h3 : v - mean s = -((s.length : ℝ)⁻¹ • ((s.erase v).sum - ((s.erase v).length : ℝ) • v)) := by
    have h4 : v = (s.length : ℝ)⁻¹ • ((s.length : ℝ) • v) := by
      rw [smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
    unfold mean
    conv_lhs => rw [h4]
    rw [← smul_sub, ← smul_neg, hsum, hlen, add_smul, one_smul]
    congr 1
    abel
  rw [h3, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL.le)]
  have h5 : (s.length : ℝ)⁻¹ * ((s.erase v).length * δ) = (1 - (s.length : ℝ)⁻¹) * δ := by
    have h6 : ((s.erase v).length : ℝ) = s.length - 1 := by linarith
    rw [h6]
    field_simp
  have h7 : (M : ℝ)⁻¹ ≤ (s.length : ℝ)⁻¹ := inv_anti₀ hL (Nat.cast_le.2 hM)
  calc (s.length : ℝ)⁻¹ * ‖(s.erase v).sum - ((s.erase v).length : ℝ) • v‖
      ≤ (s.length : ℝ)⁻¹ * ((s.erase v).length * δ) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hL.le)
    _ = (1 - (s.length : ℝ)⁻¹) * δ := h5
    _ ≤ (1 - (M : ℝ)⁻¹) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ

theorem ratio_bounds (M : ℕ) (hM : 1 ≤ M) : 0 ≤ 1 - (M : ℝ)⁻¹ ∧ 1 - (M : ℝ)⁻¹ < 1 := by
  have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h2 : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have h3 : (0 : ℝ) < (M : ℝ)⁻¹ := inv_pos.2 (by linarith)
  constructor <;> linarith

theorem sdn_supp (M : ℕ) (n : ℕ) (hn : n ≤ M) : ∀ (K : Set E), Convex ℝ K → ∀ δ : ℝ, 0 ≤ δ →
    ∀ (φ ψ : Co E) (s : List E), s.length = n → (∀ v ∈ s, v ∈ K) → Near δ s →
    (∀ t : List E, t.length = n → (∀ v ∈ t, v ∈ K) → Near ((1 - (M : ℝ)⁻¹) * δ) t → φ t = ψ t) →
    sdn mean n φ s = sdn mean n ψ s := by
  induction n with
  | zero =>
    intro K _ δ _ φ ψ s hs _ _ h
    have h0 : s = [] := List.length_eq_zero_iff.1 hs
    subst h0
    exact h [] rfl (fun v hv => absurd hv List.not_mem_nil)
      fun v hv => absurd hv List.not_mem_nil
  | succ n ih =>
    intro K hK δ hδ φ ψ s hs hsK hsd h
    have hs0 : s ≠ [] := by
      intro h0
      rw [h0] at hs
      exact absurd hs (by simp)
    have hmK := mean_mem K hK s hs0 hsK
    have hρ : 0 ≤ (1 - (M : ℝ)⁻¹) * δ := mul_nonneg (ratio_bounds M (by omega)).1 hδ
    show dl (sdn mean n fun t => φ (mean s :: t)) s = dl (sdn mean n fun t => ψ (mean s :: t)) s
    refine dl_congr _ _ _ fun f hf hfl => ?_
    refine ih (by omega) (K ∩ Metric.closedBall (mean s) ((1 - (M : ℝ)⁻¹) * δ))
      (hK.inter (convex_closedBall _ _)) δ hδ _ _ f (by omega) (fun v hv => ⟨hsK v (hf hv), ?_⟩)
      (fun v hv w hw => hsd v (hf hv) w (hf hw)) fun t ht htK htd => ?_
    · rw [Metric.mem_closedBall, dist_eq_norm]
      exact mean_dist s δ hδ hsd v (hf hv) M (by omega)
    · refine h (mean s :: t) (by rw [List.length_cons, ht]) ?_ ?_
      · intro v hv
        rcases List.mem_cons.1 hv with rfl | hv
        · exact hmK
        · exact (htK v hv).1
      · have h1 : ∀ v ∈ t, ‖v - mean s‖ ≤ (1 - (M : ℝ)⁻¹) * δ := fun v hv => by
          have h2 := (htK v hv).2
          rwa [Metric.mem_closedBall, dist_eq_norm] at h2
        intro v hv w hw
        rcases List.mem_cons.1 hv with rfl | hv <;> rcases List.mem_cons.1 hw with rfl | hw
        · rw [sub_self, norm_zero]
          exact hρ
        · rw [norm_sub_rev]
          exact h1 w hw
        · exact h1 v hv
        · exact htd v hv w hw

theorem sdr_supp (M : ℕ) (K : Set E) (hK : Convex ℝ K) (r : ℕ) : ∀ δ : ℝ, 0 ≤ δ →
    ∀ (φ ψ : Co E) (s : List E), s.length ≤ M → (∀ v ∈ s, v ∈ K) → Near δ s →
    (∀ t : List E, (∀ v ∈ t, v ∈ K) → Near ((1 - (M : ℝ)⁻¹) ^ r * δ) t → φ t = ψ t) →
    sdr mean r φ s = sdr mean r ψ s := by
  induction r with
  | zero =>
    intro δ _ φ ψ s _ hsK hsd h
    exact h s hsK (by rwa [pow_zero, one_mul])
  | succ r ih =>
    intro δ hδ φ ψ s hsM hsK hsd h
    rcases Nat.eq_zero_or_pos s.length with h0 | h0
    · have h1 : s = [] := List.length_eq_zero_iff.1 h0
      subst h1
      rw [sdr_nil, sdr_nil]
      exact h [] (fun v hv => absurd hv List.not_mem_nil) fun v hv => absurd hv List.not_mem_nil
    · refine sdn_supp M s.length hsM K hK δ hδ _ _ s rfl hsK hsd fun t ht htK htd => ?_
      refine ih _ (mul_nonneg (ratio_bounds M (by omega)).1 hδ) φ ψ t (by omega) htK htd
        fun u huK hud => h u huK ?_
      rwa [pow_succ, mul_assoc]

end Mesh

/-! ## 2. Certificates -/

/-- The unit vector number `p`. -/
def ev (N p : ℕ) : Fin (N + 1) → ℝ := fun i => if i.val = p then 1 else 0

def Cert {N : ℕ} (p : ℕ) (ε y : Fin (N + 1) → ℝ) : Prop :=
  ∑ i, ε i * y i = 1 ∧ (∀ i, |y i| ≤ 1) ∧ ∀ i, p ≤ i.val → y i = 0

/-- The points of `A` lie on one face, up to dimension `p - 1`. -/
def Good1 {N : ℕ} (p : ℕ) (A : List (Fin (N + 1) → ℝ)) : Prop :=
  ∃ ε : Fin (N + 1) → ℝ, (∀ i, |ε i| ≤ 1) ∧ (∀ i, i.val + 1 = p → ε i = 1) ∧ ∀ y ∈ A, Cert p ε y

theorem cert_ev {N : ℕ} (p : ℕ) (hp : p ≤ N) (ε : Fin (N + 1) → ℝ)
    (hε : ∀ i, i.val = p → ε i = 1) : Cert (p + 1) ε (ev N p) := by
  refine ⟨?_, fun i => ?_, fun i hi => if_neg (by omega)⟩
  · rw [Finset.sum_eq_single (⟨p, by omega⟩ : Fin (N + 1))]
    · rw [hε _ rfl, one_mul]
      exact if_pos rfl
    · intro i _ hi
      have h : ev N p i = 0 := if_neg fun h => hi (Fin.ext h)
      rw [h, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  · unfold ev
    split_ifs
    · rw [abs_one]
    · rw [abs_zero]
      exact zero_le_one

theorem good_base {N : ℕ} : Good1 1 [ev N 0] := by
  refine ⟨fun _ => 1, fun _ => by rw [abs_one], fun _ _ => rfl, fun y hy => ?_⟩
  rw [List.mem_singleton.1 hy]
  exact cert_ev 0 (Nat.zero_le _) _ fun _ _ => rfl

theorem good_same {N : ℕ} (p : ℕ) (hp : p ≤ N) (A : List (Fin (N + 1) → ℝ)) (h : Good1 (p + 1) A) :
    Good1 (p + 1) (ev N p :: A) := by
  obtain ⟨ε, h1, h2, h3⟩ := h
  refine ⟨ε, h1, h2, fun y hy => ?_⟩
  rcases List.mem_cons.1 hy with rfl | hy
  · exact cert_ev p hp ε fun i hi => h2 i (by omega)
  · exact h3 y hy

theorem good_up {N : ℕ} (p : ℕ) (hp : p + 1 ≤ N) (A : List (Fin (N + 1) → ℝ))
    (ε : Fin (N + 1) → ℝ) (h1 : ∀ i, |ε i| ≤ 1) (h : ∀ y ∈ A, Cert (p + 1) ε y) :
    Good1 (p + 2) (ev N (p + 1) :: A) := by
  refine ⟨fun i => if i.val = p + 1 then 1 else ε i, fun i => ?_,
    fun i hi => if_pos (by omega), fun y hy => ?_⟩
  · beta_reduce
    split_ifs
    · rw [abs_one]
    · exact h1 i
  · rcases List.mem_cons.1 hy with rfl | hy
    · exact cert_ev (p + 1) hp _ fun i hi => if_pos hi
    · obtain ⟨a, b, c⟩ := h y hy
      refine ⟨?_, b, fun i hi => c i (by omega)⟩
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) a
      beta_reduce
      by_cases hi : i.val = p + 1
      · rw [c i (by omega), mul_zero, mul_zero]
      · rw [if_neg hi]

theorem good_next {N : ℕ} (p : ℕ) (hp : p + 1 ≤ N) (A : List (Fin (N + 1) → ℝ))
    (h : Good1 (p + 1) A) : Good1 (p + 2) (ev N (p + 1) :: A) ∧
      Good1 (p + 2) (ev N (p + 1) :: A.map fun y => -y) := by
  obtain ⟨ε, h1, -, h3⟩ := h
  refine ⟨good_up p hp A ε h1 h3, good_up p hp _ (fun i => -ε i)
    (fun i => by rw [abs_neg]; exact h1 i) fun y hy => ?_⟩
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
  obtain ⟨a, b, c⟩ := h3 z hz
  refine ⟨?_, fun i => by rw [Pi.neg_apply, abs_neg]; exact b i,
    fun i hi => by rw [Pi.neg_apply, c i hi, neg_zero]⟩
  rw [← a]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.neg_apply, neg_mul_neg]

theorem cert_convex {N : ℕ} (p : ℕ) (ε : Fin (N + 1) → ℝ) : Convex ℝ {y | Cert p ε y} := by
  rintro y ⟨a, b, c⟩ z ⟨a', b', c'⟩ s t hs ht hst
  refine ⟨?_, fun i => ?_, fun i hi => ?_⟩
  · have h : ∀ i, ε i * (s • y + t • z) i = s * (ε i * y i) + t * (ε i * z i) := fun i => by
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    simp only [h]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, a, a', mul_one, mul_one, hst]
  · rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    obtain ⟨h1, h2⟩ := abs_le.1 (b i)
    obtain ⟨h3, h4⟩ := abs_le.1 (b' i)
    refine abs_le.2 ⟨?_, ?_⟩
    · nlinarith
    · nlinarith
  · rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, c i hi, c' i hi, smul_zero, smul_zero, add_zero]

/-- Bounded, and away from zero. -/
def Shell {N : ℕ} (y : Fin (N + 1) → ℝ) : Prop := (∀ i, |y i| ≤ 1) ∧ 1 ≤ ∑ i, |y i|

theorem cert_shell {N : ℕ} {p : ℕ} {ε y : Fin (N + 1) → ℝ} (hε : ∀ i, |ε i| ≤ 1)
    (h : Cert p ε y) : Shell y := by
  refine ⟨h.2.1, ?_⟩
  rw [← h.1]
  refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hε i)

theorem shell_ne {N : ℕ} {y : Fin (N + 1) → ℝ} (h : Shell y) : y ≠ 0 := by
  rintro rfl
  have h1 := h.2
  simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero] at h1
  linarith

theorem shell_norm {N : ℕ} {y : Fin (N + 1) → ℝ} (h : Shell y) : ‖y‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 h.1

theorem shell_closed {N : ℕ} : IsClosed {y : Fin (N + 1) → ℝ | Shell y} := by
  have h1 : IsClosed {y : Fin (N + 1) → ℝ | ∀ i, |y i| ≤ 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (continuous_apply i).abs continuous_const
  have h2 : IsClosed {y : Fin (N + 1) → ℝ | 1 ≤ ∑ i, |y i|} :=
    isClosed_le continuous_const (continuous_finsetSum _ fun i _ => (continuous_apply i).abs)
  exact h1.inter h2

/-! ## 3. The cells of the product -/

abbrev Pt (n m : ℕ) := (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ)

def org (n m p q : ℕ) : Pt n m := (ev n p, ev m q)

def neg1 (n m : ℕ) : Pt n m →ₗ[ℝ] Pt n m :=
  (-LinearMap.fst ℝ _ _).prod (LinearMap.snd ℝ _ _)

def neg2 (n m : ℕ) : Pt n m →ₗ[ℝ] Pt n m :=
  (LinearMap.fst ℝ _ _).prod (-LinearMap.snd ℝ _ _)

theorem neg1_apply {n m : ℕ} (v : Pt n m) : neg1 n m v = (-v.1, v.2) := rfl

theorem neg2_apply {n m : ℕ} (v : Pt n m) : neg2 n m v = (v.1, -v.2) := rfl

def Two {n m : ℕ} (v : Pt n m) : Prop := Shell v.1 ∧ Shell v.2

/-- The lists of the cells. -/
def Lists (n m p q : ℕ) (t : List (Pt n m)) : Prop := p ≤ n + 1 → q ≤ m + 1 →
  t.length ≤ p + q ∧ Good1 p (t.map Prod.fst) ∧ Good1 q (t.map Prod.snd)

theorem two_near {n m : ℕ} (s : List (Pt n m)) (h : ∀ v ∈ s, Two v) : Near 2 s := by
  intro v hv w hw
  have h1 : ∀ v ∈ s, ‖v‖ ≤ 1 := fun v hv =>
    max_le (shell_norm (h v hv).1) (shell_norm (h v hv).2)
  have h2 := norm_sub_le v w
  linarith [h1 v hv, h1 w hw]

theorem lists_supp (n m r : ℕ) (p q : ℕ) (hp : p ≤ n + 1) (hq : q ≤ m + 1) (φ ψ : Co (Pt n m))
    (h : ∀ t, (∀ v ∈ t, Two v) →
      Near ((1 - ((n + m + 2 : ℕ) : ℝ)⁻¹) ^ r * 2) t → φ t = ψ t) :
    chain (org n m) (neg1 n m) (neg2 n m) p q (sdr mean r φ) =
      chain (org n m) (neg1 n m) (neg2 n m) p q (sdr mean r ψ) := by
  have f1 : ∀ t : List (Pt n m), (t.map (neg1 n m)).map Prod.fst =
      (t.map Prod.fst).map fun y => -y := fun t => by rw [List.map_map, List.map_map]; rfl
  have f2 : ∀ t : List (Pt n m), (t.map (neg1 n m)).map Prod.snd = t.map Prod.snd := fun t => by
    rw [List.map_map]; rfl
  have f3 : ∀ t : List (Pt n m), (t.map (neg2 n m)).map Prod.snd =
      (t.map Prod.snd).map fun y => -y := fun t => by rw [List.map_map, List.map_map]; rfl
  have f4 : ∀ t : List (Pt n m), (t.map (neg2 n m)).map Prod.fst = t.map Prod.fst := fun t => by
    rw [List.map_map]; rfl
  refine chain_congr (org n m) (neg1 n m) (neg2 n m) (Lists n m) ?_ ?_ ?_ _ p q rfl _ _
    fun t ht => ?_
  · exact fun _ _ => ⟨by simp, good_base, good_base⟩
  · intro p q t ht
    constructor
    · intro hp hq
      obtain ⟨a, b, c⟩ := ht (by omega) hq
      refine ⟨by rw [List.length_cons]; omega, ?_, ?_⟩
      · exact (good_next p (by omega) _ b).1
      · exact good_same q (by omega) _ c
    · intro hp hq
      obtain ⟨a, b, c⟩ := ht (by omega) hq
      refine ⟨by rw [List.length_cons, List.length_map]; omega, ?_, ?_⟩
      · rw [List.map_cons, f1]
        exact (good_next p (by omega) _ b).2
      · rw [List.map_cons, f2]
        exact good_same q (by omega) _ c
  · intro p q t ht
    constructor
    · intro hp hq
      obtain ⟨a, b, c⟩ := ht hp (by omega)
      refine ⟨by rw [List.length_cons]; omega, ?_, ?_⟩
      · exact good_same p (by omega) _ b
      · exact (good_next q (by omega) _ c).1
    · intro hp hq
      obtain ⟨a, b, c⟩ := ht hp (by omega)
      refine ⟨by rw [List.length_cons, List.length_map]; omega, ?_, ?_⟩
      · rw [List.map_cons, f4]
        exact good_same p (by omega) _ b
      · rw [List.map_cons, f3]
        exact (good_next q (by omega) _ c).2
  · obtain ⟨a, ⟨ε, e1, -, e3⟩, ⟨η, g1, -, g3⟩⟩ := ht hp hq
    have hK : Convex ℝ ({y | Cert p ε y} ×ˢ {y | Cert q η y} : Set (Pt n m)) :=
      (cert_convex p ε).prod (cert_convex q η)
    have hT : ∀ v ∈ ({y | Cert p ε y} ×ˢ {y | Cert q η y} : Set (Pt n m)), Two v :=
      fun v hv => ⟨cert_shell e1 hv.1, cert_shell g1 hv.2⟩
    have htK : ∀ v ∈ t, v ∈ ({y | Cert p ε y} ×ˢ {y | Cert q η y} : Set (Pt n m)) :=
      fun v hv => ⟨e3 _ (List.mem_map_of_mem hv), g3 _ (List.mem_map_of_mem hv)⟩
    exact sdr_supp (n + m + 2) _ hK r 2 zero_le_two φ ψ t (by omega) htK
      (two_near t fun v hv => hT v (htK v hv)) fun u hu hud => h u (fun v hv => hT v (hu v hv)) hud

theorem cells (n m : ℕ) :
    Cells (org n m) (neg1 n m) (neg2 n m) mean {v : Pt n m | Two v} n m where
  hα v := by rw [neg1_apply, neg1_apply, neg_neg]
  hβ v := by rw [neg2_apply, neg2_apply, neg_neg]
  hαβ v := rfl
  bα s := mean_map _ s
  bβ s := mean_map _ s
  supp r p q hp hq φ ψ h := lists_supp n m r p q hp hq φ ψ fun t ht _ => h t ht

/-! ## 4. Signs -/

theorem exists_tau (N : ℕ) : ∃ τ : (Fin N → ℝ) → ZMod 2, ∀ w, w ≠ 0 → τ (-w) = τ w + 1 := by
  classical
  obtain ⟨Q, hQ⟩ : ∃ Q : (Fin N → ℝ) → Prop, ∀ w, Q w ↔ ∃ i, 0 < w i ∧ ∀ j < i, w j = 0 :=
    ⟨_, fun _ => Iff.rfl⟩
  have key : ∀ (w : Fin N → ℝ) (i : Fin N), 0 < w i → (∀ j < i, w j = 0) → Q w ∧ ¬ Q (-w) := by
    intro w i hi hj
    refine ⟨(hQ w).2 ⟨i, hi, hj⟩, fun h => ?_⟩
    obtain ⟨l, hl, hlj⟩ := (hQ _).1 h
    rw [Pi.neg_apply] at hl
    rcases lt_trichotomy l i with h1 | h1 | h1
    · rw [hj l h1] at hl
      linarith
    · rw [h1] at hl
      linarith
    · have h2 := hlj i h1
      rw [Pi.neg_apply] at h2
      linarith
  refine ⟨fun w => if Q w then 0 else 1, fun w hw => ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hw
  obtain ⟨i, hi, hmin⟩ := (wellFounded_lt (α := Fin N)).has_min {i | w i ≠ 0} ⟨i₀, hi₀⟩
  have hj : ∀ j < i, w j = 0 := fun j hj => by
    by_contra h
    exact hmin j h hj
  beta_reduce
  rcases lt_or_gt_of_ne hi with h | h
  · obtain ⟨h1, h2⟩ := key (-w) i (by rw [Pi.neg_apply]; linarith) fun j hji => by
      rw [Pi.neg_apply, hj j hji, neg_zero]
    rw [neg_neg] at h2
    rw [if_pos h1, if_neg h2]
    rfl
  · obtain ⟨h1, h2⟩ := key w i h hj
    rw [if_pos h1, if_neg h2]
    rfl

/-- The sign of `f`, with `τ` where `f` vanishes. -/
def sg {P : Type*} (f : P → ℝ) (τ : P → ZMod 2) (v : P) : ZMod 2 :=
  if 0 < f v then 0 else if f v < 0 then 1 else τ v

theorem sg_same {P : Type*} (f : P → ℝ) (τ : P → ZMod 2) (v w : P) (h : f w = f v)
    (hτ : τ w = τ v) : sg f τ w = sg f τ v := by
  unfold sg
  rw [h, hτ]

theorem sg_neg {P : Type*} (f : P → ℝ) (τ : P → ZMod 2) (v w : P) (h : f w = -f v)
    (hτ : τ w = τ v + 1) : sg f τ w = sg f τ v + 1 := by
  unfold sg
  rw [h, hτ]
  rcases lt_trichotomy (f v) 0 with h1 | h1 | h1
  · rw [if_pos (by linarith), if_neg (by linarith), if_pos h1]
    rfl
  · rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
  · rw [if_neg (by linarith), if_pos (by linarith), if_pos h1]
    rfl

theorem sg_change {P : Type*} (f : P → ℝ) (τ : P → ZMod 2) (v w : P) (h : sg f τ v ≠ sg f τ w) :
    f v * f w ≤ 0 := by
  by_contra hcon
  apply h
  unfold sg
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos (not_le.1 hcon) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos h1, if_pos h2]
  · rw [if_neg h1.not_gt, if_pos h1, if_neg h2.not_gt, if_pos h2]

/-! ## 5. The theorem -/

/-- **Two-sphere theorem.** -/
theorem two_sphere (n m : ℕ) (F : Fin m → Pt n m → ℝ) (G : Fin n → Pt n m → ℝ)
    (hF : ∀ i, Continuous (F i)) (hG : ∀ j, Continuous (G j))
    (hF1 : ∀ i y w, F i (-y, w) = F i (y, w)) (hF2 : ∀ i y w, F i (y, -w) = -F i (y, w))
    (hG1 : ∀ j y w, G j (-y, w) = -G j (y, w)) (hG2 : ∀ j y w, G j (y, -w) = G j (y, w)) :
    ∃ y w, y ≠ 0 ∧ w ≠ 0 ∧ (∀ i, F i (y, w) = 0) ∧ ∀ j, G j (y, w) = 0 := by
  obtain ⟨τ, hτ⟩ := exists_tau (n + 1)
  obtain ⟨σ, hσ⟩ := exists_tau (m + 1)
  obtain ⟨S, hS⟩ : ∃ S : Set (Pt n m → ℝ), S = Set.range F ∪ Set.range G := ⟨_, rfl⟩
  have hSc : ∀ f ∈ S, Continuous f := by
    rw [hS]
    rintro f (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact hF i
    · exact hG j
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 1 - ((n + m + 2 : ℕ) : ℝ)⁻¹ := ⟨_, rfl⟩
  obtain ⟨hρ0, hρ1⟩ := ratio_bounds (n + m + 2) (by omega)
  rw [← hρ] at hρ0 hρ1
  have step : ∀ r : ℕ, ∃ v : Pt n m, Two v ∧ ∀ f ∈ S, ∃ a b : Pt n m,
      ‖a - v‖ ≤ ρ ^ r * 2 ∧ ‖b - v‖ ≤ ρ ^ r * 2 ∧ f a * f b ≤ 0 := by
    intro r
    by_contra hcon
    push Not at hcon
    obtain ⟨L1, hL1⟩ : ∃ L, L = List.ofFn fun i => sg (F i) fun v => σ v.2 := ⟨_, rfl⟩
    obtain ⟨L2, hL2⟩ : ∃ L, L = List.ofFn fun j => sg (G j) fun v => τ v.1 := ⟨_, rfl⟩
    have l1 : L1.length = m := by rw [hL1, List.length_ofFn]
    have l2 : L2.length = n := by rw [hL2, List.length_ofFn]
    have h1 := chain_cup (cells n m) r L1 L2 (fun s hs v hv => by
        rw [hL1, List.mem_ofFn'] at hs
        obtain ⟨i, rfl⟩ := hs
        exact ⟨sg_same _ _ _ _ (hF1 i v.1 v.2) rfl,
          sg_neg _ _ _ _ (hF2 i v.1 v.2) (hσ _ (shell_ne hv.2))⟩) (fun s hs v hv => by
        rw [hL2, List.mem_ofFn'] at hs
        obtain ⟨j, rfl⟩ := hs
        exact ⟨sg_neg _ _ _ _ (hG1 j v.1 v.2) (hτ _ (shell_ne hv.1)),
          sg_same _ _ _ _ (hG2 j v.1 v.2) rfl⟩) l2.le l1.le
    have h2 := lists_supp n m r (L2.length + 1) (L1.length + 1) (by omega) (by omega)
      (cup (L1 ++ L2)) (fun t => 0 * cup (L1 ++ L2) t) fun t ht htd => by
        rw [zero_mul]
        by_contra h3
        have h4 := cup_change _ t h3
        rcases t with _ | ⟨v, t⟩
        · exact h3 (cup_nil _)
        obtain ⟨f, hf, h5⟩ := hcon v (ht v List.mem_cons_self)
        have h6 : ∃ s ∈ L1 ++ L2, ∃ κ, s = sg f κ := by
          rw [hS] at hf
          rcases hf with ⟨i, rfl⟩ | ⟨j, rfl⟩
          · refine ⟨sg (F i) fun v => σ v.2, List.mem_append_left _ ?_, _, rfl⟩
            rw [hL1, List.mem_ofFn']
            exact ⟨i, rfl⟩
          · refine ⟨sg (G j) fun v => τ v.1, List.mem_append_right _ ?_, _, rfl⟩
            rw [hL2, List.mem_ofFn']
            exact ⟨j, rfl⟩
        obtain ⟨s, hs, κ, rfl⟩ := h6
        obtain ⟨a, ha, b, hb, hab⟩ := h4 _ hs
        rw [← hρ] at htd
        exact absurd (sg_change f κ a b hab) (not_le.2
          (h5 a b (htd a ha v List.mem_cons_self) (htd b hb v List.mem_cons_self)))
    rw [h1, chain_null] at h2
    exact one_ne_zero h2
  choose v hv hv2 using step
  have hcl : IsClosed {v : Pt n m | Two v} :=
    (shell_closed.preimage continuous_fst).inter (shell_closed.preimage continuous_snd)
  have hK : IsCompact {v : Pt n m | Two v} :=
    Metric.isCompact_of_isClosed_isBounded hcl
      ((Metric.isBounded_closedBall (x := (0 : Pt n m)) (r := 1)).subset fun v hv => by
        rw [mem_closedBall_zero_iff]
        exact max_le (shell_norm hv.1) (shell_norm hv.2))
  obtain ⟨z, hz, θ, hθ, hlim⟩ := hK.tendsto_subseq hv
  have hsmall : Filter.Tendsto (fun r => ρ ^ θ r * 2) Filter.atTop (nhds 0) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp hθ.tendsto_atTop).mul_const 2
    rwa [zero_mul] at h
  have hzero : ∀ f ∈ S, f z = 0 := by
    intro f hf
    choose a b ha hb hab using fun r => hv2 r f hf
    have lim : ∀ a : ℕ → Pt n m, (∀ r, ‖a r - v r‖ ≤ ρ ^ r * 2) →
        Filter.Tendsto (fun r => f (a (θ r))) Filter.atTop (nhds (f z)) := by
      intro a ha
      have h1 : Filter.Tendsto (fun r => a (θ r) - v (θ r)) Filter.atTop (nhds 0) :=
        squeeze_zero_norm (fun r => ha (θ r)) hsmall
      have h2 : Filter.Tendsto (fun r => a (θ r) - v (θ r) + v (θ r)) Filter.atTop
          (nhds (0 + z)) := h1.add hlim
      simp only [sub_add_cancel, zero_add] at h2
      exact ((hSc f hf).tendsto z).comp h2
    have h3 : f z * f z ≤ 0 :=
      le_of_tendsto' ((lim a ha).mul (lim b hb)) fun r => hab (θ r)
    exact mul_self_eq_zero.1 (le_antisymm h3 (mul_self_nonneg _))
  refine ⟨z.1, z.2, shell_ne hz.1, shell_ne hz.2, fun i => hzero _ ?_, fun j => hzero _ ?_⟩
  · rw [hS]
    exact Or.inl ⟨i, rfl⟩
  · rw [hS]
    exact Or.inr ⟨j, rfl⟩

/-! ## 6. The form for complex equations -/

theorem exists_embed {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (n : ℕ)
    (h : n ≤ Module.finrank ℝ V) : ∃ e : (Fin n → ℝ) →ₗ[ℝ] V, Function.Injective e := by
  have h1 := (Module.finBasis ℝ V).linearIndependent.comp _ (Fin.castLE_injective h)
  exact ⟨_, linearIndependent_iff_injective_fintypeLinearCombination.1 h1⟩

/-- Common zeros of complex-valued functions on a product of two real spaces, both variables not
zero, when each space has more real dimensions than there are real equations odd in it. -/
theorem two_proj {V W I J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [Fintype I] [Fintype J] (F : I → V × W → ℂ) (G : J → V × W → ℂ)
    (hF : ∀ i, Continuous (F i)) (hG : ∀ j, Continuous (G j))
    (hF1 : ∀ i y w, F i (-y, w) = F i (y, w)) (hF2 : ∀ i y w, F i (y, -w) = -F i (y, w))
    (hG1 : ∀ j y w, G j (-y, w) = -G j (y, w)) (hG2 : ∀ j y w, G j (y, -w) = G j (y, w))
    (hI : 2 * Fintype.card I < Module.finrank ℝ W)
    (hJ : 2 * Fintype.card J < Module.finrank ℝ V) :
    ∃ y w, y ≠ 0 ∧ w ≠ 0 ∧ (∀ i, F i (y, w) = 0) ∧ ∀ j, G j (y, w) = 0 := by
  obtain ⟨e, he⟩ := exists_embed (V := V) (2 * Fintype.card J + 1) hJ
  obtain ⟨g, hg⟩ := exists_embed (V := W) (2 * Fintype.card I + 1) hI
  have hec : Continuous e := e.continuous_of_finiteDimensional
  have hgc : Continuous g := g.continuous_of_finiteDimensional
  have eI : Bool × I ≃ Fin (2 * Fintype.card I) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_bool])
  have eJ : Bool × J ≃ Fin (2 * Fintype.card J) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_bool])
  obtain ⟨pr, hpr⟩ : ∃ pr : Bool → ℂ → ℝ, pr = fun b z => if b then z.re else z.im := ⟨_, rfl⟩
  have hprc : ∀ b, Continuous (pr b) := by
    rw [hpr]
    rintro (_ | _)
    · exact Complex.continuous_im
    · exact Complex.continuous_re
  have hprn : ∀ b z, pr b (-z) = -pr b z := by
    rw [hpr]
    rintro (_ | _) z
    · exact Complex.neg_im z
    · exact Complex.neg_re z
  have hpr0 : ∀ z, (∀ b, pr b z = 0) → z = 0 := by
    rw [hpr]
    exact fun z h => Complex.ext (h true) (h false)
  have hpair : Continuous fun v : Pt (2 * Fintype.card J) (2 * Fintype.card I) =>
      (e v.1, g v.2) :=
    (hec.comp continuous_fst).prodMk (hgc.comp continuous_snd)
  obtain ⟨y, w, hy, hw, h1, h2⟩ := two_sphere (2 * Fintype.card J) (2 * Fintype.card I)
    (fun i v => pr (eI.symm i).1 (F (eI.symm i).2 (e v.1, g v.2)))
    (fun j v => pr (eJ.symm j).1 (G (eJ.symm j).2 (e v.1, g v.2)))
    (fun i => (hprc _).comp ((hF _).comp hpair)) (fun j => (hprc _).comp ((hG _).comp hpair))
    (fun i y w => by beta_reduce; rw [map_neg, hF1])
    (fun i y w => by beta_reduce; rw [map_neg, hF2, hprn])
    (fun i y w => by beta_reduce; rw [map_neg, hG1, hprn])
    (fun i y w => by beta_reduce; rw [map_neg, hG2])
  refine ⟨e y, g w, fun h => hy (he (h.trans (map_zero e).symm)),
    fun h => hw (hg (h.trans (map_zero g).symm)), fun i => hpr0 _ fun b => ?_,
    fun j => hpr0 _ fun b => ?_⟩
  · have h := h1 (eI (b, i))
    beta_reduce at h
    rwa [Equiv.symm_apply_apply] at h
  · have h := h2 (eJ (b, j))
    beta_reduce at h
    rwa [Equiv.symm_apply_apply] at h

end

end OMA.S_g_knyazev_argentati_sine.Endpoint.Three

#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.two_sphere
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.two_proj
