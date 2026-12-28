import BLOCK.Key
import BLOCK.Map
/-! Section 2: near a solution, the range of `f` is what that solution sees. -/
namespace BLOCK
open Matrix Topology Filter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The set of zero coordinates. -/
noncomputable def zeros (x : ι → ℝ) : Finset ι := Finset.univ.filter fun i => x i = 0
omit [DecidableEq ι] in
lemma mem_zeros {x : ι → ℝ} {i : ι} : i ∈ zeros x ↔ x i = 0 := by simp [zeros]

/-- `x` is nonnegative with zero set `ν`. -/
structure Base (x : ι → ℝ) (ν : Finset ι) : Prop where
  on : ∀ i ∈ ν, x i = 0
  off : ∀ i ∉ ν, 0 < x i

omit [Fintype ι] [DecidableEq ι] in
lemma Base.nonneg {x : ι → ℝ} {ν : Finset ι} (h : Base x ν) : 0 ≤ x := fun i => by
  by_cases hi : i ∈ ν
  · exact (h.on i hi).ge
  · exact (h.off i hi).le

omit [Fintype ι] [DecidableEq ι] in
lemma Base.res {x : ι → ℝ} {ν : Finset ι} (h : Base x ν) : res ν x = 0 := by
  ext i; exact h.on i i.2

/-- Being positive off `ν`. -/
def Pos (ν : Finset ι) : Set (ι → ℝ) := {x | ∀ i ∉ ν, 0 < x i}

omit [DecidableEq ι] in
lemma isOpen_Pos (ν : Finset ι) : IsOpen (Pos ν : Set (ι → ℝ)) := by
  have : (Pos ν : Set (ι → ℝ)) = ⋂ i, {x | i ∉ ν → 0 < x i} := by ext x; simp [Pos]
  rw [this]
  refine isOpen_iInter_of_finite fun i => ?_
  by_cases h : i ∈ ν
  · simp [h]
  · simpa [h] using isOpen_lt continuous_const (continuous_apply i)

lemma continuous_lift (A : Matrix ι ι ℝ) (ν : Finset ι) :
    Continuous fun t : (ν → ℝ) × (ι → ℝ) => lift A ν t.1 t.2 := by
  refine continuous_pi fun i => ?_
  by_cases h : i ∈ ν
  · simp only [lift, h, dite_true]; fun_prop
  · simp only [lift, h, dite_false, ng]; fun_prop

omit [DecidableEq ι] in
lemma continuous_res (ν : Finset ι) : Continuous (res ν : (ι → ℝ) → ν → ℝ) :=
  continuous_pi fun i => continuous_apply _

omit [DecidableEq ι] in
lemma norm_res_le (ν : Finset ι) (x : ι → ℝ) : ‖res ν x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm x i

lemma near_lift {A : Matrix ι ι ℝ} {ν : Finset ι} (hL : Nondegenerate (blk A ν ν)) {x : ι → ℝ}
    (hx : Base x ν) {N : Set (ι → ℝ)} (hN : N ∈ 𝓝 x) :
    ∀ᶠ p in 𝓝 x, ∀ u, f (blk A ν ν) u = res ν p → lift A ν u p ∈ N := by
  obtain ⟨C1, h1, hC1⟩ := f_bound hL
  obtain ⟨C2, h2, hC2⟩ := lift_dist A ν
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hN
  have hD : 0 < C2 * (C1 + 1) + 1 := by positivity
  filter_upwards [Metric.ball_mem_nhds x (div_pos hε hD)] with p hp u hu
  apply hb
  rw [Metric.mem_ball, dist_eq_norm] at *
  have e : lift A ν (0 : ν → ℝ) x = x := by
    have := f_off A ν x hx.off
    rwa [f_nonneg A x hx.nonneg, hx.res] at this
  have e2 : ‖res ν p‖ ≤ ‖p - x‖ := by
    have : res ν p = res ν (p - x) := by
      ext i; simp [res, hx.on i i.2]
    rw [this]; exact norm_res_le _ _
  have e3 := hC2 u 0 p x
  rw [e, sub_zero] at e3
  have e4 := hC1 u
  rw [hu] at e4
  have e5 : ‖u‖ ≤ C1 * ‖p - x‖ := e4.trans (mul_le_mul_of_nonneg_left e2 h1)
  rw [lt_div_iff₀ hD] at hp
  have e6 : C2 * (‖u‖ + ‖p - x‖) ≤ C2 * (C1 * ‖p - x‖ + ‖p - x‖) :=
    mul_le_mul_of_nonneg_left (by linarith) h2
  nlinarith [norm_nonneg (p - x)]

lemma Op_of_K {A : Matrix ι ι ℝ} {ν : Finset ι} (hL : Nondegenerate (blk A ν ν)) {x : ι → ℝ}
    (hx : Base x ν) (hK : ∀ q, q ∈ K (blk A ν ν)) : Op A x := by
  intro s hs
  rw [f_nonneg A x hx.nonneg]
  have hN : (f A) ⁻¹' s ∩ Pos ν ∈ 𝓝 x := inter_mem hs ((isOpen_Pos ν).mem_nhds hx.off)
  filter_upwards [near_lift hL hx hN] with p hp
  have := hK (res ν p)
  rw [K_eq] at this
  obtain ⟨u, hu⟩ := this
  obtain ⟨a, b⟩ := hp u hu
  have := f_lift A ν u p hu b
  rw [Set.mem_preimage, this] at a
  exact a

/-- If `f` is open at a point positive off `ν`, nearby values restrict into `K(A_νν)`. -/
lemma G_nhds {A : Matrix ι ι ℝ} {ν : Finset ι} {y : ι → ℝ} (hy : y ∈ Pos ν) (hO : Op A y) :
    {p | res ν p ∈ K (blk A ν ν)} ∈ 𝓝 (f A y) := by
  apply hO
  rw [Filter.mem_map]
  filter_upwards [(isOpen_Pos ν).mem_nhds hy] with Y hY
  change res ν (f A Y) ∈ K (blk A ν ν)
  rw [K_eq]
  exact ⟨_, f_res A ν Y fun i h => (hY i h).le⟩

/-- Lemma 1' in algebraic form. -/
lemma noFold {A : Matrix ι ι ℝ} (hA : B0 A) {x x' : ι → ℝ} (hx : 0 ≤ x) {i : ι} (hi : x i = 0)
    (hx' : x' i ≠ 0) (h : f A x' = x) : 0 < A i i := by
  rcases lt_or_gt_of_ne (hA.1.diag i) with hn | hp
  swap; · exact hp
  exfalso
  have hw : ∀ j, (A *ᵥ ng x') j = ps x' j - x j := by
    intro j; have := congrFun h j; simp only [f, Pi.sub_apply] at this; linarith
  have hz : 0 ≤ ng x' := fun j => le_max_right _ _
  have hj : ∀ j, 0 < ng x' j → (A *ᵥ ng x') j ≤ 0 := by
    intro j hj
    have : ps x' j = 0 := by
      simp only [ng, ps] at hj ⊢
      apply max_eq_right
      by_contra hc
      push Not at hc
      rw [max_eq_right (by linarith)] at hj
      exact lt_irrefl _ hj
    rw [hw, this]; have := hx j; simp at this ⊢; exact this
  rcases lt_or_gt_of_ne hx' with h1 | h1
  · have hzi : 0 < ng x' i := by simp only [ng]; rw [max_eq_left (by linarith)]; linarith
    have hwi : (A *ᵥ ng x') i = 0 := by
      rw [hw, hi, ps, max_eq_right h1.le, sub_zero]
    have hs := ppt_sw A {i} (hA.1 _) (ng x')
    have := key _ (hA.ppt {i}) i (by rw [ppt_single A i hn.ne]; simpa [piv] using hn)
      (sw {i} (A *ᵥ ng x') (ng x')) ?_ ?_ ?_
    · rw [hs, sw_mem (by simp)] at this; linarith
    · intro j
      by_cases hji : j = i
      · subst hji; rw [sw_mem (by simp), hwi]; exact le_refl _
      · rw [sw_not (by simpa using hji)]; exact hz j
    · rw [sw_mem (by simp), hwi]
    · intro j hj'
      by_cases hji : j = i
      · subst hji; rw [sw_mem (by simp), hwi] at hj'; exact (lt_irrefl _ hj').elim
      · rw [sw_not (by simpa using hji)] at hj'
        rw [hs, sw_not (by simpa using hji)]; exact hj j hj'
  · have hzi : ng x' i = 0 := by simp only [ng]; exact max_eq_right (by linarith)
    have := key A hA i hn (ng x') hz hzi hj
    rw [hw, hi, ps, max_eq_left h1.le] at this
    linarith

lemma K_single {ν : Finset ι} (hν : ν.card = 1) (A : Matrix ι ι ℝ) (h : ∀ i ∈ ν, 0 < A i i)
    (q : ν → ℝ) : q ∈ K (blk A ν ν) := by
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hν
  have ha := h i (by simp)
  rw [K_eq]
  let i' : ({i} : Finset ι) := ⟨i, by simp⟩
  have all : ∀ k : ({i} : Finset ι), k = i' := fun k => Subtype.ext (Finset.mem_singleton.1 k.2)
  rcases le_total 0 (q i') with h0 | h0
  · exact ⟨q, f_nonneg _ q fun k => by rw [all k]; exact h0⟩
  · refine ⟨fun _ => q i' / A i i, ?_⟩
    ext k
    rw [all k]
    have hd : q i' / A i i ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 ha.le
    have : ∀ v : ({i} : Finset ι) → ℝ, (blk A {i} {i} *ᵥ v) i' = A i i * v i' := by
      intro v
      rw [mulVec, dotProduct, Finset.sum_eq_single i']
      · rfl
      · intro b _ hb; exact (hb (all b)).elim
      · intro hb; exact (hb (Finset.mem_univ _)).elim
    simp only [f, Pi.sub_apply, this, ps, ng]
    rw [max_eq_right hd, max_eq_left (by linarith)]
    field_simp
    try ring

lemma K_cone {A : Matrix ι ι ℝ} {q : ι → ℝ} (hq : q ∈ K A) {c : ℝ} (hc : 0 ≤ c) : c • q ∈ K A := by
  rw [K_eq] at *; obtain ⟨x, rfl⟩ := hq; exact ⟨c • x, f_smul A c hc x⟩

lemma f_eq_flip {A : Matrix ι ι ℝ} (hA : Nondegenerate A) (γ : Finset ι) {x y : ι → ℝ} :
    f A x = f A y ↔ f (ppt A γ) (flip γ x) = f (ppt A γ) (flip γ y) := by
  rw [← f_flip A γ (hA γ) x, ← f_flip A γ (hA γ) y]
  constructor
  · intro h
    have hu : IsUnit (Cm γ A).det := isUnit_iff_ne_zero.2 (det_Cm hA γ)
    have := congrArg ((Cm γ A)⁻¹ *ᵥ ·) h
    simpa [mulVec_mulVec, nonsing_inv_mul _ hu] using this
  · intro h; rw [h]

lemma flip_base (x : ι → ℝ) : Base (flip (neg x) x) (zeros x) where
  on i hi := by
    have := mem_zeros.1 hi
    simp [flip, this]
  off i hi := by
    have h0 : x i ≠ 0 := fun h => hi (mem_zeros.2 h)
    by_cases h : i ∈ neg x
    · have := mem_neg.1 h; simp only [flip, h, ite_true]; linarith
    · have h' : ¬ x i < 0 := fun h1 => h (mem_neg.2 h1)
      simp only [flip, h, ite_false]
      exact lt_of_le_of_ne (not_lt.1 h') (Ne.symm h0)

omit [Fintype ι] in
lemma flip_ne {γ : Finset ι} {x : ι → ℝ} {i : ι} (h : x i ≠ 0) : flip γ x i ≠ 0 := by
  by_cases hi : i ∈ γ <;> simp [flip, hi, h]

lemma nz_nhds {x : ι → ℝ} (h : ∀ i, x i ≠ 0) : {y : ι → ℝ | ∀ i, y i ≠ 0} ∈ 𝓝 x := by
  have : {y : ι → ℝ | ∀ i, y i ≠ 0} = ⋂ i, {y | y i ≠ 0} := by ext; simp
  rw [this]
  exact (isOpen_iInter_of_finite fun i => isOpen_ne_fun (continuous_apply i) continuous_const).mem_nhds
    (by simpa using h)

/-- If the value `f x` is also the value at a point of an open orthant, `f` is open at `x`. -/
theorem op_of_regular : ∀ (n : ℕ) (A : Matrix ι ι ℝ), B0 A → ∀ x : ι → ℝ, (zeros x).card = n →
    (∃ x', (∀ i, x' i ≠ 0) ∧ f A x' = f A x) → Op A x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A0 hA0 x0 hn ⟨x0', h0', hf0⟩
  apply Op_of_ppt hA0.1 (neg x0)
  set A := ppt A0 (neg x0)
  have hA : B0 A := hA0.ppt _
  set x := flip (neg x0) x0
  set ν := zeros x0
  have hx : Base x ν := flip_base x0
  set x' := flip (neg x0) x0'
  have h' : ∀ i, x' i ≠ 0 := fun i => flip_ne (h0' i)
  have hf : f A x' = x := by
    rw [(f_eq_flip hA0.1 (neg x0)).1 hf0]; exact f_nonneg A x hx.nonneg
  have hL : B0 (blk A ν ν) := hA.blk ν
  refine Op_of_K hL.1 hx ?_
  rcases Nat.lt_or_ge 1 ν.card with h2 | h2
  swap
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h2 with h | h
    · intro q
      rw [Finset.card_eq_zero] at h
      have : IsEmpty ν := by rw [h]; infer_instance
      rw [K_eq]; exact ⟨0, Subsingleton.elim _ _⟩
    · exact K_single h A fun i hi => noFold hA hx.nonneg (hx.on i hi) (h' i) hf
  -- `|ν| ≥ 2`
  have hR : {p | ∃ y, (∀ i, y i ≠ 0) ∧ f A y = p} ∈ 𝓝 x := by
    have hz : (zeros x').card = 0 := by
      rw [Finset.card_eq_zero]; ext i; simp [mem_zeros, h' i]
    have hO : Op A x' := ih 0 (by omega) A hA x' hz ⟨x', h', rfl⟩
    rw [← hf]
    apply hO
    rw [Filter.mem_map]
    filter_upwards [nz_nhds h'] with y hy using ⟨y, hy, rfl⟩
  have hint : ∀ c ∈ K (blk A ν ν), c ≠ 0 → K (blk A ν ν) ∈ 𝓝 c := by
    intro c hc hc0
    have hc' := hc
    rw [K_eq] at hc'
    obtain ⟨u, hu⟩ := hc'
    have hu0 : ∃ j, u j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hc0; rw [← hu, show u = 0 from funext hcon, f_zero]
    obtain ⟨j, hj⟩ := hu0
    let P : (ν → ℝ) → ι → ℝ := fun c i => if h : i ∈ ν then c ⟨i, h⟩ else x i
    have hPc : Continuous P := by
      refine continuous_pi fun i => ?_
      by_cases h : i ∈ ν
      · simp only [P, h, dite_true]; fun_prop
      · simp only [P, h, dite_false]; fun_prop
    have hPr : ∀ c, res ν (P c) = c := fun c => by ext i; simp [P, res, i.2]
    have hP0 : P 0 = x := by
      ext i; by_cases h : i ∈ ν
      · simp [P, h, hx.on i h]
      · simp [P, h]
    have hlim : Tendsto (fun ε : ℝ => P (ε • c)) (𝓝[>] 0) (𝓝 x) := by
      have : Continuous fun ε : ℝ => P (ε • c) := hPc.comp (by fun_prop)
      have := this.tendsto 0
      rw [zero_smul, hP0] at this
      exact this.mono_left nhdsWithin_le_nhds
    have ev := (hlim.eventually (near_lift hL.1 hx ((isOpen_Pos ν).mem_nhds hx.off))).and
      ((hlim.eventually hR).and self_mem_nhdsWithin)
    obtain ⟨ε, h1, h3, hε⟩ := ev.exists
    have hε : 0 < ε := hε
    have hfu : f (blk A ν ν) (ε • u) = res ν (P (ε • c)) := by
      rw [hPr, f_smul _ _ hε.le, hu]
    have hpos := h1 _ hfu
    have hfX := f_lift A ν _ _ hfu hpos
    set X := lift A ν (ε • u) (P (ε • c)) with hX
    have hOX : Op A X := by
      refine ih (zeros X).card ?_ A hA X rfl ?_
      · rw [← hn]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨j, j.2, ?_⟩
          rw [mem_zeros]
          simp [hX, lift, hε.ne', hj]
        · intro i hi
          by_contra hiν
          have := hpos i hiν
          rw [mem_zeros.1 hi] at this
          exact lt_irrefl _ this
      · obtain ⟨y, hy, hy'⟩ := h3
        exact ⟨y, hy, hy'.trans hfX.symm⟩
    have hG := G_nhds hpos hOX
    rw [hfX] at hG
    have hcc : Continuous fun c' : ν → ℝ => P (ε • c') := hPc.comp (by fun_prop)
    filter_upwards [hcc.continuousAt.preimage_mem_nhds hG] with c' hc'
    have hc' : res ν (P (ε • c')) ∈ K (blk A ν ν) := hc'
    rw [hPr] at hc'
    have := K_cone hc' (inv_nonneg.2 hε.le)
    rwa [smul_smul, inv_mul_cancel₀ hε.ne', one_smul] at this
  have hconn : IsPreconnected ({0}ᶜ : Set (ν → ℝ)) := by
    refine (isConnected_compl_singleton_of_one_lt_rank ?_ 0).isPreconnected
    rw [rank_fun']
    simpa using h2
  have hcl := isClosed_K hL.1
  have hsub : ({0}ᶜ : Set (ν → ℝ)) ⊆ interior (K (blk A ν ν)) := by
    apply hconn.subset_of_closure_inter_subset isOpen_interior
    · have hne : (1 : ν → ℝ) ≠ 0 := by
        have : Nonempty ν := (Finset.card_pos.1 (by omega)).to_subtype
        exact one_ne_zero
      refine ⟨1, hne, mem_interior_iff_mem_nhds.2 (hint 1 ?_ hne)⟩
      rw [K_eq]; exact ⟨1, f_nonneg _ _ zero_le_one⟩
    · rintro c ⟨h1, h2⟩
      exact mem_interior_iff_mem_nhds.2 (hint c (closure_minimal interior_subset hcl h1) h2)
  intro q
  by_cases hq : q = 0
  · rw [hq, K_eq]; exact ⟨0, f_zero _⟩
  · exact interior_subset (hsub hq)

/-- The signs of the open orthant `γ`. -/
def sg (γ : Finset ι) : ι → ℝ := fun i => if i ∈ γ then -1 else 1

/-- **Lemma 2.** -/
theorem lemma2 {A : Matrix ι ι ℝ} (hA : B0 A) {x : ι → ℝ} {ν : Finset ι} (hx : Base x ν) :
    ∀ᶠ q in 𝓝 x, q ∈ K A → res ν q ∈ K (blk A ν ν) := by
  have hL : B0 (blk A ν ν) := hA.blk ν
  have main : ∀ γ : Finset ι, ∀ᶠ q in 𝓝 x, q ∈ Cone A γ → res ν q ∈ K (blk A ν ν) := by
    intro γ
    by_cases hxc : x ∈ Cone A γ
    swap
    · filter_upwards [(isClosed_Cone A γ).isOpen_compl.mem_nhds hxc] with q hq h using (hq h).elim
    obtain ⟨s, hs, hfs⟩ := (mem_Cone hA.1).1 hxc
    rw [f_orth A γ s hs] at hfs
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
      (near_lift hL.1 hx ((isOpen_Pos ν).mem_nhds hx.off))
    set IO : Set (ι → ℝ) := {y | ∀ i, 0 < sg γ i * y i} with hIO
    have IO_orth : ∀ y ∈ IO, y ∈ Orth γ ∧ ∀ i, y i ≠ 0 := by
      intro y hy
      refine ⟨fun i => ⟨fun h => ?_, fun h => ?_⟩, fun i h => ?_⟩
      · have := hy i; simp only [sg, h, ite_true] at this; linarith
      · have := hy i; simp only [sg, h, ite_false] at this; linarith
      · have := hy i; rw [h, mul_zero] at this; exact lt_irrefl _ this
    have orth_IO : ∀ y ∈ Orth γ, ∀ e ∈ IO, ∀ ε : ℝ, 0 < ε → y + ε • e ∈ IO := by
      intro y hy e he ε hε i
      have h1 := mul_pos hε (he i)
      have h2 : 0 ≤ sg γ i * y i := by
        by_cases h : i ∈ γ
        · have := (hy i).1 h; simp only [sg, h, ite_true]; linarith
        · have := (hy i).2 h; simp only [sg, h, ite_false]; linarith
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    have hsg : sg γ ∈ IO := by
      intro i; by_cases h : i ∈ γ <;> simp [sg, h]
    set W : Set (ι → ℝ) := Metric.ball x r ∩ {q | (Fm γ A)⁻¹ *ᵥ q ∈ IO} with hW
    have memW : ∀ y ∈ IO, Fm γ A *ᵥ y ∈ Metric.ball x r → Fm γ A *ᵥ y ∈ W := by
      intro y hy h
      refine ⟨h, ?_⟩
      change _ ∈ IO
      rwa [Fm_inv hA.1]
    have hWc : IsPreconnected W := by
      apply Convex.isPreconnected
      refine (convex_ball x r).inter ?_
      have hIOc : Convex ℝ IO := by
        intro a ha b hb s t hs ht hst i
        have h1 := ha i
        have h2 := hb i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have : sg γ i * (s * a i + t * b i) = s * (sg γ i * a i) + t * (sg γ i * b i) := by ring
        rw [this]
        rcases hs.eq_or_lt with h | h
        · have ht1 : t = 1 := by linarith
          rw [← h, ht1]; linarith
        · have := mul_pos h h1
          have := mul_nonneg ht h2.le
          linarith
      exact hIOc.is_linear_preimage (Matrix.mulVecLin (Fm γ A)⁻¹).isLinear
    set G : Set (ι → ℝ) := {q | res ν q ∈ K (blk A ν ν)} with hG
    have hGcl : IsClosed G := (isClosed_K hL.1).preimage (continuous_res ν)
    have hGo : ∀ c ∈ W, c ∈ G → c ∈ interior G := by
      rintro c ⟨hc1, hc2⟩ hc3
      have hc3' : res ν c ∈ K (blk A ν ν) := hc3
      rw [K_eq] at hc3'
      obtain ⟨u, hu⟩ := hc3'
      have hpos := hball c hc1 u hu
      have hfX := f_lift A ν u c hu hpos
      have hc2 : (Fm γ A)⁻¹ *ᵥ c ∈ IO := hc2
      obtain ⟨o1, o2⟩ := IO_orth _ hc2
      have hO := op_of_regular _ A hA (lift A ν u c) rfl
        ⟨_, o2, by rw [f_orth A γ _ o1, Fm_inv' hA.1, hfX]⟩
      have := G_nhds hpos hO
      rw [hfX] at this
      exact mem_interior_iff_mem_nhds.2 this
    have hne : (W ∩ interior G).Nonempty := by
      set t0 : ι → ℝ := fun i => if i ∈ ν then sg γ i else 0 with ht0
      have ht0o : t0 ∈ Orth γ := by
        intro i; constructor <;> intro h <;> by_cases hi : i ∈ ν <;> simp [ht0, sg, h, hi]
      have hreg : ∀ i, res ν t0 i ≠ 0 := by
        intro i
        simp only [res, ht0, i.2, ite_true, sg]
        split_ifs <;> norm_num
      have hO : Op (blk A ν ν) (res ν t0) := op_of_regular _ _ hL _ rfl ⟨_, hreg, rfl⟩
      have hKn : K (blk A ν ν) ∈ 𝓝 (res ν (Fm γ A *ᵥ t0)) := by
        rw [← f_orth A γ t0 ht0o, ← f_res A ν t0 fun i h => by simp [ht0, h]]
        apply hO
        rw [Filter.mem_map]
        filter_upwards with y
        change f _ y ∈ K _
        rw [K_eq]; exact ⟨y, rfl⟩
      have c1 : Continuous fun η : ℝ => res ν (Fm γ A *ᵥ (t0 + η • sg γ)) :=
        (continuous_res ν).comp (Continuous.matrix_mulVec continuous_const (by fun_prop))
      have t1 : Tendsto (fun η : ℝ => res ν (Fm γ A *ᵥ (t0 + η • sg γ))) (𝓝[>] 0)
          (𝓝 (res ν (Fm γ A *ᵥ t0))) := by
        have := c1.tendsto 0
        rw [zero_smul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      obtain ⟨η, hη1, hη⟩ := ((t1.eventually hKn).and self_mem_nhdsWithin).exists
      have hη : 0 < η := hη
      set e := t0 + η • sg γ with he
      have heIO : e ∈ IO := orth_IO t0 ht0o _ hsg η hη
      have c2 : Continuous fun ε : ℝ => Fm γ A *ᵥ (s + ε • e) :=
        Continuous.matrix_mulVec continuous_const (by fun_prop)
      have t2 : Tendsto (fun ε : ℝ => Fm γ A *ᵥ (s + ε • e)) (𝓝[>] 0) (𝓝 x) := by
        have := c2.tendsto 0
        rw [zero_smul, add_zero, hfs] at this
        exact this.mono_left nhdsWithin_le_nhds
      obtain ⟨ε, hε1, hε⟩ := ((t2.eventually (Metric.ball_mem_nhds x hr)).and
        self_mem_nhdsWithin).exists
      have hε : 0 < ε := hε
      have hw := memW _ (orth_IO s hs e heIO ε hε) hε1
      refine ⟨_, hw, hGo _ hw ?_⟩
      change res ν _ ∈ K _
      have : res ν (Fm γ A *ᵥ (s + ε • e)) = ε • res ν (Fm γ A *ᵥ e) := by
        rw [mulVec_add, mulVec_smul, hfs]
        ext i; simp [res, hx.on i i.2]
      rw [this]; exact K_cone hη1 hε.le
    have hsub : W ⊆ interior G := by
      apply hWc.subset_of_closure_inter_subset isOpen_interior hne
      rintro c ⟨h1, h2⟩
      exact hGo c h2 (closure_minimal interior_subset hGcl h1)
    filter_upwards [Metric.ball_mem_nhds x hr] with q hq hqc
    obtain ⟨s', hs', hfs'⟩ := (mem_Cone hA.1).1 hqc
    rw [f_orth A γ s' hs'] at hfs'
    have c2 : Continuous fun ε : ℝ => Fm γ A *ᵥ (s' + ε • sg γ) :=
      Continuous.matrix_mulVec continuous_const (by fun_prop)
    have t2 : Tendsto (fun ε : ℝ => Fm γ A *ᵥ (s' + ε • sg γ)) (𝓝[>] 0) (𝓝 q) := by
      have := c2.tendsto 0
      rw [zero_smul, add_zero, hfs'] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine hGcl.mem_of_tendsto t2 ?_
    filter_upwards [t2.eventually (Metric.isOpen_ball.mem_nhds hq), self_mem_nhdsWithin] with ε h1 h2
    exact interior_subset (hsub (memW _ (orth_IO s' hs' _ hsg ε h2) h1))
  filter_upwards [eventually_all.2 main] with q hq hqK
  obtain ⟨γ, h⟩ := (mem_K_iff hA.1).1 hqK
  exact hq γ h
end BLOCK
