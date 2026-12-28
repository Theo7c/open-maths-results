import BLOCK.Fiber
/-! (B0) implies INS: proved directly, without Stone's paper. -/
namespace BLOCK
open Matrix Topology Filter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! P-matrices: uniqueness of solutions. -/
def PM (A : Matrix ι ι ℝ) : Prop := ∀ γ, 0 < pminor A γ

lemma PM.add {A : Matrix ι ι ℝ} (hA : PM A) (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    PM (A + t • Matrix.single i i 1) := by
  intro γ
  by_cases hi : i ∈ γ
  · have e1 : Dr γ (A + t • Matrix.single i i 1) =
        (Dr γ A).updateRow i (Dr γ A i + t • Pi.single i 1) := by
      ext a b
      by_cases ha : a = i
      · subst ha
        by_cases hb : a = b
        · subst hb; simp [Dr, hi]
        · simp [Dr, hi, hb, Pi.single_apply, Ne.symm hb]
      · simp [Dr, ha, Ne.symm ha]
    have e2 : (Dr γ A).updateRow i (Pi.single i 1) = Dr (γ.erase i) A := by
      ext a b
      by_cases ha : a = i
      · subst ha; simp [Dr, Matrix.one_apply, Pi.single_apply, eq_comm]
      · simp [Dr, ha]
    rw [← det_Dr, e1, det_updateRow_add, updateRow_eq_self, det_updateRow_smul, e2, det_Dr, det_Dr]
    have := mul_nonneg ht (hA (γ.erase i)).le
    have := hA γ
    linarith
  · have e1 : Dr γ (A + t • Matrix.single i i 1) = Dr γ A := by
      ext a b
      by_cases ha : a = i
      · subst ha; simp [Dr, hi]
      · simp [Dr, Ne.symm ha]
    rw [← det_Dr, e1, det_Dr]; exact hA γ

lemma PM.add_sum {A : Matrix ι ι ℝ} (hA : PM A) (t : ι → ℝ) (ht : 0 ≤ t) (s : Finset ι) :
    PM (A + ∑ i ∈ s, t i • Matrix.single i i 1) := by
  induction s using Finset.induction_on with
  | empty => simpa using hA
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_comm (t a • _), ← add_assoc]
    exact ih.add a (ht a)

lemma PM.eq_zero {A : Matrix ι ι ℝ} (hA : PM A) (d : ι → ℝ) (h : ∀ i, d i * (A *ᵥ d) i ≤ 0) :
    d = 0 := by
  set t : ι → ℝ := fun i => -((A *ᵥ d) i / d i) with ht
  have ht0 : 0 ≤ t := by
    intro i
    simp only [ht, Pi.zero_apply]
    rcases eq_or_ne (d i) 0 with h0 | h0
    · simp [h0]
    · have : (A *ᵥ d) i / d i = d i * (A *ᵥ d) i / (d i ^ 2) := by field_simp
      rw [this, neg_nonneg]
      exact div_nonpos_of_nonpos_of_nonneg (h i) (by positivity)
  have hB := hA.add_sum t ht0 Finset.univ
  set B := A + ∑ i, t i • Matrix.single i i (1 : ℝ) with hBd
  have hBv : ∀ i, (B *ᵥ d) i = (A *ᵥ d) i + t i * d i := by
    intro i
    rw [hBd, add_mulVec, Pi.add_apply]
    congr 1
    have : ∑ i, t i • Matrix.single i i (1 : ℝ) = diagonal t := by
      ext a b
      rw [Matrix.sum_apply, Finset.sum_eq_single a]
      · by_cases hab : a = b
        · subst hab; simp
        · simp [hab]
      · intro c _ hc; simp [hc]
      · simp
    rw [this, mulVec_diagonal]
  set T := Finset.univ.filter fun i => d i ≠ 0 with hT
  have h0 : Dr T B *ᵥ d = 0 := by
    rw [Dr_mulVec]
    ext i
    by_cases hi : i ∈ T
    · have hdi : d i ≠ 0 := by simpa [hT] using hi
      rw [sw_mem hi, hBv, ht]; simp only [Pi.zero_apply]; field_simp; ring
    · rw [sw_not hi]; simpa [hT] using hi
  have hu : IsUnit (Dr T B).det := isUnit_iff_ne_zero.2 (by rw [det_Dr]; exact (hB T).ne')
  have := congrArg ((Dr T B)⁻¹ *ᵥ ·) h0
  simpa [mulVec_mulVec, nonsing_inv_mul _ hu] using this

lemma PM.injective {A : Matrix ι ι ℝ} (hA : PM A) : Function.Injective (f A) := by
  intro x y h
  have hv : A *ᵥ (ng x - ng y) = ps x - ps y := by
    rw [mulVec_sub]; rw [f, f] at h
    have := sub_eq_sub_iff_add_eq_add.1 h
    ext i
    have := congrFun this i
    simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
    linarith
  have hd := hA.eq_zero (ng x - ng y) fun i => by
    rw [hv]
    simp only [ng, ps, Pi.sub_apply]
    rcases le_total (x i) 0 with h1 | h1 <;> rcases le_total (y i) 0 with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2]; simp
    · rw [max_eq_right h1, max_eq_left h2, max_eq_left (by linarith : (0:ℝ) ≤ -x i),
        max_eq_right (by linarith : -y i ≤ 0)]; nlinarith
    · rw [max_eq_left h1, max_eq_right h2, max_eq_right (by linarith : -x i ≤ 0),
        max_eq_left (by linarith : (0:ℝ) ≤ -y i)]; nlinarith
    · rw [max_eq_right (by linarith : -x i ≤ 0), max_eq_right (by linarith : -y i ≤ 0)]; simp
  rw [hd, mulVec_zero] at hv
  rw [← ps_sub_ng x, ← ps_sub_ng y, sub_eq_zero.1 hv.symm, sub_eq_zero.1 hd]

lemma diag_pos_of_univ {G : Matrix ι ι ℝ} (hG : B0 G) (hK : ∀ q, q ∈ K G) (i : ι) : 0 < G i i := by
  rcases lt_or_gt_of_ne (hG.1.diag i) with h | h
  swap; · exact h
  exfalso
  set q : ι → ℝ := fun k => if k = i then 0 else 1 with hq
  have hb : Base q {i} := ⟨fun k hk => by simp [hq, Finset.mem_singleton.1 hk], fun k hk => by
    have : k ≠ i := by simpa using hk
    simp [hq, this]⟩
  obtain ⟨ε, h1, h2⟩ := (((add_single_tendsto q (-Pi.single i 1)).eventually (lemma2 hG hb)).and
    self_mem_nhdsWithin).exists
  have h2 : 0 < ε := h2
  have h3 := h1 (hK _)
  rw [K_eq] at h3
  obtain ⟨u, hu⟩ := h3
  let i' : ({i} : Finset ι) := ⟨i, by simp⟩
  have h4 := congrFun hu i'
  have e : (blk G {i} {i} *ᵥ ng u) i' = G i i * ng u i' := by
    rw [mulVec, dotProduct, Finset.sum_eq_single i']
    · rfl
    · intro b _ hb; exact (hb (Subtype.ext (Finset.mem_singleton.1 b.2))).elim
    · intro hb; exact (hb (Finset.mem_univ _)).elim
  have h5 : res {i} (q + ε • -Pi.single i 1) i' = -ε := by simp [res, i', hq]
  rw [h5, f, Pi.sub_apply, e] at h4
  have h6 : 0 ≤ ps u i' := le_max_right _ _
  have h7 := mul_nonpos_of_nonpos_of_nonneg h.le (le_max_right (-u i') 0)
  simp only [ng] at h4
  linarith

lemma PM_of_univ {L : Matrix ι ι ℝ} (hL : B0 L) (hK : ∀ q, q ∈ K L) : PM L := by
  intro γ
  induction γ using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hK' : ∀ q, q ∈ K (ppt L s) := fun q => (K_ppt hL.1 s q).1 (hK _)
    have h1 := diag_pos_of_univ (hL.ppt s) hK' a
    have h2 := pminor_ppt L s {a} (hL.1 s)
    have e : symmDiff {a} s = insert a s := by
      ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · tauto
      · rintro (rfl | hx)
        · exact Or.inl ⟨rfl, ha⟩
        · exact Or.inr ⟨hx, by rintro rfl; exact ha hx⟩
    rw [e, pminor_singleton] at h2
    rw [← h2]; exact mul_pos h1 ih

/-- At a solution of an interior `q`, `f` is open and locally injective. -/
lemma local_base {A : Matrix ι ι ℝ} (hA : B0 A) {x : ι → ℝ} {ν : Finset ι} (hx : Base x ν)
    (hK : K A ∈ 𝓝 x) : Op A x ∧ ∃ U ∈ 𝓝 x, Set.InjOn (f A) U := by
  have hL := hA.blk ν
  have huniv : ∀ q, q ∈ K (blk A ν ν) := by
    intro c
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
    obtain ⟨ε, h1, h2, h3⟩ := ((hlim.eventually (lemma2 hA hx)).and
      ((hlim.eventually hK).and self_mem_nhdsWithin)).exists
    have h3 : 0 < ε := h3
    have h4 := h1 h2
    rw [hPr] at h4
    have := K_cone h4 (inv_nonneg.2 h3.le)
    rwa [smul_smul, inv_mul_cancel₀ h3.ne', one_smul] at this
  refine ⟨Op_of_K hL.1 hx huniv, Pos ν, (isOpen_Pos ν).mem_nhds hx.off, ?_⟩
  intro y hy y' hy' h
  have h1 := f_res A ν y fun i h => (hy i h).le
  have h2 := f_res A ν y' fun i h => (hy' i h).le
  rw [h, ← h2] at h1
  have h3 := (PM_of_univ hL huniv).injective h1
  rw [← f_off A ν y hy, ← f_off A ν y' hy', h3, h]

lemma local_struct {A : Matrix ι ι ℝ} (hA : B0 A) {x : ι → ℝ} (hK : K A ∈ 𝓝 (f A x)) :
    Op A x ∧ ∃ U ∈ 𝓝 x, Set.InjOn (f A) U := by
  set γ := neg x
  have hb := flip_base x
  have hM := hA.ppt γ
  have hK' : K (ppt A γ) ∈ 𝓝 (flip γ x) := by
    rw [← f_flip A γ (hA.1 γ), f_nonneg _ _ hb.nonneg] at hK
    have hc : Continuous fun y : ι → ℝ => Cm γ A *ᵥ y :=
      Continuous.matrix_mulVec continuous_const continuous_id
    filter_upwards [hc.continuousAt.preimage_mem_nhds hK] with y hy
    exact (K_ppt hA.1 γ y).1 hy
  obtain ⟨h1, U, hU, h2⟩ := local_base hM hb hK'
  refine ⟨Op_of_ppt hA.1 γ x h1, flip γ ⁻¹' U, (continuous_flip γ).continuousAt.preimage_mem_nhds hU, ?_⟩
  intro y hy y' hy' h
  have := h2 hy hy' ((f_eq_flip hA.1 γ).1 h)
  rw [← flip_flip γ y, this, flip_flip]

/-- Solutions of nearby `p` are near solutions of `q`. -/
lemma near_fib {A : Matrix ι ι ℝ} (hA : Nondegenerate A) (q : ι → ℝ) {V : Set (ι → ℝ)}
    (hV : IsOpen V) (h : Fib A q ⊆ V) : ∀ᶠ p in 𝓝 q, Fib A p ⊆ V := by
  have main : ∀ γ : Finset ι, ∀ᶠ p in 𝓝 q, ∀ y ∈ Orth γ, f A y = p → y ∈ V := by
    intro γ
    have hc : Continuous fun p : ι → ℝ => (Fm γ A)⁻¹ *ᵥ p :=
      Continuous.matrix_mulVec continuous_const continuous_id
    have hy : ∀ p, ∀ y ∈ Orth γ, f A y = p → y = (Fm γ A)⁻¹ *ᵥ p := by
      rintro p y hy rfl; rw [f_orth A γ y hy, Fm_inv hA]
    by_cases hq : q ∈ Cone A γ
    · obtain ⟨x, hx, hxq⟩ := (mem_Cone hA).1 hq
      have hxV := h hxq
      rw [hy q x hx hxq] at hxV
      filter_upwards [hc.continuousAt.preimage_mem_nhds (hV.mem_nhds hxV)] with p hp y hyo hyp
      rw [hy p y hyo hyp]; exact hp
    · filter_upwards [(isClosed_Cone A γ).isOpen_compl.mem_nhds hq] with p hp y hyo hyp
      exact (hp ((mem_Cone hA).2 ⟨y, hyo, hyp⟩)).elim
  filter_upwards [eventually_all.2 main] with p hp y hy
  exact hp (neg y) y (orth_neg y) hy

lemma locally_const {A : Matrix ι ι ℝ} (hA : B0 A) {q : ι → ℝ} (hq : K A ∈ 𝓝 q) :
    ∀ᶠ p in 𝓝 q, (Fib A q).encard = (Fib A p).encard := by
  have hfin := finite_Fib hA.1 q
  obtain ⟨U, hU, hdis⟩ := hfin.t2_separation
  have hst : ∀ x ∈ Fib A q, Op A x ∧ ∃ W ∈ 𝓝 x, Set.InjOn (f A) W := fun x hx =>
    local_struct hA (by rw [show f A x = q from hx]; exact hq)
  choose! hO W hW hinj using hst
  let U' : (ι → ℝ) → Set (ι → ℝ) := fun x => U x ∩ interior (W x)
  have hU'o : ∀ x, IsOpen (U' x) := fun x => (hU x).2.inter isOpen_interior
  have hU'x : ∀ x ∈ Fib A q, x ∈ U' x := fun x hx =>
    ⟨(hU x).1, mem_interior_iff_mem_nhds.2 (hW x hx)⟩
  have ev1 : ∀ x ∈ Fib A q, ∀ᶠ p in 𝓝 q, ∃ y ∈ U' x, f A y = p := by
    intro x hx
    have : f A '' U' x ∈ 𝓝 q := by
      have := hO x hx (image_mem_map ((hU'o x).mem_nhds (hU'x x hx)))
      rwa [show f A x = q from hx] at this
    filter_upwards [this] with p hp
    obtain ⟨y, h1, h2⟩ := hp
    exact ⟨y, h1, h2⟩
  have ev2 := near_fib hA.1 q (V := ⋃ x ∈ Fib A q, U' x)
    (isOpen_biUnion fun x _ => hU'o x) fun x hx => Set.mem_biUnion hx (hU'x x hx)
  filter_upwards [(Set.Finite.eventually_all hfin).2 ev1, ev2] with p h1 h2
  choose! g hg1 hg2 using h1
  have e : Fib A p = g '' Fib A q := by
    ext y; constructor
    · intro hy
      obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 (h2 hy)
      refine ⟨x, hx, hinj x hx (interior_subset (hg1 x hx).2) (interior_subset hyx.2) ?_⟩
      rw [hg2 x hx]; exact hy.symm
    · rintro ⟨x, hx, rfl⟩; exact hg2 x hx
  rw [e, Set.InjOn.encard_image]
  intro x hx x' hx' he
  by_contra hne
  refine Set.disjoint_left.1 (hdis hx hx' hne) (hg1 x hx).1 ?_
  rw [he]; exact (hg1 x' hx').1

/-! The open cones and the passage between neighbours. -/
/-- The open orthant. -/
def IO (γ : Finset ι) : Set (ι → ℝ) := {y | ∀ i, 0 < sg γ i * y i}

omit [Fintype ι] in
lemma IO_iff {γ : Finset ι} {y : ι → ℝ} : y ∈ IO γ ↔ ∀ i, (i ∈ γ → y i < 0) ∧ (i ∉ γ → 0 < y i) := by
  refine forall_congr' fun i => ?_
  by_cases h : i ∈ γ <;> simp [sg, h]

omit [Fintype ι] in
lemma IO_orth {γ : Finset ι} {y : ι → ℝ} (h : y ∈ IO γ) : y ∈ Orth γ := fun i =>
  ⟨fun hi => ((IO_iff.1 h i).1 hi).le, fun hi => ((IO_iff.1 h i).2 hi).le⟩

omit [Fintype ι] in
lemma IO_ne {γ : Finset ι} {y : ι → ℝ} (h : y ∈ IO γ) (i : ι) : y i ≠ 0 := by
  intro h0; have := h i; rw [h0, mul_zero] at this; exact lt_irrefl _ this

omit [Fintype ι] in
lemma IO_add {γ : Finset ι} {y : ι → ℝ} (h : y ∈ Orth γ) {ε : ℝ} (hε : 0 < ε) :
    y + ε • sg γ ∈ IO γ := by
  rw [IO_iff]; intro i
  constructor <;> intro hi
  · have := (h i).1 hi; simp only [Pi.add_apply, Pi.smul_apply, sg, hi, ite_true, smul_eq_mul]; linarith
  · have := (h i).2 hi; simp only [Pi.add_apply, Pi.smul_apply, sg, hi, ite_false, smul_eq_mul]; linarith

lemma const_IO {A : Matrix ι ι ℝ} (hA : B0 A) (γ : Finset ι) {x y : ι → ℝ} (hx : x ∈ IO γ)
    (hy : y ∈ IO γ) : (Fib A (f A x)).encard = (Fib A (f A y)).encard := by
  have hconv : IsPreconnected (IO γ : Set (ι → ℝ)) := by
    apply Convex.isPreconnected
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
  refine hconv.induction₂ (fun x y => (Fib A (f A x)).encard = (Fib A (f A y)).encard) ?_
    (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) hx hy
  intro z hz
  have := locally_const hA (op_nz hA.1 (IO_ne hz)).K_mem
  exact nhdsWithin_le_nhds ((continuous_f A).continuousAt.eventually this)

lemma adj_IO {A : Matrix ι ι ℝ} (hA : B0 A) (γ : Finset ι) (i : ι) (hi : i ∉ γ) :
    ∃ x ∈ IO γ, ∃ y ∈ IO (insert i γ), (Fib A (f A x)).encard = (Fib A (f A y)).encard := by
  set M := ppt A γ with hM
  have hMB : B0 M := hA.ppt γ
  set b : ι → ℝ := fun k => if k = i then 0 else 1 with hb
  have hbase : Base b {i} := ⟨fun k hk => by simp [hb, Finset.mem_singleton.1 hk], fun k hk => by
    have : k ≠ i := by simpa using hk
    simp [hb, this]⟩
  have flipP : ∀ y : ι → ℝ, (∀ k, 0 < y k) → flip γ y ∈ IO γ := by
    intro y hy; rw [IO_iff]; intro k
    constructor <;> intro hk <;> simpa [flip, hk] using hy k
  have flipN : ∀ y : ι → ℝ, (∀ k ≠ i, 0 < y k) → y i < 0 → flip γ y ∈ IO (insert i γ) := by
    intro y hy hyi; rw [IO_iff]; intro k
    by_cases hk : k = i
    · subst hk; simp [flip, hi, hyi]
    · constructor <;> intro hk'
      · have : k ∈ γ := (Finset.mem_insert.1 hk').resolve_left hk
        simpa [flip, this] using hy k hk
      · have : k ∉ γ := fun h => hk' (Finset.mem_insert_of_mem h)
        simpa [flip, this] using hy k hk
  rcases lt_or_gt_of_ne (hMB.1.diag i) with h | h
  · obtain ⟨ε, ⟨h1, h2, h3⟩, h4⟩ := ((other_f h hbase).and self_mem_nhdsWithin).exists
    have h4 : 0 < ε := h4
    refine ⟨flip γ (b + ε • Pi.single i 1), flipP _ ?_, flip γ (other M i b ε), flipN _ h1 h2, ?_⟩
    · intro k; by_cases hk : k = i
      · subst hk; simp [hb, h4]
      · simp [hb, hk]
    · congr 2
      rw [f_eq_flip hA.1 γ, flip_flip, flip_flip, h3,
        f_add_single _ (hbase.on i (by simp)).ge h4, f_nonneg _ _ hbase.nonneg]
  · have hO : Op M b := Op_of_K (hMB.blk {i}).1 hbase
      (K_single (by simp) M fun k hk => by rw [Finset.mem_singleton.1 hk]; exact h)
    have hO' : Op A (flip γ b) := Op_of_ppt hA.1 γ _ (by rw [flip_flip]; exact hO)
    have hc := (continuous_f A).continuousAt.eventually (locally_const hA hO'.K_mem)
    have hc' := (continuous_flip γ).continuousAt.eventually hc
    obtain ⟨ε, h1, h2, h3⟩ := (((add_single_tendsto b (Pi.single i 1)).eventually hc').and
      (((add_single_tendsto b (-Pi.single i 1)).eventually hc').and
        self_mem_nhdsWithin)).exists
    have h3 : 0 < ε := h3
    refine ⟨_, flipP (b + ε • Pi.single i 1) ?_, _, flipN (b + ε • -Pi.single i 1) ?_ ?_,
      h1.symm.trans h2⟩
    · intro k; by_cases hk : k = i
      · subst hk; simp [hb, h3]
      · simp [hb, hk]
    · intro k hk; simp [hb, hk]
    · simp [hb, h3]

theorem ins_of_B0 (A : Matrix ι ι ℝ) (hA : B0 A) : INS A := by
  rw [ins_iff]
  have hsg : ∀ γ : Finset ι, sg γ ∈ IO γ := fun γ i => by
    by_cases h : i ∈ γ <;> simp [sg, h]
  have all : ∀ γ : Finset ι, (Fib A (f A (sg γ))).encard = (Fib A (f A (sg ∅))).encard := by
    intro γ
    induction γ using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      obtain ⟨x, hx, y, hy, h⟩ := adj_IO hA s a ha
      rw [← const_IO hA _ hy (hsg _), ← h, const_IO hA _ hx (hsg _), ih]
  have one : ∀ q, K A ∈ 𝓝 q → (Fib A q).encard = (Fib A (f A (sg ∅))).encard := by
    intro q hq
    have hqK : q ∈ K A := mem_of_mem_nhds hq
    rw [K_eq] at hqK
    obtain ⟨x, rfl⟩ := hqK
    have hc := (continuous_f A).continuousAt.eventually (locally_const hA hq)
    obtain ⟨ε, h1, h2⟩ := (((add_single_tendsto x (sg (neg x))).eventually hc).and
      self_mem_nhdsWithin).exists
    rw [h1, const_IO hA _ (IO_add (orth_neg x) h2) (hsg _), all]
  intro p hp q hq
  rw [one p hp, one q hq]
#print axioms ins_of_B0
end BLOCK
