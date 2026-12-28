import BLOCK.Conv
/-! Counting solutions: fibres of `f`. -/
namespace BLOCK
open Matrix Topology Filter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The fibre of `f_A` over `q`. -/
def Fib (A : Matrix ι ι ℝ) (q : ι → ℝ) : Set (ι → ℝ) := {x | f A x = q}

omit [DecidableEq ι] in
lemma encard_Fib (A : Matrix ι ι ℝ) (q : ι → ℝ) : (Sol A q).encard = (Fib A q).encard := by
  have h1 : Set.InjOn ng (Fib A q) := by
    intro x hx y hy h
    have hx : f A x = q := hx
    have hy : f A y = q := hy
    have e : ps x = ps y := by
      have := hx.trans hy.symm
      rw [f, f, h] at this
      exact sub_left_injective this
    rw [← ps_sub_ng x, ← ps_sub_ng y, e, h]
  have h2 : ng '' Fib A q = Sol A q := by
    ext z; constructor
    · rintro ⟨x, rfl, rfl⟩; exact sol_of_f A x
    · intro hz; exact ⟨_, (f_of_sol A q z hz).1, (f_of_sol A q z hz).2⟩
  rw [← h2, h1.encard_image]

lemma finite_Fib {A : Matrix ι ι ℝ} (hA : Nondegenerate A) (q : ι → ℝ) : (Fib A q).Finite := by
  apply (Set.finite_range fun γ : Finset ι => (Fm γ A)⁻¹ *ᵥ q).subset
  rintro x rfl
  exact ⟨neg x, by simp only; rw [f_orth A _ x (orth_neg x), Fm_inv hA]⟩

lemma Nondegenerate.blk {A : Matrix ι ι ℝ} (h : Nondegenerate A) (ν : Finset ι) :
    Nondegenerate (BLOCK.blk A ν ν) := fun γ => by rw [pminor_blk]; exact h _

lemma op_nz {A : Matrix ι ι ℝ} (hA : Nondegenerate A) {x : ι → ℝ} (hx : ∀ i, x i ≠ 0) : Op A x := by
  apply Op_of_ppt hA (neg x)
  have hb := flip_base x
  refine Op_of_K ((hA.ppt _).blk _) hb fun q => ?_
  have : IsEmpty (zeros x) := by
    refine ⟨fun i => hx i (mem_zeros.1 i.2)⟩
  rw [K_eq]; exact ⟨0, Subsingleton.elim _ _⟩

omit [DecidableEq ι] in
lemma Op.K_mem {A : Matrix ι ι ℝ} {x : ι → ℝ} (h : Op A x) : K A ∈ 𝓝 (f A x) := by
  apply h; rw [Filter.mem_map]
  filter_upwards with y
  change f A y ∈ K A
  rw [K_eq]; exact ⟨y, rfl⟩

/-- INS in terms of fibres. -/
def InsF (A : Matrix ι ι ℝ) : Prop :=
  ∀ p, K A ∈ 𝓝 p → ∀ q, K A ∈ 𝓝 q → (Fib A p).encard = (Fib A q).encard

omit [DecidableEq ι] in
lemma ins_iff (A : Matrix ι ι ℝ) : INS A ↔ InsF A := by
  simp only [INS, InsF, encard_Fib, mem_interior_iff_mem_nhds]

lemma Fib_ppt {A : Matrix ι ι ℝ} (hA : Nondegenerate A) (γ : Finset ι) (q : ι → ℝ) :
    (Fib (ppt A γ) q).encard = (Fib A (Cm γ A *ᵥ q)).encard := by
  have hu : IsUnit (Cm γ A).det := isUnit_iff_ne_zero.2 (det_Cm hA γ)
  have h1 : Fib A (Cm γ A *ᵥ q) = flip γ '' Fib (ppt A γ) q := by
    ext x; constructor
    · intro hx
      have hx : f A x = _ := hx
      refine ⟨flip γ x, ?_, flip_flip γ x⟩
      change f (ppt A γ) (flip γ x) = q
      rw [← f_flip A γ (hA γ)] at hx
      have := congrArg ((Cm γ A)⁻¹ *ᵥ ·) hx
      simpa [mulVec_mulVec, nonsing_inv_mul _ hu] using this
    · rintro ⟨y, rfl, rfl⟩
      change f A _ = _
      rw [← f_flip A γ (hA γ), flip_flip]
  rw [h1, Set.InjOn.encard_image]
  intro x _ y _ h
  rw [← flip_flip γ x, h, flip_flip]

lemma InsF.ppt {A : Matrix ι ι ℝ} (h : InsF A) (hA : Nondegenerate A) (γ : Finset ι) :
    InsF (ppt A γ) := by
  have key : ∀ p, K (BLOCK.ppt A γ) ∈ 𝓝 p → K A ∈ 𝓝 (Cm γ A *ᵥ p) := by
    intro p hp
    have hu : IsUnit (Cm γ A).det := isUnit_iff_ne_zero.2 (det_Cm hA γ)
    have hc : Continuous fun y : ι → ℝ => (Cm γ A)⁻¹ *ᵥ y :=
      Continuous.matrix_mulVec continuous_const continuous_id
    have e : (Cm γ A)⁻¹ *ᵥ (Cm γ A *ᵥ p) = p := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
    have := hc.continuousAt.preimage_mem_nhds (x := Cm γ A *ᵥ p) (by rw [e]; exact hp)
    filter_upwards [this] with y hy
    have := (K_ppt hA γ _).2 hy
    rwa [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec] at this
  intro p hp q hq
  rw [Fib_ppt hA, Fib_ppt hA]
  exact h _ (key p hp) _ (key q hq)

/-- Beyond a fold there is a second solution, on the other side of the facet. -/
noncomputable def other (M : Matrix ι ι ℝ) (i : ι) (x : ι → ℝ) (ε : ℝ) : ι → ℝ := fun k =>
  if k = i then ε / M i i else x k - ε / M i i * M k i

lemma other_tendsto (M : Matrix ι ι ℝ) {i : ι} {x : ι → ℝ} (hx : Base x {i}) :
    Tendsto (other M i x) (𝓝[>] 0) (𝓝 x) := by
  have hc : Continuous (other M i x) := by
    refine continuous_pi fun k => ?_
    by_cases h : k = i
    · simp only [other, h, ite_true]; fun_prop
    · simp only [other, h, ite_false]; fun_prop
  have := hc.tendsto 0
  have e : other M i x 0 = x := by
    ext k; by_cases h : k = i
    · subst h; simp [other, hx.on k (by simp)]
    · simp [other, h]
  rw [e] at this
  exact this.mono_left nhdsWithin_le_nhds

lemma other_f {M : Matrix ι ι ℝ} {i : ι} (hi : M i i < 0) {x : ι → ℝ} (hx : Base x {i}) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ k ≠ i, 0 < other M i x ε k) ∧ other M i x ε i < 0 ∧
      f M (other M i x ε) = x + ε • Pi.single i 1 := by
  filter_upwards [(other_tendsto M hx).eventually ((isOpen_Pos {i}).mem_nhds hx.off),
    self_mem_nhdsWithin] with ε h1 h2
  have h2 : 0 < ε := h2
  have hneg : ε / M i i < 0 := div_neg_of_pos_of_neg h2 hi
  have ho : other M i x ε i = ε / M i i := by simp [other]
  refine ⟨fun k hk => h1 k (by simpa using hk), by rw [ho]; exact hneg, ?_⟩
  have hng : ng (other M i x ε) = (-(ε / M i i)) • Pi.single i 1 := by
    ext k; by_cases hk : k = i
    · subst hk; simp only [ng, ho]; rw [max_eq_left (by linarith)]; simp
    · have := h1 k (by simpa using hk)
      simp only [ng]; rw [max_eq_right (by linarith)]; simp [hk]
  ext k
  rw [f, hng, mulVec_smul, mulVec_single_one]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.col, transpose_apply, Pi.add_apply, ps]
  by_cases hk : k = i
  · subst hk
    rw [ho, max_eq_right hneg.le, hx.on k (by simp)]
    have := hi.ne
    simp; field_simp
  · have := h1 k (by simpa using hk)
    rw [max_eq_left this.le]
    simp [other, hk]

omit [Fintype ι] in
lemma ps_add_single {x : ι → ℝ} {i : ι} (hi : 0 ≤ x i) {ε : ℝ} (hε : 0 < ε) :
    ps (x + ε • Pi.single i 1) = ps x + ε • Pi.single i 1 ∧ ng (x + ε • Pi.single i 1) = ng x := by
  constructor <;> ext k <;> by_cases hk : k = i
  · subst hk; simp only [ps, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    rw [max_eq_left (by linarith), max_eq_left hi]
  · simp [ps, hk]
  · subst hk; simp only [ng, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  · simp [ng, hk]

lemma f_add_single (M : Matrix ι ι ℝ) {x : ι → ℝ} {i : ι} (hi : 0 ≤ x i) {ε : ℝ} (hε : 0 < ε) :
    f M (x + ε • Pi.single i 1) = f M x + ε • Pi.single i 1 := by
  rw [f, (ps_add_single hi hε).1, (ps_add_single hi hε).2, f]; abel

omit [Fintype ι] in
lemma add_single_tendsto (x v : ι → ℝ) :
    Tendsto (fun ε : ℝ => x + ε • v) (𝓝[>] 0) (𝓝 x) := by
  have hc : Continuous fun ε : ℝ => x + ε • v := by fun_prop
  have := hc.tendsto 0
  rw [zero_smul, add_zero] at this
  exact this.mono_left nhdsWithin_le_nhds
end BLOCK
