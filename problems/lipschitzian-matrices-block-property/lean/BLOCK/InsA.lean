import BLOCK.Fiber
/-! A nondegenerate INS-matrix satisfies (B0): proved directly, without the 1998 paper. -/
namespace BLOCK
open Matrix Topology Filter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Near a point `q0` of the hyperplane `q_i = 0` there is one, still in the hyperplane, all of whose
solutions have nonzero coordinates except possibly the `i`-th. -/
lemma generic {M : Matrix ι ι ℝ} (hM : Nondegenerate M) (i : ι) {q0 : ι → ℝ} (hq0 : q0 i = 0)
    {U : Set (ι → ℝ)} (hU : U ∈ 𝓝 q0) :
    ∃ q ∈ U, q i = 0 ∧ ∀ x, f M x = q → ∀ k ≠ i, x k ≠ 0 := by
  let H : Submodule ℝ (ι → ℝ) := LinearMap.ker (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ)
  let l : Finset ι × {k // k ≠ i} → (ι → ℝ) →ₗ[ℝ] ℝ := fun a =>
    (LinearMap.proj a.2.1).comp (Matrix.mulVecLin (Fm a.1 M)⁻¹)
  have hl : ∀ a v, l a v = ((Fm a.1 M)⁻¹ *ᵥ v) a.2.1 := fun a v => rfl
  let V : Finset ι × {k // k ≠ i} → Submodule ℝ H := fun a => LinearMap.ker ((l a).comp H.subtype)
  have hV : ∀ a, V a ≠ ⊤ := by
    rintro ⟨γ, k, hk⟩ htop
    have h0 : ∀ v : ι → ℝ, v i = 0 → l (γ, ⟨k, hk⟩) v = 0 := by
      intro v hv
      have : (⟨v, hv⟩ : H) ∈ V (γ, ⟨k, hk⟩) := by rw [htop]; trivial
      exact this
    set a : ι → ℝ := Fm γ M *ᵥ Pi.single i 1 with ha
    have hai : a i ≠ 0 := by
      rw [ha, mulVec_single_one]
      simp only [Matrix.col, transpose_apply, Fm_col]
      split_ifs
      · exact hM.diag i
      · simp
    have hla : l (γ, ⟨k, hk⟩) a = 0 := by
      rw [hl, ha, Fm_inv hM]; simp [hk]
    have h1 := h0 (Fm γ M *ᵥ Pi.single k 1 - ((Fm γ M *ᵥ Pi.single k 1) i / a i) • a)
      (by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring)
    rw [map_sub, map_smul, hla, smul_zero, sub_zero, hl, Fm_inv hM] at h1
    simp at h1
  have hex : ∃ v : H, ∀ a, v ∉ V a := by
    by_contra hcon
    push Not at hcon
    obtain ⟨a, ha⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := V)
      (Set.eq_univ_of_forall fun v => Set.mem_iUnion.2 (hcon v))
    exact hV a ha
  obtain ⟨⟨v, hv⟩, hv'⟩ := hex
  have hvi : v i = 0 := hv
  have ev : ∀ a, ∀ᶠ t in 𝓝[>] (0 : ℝ), l a (q0 + t • v) ≠ 0 := by
    intro a
    have hva : l a v ≠ 0 := hv' a
    by_cases h : l a q0 = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : 0 < t := ht
      rw [map_add, map_smul, h, zero_add, smul_eq_mul]
      exact mul_ne_zero ht.ne' hva
    · have hc : Continuous fun t : ℝ => l a (q0 + t • v) := by
        simp only [map_add, map_smul]; fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      exact this.eventually_ne (by simpa using h)
  obtain ⟨t, h1, h2⟩ := (((add_single_tendsto q0 v).eventually hU).and (eventually_all.2 ev)).exists
  refine ⟨_, h1, by simp [hq0, hvi], fun x hx k hk h0 => h2 (neg x, ⟨k, hk⟩) ?_⟩
  rw [hl, ← hx, f_orth M _ x (orth_neg x), Fm_inv hM]; exact h0

lemma sign_of_ins {M : Matrix ι ι ℝ} (hM : Nondegenerate M) (hI : InsF M) {i j : ι}
    (hi : M i i < 0) (hj : M j j < 0) : M i j ≤ 0 := by
  by_contra h
  push Not at h
  have hij : i ≠ j := by rintro rfl; linarith
  obtain ⟨q0, x2, hq0, hx2, -, hf⟩ := two_points hij hj h
  have hK0 : K M ∈ 𝓝 q0 := by rw [← hf]; exact (op_nz hM hx2).K_mem
  obtain ⟨q, ⟨hqK, hqP⟩, hqi, hgen⟩ := generic hM i (hq0.on i (by simp))
    (inter_mem (eventually_mem_nhds_iff.2 hK0) ((isOpen_Pos {i}).mem_nhds hq0.off))
  have hq : Base q {i} := ⟨by simpa using hqi, hqP⟩
  have hfin := finite_Fib hM q
  obtain ⟨U, hU, hdis⟩ := hfin.t2_separation
  have hqF : q ∈ Fib M q := f_nonneg M q hq.nonneg
  have hlim := add_single_tendsto q (Pi.single i 1)
  -- every solution of `q` continues
  have ev1 : ∀ x ∈ Fib M q, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y ∈ U x, f M y = q + ε • Pi.single i 1 := by
    intro x hx
    have hx : f M x = q := hx
    have hUx : U x ∈ 𝓝 x := (hU x).2.mem_nhds (hU x).1
    by_cases hxi : x i = 0
    · filter_upwards [(add_single_tendsto x (Pi.single i 1)).eventually hUx, self_mem_nhdsWithin]
        with ε h1 h2
      exact ⟨_, h1, by rw [f_add_single M hxi.ge h2, hx]⟩
    · have hO : Op M x := op_nz hM fun k => by
        by_cases hk : k = i
        · rw [hk]; exact hxi
        · exact hgen x hx k hk
      have : f M '' U x ∈ 𝓝 q := by rw [← hx]; exact hO (image_mem_map hUx)
      filter_upwards [hlim.eventually this] with ε h1
      obtain ⟨y, h2, h3⟩ := h1
      exact ⟨y, h2, h3⟩
  have ev1' := (Set.Finite.eventually_all hfin).2 ev1
  have hUq : U q ∈ 𝓝 q := (hU q).2.mem_nhds (hU q).1
  obtain ⟨ε, h1, h2, h3, h4, h6, h7⟩ := (ev1'.and ((hlim.eventually hUq).and
    (((other_tendsto M hq).eventually hUq).and ((other_f hi hq).and
      ((hlim.eventually (eventually_mem_nhds_iff.2 hqK)).and self_mem_nhdsWithin))))).exists
  have h7 : 0 < ε := h7
  choose! g hg1 hg2 using h1
  set p := q + ε • Pi.single i 1 with hp
  obtain ⟨y, hyU, hyf, hyne⟩ : ∃ y ∈ U q, f M y = p ∧ y ≠ g q := by
    by_cases hc : g q = p
    · refine ⟨_, h3, h4.2.2, ?_⟩
      rw [hc]
      intro he
      have := congrFun he i
      have h8 := h4.2.1
      rw [this, hp] at h8
      simp [hqi] at h8
      linarith
    · refine ⟨p, h2, ?_, Ne.symm hc⟩
      rw [hp, f_add_single M hqi.ge h7, f_nonneg M q hq.nonneg]
  have huniq : ∀ x ∈ Fib M q, ∀ x' ∈ Fib M q, ∀ y, y ∈ U x → y ∈ U x' → x = x' := by
    intro x hx x' hx' y h1 h2
    by_contra hne
    exact Set.disjoint_left.1 (hdis hx hx' hne) h1 h2
  have hinj : Set.InjOn g (Fib M q) := by
    intro x hx x' hx' he
    exact huniq x hx x' hx' (g x) (hg1 x hx) (by rw [he]; exact hg1 x' hx')
  have hynot : y ∉ g '' Fib M q := by
    rintro ⟨x, hx, rfl⟩
    have := huniq x hx q hqF _ (hg1 x hx) hyU
    exact hyne (by rw [this])
  have hsub : insert y (g '' Fib M q) ⊆ Fib M p := by
    rintro z (rfl | ⟨x, hx, rfl⟩)
    · exact hyf
    · exact hg2 x hx
  have hc := Set.encard_le_encard hsub
  rw [Set.encard_insert_of_notMem hynot, hinj.encard_image, hI p h6 q hqK] at hc
  exact absurd hc (not_le.2 (ENat.lt_add_one_iff (hfin.encard_lt_top.ne) |>.2 le_rfl))

theorem B0_of_ins (A : Matrix ι ι ℝ) (hA : Nondegenerate A) (hI : INS A) : B0 A :=
  ⟨hA, fun γ _ _ => sign_of_ins (hA.ppt γ) (((ins_iff A).1 hI).ppt hA γ)⟩
#print axioms B0_of_ins
end BLOCK
