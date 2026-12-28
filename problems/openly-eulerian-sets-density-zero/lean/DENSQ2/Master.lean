import DENSQ2.Haar
import DENSQ2.Core

/-! # From local data to the theorem -/

namespace DENSQ2
open Set Filter Topology
open scoped ENNReal

/-- What is used about the completions `D → D_p`. -/
structure LocalData {ι : Type*} (G : ι → Type*) [∀ i, CommRing (G i)] [∀ i, TopologicalSpace (G i)]
    (D : Type*) [CommRing D] [∀ i, Algebra D (G i)] where
  P : ι → Ideal D
  max : ∀ i, (P i).IsMaximal
  ne_bot : ∀ i, P i ≠ ⊥
  inj : Function.Injective P
  ball : ∀ i, ℕ → AddSubgroup (G i)
  ball_open : ∀ i e, IsOpen (ball i e : Set (G i))
  basis : ∀ i, ∀ V ∈ 𝓝 (0 : G i), ∃ e, (ball i e : Set (G i)) ⊆ V
  mem_ball : ∀ i e d, algebraMap D (G i) d ∈ ball i e ↔ d ∈ P i ^ e
  dense : ∀ i, DenseRange (algebraMap D (G i))

set_option linter.unusedSectionVars false

namespace LocalData
variable {ι : Type*} {G : ι → Type*} [∀ i, CommRing (G i)] [∀ i, TopologicalSpace (G i)]
  {D : Type*} [CommRing D] [∀ i, Algebra D (G i)] {n : ℕ} (L : LocalData G D)
  [∀ i, IsTopologicalRing (G i)]

/-- `a + p^e D_p^n`. -/
def box (i : ι) (e : ℕ) (a : Fin n → D) : Set (Fin n → G i) :=
  {y | ∀ m, y m - algebraMap D (G i) (a m) ∈ L.ball i e}

lemma emb_mem_box (i : ι) (e : ℕ) (a x : Fin n → D) :
    emb G x i ∈ L.box i e a ↔ ∀ m, x m - a m ∈ L.P i ^ e := by
  simp only [box, emb, mem_ofPred_eq, ← map_sub, L.mem_ball]

lemma box_clopen (i : ι) (e : ℕ) (a : Fin n → D) : IsClopen (L.box i e a) := by
  have h : IsClopen (L.ball i e : Set (G i)) :=
    ⟨AddSubgroup.isClosed_of_isOpen _ (L.ball_open i e), L.ball_open i e⟩
  have : L.box i e a = ⋂ m, (fun y : Fin n → G i => y m - algebraMap D (G i) (a m)) ⁻¹'
      (L.ball i e : Set (G i)) := by
    ext y; simp [box]
  rw [this]
  exact isClopen_iInter_of_finite fun m => h.preimage (by fun_prop)

include L in
/-- Every nonempty open set contains (the image of) some `c + b D^n`, `b ≠ 0`. -/
theorem coset_in_open [IsDomain D] (V : Set (Hat G n)) (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ (c : Fin n → D) (b : Ideal D), b ≠ ⊥ ∧ coset c b ⊆ emb G ⁻¹' V := by
  classical
  obtain ⟨x, hx⟩ := hne
  obtain ⟨I, u, hu, hIV⟩ := isOpen_pi_iff.1 hV x hx
  have h1 : ∀ i : I, ∃ (e : ℕ) (d : Fin n → D), ∀ y : Fin n → G i,
      (∀ m, y m - algebraMap D (G i) (d m) ∈ L.ball i e) → y ∈ u i := by
    intro i
    have hn : u i ∈ 𝓝 (x i) := (hu i i.2).1.mem_nhds (hu i i.2).2
    have hn' : (fun w : Fin n → G i => x i + w) ⁻¹' u i ∈ 𝓝 (0 : Fin n → G i) := by
      apply ContinuousAt.preimage_mem_nhds (by fun_prop)
      simpa using hn
    rw [nhds_pi, Filter.mem_pi] at hn'
    obtain ⟨J, -, t, ht, hts⟩ := hn'
    choose e he using fun m => L.basis i (t m) (ht m)
    have hopen : ∀ m e, IsOpen ((fun z => z - x i m) ⁻¹' (L.ball i e : Set (G i))) :=
      fun m e => (L.ball_open i e).preimage (by fun_prop)
    -- a common exponent
    have hco : ∃ e0, ∀ m, (L.ball i e0 : Set (G i)) ⊆ t m := by
      obtain ⟨e0, h0⟩ := L.basis i (⋂ m, t m) (Filter.iInter_mem.2 ht)
      exact ⟨e0, fun m => h0.trans (iInter_subset _ m)⟩
    obtain ⟨e0, h0⟩ := hco
    have hd : ∀ m, ∃ d : D, algebraMap D (G i) d - x i m ∈ L.ball i e0 := by
      intro m
      obtain ⟨d, hd⟩ := (L.dense i).exists_mem_open (hopen m e0) ⟨x i m, by simp⟩
      exact ⟨d, hd⟩
    choose d hd using hd
    refine ⟨e0, d, fun y hy => ?_⟩
    have : (fun m => y m - x i m) ∈ (fun w : Fin n → G i => x i + w) ⁻¹' u i := by
      apply hts
      intro m _
      apply h0 m
      have := (L.ball i e0).add_mem (hy m) (hd m)
      simpa using this
    have h2 : x i + (fun m => y m - x i m) = y := by ext m; simp
    simpa only [mem_preimage, h2] using this
  choose e d hed using h1
  have hcop : Pairwise (Function.onFun IsCoprime fun i : I => L.P i ^ e i) := by
    intro i j hij
    have : L.P i ≠ L.P j := fun h => hij (Subtype.ext (L.inj h))
    have h1 := L.max i
    have h2 := L.max j
    exact (Ideal.isCoprime_of_isMaximal this).pow
  have hc : ∀ m, ∃ c : D, ∀ i : I, c - d i m ∈ L.P i ^ e i := by
    intro m
    obtain ⟨c, hc⟩ := Ideal.exists_forall_sub_mem_ideal hcop (fun i => d i m)
    exact ⟨c, hc⟩
  choose c hc using hc
  refine ⟨c, ∏ i : I, L.P i ^ e i, ?_, ?_⟩
  · rw [← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]
    exact fun i _ => pow_ne_zero _ (L.ne_bot i)
  · intro y hy
    apply hIV
    intro i hi
    apply hed ⟨i, hi⟩
    intro m
    have h3 : y m - c m ∈ L.P i ^ e ⟨i, hi⟩ :=
      (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ (⟨i, hi⟩ : I)))) (hy m)
    have := Ideal.add_mem _ h3 (hc m ⟨i, hi⟩)
    simp only [emb, ← map_sub, L.mem_ball]
    simpa using this

lemma eventually_notMem [IsDomain D] [IsNoetherianRing D] (i : ι) {d : D} (hd : d ≠ 0) :
    ∀ᶠ e in atTop, d ∉ L.P i ^ e := by
  have h := Ideal.iInf_pow_eq_bot_of_isDomain (L.P i) (L.max i).ne_top
  have : d ∉ ⨅ e, L.P i ^ e := by rw [h]; simpa using hd
  simp only [Ideal.mem_iInf, not_forall] at this
  obtain ⟨e0, h0⟩ := this
  exact eventually_atTop.2 ⟨e0, fun e he h' => h0 (Ideal.pow_le_pow_right he h')⟩

lemma eventually_sep [IsDomain D] [IsNoetherianRing D] (i : ι) {x y : Fin n → D} (h : x ≠ y) :
    ∀ᶠ e in atTop, ¬ ∀ m, x m - y m ∈ L.P i ^ e := by
  obtain ⟨m, hm⟩ := Function.ne_iff.1 h
  exact (L.eventually_notMem i (sub_ne_zero.2 hm)).mono fun e he h' => he (h' m)

include L in
lemma infinite [Infinite ι] : Infinite D := by
  by_contra h
  rw [not_infinite_iff_finite] at h
  have : Finite (Ideal D) := Finite.of_injective (fun I : Ideal D => (I : Set D)) SetLike.coe_injective
  exact (Finite.of_injective _ L.inj).not_infinite ‹_›

lemma haar_box_eq [∀ i, CompactSpace (G i)] (i : ι) (e : ℕ) (a b : Fin n → D) :
    haar G {x : Hat G n | x i ∈ L.box i e a} = haar G {x : Hat G n | x i ∈ L.box i e b} := by
  rw [← haar_translate (emb G (b - a)) {x : Hat G n | x i ∈ L.box i e b}]
  congr 1
  ext x
  simp only [box, mem_ofPred_eq, mem_preimage, emb, Pi.add_apply, Pi.sub_apply, map_sub]
  refine forall_congr' fun m => ?_
  rw [show algebraMap D (G i) (b m) - algebraMap D (G i) (a m) + x i m - algebraMap D (G i) (b m)
    = x i m - algebraMap D (G i) (a m) by ring]

include L in
lemma eventually_haar_box [∀ i, CompactSpace (G i)] [IsDomain D] [IsNoetherianRing D] [Infinite ι]
    [NeZero n] (i : ι) (a : Fin n → D) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∀ᶠ e in atTop, haar G {x : Hat G n | x i ∈ L.box i e a} ≤ δ := by
  have := L.infinite
  obtain ⟨N, hN⟩ := ENNReal.exists_inv_nat_lt hδ
  obtain ⟨F, hF⟩ := Infinite.exists_subset_card_eq (Fin n → D) N
  have hsep : ∀ᶠ e in atTop, ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ¬ ∀ m, x m - y m ∈ L.P i ^ e := by
    simp only [Filter.eventually_all_finset]
    intro x _ y _
    by_cases h : x = y
    · simp [h]
    · exact (L.eventually_sep i h).mono fun _ h' _ => h'
  refine hsep.mono fun e he => ?_
  have := card_mul_haar_le F (fun t => {x : Hat G n | x i ∈ L.box i e t})
    (haar G {x : Hat G n | x i ∈ L.box i e a})
    (fun t _ => (L.box_clopen i e t).isOpen.preimage (continuous_apply i))
    (by
      intro s hs t ht hst
      refine Set.disjoint_left.2 fun x hxs hxt => he s hs t ht hst fun m => ?_
      rw [← L.mem_ball, map_sub]
      have := (L.ball i e).sub_mem (hxt m) (hxs m)
      simpa using this)
    (fun t _ => L.haar_box_eq i e t a)
  rw [hF] at this
  refine le_trans ?_ hN.le
  rw [ENNReal.le_inv_iff_mul_le, mul_comm]
  exact this

include L in
/-- The construction, with a protected set `Prot` and an extra condition `Q` that holds
for all large exponents. -/
theorem master [∀ i, CompactSpace (G i)] [∀ i, T2Space (G i)] [∀ i, SecondCountableTopology (G i)]
    [IsDomain D] [IsNoetherianRing D] [Countable D] [Countable ι] [Infinite ι] [NeZero n]
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (E : ℕ → Set (Fin n → D))
    (hE : ∀ j c (b : Ideal D), b ≠ ⊥ → ¬ coset c b ⊆ E j) (Prot : Set (Fin n → D))
    (Q : ℕ → (Fin n → D) → ι → ℕ → Prop) (hQ : ∀ j z i, ∀ᶠ e in atTop, Q j z i e) :
    ∃ X : Set (Fin n → D), IsClosedIn G X ∧ OpenlyEulerian G X ∧
      ENNReal.ofReal (1 - ε) ≤ haar G (hat G X) ∧
      (∃ k : ℕ → Fin n → D, ∀ a ∈ X, a ∈ Prot ∨ ∃ j, a = k j ∧ k j ∉ E j) ∧
      ∃ q : ℕ → (Fin n → D) × ι × ℕ, ∀ a ∉ X, ∃ j, (q j).1 ∉ Prot ∧
        Q j (q j).1 (q j).2.1 (q j).2.2 ∧ ∀ m, a m - (q j).1 m ∈ L.P (q j).2.1 ^ (q j).2.2 := by
  classical
  have hδ : ∀ j : ℕ, ENNReal.ofReal (ε / 2 / 2 ^ j) ≠ 0 := fun j => by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  obtain ⟨U, hU, hcl, ⟨k, hk⟩, P, hP, hcov⟩ := core (G := fun i => Fin n → G i) (emb G) E Prot
    (fun j z i W => ∃ e, W = L.box i e z ∧ Q j z i e ∧
      haar G {x : Hat G n | x i ∈ W} ≤ ENNReal.ofReal (ε / 2 / 2 ^ j))
    (by
      intro j V hV hne
      obtain ⟨c, b, hb, hcb⟩ := L.coset_in_open V hV hne
      obtain ⟨x, hx, hxE⟩ := not_subset.1 (hE j c b hb)
      exact ⟨x, hcb hx, hxE⟩)
    (by
      intro j a K S haK
      obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset S
      have hs : ∀ᶠ e in atTop, ∀ k ∈ K, ¬ ∀ m, k m - a m ∈ L.P i ^ e := by
        rw [Filter.eventually_all_finset]
        exact fun k hk => L.eventually_sep i fun h => haK (h ▸ hk)
      obtain ⟨e, he1, he2, he3⟩ :=
        (hs.and ((hQ j a i).and (L.eventually_haar_box i a (hδ j)))).exists
      exact ⟨i, hi, L.box i e a, L.box_clopen i e a, (L.emb_mem_box i e a a).2 (by simp),
        fun k hk h => he1 k hk ((L.emb_mem_box i e a k).1 h), e, rfl, he2, he3⟩)
  have hhat : hat G (emb (D := D) G ⁻¹' univ.pi U) = univ.pi U := hcl
  have hmeas : ENNReal.ofReal (1 - ε) ≤ haar G (univ.pi U) := by
    have hPj : ∀ j, haar G (P j) ≤ ENNReal.ofReal (ε / 2 / 2 ^ j) := by
      intro j
      rcases hP j with h | ⟨z, -, i, W, ⟨e, -, -, h⟩, h'⟩
      · rw [h, haar_empty]; exact zero_le
      · rw [h']; exact h
    have hc : haar G (univ.pi U)ᶜ ≤ ENNReal.ofReal ε :=
      calc _ ≤ ∑' j, haar G (P j) := (haar_mono hcov).trans (haar_iUnion_le P)
        _ ≤ ∑' j : ℕ, ENNReal.ofReal (ε / 2 / 2 ^ j) := ENNReal.tsum_le_tsum hPj
        _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
            (summable_geometric_two' ε), tsum_geometric_two']
    rw [ENNReal.ofReal_sub _ h0.le, ENNReal.ofReal_one, tsub_le_iff_right]
    exact (one_le_haar_add_compl (univ.pi U)).trans (by gcongr)
  have hne : (univ.pi U).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    rw [h, haar_empty] at hmeas
    have := ENNReal.ofReal_eq_zero.1 (le_antisymm hmeas zero_le)
    linarith
  refine ⟨emb (D := D) G ⁻¹' univ.pi U, ?_, ?_, ?_, ⟨k, hk⟩, ?_⟩
  · rw [IsClosedIn, hhat]
  · have hloc : ∀ i, loc G (emb (D := D) G ⁻¹' univ.pi U) i = U i := by
      intro i
      have h2 : (fun (x : Fin n → D) m => algebraMap D (G i) (x m)) '' (emb (D := D) G ⁻¹' univ.pi U) =
          (fun x : Hat G n => x i) '' (emb G '' (emb (D := D) G ⁻¹' univ.pi U)) := by
        rw [image_image]; rfl
      have h3 : IsClosedMap (fun x : Hat G n => x i) := (continuous_apply i).isClosedMap
      rw [loc, h2, h3.closure_image_eq_of_continuous (continuous_apply i), hcl]
      obtain ⟨x0, hx0⟩ := hne
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx i trivial
      · intro hy
        refine ⟨Function.update x0 i y, fun m _ => ?_, by simp⟩
        by_cases hm : m = i
        · subst hm; simpa using hy
        · simpa [hm] using hx0 m trivial
    refine ⟨?_, fun i => by rw [hloc]; exact (hU i).isOpen⟩
    rw [hhat]
    congr 1
    ext1 i
    exact (hloc i).symm
  · rw [hhat]; exact hmeas
  · obtain ⟨i0⟩ : Nonempty ι := inferInstance
    have : ∀ j, ∃ q : (Fin n → D) × ι × ℕ, ∀ a, emb G a ∈ P j → q.1 ∉ Prot ∧ Q j q.1 q.2.1 q.2.2 ∧
        ∀ m, a m - q.1 m ∈ L.P q.2.1 ^ q.2.2 := by
      intro j
      rcases hP j with h | ⟨z, hz, i, W, ⟨e, hW, hq, -⟩, h'⟩
      · exact ⟨(0, i0, 0), fun a ha => by simp [h] at ha⟩
      · refine ⟨(z, i, e), fun a ha => ⟨hz, hq, ?_⟩⟩
        rw [h', hW] at ha
        exact (L.emb_mem_box i e z a).1 ha
    choose q hq using this
    refine ⟨q, fun a ha => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov ha)
    exact ⟨j, hq j a hj⟩

include L in
/-- Theorem 1(a) from local data. -/
theorem theorem1a [∀ i, CompactSpace (G i)] [∀ i, T2Space (G i)]
    [∀ i, SecondCountableTopology (G i)]
    [IsDomain D] [IsNoetherianRing D] [Countable D] [Countable ι] [Infinite ι] [NeZero n] :
    Theorem1a G D n := by
  intro ε h0 h1 E hE
  obtain ⟨X, h2, h3, h4, ⟨k, hk⟩, -⟩ := L.master h0 h1 E hE ∅ (fun _ _ _ _ => True)
    (fun _ _ _ => by simp)
  refine ⟨X, h2, h3, h4, {j | k j ∈ X ∧ k j ∉ E j}, k, ?_, fun j hj => hj.2⟩
  ext a
  constructor
  · intro ha
    rcases hk a ha with h | ⟨j, rfl, hj⟩
    · exact absurd h (by simp)
    · exact ⟨j, ⟨ha, hj⟩, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact hj.1

end LocalData
end DENSQ2
