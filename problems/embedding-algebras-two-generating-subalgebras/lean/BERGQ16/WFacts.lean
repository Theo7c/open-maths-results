import BERGQ16.WLayer

/-! # The invariant at the new level
If the run `x, s x, s x, …` is defined on `e_m v` for all `m`, then `v` has no component at the new level. -/
namespace BERGQ16.W
open Finsupp
open scoped Classical
universe u
variable {k M B X K J Λ : Type u} [Field k] [AddCommGroup M] [Module k M] [Ring B] [Algebra k B]

namespace Lay
variable (L : Lay k M B X K J Λ)

/-- A general map out of the source. -/
noncomputable def G {N : Type*} [AddCommGroup N] [Module k N] (f : List Bool → J → Option X → N) :
    L.Src →ₗ[k] N := Finsupp.lsum k fun w => L.bB.constr k (f w.1 w.2)

theorem G_single {N : Type*} [AddCommGroup N] [Module k N] (f : List Bool → J → Option X → N) (u j o) :
    L.G f (single (u, j) (L.bB o)) = f u j o := by simp [G]

theorem G_mem {N : Type*} [AddCommGroup N] [Module k N] (f : List Bool → J → Option X → N) (φ : L.Src)
    (S : Submodule k N) (h : ∀ u j o, L.co u j o φ ≠ 0 → f u j o ∈ S) : L.G f φ ∈ S := by
  rw [G, Finsupp.lsum_apply]
  refine Submodule.sum_mem _ fun w _ => ?_
  change L.bB.constr k (f w.1 w.2) (φ w) ∈ S
  rw [Module.Basis.constr_apply]
  refine Submodule.sum_mem _ fun o ho => S.smul_mem _ (h _ _ _ (Finsupp.mem_support_iff.1 ho))

theorem G_zero {N : Type*} [AddCommGroup N] [Module k N] (f : List Bool → J → Option X → N) (φ : L.Src)
    (h : ∀ u j o, L.co u j o φ ≠ 0 → f u j o = 0) : L.G f φ = 0 :=
  (Submodule.mem_bot k).1 (L.G_mem f φ ⊥ fun u j o ho => (Submodule.mem_bot k).2 (h u j o ho))

theorem Tp_eq : L.Tp = L.G fun u j o => o.elim 0 fun b => if IsL L.code false u then L.T u b j else 0 := rfl
theorem Φ_eq : L.Φ = L.G fun u j o => o.elim (L.arg u j) fun b => L.out u b j := rfl

theorem Tp_mem (φ : L.Src) (S : Submodule k (Big M X K)) (h : ∀ u j b, L.T u b j ∈ S) : L.Tp φ ∈ S := by
  rw [Tp_eq]
  refine L.G_mem _ _ _ fun u j o _ => ?_
  rcases o with _ | b
  · exact S.zero_mem
  · change (if _ then _ else _) ∈ S
    split_ifs
    · exact h _ _ _
    · exact S.zero_mem

theorem Tp_zero (φ : L.Src) (h : ∀ u j b, IsL L.code false u → L.co u j (some b) φ = 0) : L.Tp φ = 0 := by
  rw [Tp_eq]
  refine L.G_zero _ _ fun u j o ho => ?_
  rcases o with _ | b
  · rfl
  · change (if _ then _ else _) = _
    split_ifs with hu
    · exact (ho (h _ _ _ hu)).elim
    · rfl

/-- Standing hypotheses. -/
structure Ok (l : ℕ) : Prop where
  hl : ∀ x, (code2 L.code x).length = l
  hι : Function.Injective L.ι
  hc : ∀ j i, i.1 = L.n → L.c j i = 0
  h1 : L.bB none = 1
  li : ∀ a b c : k, a • L.m₀ + b • L.s L.m₀ + c • L.t L.m₀ = 0 → a = 0 ∧ b = 0 ∧ c = 0
  T1 : ∀ u b j i, i.1 = L.n → L.T u b j i ∈ Submodule.span k {L.m₀, L.t L.m₀}
  T2 : ∀ u b j i, i.1 = L.n → l + 2 ≤ i.2.1.length → L.T u b j i = 0

/-- Supported on factors of full words. -/
def Sup (l : ℕ) (φ : L.Src) : Prop := ∀ u j, ¬ InT (code2 L.code) l u → φ (u, j) = 0

/-- Nothing at depth `≥ D`. -/
def Van (D : ℕ) (φ : L.Src) : Prop := ∀ q, D ≤ q.length →
  (∀ b j, L.co q j (some b) φ = 0) ∧ ∀ a j, L.co (a :: q) j none φ = 0

variable {L} {l : ℕ} (ok : L.Ok l)
include ok

theorem Tp_long (φ : L.Src) (i) (hi : i.1 = L.n) (hq : l + 2 ≤ i.2.1.length) : L.Tp φ i = 0 := by
  have := L.Tp_mem φ (LinearMap.ker (Finsupp.lapply (R := k) i)) fun u j b => ok.T2 u b j i hi hq
  simpa using this

theorem Tp_span (φ : L.Src) (i) (hi : i.1 = L.n) : L.Tp φ i ∈ Submodule.span k {L.m₀, L.t L.m₀} :=
  L.Tp_mem φ ((Submodule.span k {L.m₀, L.t L.m₀}).comap (Finsupp.lapply (R := k) i))
    fun u j b => ok.T1 u b j i hi

theorem isL_length {i : Bool} {u : List Bool} (h : IsL L.code i u) : l + 2 ≤ u.length := by
  obtain ⟨y, a, rfl⟩ := h
  rw [leaf_length ok.hl]; omega

theorem co_child {φ : L.Src} (hφ : L.Sup l φ) {i : Bool} {u : List Bool} (h : IsL L.code i u) (a j o) :
    L.co (a :: u) j o φ = 0 := by
  obtain ⟨y, r, rfl⟩ := h
  rw [co_apply, hφ _ _ (cons_leaf_notMem ok.hl a _ r)]; simp

/-- A full word of the second kind with zero component. -/
theorem co_isL {φ : L.Src} (hφ : L.Sup l φ) {q : List Bool} (h : IsL L.code true q) {b : X} {j : J}
    (h0 : L.Φ φ (L.n, q, b, L.ι j) = 0) : L.co q j (some b) φ = 0 ∧ L.co (sw q) j (some b) φ = 0 := by
  rw [L.comp ok.hι ok.hc, ite_eq_right (isL_excl _ _ h), ite_eq_left h, co_child ok hφ h, co_child ok hφ h,
    Tp_long ok _ _ rfl (isL_length ok h)] at h0
  obtain ⟨h1, -, h2⟩ := ok.li (L.co q j (some b) φ) 0 (-L.co (sw q) j (some b) φ) (by
    rw [← h0]; split_ifs <;> simp [sub_eq_add_neg])
  exact ⟨h1, neg_eq_zero.1 h2⟩

theorem van_of_comp {φ : L.Src} (hφ : L.Sup l φ) {D : ℕ}
    (h0 : ∀ q, D ≤ q.length → ∀ b j, L.Φ φ (L.n, q, b, L.ι j) = 0) : L.Van D φ := by
  have hA : ∀ i q, IsL L.code i q → D ≤ q.length → ∀ b j, L.co q j (some b) φ = 0 := by
    intro i q hq hD b j
    cases i
    · have := (co_isL ok hφ (q := sw q) ((isL_sw _ _ _).2 hq) (h0 _ (by simpa using hD) b j)).2
      simpa using this
    · exact (co_isL ok hφ hq (h0 _ hD b j)).1
  intro q hD
  by_cases hf : IsL L.code false q
  · exact ⟨hA _ q hf hD, fun a j => co_child ok hφ hf _ _ _⟩
  by_cases ht : IsL L.code true q
  · exact ⟨hA _ q ht hD, fun a j => co_child ok hφ ht _ _ _⟩
  have hT : ∀ b j, L.Tp φ (L.n, q, b, L.ι j) = 0 := by
    intro b j
    by_cases hq : l + 2 ≤ q.length
    · exact Tp_long ok _ _ rfl hq
    · rw [L.Tp_zero φ fun u j b hu => hA _ u hu (by have := isL_length ok hu; omega) b j]; rfl
  have hx := fun b j => L.comp ok.hι ok.hc q b j φ
  simp only [h0 q hD, hT, ite_eq_right hf, ite_eq_right ht, sub_zero, add_zero] at hx
  have key : ∀ b j, L.co q j (some b) φ = 0 ∧ (b = L.x₀ → L.co (false :: q) j none φ = 0 ∧
      L.co (true :: q) j none φ = 0) := by
    intro b j
    have h := (hx b j).symm
    by_cases hb : b = L.x₀
    · rw [ite_eq_left hb, ← add_assoc] at h
      obtain ⟨h1, h2, h3⟩ := ok.li _ _ _ h
      exact ⟨h1, fun _ => ⟨h2, h3⟩⟩
    · rw [ite_eq_right hb] at h
      exact ⟨(ok.li _ 0 0 (by rw [← h]; simp)).1, fun h => (hb h).elim⟩
  refine ⟨fun b j => (key b j).1, fun a j => ?_⟩
  cases a
  · exact ((key L.x₀ j).2 rfl).1
  · exact ((key L.x₀ j).2 rfl).2

theorem Tp_van {φ : L.Src} {D : ℕ} (h : L.Van D φ) (q : List Bool) (hD : D ≤ q.length + 1) (b j) :
    L.Tp φ (L.n, q, b, L.ι j) = 0 := by
  by_cases hq : l + 2 ≤ q.length
  · exact Tp_long ok _ _ rfl hq
  · rw [L.Tp_zero φ fun u j b hu => (h u (by have := isL_length ok hu; omega)).1 b j]; rfl

theorem comp_of_van {φ : L.Src} {D : ℕ} (h : L.Van D φ) (q : List Bool) (hD : D ≤ q.length) (b j) :
    L.Φ φ (L.n, q, b, L.ι j) = 0 := by
  rw [L.comp ok.hι ok.hc, Tp_van ok h q (by omega), (h q hD).1, (h q hD).2, (h q hD).2,
    (h (sw q) (by simpa using hD)).1]
  split_ifs <;> simp

omit ok in
theorem co_ext {φ : L.Src} {u j} (h : ∀ o, L.co u j o φ = 0) : φ (u, j) = 0 :=
  L.bB.repr.map_eq_zero_iff.1 (Finsupp.ext h)

omit ok in
theorem eq_smul_of_co {φ : L.Src} {u j} (h : ∀ b, L.co u j (some b) φ = 0) :
    φ (u, j) = L.co u j none φ • L.bB none := by
  apply L.bB.repr.injective
  ext o
  rcases o with _ | b
  · simp [co_apply]
  · simpa [co_apply] using h b

omit ok in
/-- Left multiplication by `b` on the source. -/
theorem van_succ {φ : L.Src} {D : ℕ} (h : L.Van D φ) (b : B) :
    L.Van (D + 1) (Finsupp.mapRange.linearMap (LinearMap.mulLeft k b) φ) := by
  have h0 : ∀ q, D + 1 ≤ q.length → ∀ j, φ (q, j) = 0 := by
    intro q hq j
    refine co_ext fun o => ?_
    rcases o with _ | b
    · rcases q with _ | ⟨a, q⟩
      · simp at hq
      · exact (h q (by simpa using hq)).2 a j
    · exact (h q (by omega)).1 b j
  intro q hq
  refine ⟨fun b j => ?_, fun a j => ?_⟩
  · simp [co_apply, h0 q hq]
  · simp [co_apply, h0 (a :: q) (by simp; omega)]

/-- The new domain. -/
def Dom (L : Lay k M B X K J Λ) (l : ℕ) (H : Submodule k (Big M X K)) : Set (Big M X K) :=
  {y | ∃ h ∈ H, ∃ φ : L.Src, L.Sup l φ ∧ y = h + L.Φ φ}

theorem lead {H : Submodule k (Big M X K)} (hH : ∀ h ∈ H, ∀ i, i.1 = L.n → h i = 0)
    {ιe : Type*} (e : ιe → Module.End k M)
    (he : ∀ μ, (∀ m, e m μ ∈ Submodule.span k {L.m₀, L.t L.m₀}) → μ = 0)
    (βx : Module.End k (Big M X K))
    (hβ : ∀ h ∈ H, ∀ φ, L.Sup l φ → ∃ h' ∈ H, βx (h + L.Φ φ) =
      h' + L.Φ (Finsupp.mapRange.linearMap (LinearMap.mulLeft k (L.bB (some L.x₀))) φ))
    (v : Big M X K)
    (hv : ∀ m, ∀ i ≤ l + 2, (fun y => LL L.s (βx y))^[i] (LL (e m) v) ∈ Dom L l H) :
    ∀ i, i.1 = L.n → v i = 0 := by
  have sp : ∀ a c : k, a • L.m₀ + c • L.t L.m₀ ∈ Submodule.span k {L.m₀, L.t L.m₀} :=
    fun a c => Submodule.mem_span_pair.2 ⟨a, c, rfl⟩
  have sps : ∀ a : k, a • L.s L.m₀ ∈ Submodule.span k {L.m₀, L.t L.m₀} → a = 0 := by
    intro a ha
    obtain ⟨p, q, h⟩ := Submodule.mem_span_pair.1 ha
    have := (ok.li p (-a) q (by rw [neg_smul, ← h]; abel)).2.1
    exact neg_eq_zero.1 this
  -- components: everything except the `s`-part lies in the span
  have compS : ∀ (φ : L.Src), L.Sup l φ → ∀ q b j, ∃ z ∈ Submodule.span k {L.m₀, L.t L.m₀},
      L.Φ φ (L.n, q, b, L.ι j) = z + (if b = L.x₀ then L.co (false :: q) j none φ • L.s L.m₀ else 0) := by
    intro φ _ q b j
    have hT := Tp_span ok φ (L.n, q, b, L.ι j) rfl
    refine ⟨(if IsL L.code false q then 0 else L.co q j (some b) φ • L.m₀) +
      (if b = L.x₀ then L.co (true :: q) j none φ • L.t L.m₀ else 0) -
      (if IsL L.code true q then L.co (sw q) j (some b) φ • L.t L.m₀ else 0) + L.Tp φ (L.n, q, b, L.ι j),
      ?_, ?_⟩
    · refine add_mem (sub_mem (add_mem ?_ ?_) ?_) hT <;> split_ifs <;>
        first
        | exact Submodule.zero_mem _
        | exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [L.comp ok.hι ok.hc]; split_ifs <;> abel
  have compO : ∀ (φ : L.Src) q b κ, κ ∉ Set.range L.ι →
      L.Φ φ (L.n, q, b, κ) ∈ Submodule.span k {L.m₀, L.t L.m₀} := by
    intro φ q b κ hκ
    have := L.G_mem (fun u j o => o.elim (L.arg u j) fun b => L.out u b j) φ
      ((Submodule.span k {L.m₀, L.t L.m₀}).comap (Finsupp.lapply (R := k) (L.n, q, b, κ))) (by
      intro u j o _
      have hne : ∀ u' b', ¬ ((L.n, u', b', L.ι j) = (L.n, q, b, κ)) := by
        intro u' b' h; simp only [Prod.mk.injEq] at h; exact hκ ⟨j, h.2.2.2⟩
      rw [Submodule.mem_comap, Finsupp.lapply_apply]
      rcases o with _ | b'
      · rcases u with _ | ⟨a, u⟩
        · change L.c j _ ∈ _
          rw [ok.hc _ _ rfl]; exact zero_mem _
        · change (single (L.n, u, L.x₀, L.ι j) (L.lt a L.m₀) : Big M X K) _ ∈ _
          rw [Finsupp.single_apply, ite_eq_right (hne _ _)]; exact zero_mem _
      · change L.out u b' j _ ∈ _
        rw [out]
        split_ifs
        · rw [Finsupp.sub_apply, Finsupp.single_apply, ite_eq_right (hne _ _), sub_zero]
          exact ok.T1 _ _ _ _ rfl
        · rw [node, Finsupp.single_apply, ite_eq_right (hne _ _)]; exact zero_mem _)
    exact this
  have hv0 : ∀ m, LL (e m) v ∈ Dom L l H := fun m => hv m 0 (by omega)
  -- no component at full words of the second kind
  have hv2 : ∀ q, IsL L.code true q → ∀ b j, v (L.n, q, b, L.ι j) = 0 := by
    intro q hq b j
    refine he _ fun m => ?_
    obtain ⟨h, hh, φ, hφ, e1⟩ := hv0 m
    rw [← LL_apply, e1, Finsupp.add_apply, hH h hh _ rfl, zero_add]
    obtain ⟨z, hz, e2⟩ := compS φ hφ q b j
    rw [e2, co_child ok hφ hq, zero_smul]
    simpa using hz
  by_contra hcon
  push Not at hcon
  obtain ⟨i₁, hi₁, hi₁'⟩ := hcon
  obtain ⟨⟨n', q₀, b₀, κ⟩, hi, hmax⟩ := (v.support.filter fun i => i.1 = L.n).exists_max_image
    (fun i => i.2.1.length) ⟨i₁, by simp [hi₁, hi₁']⟩
  rw [Finset.mem_filter, Finsupp.mem_support_iff] at hi
  obtain ⟨hne, hn'⟩ := hi
  simp only at hn'
  subst hn'
  have hzero : ∀ q b κ, q₀.length < q.length → v (L.n, q, b, κ) = 0 := by
    intro q b κ hq
    by_contra h0
    have := hmax (L.n, q, b, κ) (by simp [h0])
    simp only at this; omega
  obtain ⟨m, hm⟩ : ∃ m, e m (v (L.n, q₀, b₀, κ)) ∉ Submodule.span k {L.m₀, L.t L.m₀} := by
    by_contra hc; push Not at hc; exact hne (he _ hc)
  have key : ∀ i ≤ l + 2, ∃ j₀, ∃ h ∈ H, ∃ φ : L.Src, L.Sup l φ ∧
      (fun y => LL L.s (βx y))^[i] (LL (e m) v) = h + L.Φ φ ∧ L.Van (q₀.length + 1 + i) φ ∧
      L.co (List.replicate (i + 1) false ++ q₀) j₀ none φ ≠ 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨h, hh, φ, hφ, e1⟩ := hv0 m
      have ec : ∀ q b κ, e m (v (L.n, q, b, κ)) = L.Φ φ (L.n, q, b, κ) := by
        intro q b κ
        rw [← LL_apply, e1, Finsupp.add_apply, hH h hh _ rfl, zero_add]
      rw [ec] at hm
      obtain ⟨j₀, rfl⟩ : κ ∈ Set.range L.ι := by
        by_contra hκ; exact hm (compO φ q₀ b₀ κ hκ)
      refine ⟨j₀, h, hh, φ, hφ, e1, van_of_comp ok hφ fun q hq b j => ?_, fun h0 => ?_⟩
      · rw [← ec, hzero q b _ (by omega), map_zero]
      · obtain ⟨z, hz, e2⟩ := compS φ hφ q₀ b₀ j₀
        have h0' : L.co (false :: q₀) j₀ none φ = 0 := h0
        rw [e2, h0', zero_smul] at hm
        exact hm (by simpa using hz)
    | succ i ih =>
      intro hi
      obtain ⟨j₀, h, hh, φ, hφ, e1, hV, hα⟩ := ih (by omega)
      obtain ⟨h', hh', e2⟩ := hβ h hh φ hφ
      obtain ⟨h2, hh2, φ2, hφ2, e3⟩ := hv m (i + 1) hi
      have e4 := e3
      rw [Function.iterate_succ_apply', e1, e2] at e4
      set ψ := Finsupp.mapRange.linearMap (LinearMap.mulLeft k (L.bB (some L.x₀))) φ with hψ
      set u := List.replicate (i + 1) false ++ q₀ with hu
      have hulen : u.length = q₀.length + 1 + i := by simp [hu]; omega
      have hVψ : L.Van (q₀.length + 1 + (i + 1)) ψ := van_succ hV _
      have ec : ∀ q b j, L.Φ φ2 (L.n, q, b, L.ι j) = L.s (L.Φ ψ (L.n, q, b, L.ι j)) := by
        intro q b j
        have := DFunLike.congr_fun e4 (L.n, q, b, L.ι j)
        rw [LL_apply, Finsupp.add_apply, Finsupp.add_apply, hH h' hh' _ rfl, hH h2 hh2 _ rfl, zero_add,
          zero_add] at this
        exact this.symm
      have hψu : ψ (u, j₀) = L.co u j₀ none φ • L.bB (some L.x₀) := by
        have := eq_smul_of_co (φ := φ) (u := u) (j := j₀) fun b => (hV u (by omega)).1 b j₀
        rw [hψ, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, LinearMap.mulLeft_apply, this, ok.h1,
          mul_smul_comm, mul_one]
      have huF : ∀ i, ¬ IsL L.code i u := by
        rintro i ⟨y, a, h⟩
        rw [hu, List.replicate_succ, List.cons_append] at h
        exact false_cons_ne_leaf _ _ _ h
      have cu : L.Φ ψ (L.n, u, L.x₀, L.ι j₀) = L.co u j₀ none φ • L.m₀ := by
        have hch : ∀ a, L.co (a :: u) j₀ none ψ = 0 := by
          intro a
          have : φ (a :: u, j₀) = 0 := co_ext fun o => by
            rcases o with _ | b
            · exact (hV u (by omega)).2 a j₀
            · exact (hV (a :: u) (by simp; omega)).1 b j₀
          simp [co_apply, hψ, this]
        rw [L.comp ok.hι ok.hc, Tp_van ok hVψ u (by omega), ite_eq_right (huF _), ite_eq_right (huF _), hch, hch,
          co_apply, hψu]
        simp
      refine ⟨j₀, h2, hh2, φ2, hφ2, e3, van_of_comp ok hφ2 fun q hq b j => ?_, fun h0 => hα ?_⟩
      · rw [ec, comp_of_van ok hVψ q hq, map_zero]
      · obtain ⟨z, hz, e5⟩ := compS φ2 hφ2 u L.x₀ j₀
        have h0' : L.co (false :: u) j₀ none φ2 = 0 := by
          rw [← h0, hu]; simp [List.replicate_succ]
        rw [ec, cu, h0', zero_smul, map_smul] at e5
        refine sps _ ?_
        rw [e5]; simpa using hz
  obtain ⟨j₀, h, hh, φ, hφ, -, -, hα⟩ := key (l + 2) le_rfl
  apply hα
  rw [co_apply, hφ _ _ (run_notMem ok.hl q₀)]; simp

end Lay
end BERGQ16.W
