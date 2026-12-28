import BERGQ16.WEval

/-! # One full step -/
namespace BERGQ16.W
open Finsupp Cardinal
open scoped Classical
universe u
variable {k M B X K E R : Type u} [Field k] [AddCommGroup M] [Module k M] [Ring B] [Algebra k B]

/-- The input of the core theorem. -/
structure Par (k M B X E R : Type u) [Field k] [AddCommGroup M] [Module k M] [Ring B] [Algebra k B] where
  bB : Module.Basis (Option X) k B
  x₀ : X
  s : Module.End k M
  t : Module.End k M
  m₀ : M
  code : E × R → List Bool
  l : ℕ
  e : E → Module.End k M
  G : X → R → Module.End k M

namespace Par
variable (P : Par k M B X E R)

structure Ok : Prop where
  hl : ∀ x, (code2 P.code x).length = P.l
  hc : Function.Injective (code2 P.code)
  h1 : P.bB none = 1
  li : ∀ a b c : k, a • P.m₀ + b • P.s P.m₀ + c • P.t P.m₀ = 0 → a = 0 ∧ b = 0 ∧ c = 0
  he : ∀ μ, (∀ m, P.e m μ ∈ Submodule.span k {P.m₀, P.t P.m₀}) → μ = 0

def lt (a : Bool) : Module.End k M := if a then P.t else P.s

/-- The full word of kind `i`. -/
def word (y : E × R) (i : Bool) : List Bool := leaf (code2 P.code) (y, i) (P.l + 2)

/-- The operator of a word under the action `β`. -/
noncomputable def evl (β : B →ₗ[k] Module.End k (Big M X K)) (u : List Bool) : Module.End k (Big M X K) :=
  ev P.lt (β (P.bB (some P.x₀))) u

/-- The relation: `Σ b w(m,r,0) e_m + t Σ b w(m,r,1) e_m`. -/
noncomputable def wd [Fintype E] (β : B →ₗ[k] Module.End k (Big M X K)) (b : X) (r : R) :
    Module.End k (Big M X K) :=
  (∑ m, β (P.bB (some b)) * P.evl β (P.word (m, r) false) * LL (P.e m)) +
    LL P.t * ∑ m, β (P.bB (some b)) * P.evl β (P.word (m, r) true) * LL (P.e m)

/-- The state after `n` steps. -/
structure St [Fintype E] (n : ℕ) (H : Submodule k (Big M X K)) (β : B →ₗ[k] Module.End k (Big M X K)) : Prop where
  le : H ≤ Lv k M X K (n + 1)
  one : ∀ h ∈ H, β 1 h = h
  mul : ∀ b b', ∀ h ∈ H, β (b * b') h = β b (β b' h)
  mem : ∀ b, ∀ h ∈ H, β b h ∈ H
  inv : ∀ v ∈ Lv k M X K (n + 1),
    (∀ m, ∀ i ≤ P.l + 2, P.evl β (List.replicate i false) (LL (P.e m) v) ∈ H) → v ∈ Lv k M X K n
  dom : ∀ v ∈ Lv k M X K n, ∀ y i u, u <:+ P.word y i → ∀ m, P.evl β u (LL (P.e m) v) ∈ H
  rel : ∀ v ∈ Lv k M X K n, ∀ b r, P.wd β b r v = LL (P.G b r) v

/-- The start: `B` acts nowhere. -/
theorem st_zero [Fintype E] (ok : P.Ok) : P.St (K := K) 0 ⊥ 0 where
  le := bot_le
  one := by rintro h rfl; simp
  mul := by rintro b b' h rfl; simp
  mem := by rintro b h rfl; simp
  inv := fun v _ hv => by
    rw [mem_Lv]
    intro i _
    refine ok.he _ fun m => ?_
    have h1 : LL (P.e m) v = 0 := by
      have := hv m 0 (Nat.zero_le _)
      simpa [evl, ev] using this
    rw [← LL_apply, h1]
    exact Submodule.zero_mem _
  dom := fun v hv y i u _ m => by
    have : v = 0 := Finsupp.ext fun i => hv i (Nat.zero_le _)
    rw [this, map_zero, map_zero]; exact Submodule.zero_mem _
  rel := fun v hv b r => by
    have : v = 0 := Finsupp.ext fun i => hv i (Nat.zero_le _)
    rw [this, map_zero, map_zero]

/-- Where the free parameters must live. -/
def Qs (N : ℕ) : Submodule k (Big M X K) where
  carrier := {z | (∀ i, N + 1 ≤ i.1 → z i = 0) ∧ ∀ i, i.1 = N →
    z i ∈ Submodule.span k {P.m₀, P.t P.m₀} ∧ (P.l + 2 ≤ i.2.1.length → z i = 0)}
  add_mem' := by
    intro a b ha hb
    refine ⟨fun i h => by rw [Finsupp.add_apply, ha.1 i h, hb.1 i h, add_zero],
      fun i h => ⟨add_mem (ha.2 i h).1 (hb.2 i h).1, fun h' => by
        rw [Finsupp.add_apply, (ha.2 i h).2 h', (hb.2 i h).2 h', add_zero]⟩⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => ⟨Submodule.zero_mem _, fun _ => rfl⟩⟩
  smul_mem' := by
    intro c z hz
    refine ⟨fun i h => by rw [Finsupp.smul_apply, hz.1 i h, smul_zero],
      fun i h => ⟨Submodule.smul_mem _ _ (hz.2 i h).1, fun h' => by
        rw [Finsupp.smul_apply, (hz.2 i h).2 h', smul_zero]⟩⟩

theorem Lv_le_Qs (N : ℕ) : Lv k M X K N ≤ P.Qs N := fun z hz =>
  ⟨fun i h => hz i (by omega), fun i h => by rw [hz i h.ge]; exact ⟨Submodule.zero_mem _, fun _ => rfl⟩⟩

theorem single_mem_Qs {N : ℕ} {q : List Bool} (hq : q.length < P.l + 2) (b : X) (κ : K) {m : M}
    (hm : m ∈ Submodule.span k {P.m₀, P.t P.m₀}) : (single (N, q, b, κ) m : Big M X K) ∈ P.Qs N := by
  refine ⟨fun i h => ?_, fun i _ => ⟨?_, fun h => ?_⟩⟩
  · rw [Finsupp.single_apply, ite_eq_right]; rintro rfl; simp at h
  · rw [Finsupp.single_apply]; split_ifs
    · exact hm
    · exact Submodule.zero_mem _
  · rw [Finsupp.single_apply, ite_eq_right]; rintro rfl; simp at h; omega

variable [Fintype E]

theorem step (ok : P.Ok) (hK : Module.rank k (Big M X K) ≤ #K) {n : ℕ} {H : Submodule k (Big M X K)}
    {β : B →ₗ[k] Module.End k (Big M X K)} (st : P.St n H β) :
    ∃ (H' : Submodule k (Big M X K)) (β' : B →ₗ[k] Module.End k (Big M X K)), P.St (n + 1) H' β' ∧
      H ≤ H' ∧ (∀ b, ∀ h ∈ H, β' b h = β b h) ∧ Lv k M X K (n + 1) ≤ H' ∧
      ∀ v ∈ Lv k M X K (n + 1), v ∉ H → ∀ b, β' b v = 0 → b = 0 := by
  obtain ⟨J, ι, c, Pj, γ, hι, hcW, hP, hdec, hPH, hcl⟩ := exists_compl hK H (Lv k M X K (n + 1)) st.le
  let o : List Bool → Module.End k (Big M X K) := ev P.lt (β (P.bB (some P.x₀)) * Pj)
  let nd : List Bool → X → J → Big M X K := fun u b j => single (n + 1, u, b, ι j) P.m₀
  let low : E × R → Bool → X → Module.End k (Big M X K) := fun y i b =>
    β (P.bB (some b)) * Pj * o (P.word y i) + ∑ q ∈ Finset.range (P.l + 2),
      linearCombination k (nd ((P.word y i).take q) b) ∘ₗ γ ∘ₗ o ((P.word y i).drop q)
  let κ : Big M X K →ₗ[k] (E × Fin (P.l + 3) → (J →₀ k)) :=
    LinearMap.pi fun p => γ ∘ₗ o (List.replicate (P.l + 2 - p.2) false) ∘ₗ LL (P.e p.1)
  let τ : X → R → Module.End k (Big M X K) := fun b r => LL (P.G b r) -
    (∑ m, low (m, r) false b * LL (P.e m)) - LL P.t * ∑ m, low (m, r) true b * LL (P.e m)
  have hoL : ∀ u, ∀ v ∈ Lv k M X K (n + 1), o u v ∈ Lv k M X K (n + 1) := fun u v hv =>
    ev_mem (βx := β (P.bB (some P.x₀)) * Pj) (fun v _ => st.le (st.mem _ (Pj v) (hP v))) u hv
  -- old values of words that stay in `H`
  have hoev : ∀ u v, (∀ u', u' <:+ u → P.evl β u' v ∈ H) → o u v = P.evl β u v := fun u v h =>
    ev_congr (H := H) (β₂ := β (P.bB (some P.x₀)) * Pj)
      (fun v hv => by rw [Module.End.mul_apply, (hPH v hv).1]) u h
  have hker : ∀ b r, ∀ v ∈ Lv k M X K (n + 1), κ v = 0 → τ b r v = 0 := by
    intro b r v hv h0
    have hγ : ∀ m, ∀ i ≤ P.l + 2, γ (o (List.replicate i false) (LL (P.e m) v)) = 0 := by
      intro m i hi
      have := congrFun h0 (m, ⟨P.l + 2 - i, by omega⟩)
      have e : P.l + 2 - (P.l + 2 - i) = i := by omega
      simpa [κ, e] using this
    have hrun : ∀ m, ∀ i ≤ P.l + 2, P.evl β (List.replicate i false) (LL (P.e m) v) ∈ H := by
      intro m i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hi
        have h1 : o (List.replicate i false) (LL (P.e m) v) = P.evl β (List.replicate i false) (LL (P.e m) v) := by
          rcases i with _ | i
          · rfl
          · change LL _ (β _ (Pj (o (List.replicate i false) _))) = LL _ (β _ (P.evl β (List.replicate i false) _))
            have h2 : o (List.replicate i false) (LL (P.e m) v) =
                P.evl β (List.replicate i false) (LL (P.e m) v) := by
              refine hoev _ _ fun u' hu' => ?_
              obtain ⟨j, hj⟩ : ∃ j, u' = List.replicate j false :=
                ⟨u'.length, List.eq_replicate_iff.2 ⟨rfl, fun x hx =>
                  List.eq_of_mem_replicate (hu'.subset hx)⟩⟩
              have hle := hu'.length_le
              rw [hj, List.length_replicate, List.length_replicate] at hle
              rw [hj]
              exact ih j (by omega) (by omega)
            rw [h2, (hPH _ (ih i (by omega) (by omega))).1]
        have h3 := hdec _ (hoL (List.replicate i false) _ (LL_mem_Lv (P.e m) hv))
        rw [hγ m i hi, map_zero, add_zero] at h3
        rw [← h1, h3]
        exact hP _
    have hvn := st.inv v hv hrun
    have hlow : ∀ m i, low (m, r) i b (LL (P.e m) v) =
        β (P.bB (some b)) (P.evl β (P.word (m, r) i) (LL (P.e m) v)) := by
      intro m i
      have hd := fun u hu => st.dom v hvn (m, r) i u hu m
      have ho : ∀ u, u <:+ P.word (m, r) i → o u (LL (P.e m) v) = P.evl β u (LL (P.e m) v) := fun u hu =>
        hoev _ _ fun u' hu' => hd u' (hu'.trans hu)
      have hz : ∀ q, γ (o ((P.word (m, r) i).drop q) (LL (P.e m) v)) = 0 := fun q => by
        rw [ho _ (List.drop_suffix _ _)]; exact (hPH _ (hd _ (List.drop_suffix _ _))).2
      simp only [low, LinearMap.add_apply, Module.End.mul_apply, LinearMap.sum_apply, LinearMap.comp_apply, hz,
        map_zero, Finset.sum_const_zero, add_zero]
      rw [ho _ List.suffix_rfl, (hPH _ (hd _ List.suffix_rfl)).1]
    have hr := st.rel v hvn b r
    simp only [wd, LinearMap.add_apply, LinearMap.sum_apply, Module.End.mul_apply] at hr
    simp only [τ, LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply, hlow]
    rw [← hr]; abel
  have hτQ : ∀ b r, ∀ v ∈ Lv k M X K (n + 1), τ b r v ∈ P.Qs (n + 1) := by
    intro b r v hv
    have hL := P.Lv_le_Qs (K := K) (X := X) (n + 1)
    have h1 : ∀ m i, ∀ f : Module.End k M, f P.m₀ ∈ Submodule.span k {P.m₀, P.t P.m₀} →
        LL f (low (m, r) i b (LL (P.e m) v)) ∈ P.Qs (n + 1) := by
      intro m i f hf
      simp only [low, LinearMap.add_apply, Module.End.mul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_add,
        map_sum]
      refine add_mem (hL (LL_mem_Lv _ (st.le (st.mem _ _ (hP _))))) (Submodule.sum_mem _ fun q hq => ?_)
      rw [linearCombination_apply, Finsupp.sum, map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      change LL f (single _ _) ∈ _
      rw [LL_single]
      refine P.single_mem_Qs ?_ _ _ hf
      rw [List.length_take]
      have := Finset.mem_range.1 hq
      omega
    simp only [τ, LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply]
    refine sub_mem (sub_mem (hL (LL_mem_Lv _ hv)) (Submodule.sum_mem _ fun m _ => ?_)) ?_
    · have h2 := h1 m false 1 (Submodule.subset_span (by simp))
      have e : (LL (1 : Module.End k M) : Module.End k (Big M X K)) = 1 := by ext; simp
      rwa [e] at h2
    · rw [map_sum]
      exact Submodule.sum_mem _ fun m _ => h1 m true P.t (Submodule.subset_span (by simp))
  have hT := fun b r => exists_factor (Lv k M X K (n + 1)) (P.Qs (n + 1)) (τ b r) κ (hτQ b r) (hker b r)
  choose Tg hTg hTgQ using hT
  let T : List Bool → X → J → Big M X K := fun u b j =>
    if h : ∃ p : E × R × Fin (P.l + 3), u = leaf (code2 P.code) ((p.1, p.2.1), false) p.2.2 then
      Tg b h.choose.2.1 (Pi.single (h.choose.1, h.choose.2.2) (single j 1)) else 0
  have hTl : ∀ m r (a : Fin (P.l + 3)) b j, T (leaf (code2 P.code) ((m, r), false) a) b j =
      Tg b r (Pi.single (m, a) (single j 1)) := by
    intro m r a b j
    have h : ∃ p : E × R × Fin (P.l + 3),
        leaf (code2 P.code) ((m, r), false) a = leaf (code2 P.code) ((p.1, p.2.1), false) p.2.2 := ⟨(m, r, a), rfl⟩
    obtain ⟨h1, h2⟩ := leaf_inj ok.hl ok.hc h.choose_spec
    simp only [Prod.mk.injEq, and_true] at h1
    have h3 := Fin.ext h2
    simp only [T, dite_eq_left h]
    rw [← h1.1, ← h1.2, ← h3]
  have hTQ : ∀ u b j, T u b j ∈ P.Qs (n + 1) := by
    intro u b j
    simp only [T]; split_ifs
    · exact hTgQ _ _ _
    · exact Submodule.zero_mem _
  let L : Lay k M B X K J (E × R) :=
    { bB := P.bB, x₀ := P.x₀, s := P.s, t := P.t, m₀ := P.m₀, code := P.code, n := n + 1, ι := ι, c := c, T := T }
  have okL : L.Ok P.l :=
    { hl := ok.hl, hι := hι, hc := fun j i hi => hcW j i (le_of_eq hi.symm), h1 := ok.h1, li := ok.li
      T1 := fun u b j i hi => ((hTQ u b j).2 i hi).1
      T2 := fun u b j i hi => ((hTQ u b j).2 i hi).2 }
  have hHn : ∀ h ∈ H, ∀ i, i.1 = L.n → h i = 0 := fun h hh i hi => st.le hh i (le_of_eq hi.symm)
  obtain ⟨β', hβ'⟩ := Lay.exists_act okL hHn hcl β
  have X' : L.Ext P.l H β β' Pj γ := ⟨ok.h1, hβ', hP, hdec, st.le, st.mem⟩
  have hD : ∀ y ∈ L.domS P.l H, ∃ h ∈ H, ∃ φ, L.Sup P.l φ ∧ y = h + L.Φ φ := fun y hy => (L.mem_domS _).1 hy
  have hmuS : ∀ b φ, L.Sup P.l φ → L.Sup P.l (L.mu b φ) := fun b φ hφ u j hu => by
    rw [L.mu_apply, hφ u j hu, mul_zero]
  have hcΦ : ∀ ζ, linearCombination k c ζ =
      L.Φ (linearCombination k (fun j => (single (([] : List Bool), j) (L.bB none) : L.Src)) ζ) := fun ζ => by
    rw [Finsupp.apply_linearCombination]
    exact congrArg (fun f => linearCombination k f ζ) (funext fun j => (L.Φ_none [] j).symm)
  refine ⟨L.domS P.l H, β', ?_, le_sup_left, fun b h hh => X'.act_old b hh, fun v hv => ?_, fun v hv hvH b hb => ?_⟩
  · constructor
    · -- level
      refine sup_le (st.le.trans (Lv_mono (by omega))) ?_
      rintro _ ⟨φ, -, rfl⟩
      rw [L.Φ_eq]
      refine L.G_mem _ _ _ fun u j o _ => ?_
      rcases o with _ | b
      · rcases u with _ | ⟨a, u⟩
        · exact Lv_mono (by omega) (hcW j)
        · exact single_mem_Lv (by change n + 1 < n + 1 + 1; omega) _
      · change L.out u b j ∈ _
        rw [Lay.out]
        split_ifs
        · exact sub_mem (hTQ u b j).1 (single_mem_Lv (by change n + 1 < n + 1 + 1; omega) _)
        · exact single_mem_Lv (by change n + 1 < n + 1 + 1; omega) _
    · intro y hy
      obtain ⟨h, hh, φ, hφ, rfl⟩ := hD y hy
      rw [hβ' _ _ hh _ hφ, st.one h hh]
      congr 2; ext w : 1; simp
    · intro b b' y hy
      obtain ⟨h, hh, φ, hφ, rfl⟩ := hD y hy
      rw [hβ' _ _ hh _ hφ, hβ' _ _ hh _ hφ, hβ' _ _ (st.mem _ _ hh) _ (hmuS _ _ hφ), st.mul _ _ h hh]
      congr 2; ext w : 1; simp [mul_assoc]
    · intro b y hy
      obtain ⟨h, hh, φ, hφ, rfl⟩ := hD y hy
      rw [hβ' _ _ hh _ hφ]
      exact (L.mem_domS _).2 ⟨_, st.mem _ _ hh, _, hmuS _ _ hφ, rfl⟩
    · -- the invariant
      intro v hv hrun
      have h0 := Lay.lead okL hHn P.e ok.he (β' (P.bB (some P.x₀)))
        (fun h hh φ hφ => ⟨_, st.mem _ _ hh, hβ' _ h hh φ hφ⟩) v (fun m i hi => by
          have h1 := hrun m i hi
          rw [evl, ev_run] at h1
          exact (L.mem_domS _).1 h1)
      intro i hi
      rcases Nat.lt_or_ge (n + 1) i.1 with h | h
      · exact hv i (by omega)
      · exact h0 i (le_antisymm h hi)
    · intro v hv y i u hu m
      exact X'.ev_dom ok.hl u hu (LL_mem_Lv _ hv)
    · -- the relation
      intro v hv b r
      have hval : ∀ m i, β' (P.bB (some b)) (P.evl β' (P.word (m, r) i) (LL (P.e m) v)) =
          low (m, r) i b (LL (P.e m) v) + ∑ a : Fin (P.l + 3),
            linearCombination k (fun j => L.out (leaf (code2 P.code) ((m, r), i) a) b j) (κ v (m, a)) := by
        intro m i
        have hw : LL (P.e m) v ∈ Lv k M X K L.n := LL_mem_Lv _ hv
        have hsuf : P.word (m, r) i <:+ leaf (code2 L.code) ((m, r), i) (P.l + 2) := List.suffix_rfl
        have h1 := X'.act_sum (inT_take hsuf) hw (X'.ev_eq ok.hl _ hsuf hw) b
        refine h1.trans ?_
        have hlen : (P.word (m, r) i).length + 1 = (P.l + 2) + (P.l + 3) := by
          rw [word, leaf_length ok.hl]; omega
        rw [hlen, Finset.sum_range_add, ← add_assoc, Finset.sum_range (n := P.l + 3)]
        congr 1
        · simp only [low, LinearMap.add_apply, Module.End.mul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
          refine congrArg₂ _ rfl (Finset.sum_congr rfl fun q hq => ?_)
          refine congrArg (fun f => linearCombination k f _) (funext fun j => ?_)
          rw [Lay.out, ite_eq_right]
          · rfl
          · rintro ⟨y, a, h⟩
            exact take_short_ne_leaf ok.hl (Finset.mem_range.1 hq) _ _ h
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [word, take_leaf ok.hl _ _ (by omega), drop_leaf ok.hl]
          rfl
      have hout1 : ∀ m (a : Fin (P.l + 3)) ζ,
          linearCombination k (fun j => L.out (leaf (code2 P.code) ((m, r), true) a) b j) ζ =
            linearCombination k (nd (leaf (code2 P.code) ((m, r), true) a) b) ζ := by
        intro m a ζ
        refine congrArg (fun f => linearCombination k f ζ) (funext fun j => ?_)
        rw [Lay.out, ite_eq_right (isL_excl _ _ ⟨_, _, rfl⟩)]; rfl
      have hout0 : ∀ m (a : Fin (P.l + 3)) ζ,
          linearCombination k (fun j => L.out (leaf (code2 P.code) ((m, r), false) a) b j) ζ =
            Tg b r (Pi.single (m, a) ζ) -
              LL P.t (linearCombination k (nd (leaf (code2 P.code) ((m, r), true) a) b) ζ) := by
        intro m a ζ
        have e1 : Tg b r (Pi.single (m, a) ζ) =
            linearCombination k (fun j => Tg b r (Pi.single (m, a) (single j 1))) ζ := by
          have : Tg b r ∘ₗ LinearMap.single k (fun _ => J →₀ k) (m, a) =
              linearCombination k (fun j => Tg b r (Pi.single (m, a) (single j 1))) := by
            ext j : 2; simp
          exact LinearMap.congr_fun this ζ
        rw [e1, Finsupp.apply_linearCombination]
        simp only [linearCombination_apply, Finsupp.sum, ← Finset.sum_sub_distrib, ← smul_sub]
        refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
        rw [Lay.out, ite_eq_left ⟨_, _, rfl⟩, sw_leaf]
        change T _ b j - _ = _
        rw [hTl]
        simp only [Function.comp, nd, LL_single]
        rfl
      have hsum : ∑ m, ∑ a : Fin (P.l + 3), Tg b r (Pi.single (m, a) (κ v (m, a))) = τ b r v := by
        rw [← hTg b r v hv, ← Fintype.sum_prod_type', ← map_sum, Finset.univ_sum_single]
      simp only [wd, LinearMap.add_apply, LinearMap.sum_apply, Module.End.mul_apply, hval, hout1, hout0,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum, map_add, map_sum]
      simp only [τ, LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply, map_sum]
      abel
  · rw [hdec v hv]
    exact add_mem (Submodule.mem_sup_left (hP v)) (Lay.lc_arg_mem (L := L) (u := []) (.inl rfl) _)
  · -- freeness
    have hsup : L.Sup P.l (linearCombination k (fun j => (single (([] : List Bool), j) (L.bB none) : L.Src)) (γ v)) :=
      Lay.lc_sup (L := L) (.inl rfl) _
    rw [hdec v hv, hcΦ, hβ' _ _ (hP v) _ hsup] at hb
    have h2 := (Lay.Φ_inj okL hHn hcl (st.mem _ _ (hP v)) (hmuS _ _ hsup) hb).2
    obtain ⟨j, hj⟩ : ∃ j, γ v j ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hvH
      have h0 : γ v = 0 := Finsupp.ext hc
      have h1 := hdec v hv
      rw [h0, map_zero, add_zero] at h1
      rw [h1]
      exact hP v
    have h3 := DFunLike.congr_fun h2 (([] : List Bool), j)
    have h4 : (linearCombination k (fun j => (single (([] : List Bool), j) (L.bB none) : L.Src)) (γ v)) ([], j) =
        γ v j • (1 : B) := by
      rw [linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
      simp only [Finsupp.smul_apply, Finsupp.single_apply, Prod.mk.injEq, true_and, smul_ite, smul_zero]
      rw [Finset.sum_ite_eq' (γ v).support j]
      split_ifs with h
      · exact congrArg _ ok.h1
      · exact (h (Finsupp.mem_support_iff.2 hj)).elim
    rw [L.mu_apply, h4, mul_smul_comm, mul_one, Finsupp.zero_apply] at h3
    exact (smul_eq_zero.1 h3).resolve_left hj

end Par
end BERGQ16.W
