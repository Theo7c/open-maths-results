import ABSCEN.Semi
import ABSCEN.FieldLem
import ABSCEN.Ext

/-! For every subgroup `T` of `M ⋊ A`, `L(T)` embeds in the kernel of the action. -/

namespace ABSCEN

open SemidirectProduct

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : ι → Type} [∀ i, Field (E i)]
  [∀ i, Finite (E i)] {A : Type} [CommGroup A] [Finite A] {χ : ∀ i, A →* (E i)ˣ}

/-- `T ∩ M` as an additive group. -/
def VT (T : Subgroup (HG χ)) : AddSubgroup (∀ i, E i) where
  carrier := {v | (inl (Multiplicative.ofAdd v) : HG χ) ∈ T}
  zero_mem' := by
    change (inl (Multiplicative.ofAdd 0) : HG χ) ∈ T
    rw [ofAdd_zero, map_one]; exact T.one_mem
  add_mem' {a b} ha hb := by
    change (inl (Multiplicative.ofAdd (a + b)) : HG χ) ∈ T
    rw [ofAdd_add, map_mul]; exact T.mul_mem ha hb
  neg_mem' {a} ha := by
    change (inl (Multiplicative.ofAdd (-a)) : HG χ) ∈ T
    rw [ofAdd_neg, map_inv]; exact T.inv_mem ha

/-- `T ∩ M` as a normal subgroup of `T`. -/
def NT (T : Subgroup (HG χ)) : Subgroup T := (rightHom.comp T.subtype).ker

instance (T : Subgroup (HG χ)) : (NT T).Normal := by unfold NT; infer_instance

theorem mem_NT {T : Subgroup (HG χ)} {x : T} : x ∈ NT T ↔ (x : HG χ).right = 1 := Iff.rfl

theorem left_mem_VT {T : Subgroup (HG χ)} (n : NT T) :
    Multiplicative.toAdd (n : HG χ).left ∈ VT T := by
  change (inl (n : HG χ).left : HG χ) ∈ T
  rw [← eq_inl (mem_NT.mp n.2)]; exact n.1.2

/-- An injective endomorphism of `T ∩ M`, seen as an automorphism of `NT T`. -/
theorem lift_NT (T : Subgroup (HG χ)) (φ : VT T →+ VT T) (hφ : Function.Injective φ) :
    ∃ ψ : NT T ≃* NT T, ∀ n : NT T, Multiplicative.toAdd (ψ n : HG χ).left =
      φ ⟨_, left_mem_VT n⟩ := by
  have hfin : Finite (HG χ) := Finite.of_equiv _ (SemidirectProduct.equivProd (φ := act χ)).symm
  let f : NT T → NT T := fun n =>
    ⟨⟨inl (Multiplicative.ofAdd (φ ⟨_, left_mem_VT n⟩ : ∀ i, E i)), (φ ⟨_, left_mem_VT n⟩).2⟩,
      by rw [mem_NT]; simp⟩
  have hf : ∀ n, Multiplicative.toAdd (f n : HG χ).left = φ ⟨_, left_mem_VT n⟩ := fun n => rfl
  let F : NT T →* NT T := MonoidHom.mk' f (by
    intro a b
    apply Subtype.ext; apply Subtype.ext
    have h1 : (⟨_, left_mem_VT (a * b)⟩ : VT T) = ⟨_, left_mem_VT a⟩ + ⟨_, left_mem_VT b⟩ := by
      apply Subtype.ext
      change Multiplicative.toAdd ((a : HG χ) * (b : HG χ)).left = _
      rw [mul_left, mem_NT.mp a.2]; simp
    change (inl (Multiplicative.ofAdd (φ ⟨_, left_mem_VT (a * b)⟩ : ∀ i, E i)) : HG χ) =
      inl (Multiplicative.ofAdd _) * inl (Multiplicative.ofAdd _)
    rw [h1, map_add, ← map_mul, ← ofAdd_add]; rfl)
  have hinj : Function.Injective F := by
    intro a b hab
    have h1 : (φ ⟨_, left_mem_VT a⟩ : ∀ i, E i) = φ ⟨_, left_mem_VT b⟩ := by
      rw [← hf, ← hf]; exact congrArg (fun x : NT T => Multiplicative.toAdd (x : HG χ).left) hab
    have h2 := congrArg Subtype.val (hφ (Subtype.ext h1))
    apply Subtype.ext; apply Subtype.ext
    rw [eq_inl (mem_NT.mp a.2), eq_inl (mem_NT.mp b.2)]
    exact congrArg _ (Multiplicative.toAdd.injective h2)
  exact ⟨MulEquiv.ofBijective F (Finite.injective_iff_bijective.mp hinj), hf⟩

theorem ext_NT {T : Subgroup (HG χ)} {a b : T} (ha : a ∈ NT T) (hb : b ∈ NT T)
    (h : ∀ i, Multiplicative.toAdd (a : HG χ).left i = Multiplicative.toAdd (b : HG χ).left i) :
    a = b := by
  apply Subtype.ext
  rw [eq_inl (mem_NT.mp ha), eq_inl (mem_NT.mp hb)]
  exact congrArg _ (Multiplicative.toAdd.injective (funext h))

theorem conj_toAdd {T : Subgroup (HG χ)} (k n : T) (hn : n ∈ NT T) (i : ι) :
    Multiplicative.toAdd ((k * n * k⁻¹ : T) : HG χ).left i =
      (χ i (k : HG χ).right : E i) * Multiplicative.toAdd (n : HG χ).left i := by
  have : ((k * n * k⁻¹ : T) : HG χ) = inl (act χ (k : HG χ).right (n : HG χ).left) :=
    conj_left (k : HG χ) (n : HG χ) (mem_NT.mp hn)
  rw [this, left_inl, act_apply]

theorem smul_mem_VT {T : Subgroup (HG χ)} (k : T) :
    ∀ v ∈ VT T, (fun i => (χ i (k : HG χ).right : E i)) * v ∈ VT T := by
  intro v hv
  have h1 : ((k : HG χ) * inl (Multiplicative.ofAdd v) * (k : HG χ)⁻¹) ∈ T :=
    T.mul_mem (T.mul_mem k.2 hv) (T.inv_mem k.2)
  rw [conj_left _ _ (by simp), left_inl] at h1
  exact h1

theorem glue {T : Subgroup (HG χ)} {K : Subgroup T} (hK : (NT T).IsComplement' K)
    (φ : VT T →+ VT T) (hφ : Function.Injective φ) (θ : K ≃* K)
    (htw : ∀ (k : K) (v : VT T) (i : ι),
      (φ ⟨(fun i => (χ i (k : HG χ).right : E i)) * v, smul_mem_VT (k : T) v v.2⟩ : ∀ i, E i) i =
        (χ i (θ k : HG χ).right : E i) * (φ v : ∀ i, E i) i) :
    ∃ α : T ≃* T, (∀ n : NT T, α n ∈ NT T ∧
      Multiplicative.toAdd (α n : HG χ).left = φ ⟨_, left_mem_VT n⟩) ∧ ∀ k : K, α k = θ k := by
  obtain ⟨ψ, hψ⟩ := lift_NT T φ hφ
  obtain ⟨α, h1, h2⟩ := exists_ext hK ψ θ (by
    intro k n
    refine ext_NT (ψ _).2 ((inferInstance : (NT T).Normal).conj_mem _ (ψ n).2 _) fun i => ?_
    rw [conj_toAdd _ _ (ψ n).2, hψ, hψ, ← htw k ⟨_, left_mem_VT n⟩ i]
    have h3 : (⟨_, left_mem_VT ⟨(k : T) * (n : T) * (k : T)⁻¹,
        (inferInstance : (NT T).Normal).conj_mem n n.2 k⟩⟩ : VT T) =
        ⟨(fun i => (χ i (k : HG χ).right : E i)) * Multiplicative.toAdd (n : HG χ).left,
          smul_mem_VT (k : T) _ (left_mem_VT n)⟩ := by
      apply Subtype.ext
      funext j
      exact conj_toAdd (k : T) (n : T) n.2 j
    exact congrArg (fun v : VT T => (φ v : ∀ i, E i) i) h3)
  exact ⟨α, fun n => by rw [h1]; exact ⟨(ψ n).2, hψ n⟩, h2⟩

theorem bound (p : ι → ℕ) [∀ i, Fact (p i).Prime] [∀ i, CharP (E i) (p i)]
    (hp : Function.Injective p) (hodd : ∀ i, p i ≠ 2) (hA : ∀ i, (Nat.card A).Coprime (p i))
    (flex : ∀ i0 : ι, ∃ (w : ℕ) (t : ι → ℕ), (Nat.card A).Coprime w ∧
      (∀ i, i ≠ i0 → ∀ a, χ i a ^ (p i ^ t i) = χ i a ^ w) ∧ ∀ a : A, a ^ w = a → a ∈ ZA χ)
    (T : Subgroup (HG χ)) :
    ∃ f : absoluteCenter T →* ZA χ, Function.Injective f := by
  have hfin : Finite (HG χ) := Finite.of_equiv _ (SemidirectProduct.equivProd (φ := act χ)).symm
  have hcop : (Nat.card (NT T)).Coprime (NT T).index := by
    have h1 : Nat.card (NT T) ∣ Nat.card (Multiplicative (∀ i, E i)) := by
      let g : NT T →* Multiplicative (∀ i, E i) := MonoidHom.mk' (fun n => (n : HG χ).left) (by
        intro a b
        change ((a : HG χ) * (b : HG χ)).left = _
        rw [mul_left, mem_NT.mp a.2]; simp)
      refine Subgroup.card_dvd_of_injective g ?_
      intro a b hab
      exact Subtype.ext (ext_NT a.2 b.2 fun i => by
        have : (a : HG χ).left = (b : HG χ).left := hab
        rw [this])
    have h2 : (NT T).index ∣ Nat.card A := by
      unfold NT; rw [Subgroup.index_ker]; exact Subgroup.card_subgroup_dvd_card _
    exact (Nat.Coprime.coprime_dvd_left h2
      (Nat.Coprime.coprime_dvd_right h1 (coprime_card p _ hA))).symm
  obtain ⟨K, hK⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hdis : ∀ x : T, x ∈ NT T → x ∈ K → x = 1 := fun x h1 h2 =>
    Subgroup.disjoint_def.mp hK.disjoint h1 h2
  -- elements of `L(T)` lie in `K`
  have hleft : ∀ x ∈ absoluteCenter T, x ∈ K := by
    intro x hx
    obtain ⟨⟨n, k⟩, hnk⟩ := hK.2 x
    replace hnk : (n : T) * (k : T) = x := hnk
    obtain ⟨α, hα1, hα2⟩ := glue hK (-AddMonoidHom.id _) neg_injective (MulEquiv.refl K) (by
      intro k v i
      simp)
    have h1 : α x = x := hx α
    rw [← hnk, map_mul, hα2, MulEquiv.refl_apply] at h1
    have h2 : α n = n := mul_right_cancel h1
    have h3 : (n : T) = 1 := by
      refine ext_NT n.2 (NT T).one_mem fun i => ?_
      have h4 := congrFun (hα1 n).2 i
      rw [h2] at h4
      replace h4 : Multiplicative.toAdd (n : HG χ).left i =
        -Multiplicative.toAdd (n : HG χ).left i := h4
      have h5 : (2 : E i) ≠ 0 := by
        intro h6
        have h7 : ((2 : ℕ) : E i) = 0 := by exact_mod_cast h6
        rw [CharP.cast_eq_zero_iff (E i) (p i)] at h7
        exact hodd i ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h7)
      have h8 : (2 : E i) * Multiplicative.toAdd (n : HG χ).left i = 0 := by
        rw [two_mul]; nth_rewrite 1 [h4]; exact neg_add_cancel _
      exact (mul_eq_zero.mp h8).resolve_left h5
    rw [← hnk, h3, one_mul]; exact k.2
  have hinj : ∀ x ∈ K, ∀ y ∈ K, (x : HG χ).right = (y : HG χ).right → x = y := by
    intro x hx y hy h
    refine mul_inv_eq_one.mp (hdis _ ?_ (K.mul_mem hx (K.inv_mem hy)))
    change (rightHom ((x : HG χ) * (y : HG χ)⁻¹)) = 1
    rw [map_mul, map_inv]
    exact mul_inv_eq_one.mpr h
  have hZ : ∀ x ∈ absoluteCenter T, (x : HG χ).right ∈ ZA χ := by
    intro x hx
    by_cases H : ∀ i, ∃ m ∈ NT T, Multiplicative.toAdd (m : HG χ).left i ≠ 0
    · rw [mem_ZA]
      intro i
      obtain ⟨m, hm, h0⟩ := H i
      have h1 := hx (MulAut.conj m)
      rw [MulAut.conj_apply] at h1
      have h2 : x * m * x⁻¹ = m := by
        rw [mul_inv_eq_iff_eq_mul] at h1 ⊢; exact h1.symm
      have h3 := conj_toAdd x m hm i
      rw [h2] at h3
      apply Units.ext
      exact (mul_eq_right₀ h0).mp h3.symm
    · push Not at H
      obtain ⟨i0, hi0⟩ := H
      obtain ⟨w, t, hw, ht, hfix⟩ := flex i0
      obtain ⟨φ, hφ, hφ2⟩ := flex_pi p hp E (VT T) t
      have hcomm : ∀ a b : K, Commute a b := by
        intro a b
        apply Subtype.ext
        refine hinj _ (K.mul_mem a.2 b.2) _ (K.mul_mem b.2 a.2) ?_
        exact mul_comm (a : HG χ).right (b : HG χ).right
      let g : K →* K := MonoidHom.mk' (fun k => k ^ w) fun a b => (hcomm a b).mul_pow w
      have hgr : ∀ k : K, ((g k : T) : HG χ).right = (k : HG χ).right ^ w := by
        intro k
        exact map_pow (rightHom.comp T.subtype) (k : T) w
      have hg : Function.Injective g := by
        intro a b hab
        apply Subtype.ext
        refine hinj _ a.2 _ b.2 ?_
        have h1 : (a : HG χ).right ^ w = (b : HG χ).right ^ w := by rw [← hgr, ← hgr, hab]
        exact (powCoprime hw).injective h1
      obtain ⟨α, -, hα2⟩ := glue hK φ hφ
        (MulEquiv.ofBijective g (Finite.injective_iff_bijective.mp hg)) (by
          intro k v i
          rw [hφ2, MulEquiv.ofBijective_apply, hgr]
          rcases eq_or_ne i i0 with rfl | hne
          · have h1 := hi0 ⟨inl (Multiplicative.ofAdd (φ v : ∀ i, E i)), (φ v).2⟩
              (by rw [mem_NT]; simp)
            replace h1 : (φ v : ∀ i, E i) i = 0 := h1
            rw [h1, mul_zero, mul_zero]
          · have h1 := congrArg Units.val (ht i hne (k : HG χ).right)
            rw [Units.val_pow_eq_pow_val] at h1
            rw [h1, map_pow])
      apply hfix
      have h1 : α x = x := hx α
      have h2 := hα2 ⟨x, hleft x hx⟩
      rw [MulEquiv.ofBijective_apply] at h2
      rw [← hgr ⟨x, hleft x hx⟩, ← h2]
      exact congrArg (fun y : T => (y : HG χ).right) h1
  refine ⟨MonoidHom.mk' (fun x => ⟨((x : T) : HG χ).right, hZ _ x.2⟩) fun a b => rfl, ?_⟩
  intro a b hab
  exact Subtype.ext (hinj _ (hleft _ a.2) _ (hleft _ b.2) (congrArg Subtype.val hab))

end ABSCEN
