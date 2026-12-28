import UTC.Lam
import UTC.Alg
/-! The `λ`-space of a representation, its multiplicity in `ξ_Λ`, and the two dimension bounds. -/
open Matrix Module
open scoped Classical
namespace UTC
variable {n : ℕ} {F : Type*} [Field F] [Fintype F] {Λ : SetPartition n}
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable (ψ : AddChar F ℂ) (a : Labelling Λ F) (ρ : Representation ℂ (UT n F) V)

lemma rho_rho (g h : UT n F) (v : V) : ρ g (ρ h v) = ρ (g * h) v := by rw [map_mul]; rfl

/-- The space on which `N` acts by `λ`. -/
def Vl : Submodule ℂ V where
  carrier := {v | ∀ x ∈ NN Λ F, ρ x v = lam ψ a x • v}
  zero_mem' := fun x _ => by simp
  add_mem' := fun {v w} hv hw x hx => by rw [map_add, hv x hx, hw x hx, smul_add]
  smul_mem' := fun c v hv x hx => by rw [map_smul, hv x hx, smul_comm]

/-- The averaging projection onto `Vl`. -/
noncomputable def PP : End ℂ V :=
  (Nat.card (NN Λ F) : ℂ)⁻¹ • ∑ x : NN Λ F, lam ψ a (x : UT n F)⁻¹ • ρ (x : UT n F)

lemma PP_apply (v : V) : PP ψ a ρ v =
    (Nat.card (NN Λ F) : ℂ)⁻¹ • ∑ x : NN Λ F, lam ψ a (x : UT n F)⁻¹ • ρ (x : UT n F) v := by
  simp [PP, LinearMap.sum_apply]

lemma PP_rho {x : UT n F} (hx : x ∈ NN Λ F) (v : V) :
    PP ψ a ρ (ρ x v) = lam ψ a x • PP ψ a ρ v := by
  rw [PP_apply, PP_apply, smul_comm (lam ψ a x)]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight (⟨x, hx⟩ : NN Λ F)) _ _ fun y => ?_
  simp only [Equiv.coe_mulRight, Subgroup.coe_mul]
  rw [map_mul, smul_smul, _root_.mul_inv_rev, ← lam_mul ψ a hx, mul_inv_cancel_left]
  rfl

lemma rho_PP {x : UT n F} (hx : x ∈ NN Λ F) (v : V) :
    ρ x (PP ψ a ρ v) = lam ψ a x • PP ψ a ρ v := by
  rw [PP_apply, smul_comm (lam ψ a x), map_smul, map_sum]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (⟨x, hx⟩ : NN Λ F)) _ _ fun y => ?_
  simp only [Equiv.coe_mulLeft, Subgroup.coe_mul]
  rw [map_mul, smul_smul, _root_.mul_inv_rev, mul_comm (lam ψ a x),
    ← lam_mul ψ a (mul_mem (inv_mem y.2) (inv_mem hx)), inv_mul_cancel_right, map_smul]
  rfl

lemma PP_mem (v : V) : PP ψ a ρ v ∈ Vl ψ a ρ := fun _ hx => rho_PP ψ a ρ hx v

lemma cardN_ne : (Nat.card (NN Λ F) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'

lemma PP_id {v : V} (hv : v ∈ Vl ψ a ρ) : PP ψ a ρ v = v := by
  rw [PP_apply]
  have : ∀ x : NN Λ F, lam ψ a (x : UT n F)⁻¹ • ρ (x : UT n F) v = v := fun x => by
    rw [hv x x.2, smul_smul, lam_inv_mul ψ a x.2, one_smul]
  rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ cardN_ne,
    one_smul]

lemma trace_PP [FiniteDimensional ℂ V] :
    LinearMap.trace ℂ V (PP ψ a ρ) = finrank ℂ (Vl ψ a ρ) :=
  LinearMap.IsProj.trace ⟨PP_mem ψ a ρ, fun _ h => PP_id ψ a ρ h⟩

/-! ### Frobenius reciprocity -/

lemma frobenius (χ : UT n F → ℂ) (hχ : ∀ g h, χ (h * g * h⁻¹) = χ g) :
    charInner χ (xi ψ a) = (Nat.card (NN Λ F) : ℂ)⁻¹ *
      ∑ g : NN Λ F, χ g * lam ψ a (g : UT n F)⁻¹ := by
  have hU : (Nat.card (UT n F) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h1 : ∀ u : UT n F, (∑ g : UT n F, χ g * star (if u⁻¹ * g * u ∈ patternSet (F := F) (cN Λ)
      then lam ψ a (u⁻¹ * g * u) else 0)) = ∑ g : NN Λ F, χ g * lam ψ a (g : UT n F)⁻¹ := by
    intro u
    have h2 : (∑ g : UT n F, χ g * star (if u⁻¹ * g * u ∈ patternSet (F := F) (cN Λ)
        then lam ψ a (u⁻¹ * g * u) else 0)) =
        ∑ g : UT n F, if g ∈ NN Λ F then χ g * lam ψ a g⁻¹ else 0 := by
      refine (Fintype.sum_equiv (MulAut.conj u).toEquiv _ _ fun g => ?_).symm
      have h3 : u⁻¹ * (u * g * u⁻¹) * u = g := by group
      change _ = χ (u * g * u⁻¹) * star (if u⁻¹ * (u * g * u⁻¹) * u ∈ NN Λ F
        then lam ψ a (u⁻¹ * (u * g * u⁻¹) * u) else 0)
      rw [h3, hχ]
      split_ifs with h
      · rw [lam_star ψ a h]
      · simp
    rw [h2, ← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) _
  have h4 : ∀ g, χ g * star (xi ψ a g) = (Nat.card (NN Λ F) : ℂ)⁻¹ *
      ∑ u : UT n F, χ g * star (if u⁻¹ * g * u ∈ patternSet (F := F) (cN Λ)
      then lam ψ a (u⁻¹ * g * u) else 0) := by
    intro g
    change χ g * star ((Nat.card (NN Λ F) : ℂ)⁻¹ * _) = _
    rw [star_mul', star_inv₀, star_natCast, star_sum, mul_left_comm, Finset.mul_sum]
  unfold charInner
  rw [Finset.sum_congr rfl fun g _ => h4 g, ← Finset.mul_sum, Finset.sum_comm,
    Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_left_comm, inv_mul_cancel_left₀ hU]

/-- `⟨χ, ξ_Λ⟩ = dim Vl` for the character `χ` of any representation. -/
lemma inner_eq [FiniteDimensional ℂ V] :
    charInner ρ.character (xi ψ a) = finrank ℂ (Vl ψ a ρ) := by
  rw [frobenius ψ a _ fun g h => ρ.char_conj g h, ← trace_PP, PP, map_smul, map_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]; rfl

/-! ### First bound: `[UT_n(q) : S] · dim Vl ≤ dim V` -/

lemma PP_rho_eq_zero (hψ : ψ ≠ 1) {u : UT n F} (hu : u ∉ SS Λ F) {v : V} (hv : v ∈ Vl ψ a ρ) :
    PP ψ a ρ (ρ u v) = 0 := by
  obtain ⟨x, hx, hx', hne⟩ := exists_conj_ne ψ a hψ hu
  have h1 : lam ψ a x • PP ψ a ρ (ρ u v) = lam ψ a (u⁻¹ * x * u) • PP ψ a ρ (ρ u v) := by
    rw [← PP_rho ψ a ρ hx, ← map_smul, ← map_smul, ← hv _ hx']
    congr 1
    rw [rho_rho, rho_rho]
    congr 2; group
  by_contra h0
  exact hne (smul_left_injective ℂ h0 h1).symm

lemma stab {g : UT n F} (hg : g ∈ SS Λ F) {v : V} (hv : v ∈ Vl ψ a ρ) : ρ g v ∈ Vl ψ a ρ := by
  intro x hx
  obtain ⟨h1, h2⟩ := lam_conj ψ a hg hx
  rw [← h2, ← map_smul, ← hv _ h1, rho_rho, rho_rho]
  congr 2; group

lemma index_mul_le [FiniteDimensional ℂ V] (hψ : ψ ≠ 1) :
    Nat.card (UT n F ⧸ SS Λ F) * finrank ℂ (Vl ψ a ρ) ≤ finrank ℂ V := by
  let f : ((UT n F ⧸ SS Λ F) → Vl ψ a ρ) →ₗ[ℂ] V :=
    ∑ c : UT n F ⧸ SS Λ F, (ρ c.out) ∘ₗ (Vl ψ a ρ).subtype ∘ₗ LinearMap.proj c
  have hfa : ∀ X, f X = ∑ c : UT n F ⧸ SS Λ F, ρ c.out (X c : V) := fun X => by
    simp [f, LinearMap.sum_apply]
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro X hX
    funext c
    ext1
    have h1 : PP ψ a ρ (ρ (c.out)⁻¹ (f X)) = X c := by
      rw [hfa, map_sum, map_sum, Finset.sum_eq_single c]
      · rw [rho_rho, inv_mul_cancel, map_one, Module.End.one_apply,
          PP_id ψ a ρ (X c).2]
      · intro b _ hb
        rw [rho_rho]
        refine PP_rho_eq_zero ψ a ρ hψ (fun h => hb ?_) (X b).2
        have := QuotientGroup.eq.2 h
        rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
        exact this.symm
      · simp
    rw [← h1, hX, map_zero, map_zero]; rfl
  have := LinearMap.finrank_le_finrank_of_injective hf
  rwa [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card] at this

/-! ### Second bound: `q^t ≤ (dim Vl)²` -/

/-- The action of `S` on `Vl`. -/
def sg : SS Λ F →* End ℂ (Vl ψ a ρ) where
  toFun g := (ρ g).restrict fun _ hv => stab ψ a ρ g.2 hv
  map_one' := by ext v; simp
  map_mul' g h := by ext v; simp

/-- The same, extended by the identity off `S`. -/
noncomputable def sgt (g : UT n F) : End ℂ (Vl ψ a ρ) :=
  if h : g ∈ SS Λ F then sg ψ a ρ ⟨g, h⟩ else 1

lemma sgt_apply {g : UT n F} (hg : g ∈ SS Λ F) (v : Vl ψ a ρ) :
    ((sgt ψ a ρ g v : Vl ψ a ρ) : V) = ρ g v := by
  rw [sgt, dite_eq_left hg]; rfl

lemma sgt_isUnit (g : UT n F) : IsUnit (sgt ψ a ρ g) := by
  unfold sgt
  split_ifs with h
  · exact (Group.isUnit (⟨g, h⟩ : SS Λ F)).map (sg ψ a ρ)
  · exact isUnit_one

lemma sgt_comm {g h : UT n F} (hg : g ∈ SS Λ F) (hh : h ∈ SS Λ F) {z : Mat n F}
    (hz : Supp (cN Λ) z) (e : mat g * mat h = mat h * mat g + z) :
    sgt ψ a ρ g * sgt ψ a ρ h = ψ (eStar a z) • (sgt ψ a ρ h * sgt ψ a ρ g) := by
  obtain ⟨x, hx, h1, h2⟩ := commute_mod ψ a hg hh hz e
  ext v
  rw [LinearMap.smul_apply, Submodule.coe_smul, Module.End.mul_apply, Module.End.mul_apply,
    sgt_apply ψ a ρ hg, sgt_apply ψ a ρ hh, sgt_apply ψ a ρ hh, sgt_apply ψ a ρ hg,
    ← h2, ← map_smul, ← map_smul, ← v.2 x hx]
  rw [rho_rho, rho_rho, rho_rho, h1, mul_assoc]

lemma supp_single {C : Finset (Fin n × Fin n)} {i j : Fin n} (h : (i, j) ∈ C) (c : F) :
    Supp C (Matrix.single i j c) := by
  intro r s hrs
  rw [Matrix.single_apply, if_neg]
  rintro ⟨rfl, rfl⟩; exact hrs h

lemma el_mem_SS {i j : Fin n} (h : (i, j) ∈ cS Λ) (c : F) :
    el (Matrix.single i j c) ∈ SS Λ F ∧ mat (el (Matrix.single i j c)) = 1 + Matrix.single i j c := by
  have h1 := supp_single h c
  have h2 := mat_el (h1.mono cS_sub_Phi)
  exact ⟨by rw [mem_SS, h2, add_sub_cancel_left]; exact h1, h2⟩

lemma pow_twoChains_le [FiniteDimensional ℂ V] (hψ : ψ ≠ 1) (h0 : finrank ℂ (Vl ψ a ρ) ≠ 0) :
    Fintype.card F ^ (twoChains Λ).card ≤ finrank ℂ (Vl ψ a ρ) ^ 2 := by
  haveI : Nontrivial (Vl ψ a ρ) := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero h0)
  have hT : ∀ p ∈ twoChains Λ, ∃ o, IsArc Λ o p.2 ∧ o < p.1 := fun p hp =>
    (Finset.mem_filter.1 hp).2
  obtain ⟨o, ho⟩ : ∃ o : Fin n × Fin n → Fin n,
      ∀ p ∈ twoChains Λ, IsArc Λ (o p) p.2 ∧ o p < p.1 := by
    refine ⟨fun p => if h : ∃ o, IsArc Λ o p.2 ∧ o < p.1 then h.choose else p.1, fun p hp => ?_⟩
    dsimp only
    rw [dite_eq_left (hT p hp)]
    exact (hT p hp).choose_spec
  have hbc : ∀ p ∈ twoChains Λ, (p.1, p.2) ∈ cS Λ := fun p hp =>
    Finset.mem_union_right _ (Finset.mem_filter.1 hp).1
  have hab : ∀ p ∈ twoChains Λ, (o p, p.1) ∈ cS Λ := fun p hp => by
    obtain ⟨k, l, h1, -, h3, h4, -⟩ := mem_Cr.1 (Finset.mem_filter.1 hp).1
    exact Finset.mem_union_right _ (mem_Cr.2 ⟨p.2, k, (ho p hp).1, h1, (ho p hp).2, h3, h4⟩)
  have comm : ∀ x ∈ twoChains Λ, ∀ y ∈ twoChains Λ, y.2 ≤ x.2 → ∀ u w : F,
      mat (el (Matrix.single (o y) y.1 u)) * mat (el (Matrix.single x.1 x.2 w)) =
        mat (el (Matrix.single x.1 x.2 w)) * mat (el (Matrix.single (o y) y.1 u)) +
          Matrix.single (o y) y.1 u * Matrix.single x.1 x.2 w := by
    intro x hx y hy hle u w
    rw [(el_mem_SS (hab y hy) u).2, (el_mem_SS (hbc x hx) w).2]
    have h1 : Matrix.single x.1 x.2 w * Matrix.single (o y) y.1 u = 0 :=
      Matrix.single_mul_single_of_ne _ _ _ _ (((ho y hy).1.lt.trans_le hle).ne') _
    have h2 : ∀ X Y : Mat n F, Y * X = 0 → (1 + X) * (1 + Y) = (1 + Y) * (1 + X) + X * Y := by
      intro X Y h
      have e1 : (1 + X) * (1 + Y) = 1 + X + Y + X * Y := by noncomm_ring
      have e2 : (1 + Y) * (1 + X) = 1 + X + Y + Y * X := by noncomm_ring
      rw [e1, e2, h, add_zero]
    exact h2 _ _ h1
  refine card_pow_le (W := Vl ψ a ρ) ψ hψ (twoChains Λ) (fun p => (p.2 : ℕ))
    (fun p u => sgt ψ a ρ (el (Matrix.single (o p) p.1 u)))
    (fun p w => sgt ψ a ρ (el (Matrix.single p.1 p.2 w)))
    (fun p => eStar a (Matrix.single (o p) p.2 1))
    (fun _ _ _ => sgt_isUnit ψ a ρ _) (fun _ _ _ => sgt_isUnit ψ a ρ _) ?_ ?_ ?_
  · intro p hp
    rw [eStar_eq_single a (ho p hp).1]
    · simp
    · intro r s _ hne
      rw [Matrix.single_apply, if_neg]
      rintro ⟨rfl, rfl⟩; exact hne rfl
  · intro x hx y hy hne hle u w
    have hle' : y.2 ≤ x.2 := hle
    have key : Supp (cN Λ) (Matrix.single (o y) y.1 u * Matrix.single x.1 x.2 w) ∧
        eStar a (Matrix.single (o y) y.1 u * Matrix.single x.1 x.2 w) = 0 := by
      by_cases h1 : y.1 = x.1
      · have h2 : y.2 < x.2 := lt_of_le_of_ne hle' fun h => hne (Prod.ext h1 h)
        have hmem : (o y, x.2) ∈ cN Λ := mem_cN.2 ⟨(ho y hy).1.lt.trans h2, fun l hl => by
          rw [hl.right_unique (ho y hy).1]; exact h2.le⟩
        rw [h1, Matrix.single_mul_single_same]
        refine ⟨supp_single hmem _, eStar_eq_zero a fun r s hrs => ?_⟩
        rw [Matrix.single_apply, if_neg]
        rintro ⟨rfl, rfl⟩
        exact h2.ne ((ho y hy).1.right_unique hrs)
      · rw [Matrix.single_mul_single_of_ne _ _ _ _ h1]
        exact ⟨Supp.zero, eStar_zero a⟩
    have := sgt_comm ψ a ρ (el_mem_SS (hab y hy) u).1 (el_mem_SS (hbc x hx) w).1 key.1
      (comm x hx y hy hle' u w)
    rwa [key.2, AddChar.map_zero_eq_one, one_smul] at this
  · intro x hx u w
    have hmem : (o x, x.2) ∈ cN Λ := mem_cN.2 ⟨(ho x hx).1.lt, fun l hl => by
      rw [hl.right_unique (ho x hx).1]⟩
    have e : Matrix.single (o x) x.1 u * Matrix.single x.1 x.2 w =
        (u * w) • Matrix.single (o x) x.2 (1 : F) := by
      rw [Matrix.single_mul_single_same, Matrix.smul_single, smul_eq_mul, mul_one]
    have h1 := comm x hx x hx le_rfl u w
    rw [e] at h1
    have := sgt_comm ψ a ρ (el_mem_SS (hab x hx) u).1 (el_mem_SS (hbc x hx) w).1
      ((supp_single hmem 1).smul _) h1
    rw [eStar_smul, mul_comm, ← mul_assoc] at this
    exact this

/-- The two bounds together. -/
theorem dim_bound [FiniteDimensional ℂ V] (hψ : ψ ≠ 1) (h0 : finrank ℂ (Vl ψ a ρ) ≠ 0) :
    Fintype.card F ^ (2 * d Λ) ≤
      Fintype.card F ^ (m Λ + (Cr Λ).card) * finrank ℂ V ^ 2 := by
  set q := Fintype.card F with hq
  have hq0 : 0 < q := Fintype.card_pos
  have h1 := index_mul_le ψ a ρ hψ
  have h2 := pow_twoChains_le ψ a ρ hψ h0
  have h3 : _ * q ^ (Cr Λ).card = q ^ d Λ := index_SS (F := F) (Λ := Λ)
  set I := Nat.card (UT n F ⧸ SS Λ F)
  set k := finrank ℂ (Vl ψ a ρ)
  set D := finrank ℂ V
  have h4 : q ^ (Cr Λ).card ≤ q ^ m Λ * k ^ 2 := by
    calc _ ≤ q ^ (m Λ + (twoChains Λ).card) := Nat.pow_le_pow_right hq0 card_Cr_le
      _ = q ^ m Λ * q ^ (twoChains Λ).card := pow_add ..
      _ ≤ _ := Nat.mul_le_mul_left _ h2
  calc q ^ (2 * d Λ) = (I ^ 2 * q ^ (Cr Λ).card) * q ^ (Cr Λ).card := by
        rw [mul_comm 2, pow_mul, ← h3]; ring
    _ ≤ (I ^ 2 * q ^ (Cr Λ).card) * (q ^ m Λ * k ^ 2) := Nat.mul_le_mul_left _ h4
    _ = q ^ (m Λ + (Cr Λ).card) * (I * k) ^ 2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)

end UTC
