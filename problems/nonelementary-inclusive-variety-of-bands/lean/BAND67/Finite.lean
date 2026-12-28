import BAND67.Defs
import BAND67.Core
import BAND67.Letters

/-! Sections 2 and 3: the inclusion `u ∈̂ V`; finite subsemigroups of `T` satisfy it, `T` does not. -/

namespace BAND67

open FreeSemigroup (of)

/-- Values of the letters: `w1, w2, p, c, s` are `0, 1, 2, 3, 4`, `x_i` is `2i+5`, `y_i` is `2i+6`. -/
def letter : ℕ → Amb
  | 0 => gn .W1
  | 1 => gn .W2
  | 2 => gn .P
  | 3 => gn .C
  | 4 => pt .z2
  | n + 5 => if n % 2 = 0 then pt (.g (n / 2)) else gn (.F (n / 2))

def lx (i : ℕ) : Word := of (2 * i + 5)
def ly (i : ℕ) : Word := of (2 * i + 6)

/-- The homomorphism `φ`. -/
def phi : Word →ₙ* Amb := FreeSemigroup.lift letter

def uu : Word := of 0 * (of 1 * (of 2 * (of 3 * ly 0)))
def VV : Set Word := {v | phi v ≠ pt .e}

@[simp] theorem phi0 : phi (of 0) = gn .W1 := rfl
@[simp] theorem phi1 : phi (of 1) = gn .W2 := rfl
@[simp] theorem phi2 : phi (of 2) = gn .P := rfl
@[simp] theorem phi3 : phi (of 3) = gn .C := rfl
@[simp] theorem phi4 : phi (of 4) = pt .z2 := rfl
@[simp] theorem phix (i : ℕ) : phi (lx i) = pt (.g i) := by
  change letter (2 * i + 5) = _
  simp [letter]
@[simp] theorem phiy (i : ℕ) : phi (ly i) = gn (.F i) := by
  change letter (2 * i + 1 + 5) = _
  have h1 : (2 * i + 1) % 2 = 1 := by omega
  have h2 : (2 * i + 1) / 2 = i := by omega
  simp [letter, h1, h2]

theorem phi_mem (v : Word) : phi v ∈ T := by
  induction v using FreeSemigroup.recOnMul with
  | ih1 n =>
    change letter n ∈ T
    unfold letter
    split
    · exact gn_mem _
    · exact gn_mem _
    · exact gn_mem _
    · exact gn_mem _
    · exact pt_mem _
    · split_ifs
      · exact pt_mem _
      · exact gn_mem _
  | ih2 a b ha hb => rw [map_mul]; exact mul_mem ha hb

theorem phi_uu : phi uu = pt .e := by
  have : Pr (phi uu) := by
    simp only [uu, map_mul, phi0, phi1, phi2, phi3, phiy]
    exact (Pr.gn _).mul ((Pr.gn _).mul ((Pr.gn _).mul ((Pr.gn _).mul (Pr.gn _))))
  apply this.full
  simp only [uu, map_mul, phi0, phi1, phi2, phi3, phiy, mul_c, gn_c, Gen.ty]
  decide

theorem V_of_c {v : Word} (t : Ty) (h : t ∉ (phi v).c) : v ∈ VV := fun h' => by
  rw [h'] at h; simp at h

theorem VV_infinite : VV.Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := lx)
  · intro i j h
    have := congrArg phi h
    simpa [pt_inj] using this
  · intro i h
    rw [phix, pt_inj] at h
    cases h

theorem T_not_satisfies : ¬ Satisfies T uu VV := by
  intro h
  let ψ : Word →ₙ* T := ⟨fun v => ⟨phi v, phi_mem v⟩, fun a b => Subtype.ext (map_mul phi a b)⟩
  obtain ⟨v, hv, e⟩ := h ψ
  exact hv ((congrArg Subtype.val e).symm.trans phi_uu)

/-- Section 3: a homomorphism into `T` that violates the inclusion takes infinitely many values. -/
theorem violation {Ψ : Word →ₙ* Amb} (hT : ∀ v, Ψ v ∈ T) (hV : ∀ v ∈ VV, Ψ v ≠ Ψ uu) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i, Ψ (lx i) = pt (.g (k i)) := by
  have E0 : Ψ uu = Ψ (of 0) * (Ψ (of 1) * (Ψ (of 2) * (Ψ (of 3) * Ψ (ly 0)))) := by
    simp only [uu, map_mul]
  have D : ∀ (v : Word) (t : Ty), t ∉ (phi v).c → Ψ v ≠ Ψ uu := fun v t h => hV v (V_of_c t h)
  have p1 := D (of 0) .w2 (by simp [Gen.ty])
  have p2 := D (of 0 * of 1) .p (by simp [Gen.ty])
  have p3 := D (of 0 * (of 1 * of 2)) .c (by simp [Gen.ty])
  have o1 := D (of 1 * (of 2 * (of 3 * ly 0))) .w1 (by simp [Gen.ty])
  have o2 := D (of 0 * (of 2 * (of 3 * ly 0))) .w2 (by simp [Gen.ty])
  have o3 := D (of 0 * (of 1 * (of 3 * ly 0))) .p (by simp [Gen.ty])
  have o4 := D (of 0 * (of 1 * (of 2 * ly 0))) .c (by simp [Gen.ty])
  have o5 := D (of 0 * (of 1 * (of 2 * of 3))) .y (by simp [Gen.ty])
  simp only [map_mul] at p2 p3 o1 o2 o3 o4 o5
  obtain ⟨hEe, G1, G2, Gp, Gc, Gy, e1, e2, e3, e4, e5, nd⟩ :=
    core (hT _) (hT _) (hT _) (hT _) (hT _) E0.symm p1 p2 p3 o1 o2 o3 o4 o5
  rw [hEe] at hV
  have B : ∀ i, Ψ (of 2 * (lx i * (of 0 * (of 1 * (of 3 * ly 0))))) ≠ pt .e := fun i =>
    hV _ (by simp [VV, pt_inj, act])
  -- step 4 for `x_0`
  obtain ⟨d, hd⟩ : ∃ d, Ψ (lx 0) = pt d := by
    rcases hT (lx 0) with h | hX
    · exact h
    change Pr _ at hX
    refine (B 0 ?_).elim
    have hp : Pr (Ψ (of 2 * (lx 0 * (of 0 * (of 1 * (of 3 * ly 0)))))) := by
      simp only [map_mul, e1, e2, e3, e4, e5]
      exact (Pr.gn _).mul (hX.mul ((Pr.gn _).mul ((Pr.gn _).mul ((Pr.gn _).mul (Pr.gn _)))))
    refine hp.full (Finset.eq_univ_iff_forall.2 fun t => ?_)
    have := five _ _ _ _ _ nd t
    simp only [map_mul, e1, e2, e3, e4, e5, mul_c, gn_c, Finset.mem_union, Finset.mem_singleton]
    tauto
  -- step 5
  have hA := hV (of 1 * (of 3 * (ly 0 * lx 0))) (by simp [VV, pt_inj, act])
  have hP := hV (of 2 * lx 0) (by simp [VV, pt_inj, act])
  have hC := hV (of 3 * lx 0) (by simp [VV, pt_inj, act])
  have hY := hV (ly 0 * lx 0) (by simp [VV, pt_inj, act])
  have hWY := hV (of 1 * (ly 0 * lx 0)) (by simp [VV, pt_inj, act])
  simp only [map_mul, e2, e3, e4, e5, hd, mul_pt, gn_f, Ne, pt_inj] at hA hP hC hY hWY
  obtain ⟨rfl, rfl, rfl, rfl, j0, rfl⟩ := step5 nd hA hP hC hY hWY
  -- step 6
  have S6 : ∀ i, ∃ k j, Ψ (lx i) = pt (.g k) ∧ Ψ (ly i) = gn (.F j) := by
    intro i
    have h0 := B i
    have h1 := hV (of 2 * lx i) (by simp [VV, pt_inj, act])
    have h2 := hV (of 1 * (ly i * lx i)) (by simp [VV, pt_inj, act])
    have h3 := hV (of 0 * (ly i * of 4)) (by simp [VV, pt_inj, act])
    have h4 := hV (of 0 * (of 1 * (of 2 * ly i))) (V_of_c .c (by simp [Gen.ty]))
    have h5 := hV (of 0 * (of 2 * (of 3 * ly i))) (V_of_c .w2 (by simp [Gen.ty]))
    simp only [map_mul, e1, e2, e3, e4, e5] at h0 h1 h2 h3 h4 h5
    exact step6 (hT _) (hT _) h0 h1 h2 h3 h4 h5
  choose k j hk hj using S6
  -- step 7
  refine ⟨k, strictMono_nat_of_lt_succ fun i => ?_, hk⟩
  have h1 := hV (ly i * lx i) (by simp [VV, pt_inj, act])
  have h2 := hV (ly i * (of 3 * lx (i + 1))) (by simp [VV, pt_inj, act])
  simp only [map_mul, e4, hk, hj, mul_pt, gn_f, Ne, pt_inj, act] at h1 h2
  have h1' : k i ≤ j i := by by_contra h; simp [h] at h1
  have h2' : j i < k (i + 1) := by by_contra h; simp [h] at h2
  exact h1'.trans_lt h2'

/-- Every finite semigroup that embeds in `T` satisfies `u ∈̂ V`. -/
theorem finite_satisfies {S : Type*} [Semigroup S] [Finite S] (ι : S →ₙ* Amb)
    (hι : Function.Injective ι) (hT : ∀ s, ι s ∈ T) : Satisfies S uu VV := by
  intro ψ
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk, hx⟩ := violation (Ψ := ι.comp ψ) (fun v => hT _)
    fun v hv h => hcon v hv (hι h).symm
  have : Function.Injective fun i => ψ (lx i) := by
    intro a b hab
    have h : ι (ψ (lx a)) = ι (ψ (lx b)) := congrArg ι hab
    have ha : ι (ψ (lx a)) = _ := hx a
    have hb : ι (ψ (lx b)) = _ := hx b
    rw [ha, hb, pt_inj] at h
    exact hk.injective (D.g.inj h)
  exact not_injective_infinite_finite _ this

end BAND67
