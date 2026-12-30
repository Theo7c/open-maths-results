/-
The structure constants `±(r+1)`: root strings and lengths. AI-written. Apache 2.0.
-/
import Coc33.Roots

open Module Set RootPairing

namespace Coc33

variable {ι F M N : Type*} [Finite ι] [Field F] [CharZero F]
  [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
  {P : RootPairing ι F M N} [P.IsCrystallographic] [P.IsReduced]

local notation "p" => P.pairingIn ℤ

/-- For roots `α, β, γ = α + β` with `β - rα, …, β + qα` the `α`-string, and `c` inversely
proportional to the squared length, `q c_β = (r+1) c_γ`. -/
lemma length_identity {α β γ : ι} (hγ : P.root γ = P.root α + P.root β) (c : ι → F)
    (hc : ∀ i, c i ≠ 0) (hcc : ∀ i j, (p i j : F) * c i = p j i * c j) :
    (P.chainTopCoeff α β : F) * c β = ((P.chainBotCoeff α β : F) + 1) * c γ := by
  have hli : LinearIndependent F ![P.root α, P.root β] :=
    P.linearIndependent_of_add_mem_range_root' ⟨γ, hγ⟩
  have hαγ : LinearIndependent F ![P.root α, P.root γ] := by simpa [hγ, add_comm] using hli
  have ne1 : P.root α ≠ P.root β := fun h => by
    exact root_add_self_notMem (P := P) α ⟨γ, by rw [hγ, h]⟩
  have ne2 : P.root α ≠ -P.root β := fun h => P.ne_zero γ (by rw [hγ, h]; simp)
  have ne3 : P.root α ≠ P.root γ := fun h => P.ne_zero β (by
    have := hγ; rw [← h] at this; simpa using this)
  have ne4 : P.root α ≠ -P.root γ := fun h => by
    obtain ⟨β', hβ'⟩ := exists_neg (P := P) β
    exact root_add_self_notMem (P := P) α ⟨β', by rw [hβ']; rw [hγ] at h; nth_rw 2 [h]; abel⟩
  have m1 := p_mem ne1 ne2
  have m2 := p_mem ne3 ne4
  have a1 := p_add (P := P) hγ α
  have a2 := p_add (P := P) hγ β
  have a3 := p_add (P := P) hγ γ
  rw [p_same] at a1 a2 a3
  have s1 := P.chainBotCoeff_sub_chainTopCoeff hli
  have s2 : P.chainBotCoeff α β + P.chainTopCoeff α β ≤ 3 := P.chainBotCoeff_add_chainTopCoeff_le_three
  have s3 : 1 ≤ P.chainTopCoeff α β := P.one_le_chainTopCoeff_of_root_add_mem ⟨γ, hγ⟩
  have e1 := hcc α β
  have e2 := hcc α γ
  have e3 := hcc β γ
  have cα := hc α
  have cβ := hc β
  have cγ := hc γ
  generalize P.chainBotCoeff α β = r at *
  generalize P.chainTopCoeff α β = q at *
  generalize p α β = y at *
  generalize p β α = x at *
  generalize p α γ = v at *
  generalize p γ α = u at *
  generalize p β γ = z at *
  generalize p γ β = w at *
  generalize c α = A at *
  generalize c β = B at *
  generalize c γ = C at *
  clear hcc hc hli hαγ ne1 ne2 ne3 ne4 hγ
  have hz : z = 2 - v := by lia
  subst hz a1 a2
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at m1 m2
  have hr : r ≤ 2 := by lia
  have hq : q ≤ 3 := by lia
  rcases m1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases m2 with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    first
    | (exfalso; lia)
    | (interval_cases r <;> interval_cases q <;> first
        | (exfalso; lia)
        | (push_cast at e1 e2 e3 ⊢; grind))

section Lie

variable {L : Type*} [LieRing L] [LieAlgebra F L] {e h : ι → L}

/-- `[e_{-α}, [e_α, e_β]] = (r+1) q e_β`. -/
lemma string_lie (he0 : ∀ α, e α ≠ 0)
    (h_e : ∀ β α, ⁅h β, e α⁆ = (p α β : F) • e α)
    (e_neg : ∀ α α', P.root α' = -P.root α → ⁅e α, e α'⁆ = h α)
    (e_add : ∀ α β γ, P.root γ = P.root α + P.root β → ∃ n : F, ⁅e α, e β⁆ = n • e γ)
    (e_zero : ∀ α β, P.root α + P.root β ≠ 0 → P.root α + P.root β ∉ range P.root →
      ⁅e α, e β⁆ = 0)
    {α α' : ι} (hα' : P.root α' = -P.root α) (n : ℕ) :
    ∀ β, LinearIndependent F ![P.root α, P.root β] → P.chainBotCoeff α β = n →
      ⁅e α', ⁅e α, e β⁆⁆ = (((n : F) + 1) * P.chainTopCoeff α β) • e β := by
  have hopp : ⁅e α', e α⁆ = -h α := by rw [← lie_skew, e_neg α α' hα']
  induction n with
  | zero =>
    intro β hli hn
    have h0 : ⁅e α', e β⁆ = 0 := by
      apply e_zero
      · rw [hα']
        intro h
        have h2 : P.root β = P.root α := by rw [neg_add_eq_zero] at h; exact h.symm
        have := LinearIndependent.pair_iff.mp hli 1 (-1) (by simp [h2])
        simp at this
      · rw [hα', neg_add_eq_sub]
        exact (P.chainBotCoeff_eq_zero_iff.mp hn).resolve_left (not_not.mpr hli)
    have s := P.chainBotCoeff_sub_chainTopCoeff hli
    rw [hn] at s
    rw [leibniz_lie, h0, lie_zero, add_zero, hopp, neg_lie, h_e, ← s, ← neg_smul]
    congr 1
    push_cast
    ring
  | succ n ih =>
    intro β hli hn
    obtain ⟨β', hβ'⟩ : P.root β - 1 • P.root α ∈ range P.root :=
      (P.root_sub_nsmul_mem_range_iff_le_chainBotCoeff hli).mpr (by lia)
    rw [one_smul] at hβ'
    have hβ : P.root β = P.root β' + P.root α := by rw [hβ']; abel
    have hli' : LinearIndependent F ![P.root α, P.root β'] := by
      have := hli
      rw [hβ] at this
      simpa [add_comm] using this
    have b1 := P.chainBotCoeff_of_add hli' hβ
    have b2 := P.chainTopCoeff_of_add hli' hβ
    have hI := ih β' hli' (by lia)
    obtain ⟨m, hm⟩ := e_add α β' β (by rw [hβ, add_comm])
    have s := P.chainBotCoeff_sub_chainTopCoeff hli
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [hm, zero_smul, lie_zero, b2] at hI
      have := (smul_eq_zero.mp hI.symm).resolve_right (he0 β')
      have h1 : ((n : F) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
      have h2 : (((P.chainTopCoeff α β + 1 : ℕ)) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      exact mul_ne_zero h1 h2 this
    have key : m • ⁅e α', ⁅e α, e β⁆⁆ =
        m • ((((n + 1 : ℕ) : F) + 1) * P.chainTopCoeff α β) • e β := by
      calc m • ⁅e α', ⁅e α, e β⁆⁆ = ⁅e α', ⁅e α, ⁅e α, e β'⁆⁆⁆ := by rw [hm]; simp
        _ = ⁅⁅e α', e α⁆, ⁅e α, e β'⁆⁆ + ⁅e α, ⁅e α', ⁅e α, e β'⁆⁆⁆ := leibniz_lie _ _ _
        _ = _ := by
          rw [hI, hopp, lie_smul, hm, neg_lie, lie_smul, h_e, ← s, hn, b2]
          simp only [smul_smul, ← neg_smul, ← add_smul]
          congr 1
          push_cast
          ring
    exact smul_right_injective _ hm0 key

/-- The structure constants of a system of root vectors compatible with an involution are
`±(r+1)`. -/
lemma structure_const (he0 : ∀ α, e α ≠ 0)
    (h_e : ∀ β α, ⁅h β, e α⁆ = (p α β : F) • e α)
    (e_neg : ∀ α α', P.root α' = -P.root α → ⁅e α, e α'⁆ = h α)
    (e_add : ∀ α β γ, P.root γ = P.root α + P.root β → ∃ n : F, ⁅e α, e β⁆ = n • e γ)
    (e_zero : ∀ α β, P.root α + P.root β ≠ 0 → P.root α + P.root β ∉ range P.root →
      ⁅e α, e β⁆ = 0)
    (θ : L →ₗ⁅F⁆ L) (hθ : ∀ α, θ (e α) = -e (P.reflectionPerm α α))
    (κ : LinearMap.BilinForm F L) (κs : ∀ x y, κ x y = κ y x)
    (κi : ∀ x y z, κ ⁅x, y⁆ z = κ x ⁅y, z⁆)
    (κ0 : ∀ α, κ (e α) (e (P.reflectionPerm α α)) ≠ 0)
    (α β γ : ι) (hγ : P.root γ = P.root α + P.root β) :
    ⁅e α, e β⁆ = ((P.chainBotCoeff α β : F) + 1) • e γ ∨
    ⁅e α, e β⁆ = (-((P.chainBotCoeff α β : F) + 1)) • e γ := by
  have rn : ∀ i, P.root (P.reflectionPerm i i) = -P.root i := fun i => by simp
  have hcc : ∀ i j, (p i j : F) * κ (e i) (e (P.reflectionPerm i i)) =
      p j i * κ (e j) (e (P.reflectionPerm j j)) := by
    have aux : ∀ i j, κ (h i) (h j) = (p i j : F) * κ (e i) (e (P.reflectionPerm i i)) := by
      intro i j
      rw [← e_neg i _ (rn i), κi, ← lie_skew, h_e, p_neg (rn i)]
      simp
    intro i j
    rw [← aux, ← aux, κs]
  have hlen := length_identity hγ (fun i => κ (e i) (e (P.reflectionPerm i i))) κ0 hcc
  obtain ⟨n, hn⟩ := e_add α β γ hγ
  have hli : LinearIndependent F ![P.root α, P.root β] :=
    P.linearIndependent_of_add_mem_range_root' ⟨γ, hγ⟩
  have hn' : ⁅e (P.reflectionPerm α α), e (P.reflectionPerm β β)⁆ =
      (-n) • e (P.reflectionPerm γ γ) := by
    have := congrArg θ hn
    rw [LieHom.map_lie, hθ, hθ, map_smul, hθ] at this
    simpa using this
  have hli' : LinearIndependent F
      ![P.root (P.reflectionPerm α α), P.root (P.reflectionPerm β β)] := by
    refine P.linearIndependent_of_add_mem_range_root' ⟨P.reflectionPerm γ γ, ?_⟩
    rw [rn, rn, rn, hγ]; abel
  have hs := string_lie he0 h_e e_neg e_add e_zero (α := P.reflectionPerm α α) (α' := α)
    (by simp) _ (P.reflectionPerm β β) hli' rfl
  rw [chainBotCoeff_reflectionPerm_left, chainTopCoeff_reflectionPerm_left,
    chainBotCoeff_reflectionPerm_right, chainTopCoeff_reflectionPerm_right] at hs
  have h1 : κ ⁅e α, e β⁆ ⁅e (P.reflectionPerm α α), e (P.reflectionPerm β β)⁆ =
      -(n ^ 2 * κ (e γ) (e (P.reflectionPerm γ γ))) := by
    rw [hn, hn']; simp; ring
  have h2 : κ ⁅e α, e β⁆ ⁅e (P.reflectionPerm α α), e (P.reflectionPerm β β)⁆ =
      -(((P.chainBotCoeff α β : F) + 1) * P.chainTopCoeff α β *
        κ (e β) (e (P.reflectionPerm β β))) := by
    rw [← lie_skew, map_neg, LinearMap.neg_apply, κi, hs]; simp
  have h3 : n ^ 2 = ((P.chainBotCoeff α β : F) + 1) ^ 2 := by
    apply mul_right_cancel₀ (κ0 γ)
    linear_combination h1 - h2 + ((P.chainBotCoeff α β : F) + 1) * hlen
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h3 with h | h
  · left; rw [hn, h]
  · right; rw [hn, h]

end Lie

end Coc33
