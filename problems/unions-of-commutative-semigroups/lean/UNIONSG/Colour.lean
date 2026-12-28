import UNIONSG.Gam
import UNIONSG.Ext

/-! # Step 5: colouring the minimal ideal, given one L-set -/

namespace UNIONSG
universe u

theorem colour {W : Type u} [Monoid W] (hW : Covered W) (X : Finset W)
    (hX : Submonoid.closure (X : Set W) = ⊤) {L M : Set W} (hL : IsL L) (hLM : L ⊆ M)
    (hM : ∀ m ∈ M, ∀ p q, p * m * q ∈ M) (hback : ∀ m ∈ M, ∀ s, s * m ∈ L → m ∈ L)
    {x y : W} (hx : x ∈ L) (hxy : x ≠ y) :
    ∃ (T : Type) (_ : Monoid T) (_ : Finite T) (f : W →* T), f x ≠ f y := by
  classical
  have hMl : ∀ m ∈ M, ∀ s, s * m ∈ M := fun m hm s => by simpa using hM m hm s 1
  have hMr : ∀ m ∈ M, ∀ s, m * s ∈ M := fun m hm s => by simpa using hM m hm 1 s
  have hfg := Gam.fg hL hW X hX fun b hb s s' h => hback _ (hMl b (hLM hb) s') s h
  have hfin := Gam.finite_orbits hL hW
  obtain ⟨K, hK, hKxy⟩ : ∃ K : Subgroup (Gam hL), K.FiniteIndex ∧
      ∀ hy : y ∈ L, ∀ k ∈ K, k • (⟨x, hx⟩ : L) ≠ ⟨y, hy⟩ := by
    by_cases hy : y ∈ L
    · obtain ⟨K, hK, h⟩ := Gam.sep hL hW hfg ⟨x, hx⟩ ⟨y, hy⟩ fun h => hxy (congrArg Subtype.val h)
      exact ⟨K, hK, fun _ => h⟩
    · exact ⟨⊤, inferInstance, fun h => absurd h hy⟩
  have hfinK : Finite (MulAction.orbitRel.Quotient K L) := finite_orbits_sub K
  let cl : L → MulAction.orbitRel.Quotient K L := fun z => Quotient.mk _ z
  have hcl : ∀ a b, cl a = cl b ↔ ∃ k ∈ K, k • b = a := by
    intro a b
    constructor
    · intro h
      obtain ⟨k, hk⟩ := (Quotient.exact h : (MulAction.orbitRel K L) a b)
      exact ⟨k, k.2, hk⟩
    · rintro ⟨k, hk, h⟩
      exact Quotient.sound ⟨⟨k, hk⟩, h⟩
  let c : W → Option (Option (MulAction.orbitRel.Quotient K L)) := fun w =>
    if h : w ∈ L then some (some (cl ⟨w, h⟩)) else if w ∈ M then some none else none
  have c1 : ∀ w (h : w ∈ L), c w = some (some (cl ⟨w, h⟩)) := fun w h => dite_eq_left h
  have c2 : ∀ w, w ∉ L → w ∈ M → c w = some none := fun w h h' =>
    (dite_eq_right h).trans (ite_eq_left h')
  have c3 : ∀ w, w ∉ M → c w = none := fun w h =>
    (dite_eq_right fun h' => h (hLM h')).trans (ite_eq_right h)
  have cM : ∀ w, c w ≠ none → w ∈ M := fun w h => by_contra fun h' => h (c3 w h')
  have cM' : ∀ w, w ∈ M → c w ≠ none := fun w h => by
    by_cases h' : w ∈ L
    · rw [c1 w h']; exact Option.some_ne_none _
    · rw [c2 w h' h]; exact Option.some_ne_none _
  refine ext_sep hW c (fun u s h => cM' _ (hMr u (cM u h) s)) ?_ ?_
  · intro u v s huv hu
    have huM := cM u hu
    have hvM := cM v (huv ▸ hu)
    by_cases huL : u ∈ L
    · by_cases hvL : v ∈ L
      · rw [c1 u huL, c1 v hvL] at huv
        obtain ⟨k, hk, hkv⟩ := (hcl _ _).1 (Option.some.inj (Option.some.inj huv))
        have hkv' : k⁻¹ • (⟨u, huL⟩ : L) = ⟨v, hvL⟩ := by rw [← hkv, inv_smul_smul]
        by_cases hs : s * v ∈ L
        · have h1 := Gam.comm hL k ⟨v, hvL⟩ s hs
          rw [hkv] at h1
          have hs' : s * u ∈ L := h1 ▸ Subtype.coe_prop _
          rw [c1 _ hs, c1 _ hs']
          congr 2
          exact (hcl _ _).2 ⟨k, hk, Subtype.ext h1.symm⟩
        · have hs' : s * u ∉ L := by
            intro hs'
            have h1 := Gam.comm hL k⁻¹ ⟨u, huL⟩ s hs'
            rw [hkv'] at h1
            exact hs (h1 ▸ Subtype.coe_prop _)
          rw [c2 _ hs (hMl v hvM s), c2 _ hs' (hMl u huM s)]
      · rw [c1 u huL, c2 v hvL hvM] at huv
        exact absurd (Option.some.inj huv) (Option.some_ne_none _)
    · by_cases hvL : v ∈ L
      · rw [c1 v hvL, c2 u huL huM] at huv
        exact absurd (Option.some.inj huv).symm (Option.some_ne_none _)
      · rw [c2 _ (fun h => huL (hback u huM s h)) (hMl u huM s),
          c2 _ (fun h => hvL (hback v hvM s h)) (hMl v hvM s)]
  · intro h
    rw [c1 x hx] at h
    by_cases hy : y ∈ L
    · rw [c1 y hy] at h
      obtain ⟨k, hk, hkv⟩ := (hcl _ _).1 (Option.some.inj (Option.some.inj h))
      exact hKxy hy k⁻¹ (inv_mem hk) (by rw [← hkv, inv_smul_smul])
    · by_cases hyM : y ∈ M
      · rw [c2 y hy hyM] at h
        exact absurd (Option.some.inj h) (Option.some_ne_none _)
      · rw [c3 y hyM] at h
        exact absurd h (Option.some_ne_none _)

end UNIONSG
