/- ft(H) = 1. -/
import ZF63Graph

namespace ZF63

/-! ### ft(H) = 1 -/

def chkH (v : Fin 43) (L : List (Fin 43)) : Bool := L.isPerm (nb v)

theorem chkH_sound (X : VSet 43) (hX : IsFort H X) (v L) (h : chkH v L = true)
    (hv : X v = false) : L.countP X ≠ 1 := by
  have := hX.2 v hv
  rwa [card_nb, ← (List.isPerm_iff.1 h).countP_eq] at this

def startEnds : Ends 43 := ⟨(0, []), (1, []), (2, [])⟩

def bits : List Bool := [false, true]
def qOf (b : Bool) : Q := if b then .i else .o0

/-- Starting states: both forts contain one of 0, 1, 2, and they are disjoint. -/
def startStates : List St :=
  bits.flatMap fun a => bits.flatMap fun b => bits.flatMap fun c =>
  bits.flatMap fun d => bits.flatMap fun e => bits.flatMap fun f =>
    if (a || b || c) && (d || e || f) && !(a && d) && !(b && e) && !(c && f) then
      [(⟨qOf a, qOf b, qOf c⟩, ⟨qOf d, qOf e, qOf f⟩)] else []

theorem mem_startStates : ∀ a b c d e f : Bool,
    ((a || b || c) && (d || e || f) && !(a && d) && !(b && e) && !(c && f)) = true →
    ((⟨qOf a, qOf b, qOf c⟩, ⟨qOf d, qOf e, qOf f⟩) : St) ∈ startStates := by
  intro a b c d e f h
  have hb : ∀ x : Bool, x ∈ bits := by decide
  unfold startStates
  refine List.mem_flatMap.2 ⟨a, hb a, List.mem_flatMap.2 ⟨b, hb b, List.mem_flatMap.2 ⟨c, hb c,
    List.mem_flatMap.2 ⟨d, hb d, List.mem_flatMap.2 ⟨e, hb e, List.mem_flatMap.2 ⟨f, hb f, ?_⟩⟩⟩⟩⟩⟩
  rw [ite_eq_left h]; exact List.mem_cons_self

/-- The exhaustive computation, evaluated by the Lean kernel. -/
theorem run_H : run chkH wordH startEnds startStates = true := by decide +kernel

theorem fort_start (F : VSet 43) (hF : IsFort H F) : (F 0 || F 1 || F 2) = true := by
  obtain ⟨v, hv, hf⟩ := meets_fort H S3 F S3_zeroForcing hF
  have : ∀ v : Fin 43, S3 v = true → v = 0 ∨ v = 1 ∨ v = 2 := by decide +kernel
  rcases this v hv with rfl | rfl | rfl <;> simp [hf]

/-- H has no two disjoint forts. -/
theorem no_two_forts (A B : VSet 43) (hA : IsFort H A) (hB : IsFort H B)
    (hAB : ∀ v, ¬ (A v = true ∧ B v = true)) : False := by
  refine run_sound chkH A B (chkH_sound A hA) (chkH_sound B hB) hAB wordH startEnds startStates
    ?_ run_H
  have q0 : ∀ (X : VSet 43) v, absQ X (v, []) = qOf (X v) := by
    intro X v; unfold absQ qOf; cases X v <;> rfl
  simp only [absT, startEnds, q0]
  apply mem_startStates
  have h0 := hAB 0; have h1 := hAB 1; have h2 := hAB 2
  have a := fort_start A hA; have b := fort_start B hB
  revert h0 h1 h2 a b
  generalize A 0 = a0; generalize A 1 = a1; generalize A 2 = a2
  generalize B 0 = b0; generalize B 1 = b1; generalize B 2 = b2
  revert a0 a1 a2 b0 b1 b2
  decide

theorem univ_fort {n} (G : Graph n) (v : Fin n) : IsFort G (fun _ => true) :=
  ⟨⟨v, rfl⟩, fun _ h => by cases h⟩

theorem ft_H : IsFortNumber H 1 := by
  constructor
  · refine ⟨fun _ _ => true, fun _ => univ_fort H 0, ?_⟩
    intro i j hij; exact absurd (Subsingleton.elim i j) hij
  · rintro m ⟨f, hf, hd⟩
    apply Classical.byContradiction
    intro hm
    exact no_two_forts (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) (hf _) (hf _)
      (hd _ _ (by simp))

end ZF63
