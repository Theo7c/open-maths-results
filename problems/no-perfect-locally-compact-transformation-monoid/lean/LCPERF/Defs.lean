import Mathlib

/-! # LCPERF: definitions and final statements (as `Prop`s; nothing assumed).
The paper composes on the right, `(k)fg = ((k)f)g`; here `g ∘ f`. Both translations are required continuous, so nothing changes. -/
namespace LCPERF
open Topology

/-- All left and right translations of `Ω^Ω` are continuous. -/
def Semitopological (Ω : Type*) (T : TopologicalSpace (Ω → Ω)) : Prop :=
  ∀ g : Ω → Ω, Continuous[T, T] (fun f => g ∘ f) ∧ Continuous[T, T] (fun f => f ∘ g)

/-- Every point has an open neighbourhood contained in a compact set. -/
def LocCompact {X : Type*} (T : TopologicalSpace X) : Prop :=
  ∀ x : X, ∃ W K : Set X, IsOpen[T] W ∧ x ∈ W ∧ W ⊆ K ∧ @IsCompact X T K

/-- No isolated points. -/
def Perfect' {X : Type*} (T : TopologicalSpace X) : Prop := ∀ x : X, ¬ IsOpen[T] {x}

def MainTheorem : Prop := ∀ (Ω : Type*) [Infinite Ω] (T : TopologicalSpace (Ω → Ω)), @T1Space _ T →
  Semitopological Ω T → ∀ (γ : Ω) (W K : Set (Ω → Ω)), IsOpen[T] W → (fun _ => γ) ∈ W → W ⊆ K → @IsCompact _ T K →
    IsOpen[T] {fun _ : Ω => γ}

def NotPerfect : Prop := ∀ (Ω : Type*) [Infinite Ω] (T : TopologicalSpace (Ω → Ω)), @T1Space _ T →
  Semitopological Ω T → LocCompact T → ¬ Perfect' T

/-- The Corollary: finite-rank maps are isolated. -/
def FiniteRank : Prop := ∀ (Ω : Type*) [Infinite Ω] (T : TopologicalSpace (Ω → Ω)), @T1Space _ T →
  Semitopological Ω T → LocCompact T → ∀ g : Ω → Ω, (Set.range g).Finite → IsOpen[T] {g}

end LCPERF
