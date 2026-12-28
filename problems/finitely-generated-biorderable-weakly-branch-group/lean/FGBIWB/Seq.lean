import FGBIWB.Block

/-! # The sequence of blocks, with detection -/
namespace FGBIWB
open BIWB7

variable {d : ℕ → ℕ}

/-- The state before the first block. -/
theorem state_zero (hd : ∀ n, 2 ≤ d n) : ∃ s : State hd, s.b = 1 ∧ s.c = 1 := by
  obtain ⟨C, Q, S⟩ := stage_odo hd (e1 hd 0)
  exact ⟨⟨_, C, Q, _, _, 1, 1, S, Subgroup.mem_zpowers _, Subgroup.one_mem _, Subgroup.one_mem _⟩,
    rfl, rfl⟩

/-- The words numbered up to `i` that are non-trivial at this state move a vertex of level `R`. -/
def Det {hd : ∀ n, 2 ≤ d n} (W : ℕ → FreeGroup (Fin 3)) (i : ℕ) (s : State hd) (R : ℕ) : Prop :=
  ∀ j ≤ i, s.φ (W j) ≠ 1 → ∃ x, ¬ Pref R (s.φ (W j) x) x

theorem exists_level {g : A d} (h : g ≠ 1) : ∃ R x, ¬ Pref R (g x) x := by
  by_contra hc
  push Not at hc
  exact h (A.ext fun x => Pref.eq fun n => hc n x)

theorem exists_R {hd : ∀ n, 2 ≤ d n} (W : ℕ → FreeGroup (Fin 3)) (i : ℕ) (s : State hd) :
    ∃ R, s.k ≤ R ∧ i ≤ R ∧ Det W i s R := by
  have h : ∀ j, ∃ R, s.φ (W j) ≠ 1 → ∃ x, ¬ Pref R (s.φ (W j) x) x := by
    intro j
    by_cases h : s.φ (W j) = 1
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨R, hR⟩ := exists_level h
      exact ⟨R, fun _ => hR⟩
  choose f hf using h
  refine ⟨s.k + i + (Finset.range (i + 1)).sup f, by omega, by omega, fun j hj h => ?_⟩
  obtain ⟨x, hx⟩ := hf j h
  have h1 : f j ≤ (Finset.range (i + 1)).sup f :=
    Finset.le_sup (f := f) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  exact ⟨x, fun h2 => hx (h2.mono (by omega))⟩

theorem exists_seq (h1 : Lemma1) (hF : FreeConj) (h4 : Lemma4) (hd : ∀ n, 2 ≤ d n)
    (W : ℕ → FreeGroup (Fin 3)) : ∃ (s : ℕ → State hd) (R : ℕ → ℕ) (a a' : ℕ → A d),
      (s 0).b = 1 ∧ (s 0).c = 1 ∧ ∀ i, (s i).k ≤ R i ∧ i ≤ R i ∧ Det W i (s i) (R i) ∧
        Link (s i) (R i) (s (i + 1)) (a i) (a' i) := by
  obtain ⟨s0, hb, hc⟩ := state_zero hd
  choose R hk hi hD using fun i (s : State hd) => exists_R W i s
  choose nx a a' hL using fun i (s : State hd) => block h1 hF h4 s (R i s) (hk i s)
  let s : ℕ → State hd := fun i => Nat.rec s0 (fun i s => nx i s) i
  exact ⟨s, fun i => R i (s i), fun i => a i (s i), fun i => a' i (s i), hb, hc,
    fun i => ⟨hk i _, hi i _, hD i _, hL i (s i)⟩⟩

end FGBIWB
