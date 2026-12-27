import Mathlib
import TwoCapModel

/-! The knot argument: the largest partial sum bounds the integral up to every admissible end. -/

open MeasureTheory Set

namespace TwoCap

/-- `F` grows on shell `l` (radii `1+lw` to `1+(l+1)w`) at rate at most `U l / S`. -/
def Grows (F : ℝ → ℝ) (w : ℝ) (U : ℕ → ℤ) (n : ℕ) : Prop :=
  ∀ l < n, ∀ p p', 1 + l * w ≤ p → p ≤ p' → p' ≤ 1 + (l + 1) * w →
    F p' ≤ F p + (p' - p) * (U l / 1048576)

variable {F : ℝ → ℝ} {w : ℝ} {U : ℕ → ℤ} {N : ℕ}

lemma le_loopD (U : ℕ → ℤ) : ∀ (n l : ℕ) (cum best : ℤ), best ≤ loopD U n l cum best := by
  intro n
  induction n with
  | zero => intro l cum best; exact le_rfl
  | succ n ih => intro l cum best; exact (le_max_left _ _).trans (ih _ _ _)

lemma loopD_sound (hw : 0 ≤ w) (hF : Grows F w U N) : ∀ (n l : ℕ) (cum best : ℤ), l + n ≤ N → cum ≤ best →
    F (1 + l * w) ≤ w * (cum / 1048576) → ∀ p, 1 + l * w ≤ p → p ≤ 1 + (l + n : ℕ) * w →
    F p ≤ w * (loopD U n l cum best / 1048576) := by
  intro n
  induction n with
  | zero =>
    intro l cum best _ hcb h p h1 h2
    have : p = 1 + l * w := le_antisymm (by simpa using h2) h1
    rw [this]
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hw)
    have : (cum : ℝ) ≤ best := by exact_mod_cast hcb
    simp only [loopD]; linarith
  | succ n ih =>
    intro l cum best hN hcb h p h1 h2
    simp only [loopD]
    rcases le_total p (1 + (l + 1 : ℕ) * w) with hp | hp
    · have h3 := hF l (by omega) (1 + l * w) p le_rfl h1 (by push_cast at hp; linarith)
      have h4 := le_loopD U n (l + 1) (cum + U l) (max best (cum + U l))
      have h5 : cum ≤ loopD U n (l + 1) (cum + U l) (max best (cum + U l)) :=
        (hcb.trans (le_max_left _ _)).trans h4
      have h6 : cum + U l ≤ loopD U n (l + 1) (cum + U l) (max best (cum + U l)) :=
        (le_max_right _ _).trans h4
      generalize loopD U n (l + 1) (cum + U l) (max best (cum + U l)) = X at h5 h6
      have h5' : (cum : ℝ) ≤ X := by exact_mod_cast h5
      have h6' : (cum : ℝ) + U l ≤ X := by exact_mod_cast h6
      push_cast at hp
      have hs0 : 0 ≤ p - (1 + l * w) := by linarith
      have hs1 : p - (1 + l * w) ≤ w := by linarith
      generalize p - (1 + l * w) = s at h3 hs0 hs1
      rcases le_total 0 (U l : ℝ) with hU | hU <;> nlinarith
    · refine ih (l + 1) (cum + U l) _ (by omega) (le_max_right _ _) ?_ p hp ?_
      · have h3 := hF l (by omega) (1 + l * w) (1 + (l + 1) * w) le_rfl (by nlinarith) le_rfl
        push_cast; linarith
      · rwa [show l + 1 + n = l + (n + 1) by omega]

lemma loopC_sound (hw : 0 ≤ w) (hF : Grows F w U N) {out : ℕ → Bool} {ρ : ℝ}
    (hout : ∀ l < N, out l = false → 1 + (l + 1 : ℕ) * w ≤ ρ) : ∀ (n l : ℕ) (cum : ℤ), l + n ≤ N →
    F (1 + l * w) ≤ w * (cum / 1048576) → 1 + l * w ≤ ρ → ∀ p, ρ ≤ p → p ≤ 1 + (l + n : ℕ) * w →
    F p ≤ w * (loopC U out n l cum / 1048576) := by
  intro n
  induction n with
  | zero =>
    intro l cum _ h hρ p h1 h2
    have : p = 1 + l * w := le_antisymm (by simpa using h2) (hρ.trans h1)
    rw [this]; exact h
  | succ n ih =>
    intro l cum hN h hρ p h1 h2
    unfold loopC
    split_ifs with ho
    · exact loopD_sound hw hF _ _ _ _ hN le_rfl h p (hρ.trans h1) h2
    · refine ih (l + 1) _ (by omega) ?_ (hout l (by omega) (by simpa using ho)) p h1 ?_
      · have h3 := hF l (by omega) (1 + l * w) (1 + (l + 1) * w) le_rfl (by nlinarith) le_rfl
        push_cast; linarith
      · rwa [show l + 1 + n = l + (n + 1) by omega]

lemma reach_le (T : Tables) (z0 : ℤ) : ∀ n l, reach T z0 n l ≤ l + n := by
  intro n
  induction n with
  | zero => intro l; exact le_rfl
  | succ n ih =>
    intro l; unfold reach; split_ifs
    · exact (ih _).trans (by omega)
    · omega

lemma reach_stop (T : Tables) (z0 : ℤ) : ∀ n l, reach T z0 n l = l + n ∨
    1048576 * 1048576 < z0 * T.rl[reach T z0 n l]! := by
  intro n
  induction n with
  | zero => intro l; exact Or.inl rfl
  | succ n ih =>
    intro l; unfold reach; split_ifs with h
    · rcases ih (l + 1) with h' | h'
      · left; omega
      · exact Or.inr h'
    · exact Or.inr (not_le.1 h)

end TwoCap
