import IDFD.Prime

/-! The union of the tower. `hnext` is the basic step, proved in `Step.lean`. -/

namespace IDFD
open MvPolynomial

variable {L : Type} [Field L] [Algebra ℚ L]

/-- The properties of the union used in the final proof. -/
structure Final (R : Subalgebra ℚ (W L)) : Prop where
  rat : ∀ w ∈ R, ∃ p, ph w = qq p
  u : ∀ l i, lu l i ∈ R
  s : ∀ k, sv k ∈ R
  split : ∀ a ∈ R, ∀ b ∈ R, (¬ ∃ f ∈ R, ∃ g ∈ R, f * a + g * b = 1) →
    ∃ x ∈ R, ∃ a' ∈ R, ∃ b' ∈ R, a = x * a' ∧ b = x * b' ∧
      (¬ ∃ z ∈ R, x * z = 1) ∧ (¬ ∃ z ∈ R, a' * z = 1)

/-- The starting ring `R₀`. -/
lemma good_zero : Good 0 (Algebra.adjoin ℚ {w : W L | ∃ l i, w = lu l i}) := by
  refine ⟨fun w hw c => ?_, fun w hw => ?_, fun l i => Algebra.subset_adjoin ⟨l, i, rfl⟩,
    fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  · induction hw using Algebra.adjoin_induction with
    | mem w hw =>
      obtain ⟨l, i, rfl⟩ := hw
      rw [lu, rh_io, map_mul, map_C, map_X]
      have : (rr L 0 c : P L →+* P L) (C l) = C l := (rr L 0 c).commutes l
      rw [this]
    | algebraMap r =>
      have : (rh (rr L 0 c : P L →+* P L)).comp (algebraMap ℚ (W L)) = algebraMap ℚ (W L) :=
        RingHom.ext_rat _ _
      exact RingHom.congr_fun this r
    | add _ _ _ _ h1 h2 => rw [map_add, h1, h2]
    | mul _ _ _ _ h1 h2 => rw [map_mul, h1, h2]
  · induction hw using Algebra.adjoin_induction with
    | mem w hw =>
      obtain ⟨l, i, rfl⟩ := hw
      exact ⟨0, by rw [lu, ph_io]; simp⟩
    | algebraMap r =>
      have : (ph (L := L)).comp (algebraMap ℚ (W L)) = qq.comp C := RingHom.ext_rat _ _
      exact ⟨C r, RingHom.congr_fun this r⟩
    | add _ _ _ _ h1 h2 =>
      obtain ⟨p, hp⟩ := h1; obtain ⟨q, hq⟩ := h2; exact ⟨p + q, by rw [map_add, map_add, hp, hq]⟩
    | mul _ _ _ _ h1 h2 =>
      obtain ⟨p, hp⟩ := h1; obtain ⟨q, hq⟩ := h2; exact ⟨p * q, by rw [map_mul, map_mul, hp, hq]⟩

theorem exists_final [Countable L]
    (hnext : ∀ (n : ℕ) (S : Subalgebra ℚ (W L)), Good n S → ∀ a b, a ∈ S → b ∈ S →
      (¬ ∃ f ∈ S, ∃ g ∈ S, f * a + g * b = 1) → ∃ S', Next n a b S S') :
    ∃ R : Subalgebra ℚ (W L), Final R := by
  have step : ∀ (n : ℕ) (S : Subalgebra ℚ (W L)), Good n S → ∀ a b, ∃ S', Next n a b S S' := by
    intro n S hS a b
    by_cases h : a ∈ S ∧ b ∈ S ∧ ¬ ∃ f ∈ S, ∃ g ∈ S, f * a + g * b = 1
    · exact hnext n S hS a b h.1 h.2.1 h.2.2
    · obtain ⟨S', h1, h2, h3, -⟩ := hnext n S hS 0 0 (zero_mem _) (zero_mem _) (by simp)
      exact ⟨S', h1, h2, h3, fun ha hb hab => absurd ⟨ha, hb, hab⟩ h⟩
  obtain ⟨en, hen⟩ := exists_surjective_nat (W L × W L)
  let e : ℕ → W L × W L := fun n => en (Nat.unpair n).1
  choose nx hnx using step
  let F' : (n : ℕ) → {S : Subalgebra ℚ (W L) // Good n S} := fun n =>
    Nat.rec ⟨_, good_zero⟩ (fun n S => ⟨nx n S.1 S.2 (e n).1 (e n).2, (hnx n S.1 S.2 _ _).2.1⟩) n
  let F : ℕ → Subalgebra ℚ (W L) := fun n => (F' n).1
  have hG : ∀ n, Good n (F n) := fun n => (F' n).2
  have hN : ∀ n, Next n (e n).1 (e n).2 (F n) (F (n + 1)) := fun n =>
    hnx n (F' n).1 (F' n).2 (e n).1 (e n).2
  have hmono : Monotone F := monotone_nat_of_le_succ fun n => (hN n).1
  have hmem : ∀ w, w ∈ iSup F ↔ ∃ n, w ∈ F n := by
    intro w
    rw [← SetLike.mem_coe, Subalgebra.coe_iSup_of_directed hmono.directed_le]
    simp
  have hrefl : ∀ n, ∀ y ∈ F n, (∃ z ∈ iSup F, y * z = 1) → ∃ z ∈ F n, y * z = 1 := by
    rintro n y hy ⟨z, hz, hyz⟩
    obtain ⟨m, hm⟩ := (hmem z).1 hz
    have : ∀ k, (∃ z ∈ F (n + k), y * z = 1) → ∃ z ∈ F n, y * z = 1 := by
      intro k
      induction k with
      | zero => exact id
      | succ k ih => exact fun h => ih ((hN (n + k)).2.2.1 y (hmono (Nat.le_add_right n k) hy) h)
    exact this m ⟨z, hmono (Nat.le_add_left m n) hm, hyz⟩
  refine ⟨iSup F, fun w hw => ?_, fun l i => (hmem _).2 ⟨0, (hG 0).u l i⟩,
    fun k => (hmem _).2 ⟨k + 1, (hG _).s k (Nat.lt_succ_self k)⟩, fun a ha b hb hab => ?_⟩
  · obtain ⟨n, hn⟩ := (hmem w).1 hw; exact (hG n).rat w hn
  · obtain ⟨n, hn⟩ := (hmem a).1 ha
    obtain ⟨m, hm⟩ := (hmem b).1 hb
    obtain ⟨k, hk⟩ := hen (a, b)
    set N := Nat.pair k (n + m) with hNd
    have hNn : n + m ≤ N := Nat.right_le_pair _ _
    have heN : e N = (a, b) := by simp only [e, hNd, Nat.unpair_pair]; exact hk
    have hle : F N ≤ iSup F := le_iSup F N
    have hle' : F (N + 1) ≤ iSup F := le_iSup F (N + 1)
    have h4 := (hN N).2.2.2
    rw [heN] at h4
    obtain ⟨x, hx, a', ha', b', hb', h5, h6, h7, h8⟩ := h4 (hmono (by omega) hn)
      (hmono (by omega) hm)
      (by rintro ⟨f, hf, g, hg, hfg⟩; exact hab ⟨f, hle hf, g, hle hg, hfg⟩)
    exact ⟨x, hle' hx, a', hle' ha', b', hle' hb', h5, h6,
      fun h => h7 (hrefl _ x hx h), fun h => h8 (hrefl _ a' ha' h)⟩

end IDFD
