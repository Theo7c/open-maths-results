import FGBIWB.Move
import FGBIWB.StepPlus

/-! # One block: two steps, one generator for `b` and one for `c` -/
namespace FGBIWB
open BIWB7

variable {d : ℕ → ℕ}

/-- The ray with digit `1` at `R` only. -/
def e1 (hd : ∀ n, 2 ≤ d n) (R : ℕ) : X d := fun i =>
  ⟨if i = R then 1 else 0, by have := hd i; split <;> omega⟩

/-- The ray with digit `1` at `R` and `R + 1` only. -/
def e2 (hd : ∀ n, 2 ≤ d n) (R : ℕ) : X d := fun i =>
  ⟨if i = R ∨ i = R + 1 then 1 else 0, by have := hd i; split <;> omega⟩

theorem pos_of_step {v : X d} {n : ℕ} {U : Subgroup (A d)} {C : Set (A d)} {U' : Subgroup (A d)}
    {C' : Set (A d)} {a : A d} {ρ : U' →* A d} (S : Step v n U C U' C' a ρ) (g g' : Fin 3 → A d)
    (hg : ∀ i, g i ∈ U) (h : ∀ i, g' i = g i ∨ g' i = g i * a) (W : FreeGroup (Fin 3))
    (hW : FreeGroup.lift g W ∈ C) : FreeGroup.lift g' W ∈ C' := by
  have hg' : ∀ i, g' i ∈ U' := by
    intro i
    rcases h i with h | h <;> rw [h]
    · exact S.le (hg i)
    · exact U'.mul_mem (S.le (hg i)) S.mem
  let ψ : FreeGroup (Fin 3) →* U' := FreeGroup.lift fun i => ⟨g' i, hg' i⟩
  have h1 : U'.subtype.comp ψ = FreeGroup.lift g' := by
    ext1 i; simp [ψ]
  have h2 : ρ.comp ψ = FreeGroup.lift g := by
    ext1 i
    simp only [MonoidHom.comp_apply, ψ, FreeGroup.lift_apply_of]
    rcases h i with h | h
    · rw [show (⟨g' i, hg' i⟩ : U') = ⟨g i, S.le (hg i)⟩ from Subtype.ext h, S.ret _ (hg i)]
    · rw [show (⟨g' i, hg' i⟩ : U') = ⟨g i, S.le (hg i)⟩ * ⟨a, S.mem⟩ from Subtype.ext h,
        map_mul, S.ret _ (hg i), S.ret_a, mul_one]
  have h3 := S.pos (ψ W) (by rw [← MonoidHom.comp_apply, h2]; exact hW)
  rwa [← h1]

/-- A stage together with the current partial products `b`, `c`. -/
structure State (hd : ∀ n, 2 ≤ d n) where
  U : Subgroup (A d)
  C : Set (A d)
  Q : Set (A d)
  v : X d
  k : ℕ
  b : A d
  c : A d
  S : Stage v k U C Q
  ht : odo hd ∈ U
  hb : b ∈ U
  hc : c ∈ U

/-- The letters go to `t`, `b`, `c`. -/
def State.φ {hd : ∀ n, 2 ≤ d n} (s : State hd) : FreeGroup (Fin 3) →* A d :=
  FreeGroup.lift ![odo hd, s.b, s.c]

/-- `s'` comes from `s` by the block at `R`, with new generators `a`, `a'`. -/
structure Link {hd : ∀ n, 2 ≤ d n} (s : State hd) (R : ℕ) (s' : State hd) (a a' : A d) : Prop where
  b : s'.b = s.b * a
  c : s'.c = s.c * a'
  k : s'.k = R + 4
  ha : a ∈ H (R + 2) (e2 hd R)
  ha' : a' ∈ H (R + 3) (e1 hd R)
  pos : ∀ W, s.φ W ∈ s.C → s'.φ W ∈ s'.C
  nc : a * (odo hd ^ N d (R + 1) * a' * (odo hd ^ N d (R + 1))⁻¹) ≠
    (odo hd ^ N d (R + 1) * a' * (odo hd ^ N d (R + 1))⁻¹) * a

/-- `t ^ N_{R+1}` moves `T(e1, R+3)` into `T(e2, R+2)`. -/
theorem shift_e (hd : ∀ n, 2 ≤ d n) (R : ℕ) {x : X d} (hx : Pref (R + 2) (e1 hd R) x) :
    Pref (R + 2) (e2 hd R) ((odo hd ^ N d (R + 1)) x) := by
  obtain ⟨h1, h2⟩ := odo_shift hd (R + 1) x
  intro i hi
  apply Fin.ext
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
  · rw [h1 i h, ← hx i hi]
    change (if _ then 1 else 0) = if _ then 1 else 0
    by_cases h' : i = R
    · simp [h']
    · rw [ite_eq_right h', ite_eq_right (by omega)]
  · rw [h2, ← hx _ hi]
    change (if _ then 1 else 0) = ((if _ then 1 else 0) + 1) % _
    rw [ite_eq_left (Or.inr rfl), ite_eq_right (by omega)]
    exact (Nat.mod_eq_of_lt (hd _)).symm

/-- If `x` commutes with `a` in `H n v` and `a` moves something, then `x` fixes the vertex. -/
theorem stab_of_comm {n : ℕ} {v : X d} {a x : A d} (ha : a ∈ H n v) (h1 : ¬ Fixes a n v)
    (hc : x * a = a * x) : Stab x n v := by
  by_contra hs
  refine h1 fun y hy => ?_
  have h2 : ¬ Pref n v (x y) := fun h => hs (h.trans ((app_pref x).2 hy.symm))
  have h3 := congrArg (fun g : A d => g y) hc
  simp only [mul_app] at h3
  rw [ha _ h2, app_inj] at h3
  exact h3

theorem block (h1 : Lemma1) (hF : FreeConj) (h4 : Lemma4) {hd : ∀ n, 2 ≤ d n} (s : State hd)
    (R : ℕ) (hR : s.k ≤ R) : ∃ (s' : State hd) (a a' : A d), Link s R s' a a' := by
  obtain ⟨Q1, S1⟩ := stage_move s.S (trans_odo hd s.ht) (m := R + 2) (by omega) (e2 hd R)
  obtain ⟨U1, C1, Q2, a, ρ1, S2, T1⟩ := step_plus h1 hF h4 hd S1 (trans_odo hd s.ht _)
  have ht1 : odo hd ∈ U1 := T1.le s.ht
  obtain ⟨Q3, S3⟩ := stage_move S2 (trans_odo hd ht1) (m := R + 3) le_rfl (e1 hd R)
  obtain ⟨U2, C2, Q4, a', ρ2, S4, T2⟩ := step_plus h1 hF h4 hd S3 (trans_odo hd ht1 _)
  refine ⟨⟨U2, C2, Q4, e1 hd R, R + 4, s.b * a, s.c * a', S4, T2.le ht1,
    T2.le (U1.mul_mem (T1.le s.hb) T1.mem), U2.mul_mem (T2.le (T1.le s.hc)) T2.mem⟩, a, a',
    rfl, rfl, rfl, T1.supp, T2.supp, ?_, ?_⟩
  · intro W hW
    have h5 : FreeGroup.lift ![odo hd, s.b * a, s.c] W ∈ C1 := by
      refine pos_of_step T1 _ _ ?_ ?_ W hW
      · intro i; fin_cases i
        · exact s.ht
        · exact s.hb
        · exact s.hc
      · intro i; fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
    refine pos_of_step T2 _ _ ?_ ?_ W h5
    · intro i; fin_cases i
      · exact ht1
      · exact U1.mul_mem (T1.le s.hb) T1.mem
      · exact T1.le s.hc
    · intro i; fin_cases i
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  · set T := odo hd ^ N d (R + 1) with hT
    intro hc
    have hTU : T ∈ U1 := U1.pow_mem ht1 _
    have hc' : (T⁻¹ * a * T) * a' = a' * (T⁻¹ * a * T) := by
      calc _ = T⁻¹ * (a * (T * a' * T⁻¹)) * T := by group
        _ = _ := by rw [hc]; group
    have hst := stab_of_comm T2.supp (T2.moves _ _ le_rfl (Pref.refl _ _)) hc'
    have hfx := T2.comm _ (U1.mul_mem (U1.mul_mem (U1.inv_mem hTU) T1.mem) hTU) hst hc'
    refine T1.moves (R + 3) (T (e1 hd R)) (by omega) (shift_e hd R (Pref.refl _ _)) fun x hx => ?_
    have h6 := hfx (T⁻¹ x) (by
      have := (app_pref T⁻¹).2 hx
      rwa [inv_app_self] at this)
    change T⁻¹ (a (T (T⁻¹ x))) = _ at h6
    rwa [app_inv_self, app_inj] at h6

end FGBIWB
