import BIWB7.Interfaces

/-! Lemma 1 from its density half: build `a` as a limit of successive approximations. -/
namespace BIWB7

variable {d : ℕ → ℕ}

theorem agree_refl (m : ℕ) (a : A d) : AgreeTo m a a := fun _ => Pref.refl _ _

theorem agree_mono {m n : ℕ} (h : m ≤ n) {a b : A d} (hab : AgreeTo n a b) : AgreeTo m a b :=
  fun x => (hab x).mono h

theorem agree_trans {m : ℕ} {a b c : A d} (h : AgreeTo m a b) (h' : AgreeTo m b c) :
    AgreeTo m a c := fun x => (h x).trans (h' x)

theorem agree_mul {m : ℕ} {a b c e : A d} (h : AgreeTo m a b) (h' : AgreeTo m c e) :
    AgreeTo m (a * c) (b * e) := fun x => by
  simp only [mul_app]
  exact (h (c x)).trans ((app_pref b).2 (h' x))

theorem agree_inv {m : ℕ} {a b : A d} (h : AgreeTo m a b) : AgreeTo m a⁻¹ b⁻¹ := fun x => by
  have h1 := h (a⁻¹ x)
  rw [app_inv_self] at h1
  apply (app_pref b).1
  rw [app_inv_self]
  exact h1.symm

theorem agree_eval {m : ℕ} {a b : A d} (h : AgreeTo m a b) (P : Subgroup (A d))
    (w : Monoid.Coprod P (Multiplicative ℤ)) : AgreeTo m (evalAt P a w) (evalAt P b w) := by
  induction w using Monoid.Coprod.induction_on with
  | inl p => simp only [evalAt, Monoid.Coprod.lift_apply_inl]; exact agree_refl _ _
  | inr k =>
    simp only [evalAt, Monoid.Coprod.lift_apply_inr, zpowersHom_apply]
    have hn : ∀ j : ℕ, AgreeTo m (a ^ j) (b ^ j) := by
      intro j
      induction j with
      | zero => simpa using agree_refl m (1 : A d)
      | succ j ih => rw [pow_succ, pow_succ]; exact agree_mul ih h
    obtain ⟨j, hj | hj⟩ := Int.eq_nat_or_neg k.toAdd
    · rw [hj, zpow_natCast, zpow_natCast]; exact hn j
    · rw [hj, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]; exact agree_inv (hn j)
  | mul u v hu hv => rw [map_mul, map_mul]; exact agree_mul hu hv

theorem open_not_fixes {P : Subgroup (A d)} {a : A d} {w : Monoid.Coprod P (Multiplicative ℤ)}
    {m : ℕ} {z : X d} (h : ¬ Fixes (evalAt P a w) m z) :
    ∃ M, ∀ b, AgreeTo M a b → ¬ Fixes (evalAt P b w) m z := by
  simp only [Fixes, not_forall] at h
  obtain ⟨x, hx, hne⟩ := h
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
  refine ⟨k + 1, fun b hab hf => hk ?_⟩
  have := agree_eval hab P w x k k.lt_succ_self
  rwa [hf x hx] at this

theorem limit (s : ℕ → A d) (L : ℕ → ℕ) (hL : Monotone L) (hk : ∀ k, k ≤ L k)
    (hs : ∀ k, AgreeTo (L k) (s k) (s (k + 1))) :
    ∃ b : A d, ∀ k, AgreeTo (L k) (s k) b := by
  have hchain : ∀ k j, k ≤ j → AgreeTo (L k) (s k) (s j) := by
    intro k j hkj
    induction j, hkj using Nat.le_induction with
    | base => exact agree_refl _ _
    | succ j hkj ih => exact agree_trans ih (agree_mono (hL hkj) (hs j))
  have hlt : ∀ i, i < L (i + 1) := fun i => lt_of_lt_of_le i.lt_succ_self (hk _)
  have hstab : ∀ (t : ℕ → A d), (∀ k j, k ≤ j → AgreeTo (L k) (t k) (t j)) →
      ∀ k x, Pref (L k) (t k x) (fun i => t (i + 1) x i) := by
    intro t ht k x i hi
    have h1 := ht k (max k (i + 1)) (le_max_left _ _) x i hi
    have h2 := ht (i + 1) (max k (i + 1)) (le_max_right _ _) x i (hlt i)
    exact h1.trans h2.symm
  let f : X d → X d := fun x i => s (i + 1) x i
  let g : X d → X d := fun x i => (s (i + 1))⁻¹ x i
  have hf : ∀ k x, Pref (L k) (s k x) (f x) := hstab s hchain
  have hg : ∀ k x, Pref (L k) ((s k)⁻¹ x) (g x) :=
    hstab (fun k => (s k)⁻¹) (fun k j h => agree_inv (hchain k j h))
  have fg : ∀ x, f (g x) = x := by
    intro x
    funext i
    have h1 := (app_pref (s (i + 1))).2 (hg (i + 1) x)
    rw [app_inv_self] at h1
    exact (h1 i (hlt i)).symm
  have gf : ∀ x, g (f x) = x := by
    intro x
    funext i
    have h1 := (app_pref (s (i + 1))⁻¹).2 (hf (i + 1) x)
    rw [inv_app_self] at h1
    exact (h1 i (hlt i)).symm
  have hmem : (⟨f, g, gf, fg⟩ : Equiv.Perm (X d)) ∈ A d := by
    intro n x y
    have hx := (hf n x).mono (hk n)
    have hy := (hf n y).mono (hk n)
    change Pref n (f x) (f y) ↔ Pref n x y
    refine Iff.trans ?_ (app_pref (s n))
    exact ⟨fun h => hx.trans (h.trans hy.symm), fun h => hx.symm.trans (h.trans hy)⟩
  exact ⟨⟨_, hmem⟩, fun k x => hf k x⟩

/-- Some element of `H n v` adds `1` to coordinate `n` on the rays through (`v`, `n`). -/
theorem exists_start (hd : ∀ n, 2 ≤ d n) (n : ℕ) (v : X d) :
    ∃ a ∈ H n v, ∀ x, Pref n v x → ((a x) n).val = ((x n).val + 1) % d n := by
  classical
  have he : ∃ e : Equiv.Perm (Fin (d n)), ∀ i, (e i).val = (i + 1) % d n := by
    have : ∀ m, 2 ≤ m → ∃ e : Equiv.Perm (Fin m), ∀ i, (e i).val = (i + 1) % m := by
      intro m hm
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      refine ⟨finRotate (k + 1), fun i => ?_⟩
      rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    exact this _ (hd n)
  obtain ⟨e, he⟩ := he
  let F : Equiv.Perm (Fin (d n)) → X d → X d := fun σ x =>
    if Pref n v x then Function.update x n (σ (x n)) else x
  have hlow : ∀ σ x, Pref n x (F σ x) := by
    intro σ x i hi
    simp only [F]
    split
    · rw [Function.update_of_ne (Nat.ne_of_lt hi)]
    · rfl
  have hiff : ∀ σ x, Pref n v (F σ x) ↔ Pref n v x := fun σ x =>
    ⟨fun h => h.trans (hlow σ x).symm, fun h => h.trans (hlow σ x)⟩
  have hin : ∀ σ x, Pref n v x → F σ x = Function.update x n (σ (x n)) := fun σ x h => if_pos h
  have hout : ∀ σ x, ¬ Pref n v x → F σ x = x := fun σ x h => if_neg h
  have hinv : ∀ σ τ : Equiv.Perm (Fin (d n)), (∀ i, τ (σ i) = i) → ∀ x, F τ (F σ x) = x := by
    intro σ τ h x
    by_cases hx : Pref n v x
    · rw [hin τ _ ((hiff σ x).2 hx), hin σ x hx]
      simp [h]
    · rw [hout σ x hx, hout τ x hx]
  let p : Equiv.Perm (X d) :=
    ⟨F e, F e.symm, hinv e e.symm e.symm_apply_apply, hinv e.symm e e.apply_symm_apply⟩
  have hmono : ∀ σ m x y, Pref m x y → Pref m (F σ x) (F σ y) := by
    intro σ m x y h i hi
    by_cases hin' : i < n
    · rw [← hlow σ x i hin', ← hlow σ y i hin']; exact h i hi
    have hxy : Pref n x y := h.mono (by omega)
    by_cases hx : Pref n v x
    · rw [hin σ x hx, hin σ y (hx.trans hxy)]
      by_cases hin2 : i = n
      · subst hin2; simp [h i hi]
      · have : i ≠ n := hin2
        rw [Function.update_of_ne this, Function.update_of_ne this]; exact h i hi
    · rw [hout σ x hx, hout σ y (fun hy => hx (hy.trans hxy.symm))]; exact h i hi
  have hmem : p ∈ A d := by
    intro m x y
    change Pref m (F e x) (F e y) ↔ Pref m x y
    refine ⟨fun h => ?_, hmono e m x y⟩
    have := hmono e.symm m _ _ h
    rwa [hinv e e.symm e.symm_apply_apply, hinv e e.symm e.symm_apply_apply] at this
  refine ⟨⟨p, hmem⟩, fun x hx => hout e x hx, fun x hx => ?_⟩
  change (F e x n).val = _
  rw [hin e x hx, Function.update_self, he]

theorem lemma1_of_density : Density → Lemma1 := by
  intro hD d hd n v P hP hPH hTF
  classical
  obtain ⟨a₀, ha₀, hadd⟩ := exists_start hd n v
  have : Countable (Monoid.Coprod P (Multiplicative ℤ)) := by
    have : Countable (FreeMonoid (P ⊕ Multiplicative ℤ)) :=
      inferInstanceAs (Countable (List (P ⊕ Multiplicative ℤ)))
    exact Function.Surjective.countable
      (f := (Monoid.Coprod.mk : FreeMonoid (P ⊕ Multiplicative ℤ) →* _))
      Monoid.Coprod.mk_surjective
  let T := Monoid.Coprod P (Multiplicative ℤ) × (Σ m : ℕ, ((i : Fin m) → Fin (d i)))
  have : Nonempty T := ⟨(1, ⟨0, fun i => i.elim0⟩)⟩
  obtain ⟨task, htask⟩ := exists_surjective_nat T
  let ray : (Σ m : ℕ, ((i : Fin m) → Fin (d i))) → X d := fun s i =>
    if h : i < s.1 then s.2 ⟨i, h⟩ else v i
  have step : ∀ (k : ℕ) (q : A d × ℕ), q.1 ∈ H n v → ∃ q' : A d × ℕ, q'.1 ∈ H n v ∧
      q.2 < q'.2 ∧ AgreeTo q.2 q.1 q'.1 ∧
      ((task k).1 ≠ 1 → n ≤ (task k).2.1 → Pref n v (ray (task k).2) →
        ∀ b, AgreeTo q'.2 q'.1 b →
          ¬ Fixes (evalAt P b (task k).1) (task k).2.1 (ray (task k).2)) := by
    intro k q hq
    by_cases hc : (task k).1 ≠ 1 ∧ n ≤ (task k).2.1 ∧ Pref n v (ray (task k).2)
    · obtain ⟨a', ha', hag, hnf⟩ :=
        hD d hd n v P hP hPH hTF _ hc.1 _ _ hc.2.1 hc.2.2 q.1 hq q.2
      obtain ⟨M, hM⟩ := open_not_fixes hnf
      exact ⟨(a', max q.2 M + 1), ha', Nat.lt_succ_of_le (le_max_left _ _), hag,
        fun _ _ _ b hb => hM b (agree_mono ((le_max_right q.2 M).trans (Nat.le_succ _)) hb)⟩
    · exact ⟨(q.1, q.2 + 1), hq, Nat.lt_succ_self _, agree_refl _ _,
        fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc⟩
  choose next hnext using step
  let seq : ℕ → {q : A d × ℕ // q.1 ∈ H n v} := fun k =>
    Nat.rec ⟨(a₀, n + 1), ha₀⟩ (fun k q => ⟨next k q.1 q.2, (hnext k q.1 q.2).1⟩) k
  let s : ℕ → A d := fun k => (seq k).1.1
  let L : ℕ → ℕ := fun k => (seq k).1.2
  have hLlt : ∀ k, L k < L (k + 1) := fun k => (hnext k (seq k).1 (seq k).2).2.1
  have hag : ∀ k, AgreeTo (L k) (s k) (s (k + 1)) := fun k => (hnext k (seq k).1 (seq k).2).2.2.1
  have hL : StrictMono L := strictMono_nat_of_lt_succ hLlt
  obtain ⟨b, hb⟩ := limit s L hL.monotone (fun k => hL.id_le k) hag
  refine ⟨b, ?_, ?_, ?_⟩
  · intro x hx
    funext i
    have h1 : s (i + 1) ∈ H n v := (seq (i + 1)).2
    have h2 := hb (i + 1) x i (lt_of_lt_of_le i.lt_succ_self (hL.id_le _))
    rw [← h2, h1 x hx]
  · intro x hx
    have h1 : Pref (n + 1) (a₀ x) (b x) := hb 0 x
    rw [← h1 n n.lt_succ_self]
    exact hadd x hx
  · intro w hw m z hm hz hfix
    obtain ⟨k, hk⟩ := htask (w, ⟨m, fun i => z i⟩)
    have hray : Pref m z (ray ⟨m, fun i => z i⟩) := by
      intro i hi
      simp [ray, hi]
    have h := (hnext k (seq k).1 (seq k).2).2.2.2
    rw [hk] at h
    exact h hw hm (hz.trans (hray.mono hm)) b (hb (k + 1))
      (fun x hx => hfix x (hray.trans hx))

end BIWB7

#print axioms BIWB7.lemma1_of_density
