import DPM.Gadget

/-! The explicit cover of the gadget and Lemma 2. Colours are numbered from 0. -/
namespace DPM

/-- Number of core colours: twice `need`. -/
def cs (v : HV) : ℕ := if big v then 6 else 4

def tab (a b c d : ℕ) (i : Fin 6) : ℕ :=
  match i.val with | 0 => a | 1 => b | 2 => c | 3 => d | _ => 9

-- alpha: 1C 2A 3B 4D;  beta: 2D 3A 4B 6E;  s3: 3A 4B 5F 6E;  s4: 1C 2D 5E 6F
def X1 := tab 0 1 2 3
def W1 := tab 2 0 1 3
def X2 := tab 1 2 3 5
def W2 := tab 3 0 1 4
def X3 := tab 2 3 4 5
def W3 := tab 0 1 5 4
def X4 := tab 0 1 4 5
def W4 := tab 2 3 4 5

def me : HV → HV → Fin 6 → Fin 6 → Bool
  | .x, .y1, c, i => X3 i == c.val
  | .w, .y1, c, i => W3 i == c.val
  | .x, .y2, c, i => X4 i == c.val
  | .w, .y2, c, i => W4 i == c.val
  | .x, .u1, c, i => X1 i == c.val
  | .u1, .v1, i, j => i.val == j.val
  | .w, .v1, c, i => W1 i == c.val
  | .x, .u2, c, i => X2 i == c.val
  | .u2, .v2, i, j => i.val == j.val
  | .w, .v2, c, i => W2 i == c.val
  | _, _, _, _ => false

def mm (a b : HV) (i j : Fin 6) : Bool := me a b i j || me b a j i

theorem mm_match : ∀ a b : HV, hadj a b = true → ∀ i j j' : Fin 6, i.val < cs a → j.val < cs b →
    j'.val < cs b → mm a b i j = true → mm a b i j' = true → j = j' := by
  decide +kernel

def hit (X Y : Fin 6 → ℕ) (s s' t t' i : Fin 6) : Bool :=
  X i == s.val || X i == s'.val || Y i == t.val || Y i == t'.val

def both (X Y : Fin 6 → ℕ) (s s' t t' i : Fin 6) : Bool :=
  (X i == s.val || X i == s'.val) && (Y i == t.val || Y i == t'.val)

/-- The finite check: all pairs of 2-sets `{s, s'}`, `{t, t'}`. -/
theorem table : ∀ s s' t t' : Fin 6, s ≠ s' → t ≠ t' →
    (∃ i : Fin 6, i.val < 4 ∧ both X1 W1 s s' t t' i = true) ∨
    (∃ i : Fin 6, i.val < 4 ∧ both X2 W2 s s' t t' i = true) ∨
    (∀ i j : Fin 6, i.val < 4 → j.val < 4 → i ≠ j →
      hit X3 W3 s s' t t' i = true ∨ hit X3 W3 s s' t t' j = true) ∨
    (∀ i j : Fin 6, i.val < 4 → j.val < 4 → i ≠ j →
      hit X4 W4 s s' t t' i = true ∨ hit X4 W4 s s' t t' j = true) := by
  decide +kernel

theorem pig : ∀ i : Fin 6, i.val < 4 → ∀ p : Fin 6, p.val < 4 → p ≠ i → ∀ q : Fin 6, q.val < 4 →
    q ≠ i → p ≠ q → ∀ r : Fin 6, r.val < 4 → r ≠ i → p ≠ r → q ≠ r → ∀ s : Fin 6, s.val < 4 →
    s ≠ i → p ≠ s → q ≠ s → r ≠ s → False := by
  intro i hi p hp pi q hq qi pq r hr ri pr qr s hs si ps qs rs
  have h5 : ({i, p, q, r, s} : Finset (Fin 6)).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_pair rs] <;> simp [*, pi.symm, qi.symm, ri.symm, si.symm]
  have h4 : ({i, p, q, r, s} : Finset (Fin 6)) ⊆ {0, 1, 2, 3} := by
    have : ∀ a : Fin 6, a.val < 4 → a ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := by decide
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> exact this _ (by assumption)
  have := Finset.card_le_card h4
  rw [h5] at this
  exact absurd this (by decide)

/-- **Lemma 2.** No independent set of the core cover has two colours in every fibre. -/
theorem lemma2 (In : HV → Fin 6 → Prop) (hb : ∀ v i, In v i → i.val < cs v)
    (h2 : ∀ v, ∃ i j, i ≠ j ∧ In v i ∧ In v j)
    (hind : ∀ a b, hadj a b = true → ∀ i j, In a i → In b j → mm a b i j = false) : False := by
  have H : ∀ a b, he a b = true → ∀ i j, In a i → In b j → me a b i j = false := by
    intro a b h i j hi hj
    have := hind a b (by simp [hadj, h]) i j hi hj
    simp only [mm, Bool.or_eq_false_iff] at this
    exact this.1
  obtain ⟨s, s', hs, is, is'⟩ := h2 .x
  obtain ⟨t, t', ht, it, it'⟩ := h2 .w
  have Y : ∀ (y : HV) (X Z : Fin 6 → ℕ), he .x y = true → he .w y = true →
      (∀ c i, me .x y c i = (X i == c.val)) → (∀ c i, me .w y c i = (Z i == c.val)) → cs y = 4 →
      ¬ ∀ i j : Fin 6, i.val < 4 → j.val < 4 → i ≠ j →
        hit X Z s s' t t' i = true ∨ hit X Z s s' t t' j = true := by
    intro y X Z e1 e2 m1 m2 c4 h
    have hh : ∀ i, In y i → hit X Z s s' t t' i = false := by
      intro i hi
      simp only [hit, ← m1, ← m2, H _ _ e1 _ _ is hi, H _ _ e1 _ _ is' hi, H _ _ e2 _ _ it hi,
        H _ _ e2 _ _ it' hi, Bool.or_self]
    obtain ⟨i, j, hij, hi, hj⟩ := h2 y
    rcases h i j (c4 ▸ hb y i hi) (c4 ▸ hb y j hj) hij with h | h
    · rw [hh i hi] at h; exact absurd h (by decide)
    · rw [hh j hj] at h; exact absurd h (by decide)
  have P : ∀ (u v : HV) (X Z : Fin 6 → ℕ), he .x u = true → he u v = true → he .w v = true →
      (∀ c i, me .x u c i = (X i == c.val)) → (∀ i j, me u v i j = (i.val == j.val)) →
      (∀ c i, me .w v c i = (Z i == c.val)) → cs u = 4 → cs v = 4 →
      ¬ ∃ i : Fin 6, i.val < 4 ∧ both X Z s s' t t' i = true := by
    rintro u v X Z e1 e2 e3 m1 m2 m3 cu cv ⟨i, hi, h⟩
    obtain ⟨p, q, hpq, hp, hq⟩ := h2 u
    obtain ⟨r, r', hr, hr1, hr2⟩ := h2 v
    have nu : ¬ In u i := by
      intro hu
      simp only [both, ← m1, H _ _ e1 _ _ is hu, H _ _ e1 _ _ is' hu, Bool.or_self,
        Bool.false_and] at h
      exact absurd h (by decide)
    have nv : ¬ In v i := by
      intro hv
      simp only [both, ← m3, H _ _ e3 _ _ it hv, H _ _ e3 _ _ it' hv, Bool.or_self,
        Bool.and_false] at h
      exact absurd h (by decide)
    have uv : ∀ a b, In u a → In v b → a ≠ b := by
      rintro a _ ha hb' rfl
      have := H _ _ e2 _ _ ha hb'
      rw [m2] at this
      simp at this
    exact pig i hi p (cu ▸ hb _ _ hp) (fun e => nu (e ▸ hp)) q (cu ▸ hb _ _ hq)
      (fun e => nu (e ▸ hq)) hpq r (cv ▸ hb _ _ hr1) (fun e => nv (e ▸ hr1)) (uv _ _ hp hr1)
      (uv _ _ hq hr1) r' (cv ▸ hb _ _ hr2) (fun e => nv (e ▸ hr2)) (uv _ _ hp hr2) (uv _ _ hq hr2) hr
  rcases table s s' t t' hs ht with h | h | h | h
  · exact P .u1 .v1 X1 W1 rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl h
  · exact P .u2 .v2 X2 W2 rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl h
  · exact Y .y1 X3 W3 rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) rfl h
  · exact Y .y2 X4 W4 rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) rfl h

end DPM
