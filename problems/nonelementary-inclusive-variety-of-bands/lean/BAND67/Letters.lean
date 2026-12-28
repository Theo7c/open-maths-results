import BAND67.Band

/-! Section 3, steps 5 and 6, as statements about elements of `T`. -/

namespace BAND67

/-- The table on kinds of points; `b` says whether the comparison of indices succeeds. -/
def kact (b : Bool) : Ty → K → K
  | .p, .g => .q
  | .p, .q => .q
  | .p, _ => .e
  | .w1, .z2 => .z2
  | .w1, _ => .e
  | .w2, .z1 => .z1
  | .w2, _ => .e
  | .c, .z1 => .z1
  | .c, .z2 => .z2
  | .c, .g => .h
  | .c, .h => .h
  | .c, _ => .e
  | .y, .z1 => .z1
  | .y, .z2 => .z2
  | .y, .g => if b then .z1 else .e
  | .y, .h => if b then .z1 else .e
  | .y, _ => .e

theorem kind_act (G : Gen) (d : D) : ∃ b, (act G d).kind = kact b G.ty d.kind := by
  cases G <;> cases d <;>
    first
    | exact ⟨true, rfl⟩
    | (simp only [act, Gen.ty, D.kind, kact]
       split_ifs
       · exact ⟨true, rfl⟩
       · exact ⟨false, rfl⟩)

theorem step5_table : ∀ (k : K) (tp : Ty) (b1 : Bool), kact b1 tp k ≠ .e →
    ∀ (tc : Ty), tp ≠ tc → ∀ (b2 : Bool), kact b2 tc k ≠ .e →
    ∀ (ty : Ty), tp ≠ ty → tc ≠ ty → ∀ (b3 : Bool), kact b3 ty k ≠ .e →
    ∀ (t2 : Ty), t2 ≠ tp → t2 ≠ tc → t2 ≠ ty → ∀ (b4 : Bool), kact b4 t2 (kact b3 ty k) ≠ .e →
    ∀ (b5 b6 : Bool), kact b5 t2 (kact b6 tc (kact b3 ty k)) ≠ .e →
    tp = .p ∧ tc = .c ∧ ty = .y ∧ t2 = .w2 := by
  decide +kernel

/-- Step 5: the five letters go to generators of their own types. -/
theorem step5 {G1 G2 Gp Gc Gy : Gen} {d : D} (nd : [G1.ty, G2.ty, Gp.ty, Gc.ty, Gy.ty].Nodup)
    (hA : act G2 (act Gc (act Gy d)) ≠ .e) (hP : act Gp d ≠ .e) (hC : act Gc d ≠ .e)
    (hY : act Gy d ≠ .e) (hWY : act G2 (act Gy d) ≠ .e) :
    G1 = .W1 ∧ G2 = .W2 ∧ Gp = .P ∧ Gc = .C ∧ ∃ j, Gy = .F j := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at nd
  obtain ⟨⟨n12, n1p, n1c, n1y⟩, ⟨n2p, n2c, n2y⟩, ⟨npc, npy⟩, ncy⟩ := nd
  obtain ⟨b1, e1⟩ := kind_act Gp d
  obtain ⟨b2, e2⟩ := kind_act Gc d
  obtain ⟨b3, e3⟩ := kind_act Gy d
  obtain ⟨b4, e4⟩ := kind_act G2 (act Gy d)
  obtain ⟨b6, e6⟩ := kind_act Gc (act Gy d)
  obtain ⟨b5, e5⟩ := kind_act G2 (act Gc (act Gy d))
  rw [e6, e3] at e5
  rw [e3] at e4
  rw [Ne, ← kind_e] at hA hP hC hY hWY
  obtain ⟨t1, t2, t3, t4⟩ := step5_table d.kind Gp.ty b1 (e1 ▸ hP) Gc.ty npc b2 (e2 ▸ hC) Gy.ty npy ncy
    b3 (e3 ▸ hY) G2.ty n2p n2c n2y b4 (e4 ▸ hWY) b5 b6 (e5 ▸ hA)
  rw [t1] at n1p; rw [t2] at n1c; rw [t3] at n1y; rw [t4] at n12
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases G1 <;> simp_all [Gen.ty]
  · cases G2 <;> simp_all [Gen.ty]
  · cases Gp <;> simp_all [Gen.ty]
  · cases Gc <;> simp_all [Gen.ty]
  · cases Gy <;> simp_all [Gen.ty]

theorem W2_ne {d : D} (h : act .W2 d ≠ .e) : d = .z1 := by cases d <;> simp_all [act]
theorem W1_ne {d : D} (h : act .W1 d ≠ .e) : d = .z2 := by cases d <;> simp_all [act]
theorem P_ne {d : D} (h : act .P d ≠ .e) : (∃ k, d = .g k) ∨ ∃ k, d = .q k := by
  cases d <;> simp_all [act]

theorem from_q {x : Amb} (hx : Pr x) (k : ℕ) : x.f (.q k) = .q k ∨ x.f (.q k) = .e := by
  refine Pr.ind (p := fun x => x.f (.q k) = .q k ∨ x.f (.q k) = .e) ?_ ?_ hx
  · intro G; cases G <;> simp [act]
  · intro G x _ ih
    rw [mul_f]
    rcases ih with h | h <;> rw [h]
    · cases G <;> simp [act]
    · exact Or.inr (act_e G)

theorem from_g {x : Amb} (hx : Pr x) (k : ℕ) : Ty.y ∉ x.c → x.f (.g k) ≠ .z1 ∧ x.f (.g k) ≠ .z2 := by
  refine Pr.ind (p := fun x => Ty.y ∉ x.c → x.f (.g k) ≠ .z1 ∧ x.f (.g k) ≠ .z2) ?_ ?_ hx
  · intro G; cases G <;> simp [act, Gen.ty]
  · intro G x _ ih h
    simp only [mul_c, gn_c, Finset.mem_union, Finset.mem_singleton, not_or] at h
    have := ih h.2
    have h1 := h.1
    rw [mul_f]
    generalize x.f (.g k) = d at this
    cases G <;> cases d <;> simp_all [act, Gen.ty]

/-- Step 6. -/
theorem step6 {X Y S : Amb} {j0 : ℕ} (hX : X ∈ T) (hY : Y ∈ T)
    (h0 : gn .P * (X * (gn .W1 * (gn .W2 * (gn .C * gn (.F j0))))) ≠ pt .e)
    (h1 : gn .P * X ≠ pt .e) (h2 : gn .W2 * (Y * X) ≠ pt .e) (h3 : gn .W1 * (Y * S) ≠ pt .e)
    (h4 : gn .W1 * (gn .W2 * (gn .P * Y)) ≠ pt .e) (h5 : gn .W1 * (gn .P * (gn .C * Y)) ≠ pt .e) :
    ∃ k j, X = pt (.g k) ∧ Y = gn (.F j) := by
  rcases hX with ⟨d, rfl⟩ | hX
  swap
  · change Pr X at hX
    refine (h0 (Pr.full ?_ ?_)).elim
    · exact (Pr.gn _).mul (hX.mul ((Pr.gn _).mul ((Pr.gn _).mul ((Pr.gn _).mul (Pr.gn _)))))
    · rw [Finset.eq_univ_iff_forall]; intro t; cases t <;> simp [Gen.ty]
  rcases hY with ⟨d', rfl⟩ | hY
  · simp only [pt_mul, mul_pt, gn_f, Ne, pt_inj] at h2 h3
    have h2 : ¬ act .W2 d' = .e := h2
    rw [W2_ne h2] at h3
    exact (h3 rfl).elim
  change Pr Y at hY
  simp only [mul_pt, gn_f, Ne, pt_inj] at h1 h2
  have hz := W2_ne h2
  rcases P_ne h1 with ⟨k, rfl⟩ | ⟨k, rfl⟩
  swap
  · rcases from_q hY k with h | h <;> rw [h] at hz <;> cases hz
  have yy : Ty.y ∈ Y.c := by
    by_contra h
    exact (from_g hY k h).1 hz
  have yp : Ty.p ∉ Y.c := fun h => by
    have := hY.mem _ h (.g k); rw [hz] at this; exact absurd this (by simp [Fix, kfix, D.kind])
  have y1 : Ty.w1 ∉ Y.c := fun h => by
    have := hY.mem _ h (.g k); rw [hz] at this; exact absurd this (by simp [Fix, kfix, D.kind])
  have yc : Ty.c ∉ Y.c := fun h => h4 (Pr.full
    ((Pr.gn _).mul ((Pr.gn _).mul ((Pr.gn _).mul hY)))
    (by rw [Finset.eq_univ_iff_forall]; intro t; cases t <;> simp [Gen.ty, h, yy]))
  have y2 : Ty.w2 ∉ Y.c := fun h => h5 (Pr.full
    ((Pr.gn _).mul ((Pr.gn _).mul ((Pr.gn _).mul hY)))
    (by rw [Finset.eq_univ_iff_forall]; intro t; cases t <;> simp [Gen.ty, h, yy]))
  have : Y.c = {.y} := by ext t; cases t <;> simp [*]
  obtain ⟨G, hG, rfl⟩ := hY.single _ this
  cases G <;> simp [Gen.ty] at hG
  exact ⟨k, _, rfl, rfl⟩

end BAND67
