import TwoCapFineMesh

/-! The cell check on the finer meshes. The parameter tables are those of `mkCert` with `N = 1` and are
checked and proved exactly as before (`Cert.Checked`, `Cert.tables_ok`); only the mesh is replaced. -/

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace TwoCap
open TStar

namespace Cert

/-- the same certificate on another mesh -/
def remesh (c : Cert) (N : ℕ) (M : Mesh) : Cert := { c with N := N, lo := M.lo, hi := M.hi, C := M.C }

lemma incell_mesh {c : Cert} {N : ℕ} {M : Mesh} (hM : M.Ok N) (p7 : 0 < N) (p8 : 1048576 % N = 0)
    {i j : ℕ} (hi : i < N) (hj : j < 2 * N) {θ : E3}
    (hθ : ‖θ‖ = 1) (h1 : (i : ℝ) / N ≤ θ 2) (h2 : θ 2 ≤ (i + 1) / N)
    (h3 : Real.cos (Real.pi * ((j + 1) / (2 * N : ℕ))) * √(θ 0 ^ 2 + θ 1 ^ 2) ≤ θ 0)
    (h4 : θ 0 ≤ Real.cos (Real.pi * (j / (2 * N : ℕ))) * √(θ 0 ^ 2 + θ 1 ^ 2)) :
    InCell ((c.remesh N M).edge i) ((c.remesh N M).edge (i + 1))
      (lowMul M.lo[i + 1]! M.hi[i]! M.C[j + 1]!.1) (highMul M.lo[i + 1]! M.hi[i]! M.C[j]!.2)
      (θ 0) (θ 2) := by
  change InCell (medge N i) (medge N (i + 1)) _ _ _ _
  have hN : (0 : ℝ) < N := by exact_mod_cast p7
  obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero p8
  have hed : ∀ i : ℕ, ((medge N i : ℤ) : ℝ) = 1048576 * (i / N) := by
    intro i
    have : 1048576 / N = u := by rw [hu]; exact Nat.mul_div_cancel_left _ p7
    unfold medge
    rw [this]
    have hu' : (1048576 : ℝ) = N * u := by exact_mod_cast hu
    push_cast; rw [hu']; field_simp
  have hcos := hM.cos
  have he := hM.edge
  set ρ := √(θ 0 ^ 2 + θ 1 ^ 2) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ2 : ρ ^ 2 = 1 - θ 2 ^ 2 := by
    rw [hρ, Real.sq_sqrt (by positivity)]; linarith [sq_sum hθ]
  have z0 : 0 ≤ θ 2 := le_trans (by positivity) h1
  -- the two radii
  obtain ⟨a1, -, a2, -⟩ := he (i + 1) (by omega)
  obtain ⟨-, b1, -, b2⟩ := he i (by omega)
  have a1' : (0 : ℝ) ≤ M.lo[i + 1]! := by exact_mod_cast a1
  have b1' : (0 : ℝ) ≤ M.hi[i]! := by exact_mod_cast b1
  have a2' : (M.lo[i + 1]! : ℝ) ^ 2 ≤ 1048576 ^ 2 - (medge N (i + 1) : ℝ) ^ 2 := by exact_mod_cast a2
  have b2' : (1048576 : ℝ) ^ 2 - (medge N i : ℝ) ^ 2 ≤ (M.hi[i]! : ℝ) ^ 2 := by exact_mod_cast b2
  rw [hed] at a2' b2'
  push_cast at a2'
  have s1 : θ 2 ^ 2 ≤ (((i : ℝ) + 1) / N) ^ 2 := pow_le_pow_left₀ z0 h2 2
  have s2 : ((i : ℝ) / N) ^ 2 ≤ θ 2 ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have r1 : (M.lo[i + 1]! : ℝ) ≤ 1048576 * ρ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hρ2]; rw [mul_pow] at a2'; linarith
  have r2 : 1048576 * ρ ≤ (M.hi[i]! : ℝ) := by
    refine le_of_sq_le_sq ?_ b1'
    rw [mul_pow, hρ2]; rw [mul_pow] at b2'; linarith
  have c1 := (hcos (j + 1) (by omega)).1
  have c2 := (hcos j (by omega)).2
  push_cast at c1 c2 h3 h4
  have hR : 0 ≤ 1048576 * ρ := by positivity
  refine ⟨by unfold medge; positivity, by rw [hed]; linarith, by rw [hed]; push_cast; linarith, ?_, ?_⟩
  · refine (fl_le _).trans ?_
    rw [div_le_iff₀ (by norm_num)]
    have k : ((if 0 ≤ M.C[j + 1]!.1 then M.lo[i + 1]! else M.hi[i]! : ℤ) : ℝ) * M.C[j + 1]!.1 ≤
        1048576 * ρ * M.C[j + 1]!.1 := by
      split_ifs with hh
      · exact mul_le_mul_of_nonneg_right r1 (by exact_mod_cast hh)
      · exact mul_le_mul_of_nonpos_right r2 (by exact_mod_cast (not_le.1 hh).le)
    have := mul_le_mul_of_nonneg_left c1 hR
    rw [Int.cast_mul]
    linarith
  · refine le_trans ?_ (le_ce _)
    rw [le_div_iff₀ (by norm_num)]
    have k : 1048576 * ρ * M.C[j]!.2 ≤
        ((if 0 ≤ M.C[j]!.2 then M.hi[i]! else M.lo[i + 1]! : ℤ) : ℝ) * M.C[j]!.2 := by
      split_ifs with hh
      · exact mul_le_mul_of_nonneg_right r2 (by exact_mod_cast hh)
      · exact mul_le_mul_of_nonpos_right r1 (by exact_mod_cast (not_le.1 hh).le)
    have := mul_le_mul_of_nonneg_left c2 hR
    rw [Int.cast_mul]
    linarith

/-- `Cert.sound` with the parameter tables of `c` (checked) and any proved mesh. -/
theorem sound_mesh {c : Cert} (h : c.Checked) {N : ℕ} {M : Mesh} (hM : M.Ok N) (p7 : 0 < N)
    (p8 : 1048576 % N = 0)
    (htot : (4 * (c.remesh N M).tot : ℚ) / (N * (2 * N) * 1048576) < c.rhs c.m)
    {lam D t : ℝ} (hl0 : c.l0 ≤ lam) (hl1 : lam ≤ c.l1) (hD0 : c.D0 ≤ D) (hD1 : D ≤ c.D1)
    (ht0 : ang c.i0 ≤ t) (ht1 : t ≤ ang c.i1) :
    ¬ ∃ (K : Set E3) (v : ℝ), Setting K lam D v e3 (uu t) := by
  have hT := tables_ok h
  have hN : (0 : ℝ) < N := by exact_mod_cast p7
  have hm : (0 : ℝ) < c.m := by exact_mod_cast hT.m_pos
  have hlam : 0 < lam := hT.l0_pos.trans_le hl0
  have hD : 1 < D := hT.D0_gt.trans_le hD0
  refine mesh_exclude (N := N) (n := 2 * N) hlam hD (form_trace c.T) p7 (by omega)
    (fun k => (D - 1) / c.m * ((c.remesh N M).cell k.1 k.2 / 1048576)) ?_ ?_
  · intro k hk1 hk2 θ hθ h1 h2 h3 h4
    exact cell_bound hT hθ (incell_mesh (c := c) hM p7 p8 hk1 hk2 hθ h1 h2 h3 h4) hl0 hl1 hD0 hD1 ht0 ht1
  · have hr := rhs_sound hT.m_pos hT.l0_pos hl0 hl1 hD.le hD1
    have hsum : ∑ k ∈ Finset.range N ×ˢ Finset.range (2 * N),
        (D - 1) / c.m * (((c.remesh N M).cell k.1 k.2 : ℝ) / 1048576) =
          (D - 1) / c.m * ((c.remesh N M).tot / 1048576) := by
      rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_product, tot, sumTo_eq]
      simp only [row, sumTo_eq]
      push_cast; rfl
    have ht : (4 * (c.remesh N M).tot : ℝ) / (N * (2 * N) * 1048576) <
        ∑ l ∈ Finset.range c.m, rterm c.l0 c.l1 (1 + ((l : ℝ) + 1) / c.m * (c.D1 - 1)) := by
      have := (Rat.cast_lt (K := ℝ)).2 htot
      rw [rhs_eq] at this
      push_cast [rt_eq] at this
      exact this
    have hw : 0 < (D - 1) / c.m := div_pos (by linarith) hm
    rw [hsum]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hr Real.pi_pos.le)
    calc 4 * Real.pi / (N * (2 * N : ℕ)) * ((D - 1) / c.m * ((c.remesh N M).tot / 1048576)) =
        Real.pi * ((D - 1) / c.m * ((4 * (c.remesh N M).tot : ℝ) / (N * (2 * N) * 1048576))) := by
          push_cast; field_simp
      _ < _ := by gcongr

/-- `Checked`, as a program -/
def tabB (c : Cert) : Bool :=
  c.paramCheck && decide (∀ l < c.m, c.shellCheck l = true) &&
  decide (∀ i < c.N + 1, c.edgeCheck i = true) &&
  decide (∀ j < 2 * c.N + 1, cosCheck (j * (5760 / c.N)) c.C[j]! = true)

lemma checked_of_tabB {c : Cert} (h : c.tabB = true) : c.Checked := by
  simp only [tabB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

end Cert

/-- one accepted cell on a mesh `N ∣ 23040`, `N ∣ 2^20` -/
def fineB (b : Box) (N m : ℕ) (A B C : ℤ) : Bool :=
  let c := mkCert b 1 m A B C
  decide (0 < b.i0 ∧ 0 < N ∧ 1048576 % N = 0 ∧ 23040 % N = 0) && c.tabB &&
  decide ((4 * Cert.sumTo (c.remesh N (meshOf N)).rowQ N : ℚ) / (N * (2 * N) * 1048576) < c.rhs c.m)

theorem fineB_excl {b : Box} {N m : ℕ} {A B C : ℤ} (h : fineB b N m A B C = true) : Excl b := by
  simp only [fineB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hi, h0, h1, h2⟩, h3⟩, h4⟩ := h
  have hc := Cert.checked_of_tabB h3
  rw [Cert.rowQ_eq, meshOf_eq] at h4
  intro lam D t v K u0 u1 g1 g2 g3 g4 g5 g6 hu hK
  have ha := (Cert.tables_ok hc).t1_le
  have hpi := Real.pi_pos
  have h0' : 0 < Cert.ang b.i0 := by
    unfold Cert.ang
    have : (0 : ℝ) < b.i0 := by exact_mod_cast hi
    positivity
  exact no_setting_of_angle (h0'.trans_le g5) (by
      have : t ≤ Real.pi / 2 := g6.trans ha
      linarith) hu
    (Cert.sound_mesh hc (mkMesh_ok h0 h1 h2) h0 h1 h4 g1 g2 g3 g4 g5 g6) ⟨K, v, hK⟩

/-- Not inlined, so that `par` starts the first task before it computes `y`. -/
@[noinline] def join (t : Task Bool) (y : Bool) : Bool := t.get && y

/-- both, evaluated on two threads. `Task.spawn` is an ordinary function in the logic, so this is `&&` (`par_eq`);
only the running time changes. -/
def par (f g : Unit → Bool) : Bool := join (Task.spawn f) (g ())

lemma par_eq (f g : Unit → Bool) : par f g = (f () && g ()) := rfl

/-- the accepted cells of a tree, on the finer meshes -/
def Tree.cellsF : Tree → Box → Bool
  | acc N m A B C, b => fineB b N m A B C
  | emp, _ => true
  | cutL x s t, b => par (fun _ => s.cellsF { b with l1 := x }) (fun _ => t.cellsF { b with l0 := x })
  | cutD x s t, b => par (fun _ => s.cellsF { b with D1 := x }) (fun _ => t.cellsF { b with D0 := x })
  | cutA x s t, b => par (fun _ => s.cellsF { b with i1 := x }) (fun _ => t.cellsF { b with i0 := x })

theorem Tree.excl_of_fine : ∀ {T : Tree} {b : Box}, T.cover b = true → T.cellsF b = true → Excl b := by
  intro T
  induction T with
  | acc N m A B C => intro b _ h; exact fineB_excl h
  | emp => intro b h _; exact Tree.sound .emp b h
  | cutL x s t hs ht =>
    intro b g h lam D a v K u0 u1 h1 h2 h3 h4 h5 h6 hu
    simp only [cover, cellsF, par_eq, Bool.and_eq_true] at g h
    rcases le_total lam x with hx | hx
    · exact hs g.1 h.1 h1 hx h3 h4 h5 h6 hu
    · exact ht g.2 h.2 hx h2 h3 h4 h5 h6 hu
  | cutD x s t hs ht =>
    intro b g h lam D a v K u0 u1 h1 h2 h3 h4 h5 h6 hu
    simp only [cover, cellsF, par_eq, Bool.and_eq_true] at g h
    rcases le_total D x with hx | hx
    · exact hs g.1 h.1 h1 h2 h3 hx h5 h6 hu
    · exact ht g.2 h.2 h1 h2 hx h4 h5 h6 hu
  | cutA x s t hs ht =>
    intro b g h lam D a v K u0 u1 h1 h2 h3 h4 h5 h6 hu
    simp only [cover, cellsF, par_eq, Bool.and_eq_true] at g h
    rcases le_total a (Cert.ang x) with hx | hx
    · exact hs g.1 h.1 h1 h2 h3 h4 h5 hx hu
    · exact ht g.2 h.2 h1 h2 h3 h4 hx h6 hu

end TwoCap

#print axioms TwoCap.Cert.sound_mesh
#print axioms TwoCap.Tree.excl_of_fine
