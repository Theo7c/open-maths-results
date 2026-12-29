import TCHSH.ProgC3h1
import TCHSH.CornerDef
/-! The straight-line program computes the readable corner formula. Generated file. -/
open Real
noncomputable section
namespace TCHSH
open Eval
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem runC3h1 (a y g : ℝ) : Run [g, y, a] progC3h1 (bl3 a y g).h1 := by
  obtain ⟨x3, h3⟩ : ∃ x : ℝ, x = Real.cos y := ⟨_, rfl⟩
  obtain ⟨x4, h4⟩ : ∃ x : ℝ, x = Real.sin y := ⟨_, rfl⟩
  obtain ⟨x5, h5⟩ : ∃ x : ℝ, x = a * x3 := ⟨_, rfl⟩
  obtain ⟨x6, h6⟩ : ∃ x : ℝ, x = a * x4 := ⟨_, rfl⟩
  obtain ⟨x7, h7⟩ : ∃ x : ℝ, x = Real.cos g := ⟨_, rfl⟩
  obtain ⟨x8, h8⟩ : ∃ x : ℝ, x = Real.sin g := ⟨_, rfl⟩
  obtain ⟨x9, h9⟩ : ∃ x : ℝ, x = x7 * (2) := ⟨_, rfl⟩
  obtain ⟨x10, h10⟩ : ∃ x : ℝ, x = x7 * x7 := ⟨_, rfl⟩
  obtain ⟨x11, h11⟩ : ∃ x : ℝ, x = x10 + (1) := ⟨_, rfl⟩
  obtain ⟨x12, h12⟩ : ∃ x : ℝ, x = √x11 := ⟨_, rfl⟩
  obtain ⟨x13, h13⟩ : ∃ x : ℝ, x = x12 * (2 * √2) := ⟨_, rfl⟩
  obtain ⟨x14, h14⟩ : ∃ x : ℝ, x = x12⁻¹ := ⟨_, rfl⟩
  obtain ⟨x15, h15⟩ : ∃ x : ℝ, x = x7 * x14 := ⟨_, rfl⟩
  obtain ⟨x16, h16⟩ : ∃ x : ℝ, x = x15 * √2 := ⟨_, rfl⟩
  obtain ⟨x17, h17⟩ : ∃ x : ℝ, x = x13 + x9 := ⟨_, rfl⟩
  obtain ⟨x18, h18⟩ : ∃ x : ℝ, x = x17 + (2) := ⟨_, rfl⟩
  obtain ⟨x19, h19⟩ : ∃ x : ℝ, x = x13 * (3) := ⟨_, rfl⟩
  obtain ⟨x20, h20⟩ : ∃ x : ℝ, x = x8 * (2) := ⟨_, rfl⟩
  obtain ⟨x21, h21⟩ : ∃ x : ℝ, x = x19 - x20 := ⟨_, rfl⟩
  obtain ⟨x22, h22⟩ : ∃ x : ℝ, x = x7 * (2 * √2) := ⟨_, rfl⟩
  obtain ⟨x23, h23⟩ : ∃ x : ℝ, x = x21 - x22 := ⟨_, rfl⟩
  obtain ⟨x24, h24⟩ : ∃ x : ℝ, x = x18 * x23 := ⟨_, rfl⟩
  obtain ⟨x25, h25⟩ : ∃ x : ℝ, x = x13 * (16) := ⟨_, rfl⟩
  obtain ⟨x26, h26⟩ : ∃ x : ℝ, x = x7 * -(1) := ⟨_, rfl⟩
  obtain ⟨x27, h27⟩ : ∃ x : ℝ, x = x26 + (1) := ⟨_, rfl⟩
  obtain ⟨x28, h28⟩ : ∃ x : ℝ, x = x27 * x27 := ⟨_, rfl⟩
  obtain ⟨x29, h29⟩ : ∃ x : ℝ, x = x25 * x28 := ⟨_, rfl⟩
  obtain ⟨x30, h30⟩ : ∃ x : ℝ, x = x29⁻¹ := ⟨_, rfl⟩
  obtain ⟨x31, h31⟩ : ∃ x : ℝ, x = x24 * x30 := ⟨_, rfl⟩
  obtain ⟨x32, h32⟩ : ∃ x : ℝ, x = Real.cos x5 := ⟨_, rfl⟩
  obtain ⟨x33, h33⟩ : ∃ x : ℝ, x = Real.cos x6 := ⟨_, rfl⟩
  obtain ⟨x34, h34⟩ : ∃ x : ℝ, x = x31 * x13 := ⟨_, rfl⟩
  obtain ⟨x35, h35⟩ : ∃ x : ℝ, x = x34 + -(3 / 4) := ⟨_, rfl⟩
  obtain ⟨x36, h36⟩ : ∃ x : ℝ, x = x16 * (1 / √2 / 4) := ⟨_, rfl⟩
  obtain ⟨x37, h37⟩ : ∃ x : ℝ, x = x16 * (1 / 4) := ⟨_, rfl⟩
  obtain ⟨x38, h38⟩ : ∃ x : ℝ, x = x31 * x32 := ⟨_, rfl⟩
  obtain ⟨x39, h39⟩ : ∃ x : ℝ, x = x38 * x33 := ⟨_, rfl⟩
  obtain ⟨x40, h40⟩ : ∃ x : ℝ, x = x39 * (2) := ⟨_, rfl⟩
  obtain ⟨x41, h41⟩ : ∃ x : ℝ, x = x40 * -(1) := ⟨_, rfl⟩
  obtain ⟨x42, h42⟩ : ∃ x : ℝ, x = x41 + (1 / √2 / 4) := ⟨_, rfl⟩
  obtain ⟨x43, h43⟩ : ∃ x : ℝ, x = x31 * x9 := ⟨_, rfl⟩
  obtain ⟨x44, h44⟩ : ∃ x : ℝ, x = x43 * x32 := ⟨_, rfl⟩
  obtain ⟨x45, h45⟩ : ∃ x : ℝ, x = x36 - x44 := ⟨_, rfl⟩
  obtain ⟨x46, h46⟩ : ∃ x : ℝ, x = x35 - x45 := ⟨_, rfl⟩
  obtain ⟨x47, h47⟩ : ∃ x : ℝ, x = x46 + x37 := ⟨_, rfl⟩
  obtain ⟨x48, h48⟩ : ∃ x : ℝ, x = x47 - x42 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : At, A = cAt (Real.arcsin (Real.sin g * (1 / √2))) a y g := ⟨_, rfl⟩
  have a_cg : A.cg = x7 := by rw [hA]; simp only [cAt, vq, h7] <;> ring_nf
  have a_al : A.al = x9 := by rw [hA]; simp only [cAt, vq, h9, h7] <;> ring_nf
  have a_iw : A.iw = x14 := by rw [hA]; simp only [cAt, vq, h14, h12, h11, h10, h7] <;> ring_nf
  have a_c : A.c = x16 := by rw [hA]; simp only [cAt, vq, h16, h15, h14, h12, h11, h10, h7] <;> ring_nf
  have a_s : A.s = x31 := by rw [hA]; simp only [cAt, vq, h31, h30, h29, h28, h27, h26, h25, h24, h23, h22, h21, h20, h19, h18, h17, h13, h12, h11, h10, h9, h8, h7] <;> ring_nf
  have a_q : A.q = x13 := by rw [hA]; simp only [cAt, vq, h13, h12, h11, h10, h7] <;> ring_nf
  have a_r : A.r = a := by rw [hA]; rfl
  have a_ca : A.ca = x32 := by rw [hA]; simp only [cAt, vq, h32, h5, h3] <;> ring_nf
  have a_cd : A.cd = x33 := by rw [hA]; simp only [cAt, vq, h33, h6, h4] <;> ring_nf
  obtain ⟨B, hB⟩ : ∃ B : Bl, B = A.bl3 11 := ⟨_, rfl⟩
  have b_h1 : B.h1 = x48 := by rw [hB]; simp only [At.bl3, At.l11, At.l22, At.mix, At.base, At.e3a, At.e3b, At.e2b, At.ZI, At.ZX3, At.XZ3, At.ZZ3, At.YY, At.ZZ2, At.IX2, At.XX2, At.ZX2, a_cg, a_al, a_iw, a_c, a_s, a_q, a_r, a_ca, a_cd, h48, h47, h46, h45, h44, h43, h42, h41, h40, h39, h38, h37, h36, h35, h34] <;> ring
  have e : (bl3 a y g).h1 = x48 := by rw [← b_h1, hB, hA]; rfl
  rw [e]; unfold progC3h1
  refine .cons (.cos' rfl h3) ?_
  refine .cons (.sin' rfl h4) ?_
  refine .cons (.mul' rfl rfl h5) ?_
  refine .cons (.mul' rfl rfl h6) ?_
  refine .cons (.cos' rfl h7) ?_
  refine .cons (.sin' rfl h8) ?_
  refine .cons (.scale' (r := (2)) (by norm_num) rfl h9) ?_
  refine .cons (.mul' rfl rfl h10) ?_
  refine .cons (.addc' (r := (1)) (by norm_num) rfl h11) ?_
  refine .cons (.sqrt' rfl h12) ?_
  refine .cons (.scale' (r := (2 * √2)) c2r2 rfl h13) ?_
  refine .cons (.inv' rfl h14) ?_
  refine .cons (.mul' rfl rfl h15) ?_
  refine .cons (.scale' (r := √2) cr2 rfl h16) ?_
  refine .cons (.add' rfl rfl h17) ?_
  refine .cons (.addc' (r := (2)) (by norm_num) rfl h18) ?_
  refine .cons (.scale' (r := (3)) (by norm_num) rfl h19) ?_
  refine .cons (.scale' (r := (2)) (by norm_num) rfl h20) ?_
  refine .cons (.sub' rfl rfl h21) ?_
  refine .cons (.scale' (r := (2 * √2)) c2r2 rfl h22) ?_
  refine .cons (.sub' rfl rfl h23) ?_
  refine .cons (.mul' rfl rfl h24) ?_
  refine .cons (.scale' (r := (16)) (by norm_num) rfl h25) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h26) ?_
  refine .cons (.addc' (r := (1)) (by norm_num) rfl h27) ?_
  refine .cons (.mul' rfl rfl h28) ?_
  refine .cons (.mul' rfl rfl h29) ?_
  refine .cons (.inv' rfl h30) ?_
  refine .cons (.mul' rfl rfl h31) ?_
  refine .cons (.cos' rfl h32) ?_
  refine .cons (.cos' rfl h33) ?_
  refine .cons (.mul' rfl rfl h34) ?_
  refine .cons (.addc' (r := (3 / 4)) (by norm_num) rfl h35) ?_
  refine .cons (.scale' (r := (1 / √2 / 4)) (ci4.trans (by norm_num)) rfl h36) ?_
  refine .cons (.scale' (r := (1 / 4)) (by norm_num) rfl h37) ?_
  refine .cons (.mul' rfl rfl h38) ?_
  refine .cons (.mul' rfl rfl h39) ?_
  refine .cons (.scale' (r := (2)) (by norm_num) rfl h40) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h41) ?_
  refine .cons (.addc' (r := (1 / √2 / 4)) (ci4.trans (by norm_num)) rfl h42) ?_
  refine .cons (.mul' rfl rfl h43) ?_
  refine .cons (.mul' rfl rfl h44) ?_
  refine .cons (.sub' rfl rfl h45) ?_
  refine .cons (.sub' rfl rfl h46) ?_
  refine .cons (.add' rfl rfl h47) ?_
  refine .cons (.sub' rfl rfl h48) ?_
  exact .nil
end TCHSH
#print axioms TCHSH.runC3h1
