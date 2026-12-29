import TCHSH.ProgC3dH
import TCHSH.CornerDef
/-! The straight-line program computes the readable corner formula. Generated file. -/
open Real
noncomputable section
namespace TCHSH
open Eval
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem runC3dH (a y g : ℝ) : Run [g, y, a] progC3dH (bl3 a y g).dH := by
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
  obtain ⟨x17, h17⟩ : ∃ x : ℝ, x = x8 * x14 := ⟨_, rfl⟩
  obtain ⟨x18, h18⟩ : ∃ x : ℝ, x = x13 + x9 := ⟨_, rfl⟩
  obtain ⟨x19, h19⟩ : ∃ x : ℝ, x = x18 + (2) := ⟨_, rfl⟩
  obtain ⟨x20, h20⟩ : ∃ x : ℝ, x = x13 * (3) := ⟨_, rfl⟩
  obtain ⟨x21, h21⟩ : ∃ x : ℝ, x = x8 * (2) := ⟨_, rfl⟩
  obtain ⟨x22, h22⟩ : ∃ x : ℝ, x = x20 - x21 := ⟨_, rfl⟩
  obtain ⟨x23, h23⟩ : ∃ x : ℝ, x = x7 * (2 * √2) := ⟨_, rfl⟩
  obtain ⟨x24, h24⟩ : ∃ x : ℝ, x = x22 - x23 := ⟨_, rfl⟩
  obtain ⟨x25, h25⟩ : ∃ x : ℝ, x = x19 * x24 := ⟨_, rfl⟩
  obtain ⟨x26, h26⟩ : ∃ x : ℝ, x = x13 * (16) := ⟨_, rfl⟩
  obtain ⟨x27, h27⟩ : ∃ x : ℝ, x = x7 * -(1) := ⟨_, rfl⟩
  obtain ⟨x28, h28⟩ : ∃ x : ℝ, x = x27 + (1) := ⟨_, rfl⟩
  obtain ⟨x29, h29⟩ : ∃ x : ℝ, x = x28 * x28 := ⟨_, rfl⟩
  obtain ⟨x30, h30⟩ : ∃ x : ℝ, x = x26 * x29 := ⟨_, rfl⟩
  obtain ⟨x31, h31⟩ : ∃ x : ℝ, x = x30⁻¹ := ⟨_, rfl⟩
  obtain ⟨x32, h32⟩ : ∃ x : ℝ, x = x25 * x31 := ⟨_, rfl⟩
  obtain ⟨x33, h33⟩ : ∃ x : ℝ, x = x8 * (1 / √2) := ⟨_, rfl⟩
  obtain ⟨x34, h34⟩ : ∃ x : ℝ, x = Real.arcsin x33 := ⟨_, rfl⟩
  obtain ⟨x35, h35⟩ : ∃ x : ℝ, x = Real.cos x5 := ⟨_, rfl⟩
  obtain ⟨x36, h36⟩ : ∃ x : ℝ, x = Real.cos x6 := ⟨_, rfl⟩
  obtain ⟨x37, h37⟩ : ∃ x : ℝ, x = x3 * x3 := ⟨_, rfl⟩
  obtain ⟨x38, h38⟩ : ∃ x : ℝ, x = x5 * (1 / 2) := ⟨_, rfl⟩
  obtain ⟨x39, h39⟩ : ∃ x : ℝ, x = Real.sinc x38 := ⟨_, rfl⟩
  obtain ⟨x40, h40⟩ : ∃ x : ℝ, x = x39 * x39 := ⟨_, rfl⟩
  obtain ⟨x41, h41⟩ : ∃ x : ℝ, x = x37 * x40 := ⟨_, rfl⟩
  obtain ⟨x42, h42⟩ : ∃ x : ℝ, x = x41 * (1 / 2) := ⟨_, rfl⟩
  obtain ⟨x43, h43⟩ : ∃ x : ℝ, x = Real.sinc x5 := ⟨_, rfl⟩
  obtain ⟨x44, h44⟩ : ∃ x : ℝ, x = x3 * x43 := ⟨_, rfl⟩
  obtain ⟨x45, h45⟩ : ∃ x : ℝ, x = Real.sinc x6 := ⟨_, rfl⟩
  obtain ⟨x46, h46⟩ : ∃ x : ℝ, x = x4 * x45 := ⟨_, rfl⟩
  obtain ⟨x47, h47⟩ : ∃ x : ℝ, x = a * x42 := ⟨_, rfl⟩
  obtain ⟨x48, h48⟩ : ∃ x : ℝ, x = x44 - x47 := ⟨_, rfl⟩
  obtain ⟨x49, h49⟩ : ∃ x : ℝ, x = x48 * (1 + √2) := ⟨_, rfl⟩
  obtain ⟨x50, h50⟩ : ∃ x : ℝ, x = x4 * (π / 4) := ⟨_, rfl⟩
  obtain ⟨x51, h51⟩ : ∃ x : ℝ, x = x34⁻¹ := ⟨_, rfl⟩
  obtain ⟨x52, h52⟩ : ∃ x : ℝ, x = x50 * x51 := ⟨_, rfl⟩
  obtain ⟨x53, h53⟩ : ∃ x : ℝ, x = a * x52 := ⟨_, rfl⟩
  obtain ⟨x54, h54⟩ : ∃ x : ℝ, x = Real.sinc x53 := ⟨_, rfl⟩
  obtain ⟨x55, h55⟩ : ∃ x : ℝ, x = x52 * x54 := ⟨_, rfl⟩
  obtain ⟨x56, h56⟩ : ∃ x : ℝ, x = x52 * x52 := ⟨_, rfl⟩
  obtain ⟨x57, h57⟩ : ∃ x : ℝ, x = x53 * (1 / 2) := ⟨_, rfl⟩
  obtain ⟨x58, h58⟩ : ∃ x : ℝ, x = Real.sinc x57 := ⟨_, rfl⟩
  obtain ⟨x59, h59⟩ : ∃ x : ℝ, x = x58 * x58 := ⟨_, rfl⟩
  obtain ⟨x60, h60⟩ : ∃ x : ℝ, x = x56 * x59 := ⟨_, rfl⟩
  obtain ⟨x61, h61⟩ : ∃ x : ℝ, x = x60 * (1 / 2) := ⟨_, rfl⟩
  obtain ⟨x62, h62⟩ : ∃ x : ℝ, x = a * x61 := ⟨_, rfl⟩
  obtain ⟨x63, h63⟩ : ∃ x : ℝ, x = x55 - x62 := ⟨_, rfl⟩
  obtain ⟨x64, h64⟩ : ∃ x : ℝ, x = x63 * (1 + √2) := ⟨_, rfl⟩
  obtain ⟨x65, h65⟩ : ∃ x : ℝ, x = x32 * x13 := ⟨_, rfl⟩
  obtain ⟨x66, h66⟩ : ∃ x : ℝ, x = x65 + -(3 / 4) := ⟨_, rfl⟩
  obtain ⟨x67, h67⟩ : ∃ x : ℝ, x = x16 * (1 / √2 / 4) := ⟨_, rfl⟩
  obtain ⟨x68, h68⟩ : ∃ x : ℝ, x = x16 * (1 / 4) := ⟨_, rfl⟩
  obtain ⟨x69, h69⟩ : ∃ x : ℝ, x = x32 * x35 := ⟨_, rfl⟩
  obtain ⟨x70, h70⟩ : ∃ x : ℝ, x = x69 * x36 := ⟨_, rfl⟩
  obtain ⟨x71, h71⟩ : ∃ x : ℝ, x = x70 * (2) := ⟨_, rfl⟩
  obtain ⟨x72, h72⟩ : ∃ x : ℝ, x = x71 * -(1) := ⟨_, rfl⟩
  obtain ⟨x73, h73⟩ : ∃ x : ℝ, x = x72 + (1 / √2 / 4) := ⟨_, rfl⟩
  obtain ⟨x74, h74⟩ : ∃ x : ℝ, x = x32 * x9 := ⟨_, rfl⟩
  obtain ⟨x75, h75⟩ : ∃ x : ℝ, x = x74 * x35 := ⟨_, rfl⟩
  obtain ⟨x76, h76⟩ : ∃ x : ℝ, x = x67 - x75 := ⟨_, rfl⟩
  obtain ⟨x77, h77⟩ : ∃ x : ℝ, x = x66 - x76 := ⟨_, rfl⟩
  obtain ⟨x78, h78⟩ : ∃ x : ℝ, x = x77 + x68 := ⟨_, rfl⟩
  obtain ⟨x79, h79⟩ : ∃ x : ℝ, x = x78 - x73 := ⟨_, rfl⟩
  obtain ⟨x80, h80⟩ : ∃ x : ℝ, x = x66 + x76 := ⟨_, rfl⟩
  obtain ⟨x81, h81⟩ : ∃ x : ℝ, x = x80 - x68 := ⟨_, rfl⟩
  obtain ⟨x82, h82⟩ : ∃ x : ℝ, x = x81 - x73 := ⟨_, rfl⟩
  obtain ⟨x83, h83⟩ : ∃ x : ℝ, x = x32 * x44 := ⟨_, rfl⟩
  obtain ⟨x84, h84⟩ : ∃ x : ℝ, x = x83 * x46 := ⟨_, rfl⟩
  obtain ⟨x85, h85⟩ : ∃ x : ℝ, x = x84 * (2) := ⟨_, rfl⟩
  obtain ⟨x86, h86⟩ : ∃ x : ℝ, x = x17 * x49 := ⟨_, rfl⟩
  obtain ⟨x87, h87⟩ : ∃ x : ℝ, x = x86 * x64 := ⟨_, rfl⟩
  obtain ⟨x88, h88⟩ : ∃ x : ℝ, x = x87 * (1 / √2 / 4) := ⟨_, rfl⟩
  obtain ⟨x89, h89⟩ : ∃ x : ℝ, x = x85 - x88 := ⟨_, rfl⟩
  obtain ⟨x90, h90⟩ : ∃ x : ℝ, x = x17 * x49 := ⟨_, rfl⟩
  obtain ⟨x91, h91⟩ : ∃ x : ℝ, x = x90 * x64 := ⟨_, rfl⟩
  obtain ⟨x92, h92⟩ : ∃ x : ℝ, x = x91 * (1 / 4) := ⟨_, rfl⟩
  obtain ⟨x93, h93⟩ : ∃ x : ℝ, x = x89 + x92 := ⟨_, rfl⟩
  obtain ⟨x94, h94⟩ : ∃ x : ℝ, x = a * a := ⟨_, rfl⟩
  obtain ⟨x95, h95⟩ : ∃ x : ℝ, x = x93 * x94 := ⟨_, rfl⟩
  obtain ⟨x96, h96⟩ : ∃ x : ℝ, x = x79 * x82 := ⟨_, rfl⟩
  obtain ⟨x97, h97⟩ : ∃ x : ℝ, x = x95 * x95 := ⟨_, rfl⟩
  obtain ⟨x98, h98⟩ : ∃ x : ℝ, x = x96 - x97 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : At, A = cAt (Real.arcsin (Real.sin g * (1 / √2))) a y g := ⟨_, rfl⟩
  have a_cg : A.cg = x7 := by rw [hA]; simp only [cAt, vq, h7] <;> ring_nf
  have a_al : A.al = x9 := by rw [hA]; simp only [cAt, vq, h9, h7] <;> ring_nf
  have a_iw : A.iw = x14 := by rw [hA]; simp only [cAt, vq, h14, h12, h11, h10, h7] <;> ring_nf
  have a_c : A.c = x16 := by rw [hA]; simp only [cAt, vq, h16, h15, h14, h12, h11, h10, h7] <;> ring_nf
  have a_S : A.S = x17 := by rw [hA]; simp only [cAt, vq, h17, h14, h12, h11, h10, h8, h7] <;> ring_nf
  have a_s : A.s = x32 := by rw [hA]; simp only [cAt, vq, h32, h31, h30, h29, h28, h27, h26, h25, h24, h23, h22, h21, h20, h19, h18, h13, h12, h11, h10, h9, h8, h7] <;> ring_nf
  have a_q : A.q = x13 := by rw [hA]; simp only [cAt, vq, h13, h12, h11, h10, h7] <;> ring_nf
  have a_r : A.r = a := by rw [hA]; rfl
  have a_saR : A.saR = x44 := by rw [hA]; simp only [cAt, vq, h44, h43, h5, h3] <;> ring_nf
  have a_sdR : A.sdR = x46 := by rw [hA]; simp only [cAt, vq, h46, h45, h6, h4] <;> ring_nf
  have a_ca : A.ca = x35 := by rw [hA]; simp only [cAt, vq, h35, h5, h3] <;> ring_nf
  have a_cd : A.cd = x36 := by rw [hA]; simp only [cAt, vq, h36, h6, h4] <;> ring_nf
  have a_qa : A.qa = x42 := by rw [hA]; simp only [cAt, vq, h42, h41, h40, h39, h38, h37, h5, h3] <;> ring_nf
  have a_gaR : A.gaR = x49 := by rw [hA]; simp only [cAt, vq, h49, h48, h47, h44, h43, h42, h41, h40, h39, h38, h37, h5, h3] <;> ring_nf
  have a_gbR : A.gbR = x64 := by rw [hA]; simp only [cAt, vq, h64, h63, h62, h61, h60, h59, h58, h57, h56, h55, h54, h53, h52, h51, h50, h34, h33, h8, h4] <;> ring_nf
  obtain ⟨B, hB⟩ : ∃ B : Bl, B = A.bl3 11 := ⟨_, rfl⟩
  have b_h1 : B.h1 = x79 := by rw [hB]; simp only [At.bl3, At.l11, At.l22, At.mix, At.base, At.e3a, At.e3b, At.e2b, At.ZI, At.ZX3, At.XZ3, At.ZZ3, At.YY, At.ZZ2, At.IX2, At.XX2, At.ZX2, a_cg, a_al, a_iw, a_c, a_S, a_s, a_q, a_r, a_saR, a_sdR, a_ca, a_cd, a_qa, a_gaR, a_gbR, h79, h78, h77, h76, h75, h74, h73, h72, h71, h70, h69, h68, h67, h66, h65] <;> ring
  have b_h2 : B.h2 = x82 := by rw [hB]; simp only [At.bl3, At.l11, At.l22, At.mix, At.base, At.e3a, At.e3b, At.e2b, At.ZI, At.ZX3, At.XZ3, At.ZZ3, At.YY, At.ZZ2, At.IX2, At.XX2, At.ZX2, a_cg, a_al, a_iw, a_c, a_S, a_s, a_q, a_r, a_saR, a_sdR, a_ca, a_cd, a_qa, a_gaR, a_gbR, h82, h81, h80, h76, h75, h74, h73, h72, h71, h70, h69, h68, h67, h66, h65] <;> ring
  have b_h12 : B.h12 = x95 := by rw [hB]; simp only [At.bl3, At.l11, At.l22, At.mix, At.base, At.e3a, At.e3b, At.e2b, At.ZI, At.ZX3, At.XZ3, At.ZZ3, At.YY, At.ZZ2, At.IX2, At.XX2, At.ZX2, a_cg, a_al, a_iw, a_c, a_S, a_s, a_q, a_r, a_saR, a_sdR, a_ca, a_cd, a_qa, a_gaR, a_gbR, h95, h94, h93, h92, h91, h90, h89, h88, h87, h86, h85, h84, h83] <;> ring
  have b_dH : B.dH = x98 := by simp only [Bl.dH, b_h1, b_h2, b_h12, h98, h97, h96] <;> ring
  have e : (bl3 a y g).dH = x98 := by rw [← b_dH, hB, hA]; rfl
  rw [e]; unfold progC3dH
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
  refine .cons (.mul' rfl rfl h17) ?_
  refine .cons (.add' rfl rfl h18) ?_
  refine .cons (.addc' (r := (2)) (by norm_num) rfl h19) ?_
  refine .cons (.scale' (r := (3)) (by norm_num) rfl h20) ?_
  refine .cons (.scale' (r := (2)) (by norm_num) rfl h21) ?_
  refine .cons (.sub' rfl rfl h22) ?_
  refine .cons (.scale' (r := (2 * √2)) c2r2 rfl h23) ?_
  refine .cons (.sub' rfl rfl h24) ?_
  refine .cons (.mul' rfl rfl h25) ?_
  refine .cons (.scale' (r := (16)) (by norm_num) rfl h26) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h27) ?_
  refine .cons (.addc' (r := (1)) (by norm_num) rfl h28) ?_
  refine .cons (.mul' rfl rfl h29) ?_
  refine .cons (.mul' rfl rfl h30) ?_
  refine .cons (.inv' rfl h31) ?_
  refine .cons (.mul' rfl rfl h32) ?_
  refine .cons (.scale' (r := (1 / √2)) cr0 rfl h33) ?_
  refine .cons (.asin' rfl h34) ?_
  refine .cons (.cos' rfl h35) ?_
  refine .cons (.cos' rfl h36) ?_
  refine .cons (.mul' rfl rfl h37) ?_
  refine .cons (.scale' (r := (1 / 2)) (by norm_num) rfl h38) ?_
  refine .cons (.sinc' rfl h39) ?_
  refine .cons (.mul' rfl rfl h40) ?_
  refine .cons (.mul' rfl rfl h41) ?_
  refine .cons (.scale' (r := (1 / 2)) (by norm_num) rfl h42) ?_
  refine .cons (.sinc' rfl h43) ?_
  refine .cons (.mul' rfl rfl h44) ?_
  refine .cons (.sinc' rfl h45) ?_
  refine .cons (.mul' rfl rfl h46) ?_
  refine .cons (.mul' rfl rfl h47) ?_
  refine .cons (.sub' rfl rfl h48) ?_
  refine .cons (.scale' (r := (1 + √2)) cK2 rfl h49) ?_
  refine .cons (.scale' (r := (π / 4)) cpi4 rfl h50) ?_
  refine .cons (.inv' rfl h51) ?_
  refine .cons (.mul' rfl rfl h52) ?_
  refine .cons (.mul' rfl rfl h53) ?_
  refine .cons (.sinc' rfl h54) ?_
  refine .cons (.mul' rfl rfl h55) ?_
  refine .cons (.mul' rfl rfl h56) ?_
  refine .cons (.scale' (r := (1 / 2)) (by norm_num) rfl h57) ?_
  refine .cons (.sinc' rfl h58) ?_
  refine .cons (.mul' rfl rfl h59) ?_
  refine .cons (.mul' rfl rfl h60) ?_
  refine .cons (.scale' (r := (1 / 2)) (by norm_num) rfl h61) ?_
  refine .cons (.mul' rfl rfl h62) ?_
  refine .cons (.sub' rfl rfl h63) ?_
  refine .cons (.scale' (r := (1 + √2)) cK2 rfl h64) ?_
  refine .cons (.mul' rfl rfl h65) ?_
  refine .cons (.addc' (r := (3 / 4)) (by norm_num) rfl h66) ?_
  refine .cons (.scale' (r := (1 / √2 / 4)) (ci4.trans (by norm_num)) rfl h67) ?_
  refine .cons (.scale' (r := (1 / 4)) (by norm_num) rfl h68) ?_
  refine .cons (.mul' rfl rfl h69) ?_
  refine .cons (.mul' rfl rfl h70) ?_
  refine .cons (.scale' (r := (2)) (by norm_num) rfl h71) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h72) ?_
  refine .cons (.addc' (r := (1 / √2 / 4)) (ci4.trans (by norm_num)) rfl h73) ?_
  refine .cons (.mul' rfl rfl h74) ?_
  refine .cons (.mul' rfl rfl h75) ?_
  refine .cons (.sub' rfl rfl h76) ?_
  refine .cons (.sub' rfl rfl h77) ?_
  refine .cons (.add' rfl rfl h78) ?_
  refine .cons (.sub' rfl rfl h79) ?_
  refine .cons (.add' rfl rfl h80) ?_
  refine .cons (.sub' rfl rfl h81) ?_
  refine .cons (.sub' rfl rfl h82) ?_
  refine .cons (.mul' rfl rfl h83) ?_
  refine .cons (.mul' rfl rfl h84) ?_
  refine .cons (.scale' (r := (2)) (by norm_num) rfl h85) ?_
  refine .cons (.mul' rfl rfl h86) ?_
  refine .cons (.mul' rfl rfl h87) ?_
  refine .cons (.scale' (r := (1 / √2 / 4)) (ci4.trans (by norm_num)) rfl h88) ?_
  refine .cons (.sub' rfl rfl h89) ?_
  refine .cons (.mul' rfl rfl h90) ?_
  refine .cons (.mul' rfl rfl h91) ?_
  refine .cons (.scale' (r := (1 / 4)) (by norm_num) rfl h92) ?_
  refine .cons (.add' rfl rfl h93) ?_
  refine .cons (.mul' rfl rfl h94) ?_
  refine .cons (.mul' rfl rfl h95) ?_
  refine .cons (.mul' rfl rfl h96) ?_
  refine .cons (.mul' rfl rfl h97) ?_
  refine .cons (.sub' rfl rfl h98) ?_
  exact .nil
end TCHSH
#print axioms TCHSH.runC3dH
