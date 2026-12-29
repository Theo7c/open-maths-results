import TCHSH.ProgIIBt
import TCHSH.Core
/-! The straight-line program computes the readable formula. Generated file. -/
open Real
noncomputable section
namespace TCHSH
open Eval
/-- the bounded formula with `b = π/2 - y`, with the first term replaced by a lower bound valid for `n ≥ 3` -/
def chartIIBt (a y g : ℝ) : ℝ :=
  let be := Real.arcsin (Real.sin g * (1 / √2))
  let rho := (Real.sin g * (1 / √2) * (Real.cos y)⁻¹) ^ 2
  let t := y * (π / 4) * (π / 2 - be)⁻¹
  coreV (Real.cos a) (Real.sin a) (Real.cos a * Real.sin a * 2) ((Real.cos a - Real.sin a) * (Real.cos a + Real.sin a)) (Real.sin y) (Real.cos y) ((Real.cos a + Real.sin a - 1) * (1 + √2)) ((Real.cos t + Real.sin t - 1) * (1 + √2)) (Real.cos g) (Real.sin g)
    (10 - rho * 18) false

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem runIIBt (a y g : ℝ) : Run [g, y, a] progIIBt (chartIIBt a y g) := by
  obtain ⟨x3, h3⟩ : ∃ x : ℝ, x = Real.cos g := ⟨_, rfl⟩
  obtain ⟨x4, h4⟩ : ∃ x : ℝ, x = Real.sin g := ⟨_, rfl⟩
  obtain ⟨x5, h5⟩ : ∃ x : ℝ, x = x4 * (1 / √2) := ⟨_, rfl⟩
  obtain ⟨x6, h6⟩ : ∃ x : ℝ, x = Real.arcsin x5 := ⟨_, rfl⟩
  obtain ⟨x7, h7⟩ : ∃ x : ℝ, x = Real.cos y := ⟨_, rfl⟩
  obtain ⟨x8, h8⟩ : ∃ x : ℝ, x = Real.sin y := ⟨_, rfl⟩
  obtain ⟨x9, h9⟩ : ∃ x : ℝ, x = x7⁻¹ := ⟨_, rfl⟩
  obtain ⟨x10, h10⟩ : ∃ x : ℝ, x = x5 * x9 := ⟨_, rfl⟩
  obtain ⟨x11, h11⟩ : ∃ x : ℝ, x = x10 * x10 := ⟨_, rfl⟩
  obtain ⟨x12, h12⟩ : ∃ x : ℝ, x = y * (π / 4) := ⟨_, rfl⟩
  obtain ⟨x13, h13⟩ : ∃ x : ℝ, x = x6 * -(1) := ⟨_, rfl⟩
  obtain ⟨x14, h14⟩ : ∃ x : ℝ, x = x13 + (π / 2) := ⟨_, rfl⟩
  obtain ⟨x15, h15⟩ : ∃ x : ℝ, x = x14⁻¹ := ⟨_, rfl⟩
  obtain ⟨x16, h16⟩ : ∃ x : ℝ, x = x12 * x15 := ⟨_, rfl⟩
  obtain ⟨x17, h17⟩ : ∃ x : ℝ, x = Real.cos x16 := ⟨_, rfl⟩
  obtain ⟨x18, h18⟩ : ∃ x : ℝ, x = Real.sin x16 := ⟨_, rfl⟩
  obtain ⟨x19, h19⟩ : ∃ x : ℝ, x = x17 + x18 := ⟨_, rfl⟩
  obtain ⟨x20, h20⟩ : ∃ x : ℝ, x = x19 + -(1) := ⟨_, rfl⟩
  obtain ⟨x21, h21⟩ : ∃ x : ℝ, x = x20 * (1 + √2) := ⟨_, rfl⟩
  obtain ⟨x22, h22⟩ : ∃ x : ℝ, x = Real.cos a := ⟨_, rfl⟩
  obtain ⟨x23, h23⟩ : ∃ x : ℝ, x = Real.sin a := ⟨_, rfl⟩
  obtain ⟨x24, h24⟩ : ∃ x : ℝ, x = x22 * x23 := ⟨_, rfl⟩
  obtain ⟨x25, h25⟩ : ∃ x : ℝ, x = x24 * (2) := ⟨_, rfl⟩
  obtain ⟨x26, h26⟩ : ∃ x : ℝ, x = x22 - x23 := ⟨_, rfl⟩
  obtain ⟨x27, h27⟩ : ∃ x : ℝ, x = x22 + x23 := ⟨_, rfl⟩
  obtain ⟨x28, h28⟩ : ∃ x : ℝ, x = x26 * x27 := ⟨_, rfl⟩
  obtain ⟨x29, h29⟩ : ∃ x : ℝ, x = x22 + x23 := ⟨_, rfl⟩
  obtain ⟨x30, h30⟩ : ∃ x : ℝ, x = x29 + -(1) := ⟨_, rfl⟩
  obtain ⟨x31, h31⟩ : ∃ x : ℝ, x = x30 * (1 + √2) := ⟨_, rfl⟩
  obtain ⟨x32, h32⟩ : ∃ x : ℝ, x = x11 * (18) := ⟨_, rfl⟩
  obtain ⟨x33, h33⟩ : ∃ x : ℝ, x = x32 * -(1) := ⟨_, rfl⟩
  obtain ⟨x34, h34⟩ : ∃ x : ℝ, x = x33 + (10) := ⟨_, rfl⟩
  obtain ⟨x35, h35⟩ : ∃ x : ℝ, x = x3 * (2) := ⟨_, rfl⟩
  obtain ⟨x36, h36⟩ : ∃ x : ℝ, x = x3 * x3 := ⟨_, rfl⟩
  obtain ⟨x37, h37⟩ : ∃ x : ℝ, x = x36 + (1) := ⟨_, rfl⟩
  obtain ⟨x38, h38⟩ : ∃ x : ℝ, x = √x37 := ⟨_, rfl⟩
  obtain ⟨x39, h39⟩ : ∃ x : ℝ, x = x38 * (2 * √2) := ⟨_, rfl⟩
  obtain ⟨x40, h40⟩ : ∃ x : ℝ, x = x38⁻¹ := ⟨_, rfl⟩
  obtain ⟨x41, h41⟩ : ∃ x : ℝ, x = x3 * x40 := ⟨_, rfl⟩
  obtain ⟨x42, h42⟩ : ∃ x : ℝ, x = x41 * √2 := ⟨_, rfl⟩
  obtain ⟨x43, h43⟩ : ∃ x : ℝ, x = x4 * x40 := ⟨_, rfl⟩
  obtain ⟨x44, h44⟩ : ∃ x : ℝ, x = x39 * (3) := ⟨_, rfl⟩
  obtain ⟨x45, h45⟩ : ∃ x : ℝ, x = x4 * (2) := ⟨_, rfl⟩
  obtain ⟨x46, h46⟩ : ∃ x : ℝ, x = x44 - x45 := ⟨_, rfl⟩
  obtain ⟨x47, h47⟩ : ∃ x : ℝ, x = x3 * (2 * √2) := ⟨_, rfl⟩
  obtain ⟨x48, h48⟩ : ∃ x : ℝ, x = x46 - x47 := ⟨_, rfl⟩
  obtain ⟨x49, h49⟩ : ∃ x : ℝ, x = x39 + x35 := ⟨_, rfl⟩
  obtain ⟨x50, h50⟩ : ∃ x : ℝ, x = x49 + (2) := ⟨_, rfl⟩
  obtain ⟨x51, h51⟩ : ∃ x : ℝ, x = x50 * x48 := ⟨_, rfl⟩
  obtain ⟨x52, h52⟩ : ∃ x : ℝ, x = x3 + (1) := ⟨_, rfl⟩
  obtain ⟨x53, h53⟩ : ∃ x : ℝ, x = x52 * (1 / 2) := ⟨_, rfl⟩
  obtain ⟨x54, h54⟩ : ∃ x : ℝ, x = x53 * x53 := ⟨_, rfl⟩
  obtain ⟨x55, h55⟩ : ∃ x : ℝ, x = x51 * x54 := ⟨_, rfl⟩
  obtain ⟨x56, h56⟩ : ∃ x : ℝ, x = x39 * (16) := ⟨_, rfl⟩
  obtain ⟨x57, h57⟩ : ∃ x : ℝ, x = x56⁻¹ := ⟨_, rfl⟩
  obtain ⟨x58, h58⟩ : ∃ x : ℝ, x = x55 * x57 := ⟨_, rfl⟩
  obtain ⟨x59, h59⟩ : ∃ x : ℝ, x = x39 * (16) := ⟨_, rfl⟩
  obtain ⟨x60, h60⟩ : ∃ x : ℝ, x = x3 * -(1) := ⟨_, rfl⟩
  obtain ⟨x61, h61⟩ : ∃ x : ℝ, x = x60 + (1) := ⟨_, rfl⟩
  obtain ⟨x62, h62⟩ : ∃ x : ℝ, x = x61 * x61 := ⟨_, rfl⟩
  obtain ⟨x63, h63⟩ : ∃ x : ℝ, x = x59 * x62 := ⟨_, rfl⟩
  obtain ⟨x64, h64⟩ : ∃ x : ℝ, x = x50 * x48 := ⟨_, rfl⟩
  obtain ⟨x65, h65⟩ : ∃ x : ℝ, x = x64⁻¹ := ⟨_, rfl⟩
  obtain ⟨x66, h66⟩ : ∃ x : ℝ, x = x63 * x65 := ⟨_, rfl⟩
  obtain ⟨x67, h67⟩ : ∃ x : ℝ, x = x42 * (1 / √2 / 4) := ⟨_, rfl⟩
  obtain ⟨x68, h68⟩ : ∃ x : ℝ, x = x67 * x31 := ⟨_, rfl⟩
  obtain ⟨x69, h69⟩ : ∃ x : ℝ, x = x42 * x21 := ⟨_, rfl⟩
  obtain ⟨x70, h70⟩ : ∃ x : ℝ, x = x69 * (1 / 4) := ⟨_, rfl⟩
  obtain ⟨x71, h71⟩ : ∃ x : ℝ, x = x21 * (1 / √2 / 4) := ⟨_, rfl⟩
  obtain ⟨x72, h72⟩ : ∃ x : ℝ, x = x31 * x21 := ⟨_, rfl⟩
  obtain ⟨x73, h73⟩ : ∃ x : ℝ, x = x72 * (1 / √2 / 4) := ⟨_, rfl⟩
  obtain ⟨x74, h74⟩ : ∃ x : ℝ, x = x43 * (1 / √2 / 4) := ⟨_, rfl⟩
  obtain ⟨x75, h75⟩ : ∃ x : ℝ, x = x74 * x31 := ⟨_, rfl⟩
  obtain ⟨x76, h76⟩ : ∃ x : ℝ, x = x75 * -(1) := ⟨_, rfl⟩
  obtain ⟨x77, h77⟩ : ∃ x : ℝ, x = x43 * x31 := ⟨_, rfl⟩
  obtain ⟨x78, h78⟩ : ∃ x : ℝ, x = x77 * x21 := ⟨_, rfl⟩
  obtain ⟨x79, h79⟩ : ∃ x : ℝ, x = x78 * (1 / 4) := ⟨_, rfl⟩
  obtain ⟨x80, h80⟩ : ∃ x : ℝ, x = x35 * x22 := ⟨_, rfl⟩
  obtain ⟨x81, h81⟩ : ∃ x : ℝ, x = x35 * x23 := ⟨_, rfl⟩
  obtain ⟨x82, h82⟩ : ∃ x : ℝ, x = x22 * x8 := ⟨_, rfl⟩
  obtain ⟨x83, h83⟩ : ∃ x : ℝ, x = x82 * (2) := ⟨_, rfl⟩
  obtain ⟨x84, h84⟩ : ∃ x : ℝ, x = x22 * x7 := ⟨_, rfl⟩
  obtain ⟨x85, h85⟩ : ∃ x : ℝ, x = x84 * (2) := ⟨_, rfl⟩
  obtain ⟨x86, h86⟩ : ∃ x : ℝ, x = x23 * x8 := ⟨_, rfl⟩
  obtain ⟨x87, h87⟩ : ∃ x : ℝ, x = x86 * (2) := ⟨_, rfl⟩
  obtain ⟨x88, h88⟩ : ∃ x : ℝ, x = x23 * x7 := ⟨_, rfl⟩
  obtain ⟨x89, h89⟩ : ∃ x : ℝ, x = x88 * (2) := ⟨_, rfl⟩
  obtain ⟨x90, h90⟩ : ∃ x : ℝ, x = x89 * -(1) := ⟨_, rfl⟩
  obtain ⟨x91, h91⟩ : ∃ x : ℝ, x = x35 * x35 := ⟨_, rfl⟩
  obtain ⟨x92, h92⟩ : ∃ x : ℝ, x = x91 + (4) := ⟨_, rfl⟩
  obtain ⟨x93, h93⟩ : ∃ x : ℝ, x = x35 * x8 := ⟨_, rfl⟩
  obtain ⟨x94, h94⟩ : ∃ x : ℝ, x = x93 * (4) := ⟨_, rfl⟩
  obtain ⟨x95, h95⟩ : ∃ x : ℝ, x = x35 * x28 := ⟨_, rfl⟩
  obtain ⟨x96, h96⟩ : ∃ x : ℝ, x = x95 * x7 := ⟨_, rfl⟩
  obtain ⟨x97, h97⟩ : ∃ x : ℝ, x = x96 * (4) := ⟨_, rfl⟩
  obtain ⟨x98, h98⟩ : ∃ x : ℝ, x = x25 * x7 := ⟨_, rfl⟩
  obtain ⟨x99, h99⟩ : ∃ x : ℝ, x = x98 * x8 := ⟨_, rfl⟩
  obtain ⟨x100, h100⟩ : ∃ x : ℝ, x = x99 * (8) := ⟨_, rfl⟩
  obtain ⟨x101, h101⟩ : ∃ x : ℝ, x = x92 * (3 / 4) := ⟨_, rfl⟩
  obtain ⟨x102, h102⟩ : ∃ x : ℝ, x = x94 * x70 := ⟨_, rfl⟩
  obtain ⟨x103, h103⟩ : ∃ x : ℝ, x = x101 - x102 := ⟨_, rfl⟩
  obtain ⟨x104, h104⟩ : ∃ x : ℝ, x = x100 * x79 := ⟨_, rfl⟩
  obtain ⟨x105, h105⟩ : ∃ x : ℝ, x = x103 - x104 := ⟨_, rfl⟩
  obtain ⟨x106, h106⟩ : ∃ x : ℝ, x = x92 * x80 := ⟨_, rfl⟩
  obtain ⟨x107, h107⟩ : ∃ x : ℝ, x = x94 * x83 := ⟨_, rfl⟩
  obtain ⟨x108, h108⟩ : ∃ x : ℝ, x = x106 + x107 := ⟨_, rfl⟩
  obtain ⟨x109, h109⟩ : ∃ x : ℝ, x = x97 * x85 := ⟨_, rfl⟩
  obtain ⟨x110, h110⟩ : ∃ x : ℝ, x = x108 + x109 := ⟨_, rfl⟩
  obtain ⟨x111, h111⟩ : ∃ x : ℝ, x = x67 * x110 := ⟨_, rfl⟩
  obtain ⟨x112, h112⟩ : ∃ x : ℝ, x = x92 * x81 := ⟨_, rfl⟩
  obtain ⟨x113, h113⟩ : ∃ x : ℝ, x = x94 * x87 := ⟨_, rfl⟩
  obtain ⟨x114, h114⟩ : ∃ x : ℝ, x = x112 + x113 := ⟨_, rfl⟩
  obtain ⟨x115, h115⟩ : ∃ x : ℝ, x = x97 * x90 := ⟨_, rfl⟩
  obtain ⟨x116, h116⟩ : ∃ x : ℝ, x = x114 + x115 := ⟨_, rfl⟩
  obtain ⟨x117, h117⟩ : ∃ x : ℝ, x = x68 * x116 := ⟨_, rfl⟩
  obtain ⟨x118, h118⟩ : ∃ x : ℝ, x = x111 + x117 := ⟨_, rfl⟩
  obtain ⟨x119, h119⟩ : ∃ x : ℝ, x = x92 * x83 := ⟨_, rfl⟩
  obtain ⟨x120, h120⟩ : ∃ x : ℝ, x = x94 * x80 := ⟨_, rfl⟩
  obtain ⟨x121, h121⟩ : ∃ x : ℝ, x = x119 + x120 := ⟨_, rfl⟩
  obtain ⟨x122, h122⟩ : ∃ x : ℝ, x = x100 * x90 := ⟨_, rfl⟩
  obtain ⟨x123, h123⟩ : ∃ x : ℝ, x = x121 - x122 := ⟨_, rfl⟩
  obtain ⟨x124, h124⟩ : ∃ x : ℝ, x = x71 * x123 := ⟨_, rfl⟩
  obtain ⟨x125, h125⟩ : ∃ x : ℝ, x = x118 + x124 := ⟨_, rfl⟩
  obtain ⟨x126, h126⟩ : ∃ x : ℝ, x = x92 * x87 := ⟨_, rfl⟩
  obtain ⟨x127, h127⟩ : ∃ x : ℝ, x = x94 * x81 := ⟨_, rfl⟩
  obtain ⟨x128, h128⟩ : ∃ x : ℝ, x = x126 + x127 := ⟨_, rfl⟩
  obtain ⟨x129, h129⟩ : ∃ x : ℝ, x = x100 * x85 := ⟨_, rfl⟩
  obtain ⟨x130, h130⟩ : ∃ x : ℝ, x = x128 + x129 := ⟨_, rfl⟩
  obtain ⟨x131, h131⟩ : ∃ x : ℝ, x = x73 * x130 := ⟨_, rfl⟩
  obtain ⟨x132, h132⟩ : ∃ x : ℝ, x = x125 + x131 := ⟨_, rfl⟩
  obtain ⟨x133, h133⟩ : ∃ x : ℝ, x = x92 * x85 := ⟨_, rfl⟩
  obtain ⟨x134, h134⟩ : ∃ x : ℝ, x = x97 * x80 := ⟨_, rfl⟩
  obtain ⟨x135, h135⟩ : ∃ x : ℝ, x = x133 + x134 := ⟨_, rfl⟩
  obtain ⟨x136, h136⟩ : ∃ x : ℝ, x = x100 * x87 := ⟨_, rfl⟩
  obtain ⟨x137, h137⟩ : ∃ x : ℝ, x = x135 + x136 := ⟨_, rfl⟩
  obtain ⟨x138, h138⟩ : ∃ x : ℝ, x = x74 * x137 := ⟨_, rfl⟩
  obtain ⟨x139, h139⟩ : ∃ x : ℝ, x = x132 + x138 := ⟨_, rfl⟩
  obtain ⟨x140, h140⟩ : ∃ x : ℝ, x = x92 * x90 := ⟨_, rfl⟩
  obtain ⟨x141, h141⟩ : ∃ x : ℝ, x = x97 * x81 := ⟨_, rfl⟩
  obtain ⟨x142, h142⟩ : ∃ x : ℝ, x = x140 + x141 := ⟨_, rfl⟩
  obtain ⟨x143, h143⟩ : ∃ x : ℝ, x = x100 * x83 := ⟨_, rfl⟩
  obtain ⟨x144, h144⟩ : ∃ x : ℝ, x = x142 - x143 := ⟨_, rfl⟩
  obtain ⟨x145, h145⟩ : ∃ x : ℝ, x = x76 * x144 := ⟨_, rfl⟩
  obtain ⟨x146, h146⟩ : ∃ x : ℝ, x = x139 + x145 := ⟨_, rfl⟩
  obtain ⟨x147, h147⟩ : ∃ x : ℝ, x = x146 * -(1) := ⟨_, rfl⟩
  obtain ⟨x148, h148⟩ : ∃ x : ℝ, x = x39 * x105 := ⟨_, rfl⟩
  obtain ⟨x149, h149⟩ : ∃ x : ℝ, x = x148 + x147 := ⟨_, rfl⟩
  obtain ⟨x150, h150⟩ : ∃ x : ℝ, x = x149 * (4) := ⟨_, rfl⟩
  obtain ⟨x151, h151⟩ : ∃ x : ℝ, x = x80 * -(1) := ⟨_, rfl⟩
  obtain ⟨x152, h152⟩ : ∃ x : ℝ, x = x81 * -(1) := ⟨_, rfl⟩
  obtain ⟨x153, h153⟩ : ∃ x : ℝ, x = x83 * -(1) := ⟨_, rfl⟩
  obtain ⟨x154, h154⟩ : ∃ x : ℝ, x = x87 * -(1) := ⟨_, rfl⟩
  obtain ⟨x155, h155⟩ : ∃ x : ℝ, x = x85 * -(1) := ⟨_, rfl⟩
  obtain ⟨x156, h156⟩ : ∃ x : ℝ, x = x90 * -(1) := ⟨_, rfl⟩
  obtain ⟨x157, h157⟩ : ∃ x : ℝ, x = x39 + x152 := ⟨_, rfl⟩
  obtain ⟨x158, h158⟩ : ∃ x : ℝ, x = x157 + x156 := ⟨_, rfl⟩
  obtain ⟨x159, h159⟩ : ∃ x : ℝ, x = x39 + x152 := ⟨_, rfl⟩
  obtain ⟨x160, h160⟩ : ∃ x : ℝ, x = x159 - x156 := ⟨_, rfl⟩
  obtain ⟨x161, h161⟩ : ∃ x : ℝ, x = x39 - x152 := ⟨_, rfl⟩
  obtain ⟨x162, h162⟩ : ∃ x : ℝ, x = x161 - x156 := ⟨_, rfl⟩
  obtain ⟨x163, h163⟩ : ∃ x : ℝ, x = x39 - x152 := ⟨_, rfl⟩
  obtain ⟨x164, h164⟩ : ∃ x : ℝ, x = x163 + x156 := ⟨_, rfl⟩
  obtain ⟨x165, h165⟩ : ∃ x : ℝ, x = x154 * -(1) := ⟨_, rfl⟩
  obtain ⟨x166, h166⟩ : ∃ x : ℝ, x = x151 + x155 := ⟨_, rfl⟩
  obtain ⟨x167, h167⟩ : ∃ x : ℝ, x = x151 - x155 := ⟨_, rfl⟩
  obtain ⟨x168, h168⟩ : ∃ x : ℝ, x = x31 * (0) := ⟨_, rfl⟩
  obtain ⟨x169, h169⟩ : ∃ x : ℝ, x = x168 + (3 / 4) := ⟨_, rfl⟩
  obtain ⟨x170, h170⟩ : ∃ x : ℝ, x = x67 * -(1) := ⟨_, rfl⟩
  obtain ⟨x171, h171⟩ : ∃ x : ℝ, x = x68 * -(1) := ⟨_, rfl⟩
  obtain ⟨x172, h172⟩ : ∃ x : ℝ, x = x70 * -(1) := ⟨_, rfl⟩
  obtain ⟨x173, h173⟩ : ∃ x : ℝ, x = x71 * -(1) := ⟨_, rfl⟩
  obtain ⟨x174, h174⟩ : ∃ x : ℝ, x = x73 * -(1) := ⟨_, rfl⟩
  obtain ⟨x175, h175⟩ : ∃ x : ℝ, x = x74 * -(1) := ⟨_, rfl⟩
  obtain ⟨x176, h176⟩ : ∃ x : ℝ, x = x76 * -(1) := ⟨_, rfl⟩
  obtain ⟨x177, h177⟩ : ∃ x : ℝ, x = x79 * -(1) := ⟨_, rfl⟩
  obtain ⟨x178, h178⟩ : ∃ x : ℝ, x = x169 + x171 := ⟨_, rfl⟩
  obtain ⟨x179, h179⟩ : ∃ x : ℝ, x = x178 + x176 := ⟨_, rfl⟩
  obtain ⟨x180, h180⟩ : ∃ x : ℝ, x = x169 + x171 := ⟨_, rfl⟩
  obtain ⟨x181, h181⟩ : ∃ x : ℝ, x = x180 - x176 := ⟨_, rfl⟩
  obtain ⟨x182, h182⟩ : ∃ x : ℝ, x = x169 - x171 := ⟨_, rfl⟩
  obtain ⟨x183, h183⟩ : ∃ x : ℝ, x = x182 - x176 := ⟨_, rfl⟩
  obtain ⟨x184, h184⟩ : ∃ x : ℝ, x = x169 - x171 := ⟨_, rfl⟩
  obtain ⟨x185, h185⟩ : ∃ x : ℝ, x = x184 + x176 := ⟨_, rfl⟩
  obtain ⟨x186, h186⟩ : ∃ x : ℝ, x = x172 + x174 := ⟨_, rfl⟩
  obtain ⟨x187, h187⟩ : ∃ x : ℝ, x = x172 - x174 := ⟨_, rfl⟩
  obtain ⟨x188, h188⟩ : ∃ x : ℝ, x = x170 + x175 := ⟨_, rfl⟩
  obtain ⟨x189, h189⟩ : ∃ x : ℝ, x = x170 - x175 := ⟨_, rfl⟩
  obtain ⟨x190, h190⟩ : ∃ x : ℝ, x = x173 - x177 := ⟨_, rfl⟩
  obtain ⟨x191, h191⟩ : ∃ x : ℝ, x = x173 + x177 := ⟨_, rfl⟩
  obtain ⟨x192, h192⟩ : ∃ x : ℝ, x = x158 * x160 := ⟨_, rfl⟩
  obtain ⟨x193, h193⟩ : ∃ x : ℝ, x = x154 * x154 := ⟨_, rfl⟩
  obtain ⟨x194, h194⟩ : ∃ x : ℝ, x = x192 - x193 := ⟨_, rfl⟩
  obtain ⟨x195, h195⟩ : ∃ x : ℝ, x = x179 * x181 := ⟨_, rfl⟩
  obtain ⟨x196, h196⟩ : ∃ x : ℝ, x = x186 * x186 := ⟨_, rfl⟩
  obtain ⟨x197, h197⟩ : ∃ x : ℝ, x = x195 - x196 := ⟨_, rfl⟩
  obtain ⟨x198, h198⟩ : ∃ x : ℝ, x = x154 * x186 := ⟨_, rfl⟩
  obtain ⟨x199, h199⟩ : ∃ x : ℝ, x = x186 * x154 := ⟨_, rfl⟩
  obtain ⟨x200, h200⟩ : ∃ x : ℝ, x = x198 + x199 := ⟨_, rfl⟩
  obtain ⟨x201, h201⟩ : ∃ x : ℝ, x = x158 * x181 := ⟨_, rfl⟩
  obtain ⟨x202, h202⟩ : ∃ x : ℝ, x = x200 - x201 := ⟨_, rfl⟩
  obtain ⟨x203, h203⟩ : ∃ x : ℝ, x = x179 * x160 := ⟨_, rfl⟩
  obtain ⟨x204, h204⟩ : ∃ x : ℝ, x = x202 - x203 := ⟨_, rfl⟩
  obtain ⟨x205, h205⟩ : ∃ x : ℝ, x = x162 * x164 := ⟨_, rfl⟩
  obtain ⟨x206, h206⟩ : ∃ x : ℝ, x = x165 * x165 := ⟨_, rfl⟩
  obtain ⟨x207, h207⟩ : ∃ x : ℝ, x = x205 - x206 := ⟨_, rfl⟩
  obtain ⟨x208, h208⟩ : ∃ x : ℝ, x = x183 * x185 := ⟨_, rfl⟩
  obtain ⟨x209, h209⟩ : ∃ x : ℝ, x = x187 * x187 := ⟨_, rfl⟩
  obtain ⟨x210, h210⟩ : ∃ x : ℝ, x = x208 - x209 := ⟨_, rfl⟩
  obtain ⟨x211, h211⟩ : ∃ x : ℝ, x = x165 * x187 := ⟨_, rfl⟩
  obtain ⟨x212, h212⟩ : ∃ x : ℝ, x = x187 * x165 := ⟨_, rfl⟩
  obtain ⟨x213, h213⟩ : ∃ x : ℝ, x = x211 + x212 := ⟨_, rfl⟩
  obtain ⟨x214, h214⟩ : ∃ x : ℝ, x = x162 * x185 := ⟨_, rfl⟩
  obtain ⟨x215, h215⟩ : ∃ x : ℝ, x = x213 - x214 := ⟨_, rfl⟩
  obtain ⟨x216, h216⟩ : ∃ x : ℝ, x = x183 * x164 := ⟨_, rfl⟩
  obtain ⟨x217, h217⟩ : ∃ x : ℝ, x = x215 - x216 := ⟨_, rfl⟩
  obtain ⟨x218, h218⟩ : ∃ x : ℝ, x = x194 * x210 := ⟨_, rfl⟩
  obtain ⟨x219, h219⟩ : ∃ x : ℝ, x = x204 * x217 := ⟨_, rfl⟩
  obtain ⟨x220, h220⟩ : ∃ x : ℝ, x = x218 + x219 := ⟨_, rfl⟩
  obtain ⟨x221, h221⟩ : ∃ x : ℝ, x = x197 * x207 := ⟨_, rfl⟩
  obtain ⟨x222, h222⟩ : ∃ x : ℝ, x = x220 + x221 := ⟨_, rfl⟩
  obtain ⟨x223, h223⟩ : ∃ x : ℝ, x = x204 * x210 := ⟨_, rfl⟩
  obtain ⟨x224, h224⟩ : ∃ x : ℝ, x = x197 * x217 := ⟨_, rfl⟩
  obtain ⟨x225, h225⟩ : ∃ x : ℝ, x = x223 + x224 := ⟨_, rfl⟩
  obtain ⟨x226, h226⟩ : ∃ x : ℝ, x = x197 * x210 := ⟨_, rfl⟩
  obtain ⟨x227, h227⟩ : ∃ x : ℝ, x = x222 * (1) := ⟨_, rfl⟩
  obtain ⟨x228, h228⟩ : ∃ x : ℝ, x = x227 + (0) := ⟨_, rfl⟩
  obtain ⟨x229, h229⟩ : ∃ x : ℝ, x = x225 * (1) := ⟨_, rfl⟩
  obtain ⟨x230, h230⟩ : ∃ x : ℝ, x = x229 + (0) := ⟨_, rfl⟩
  obtain ⟨x231, h231⟩ : ∃ x : ℝ, x = x226 * (1) := ⟨_, rfl⟩
  obtain ⟨x232, h232⟩ : ∃ x : ℝ, x = x231 + (0) := ⟨_, rfl⟩
  obtain ⟨x233, h233⟩ : ∃ x : ℝ, x = x158 * x153 := ⟨_, rfl⟩
  obtain ⟨x234, h234⟩ : ∃ x : ℝ, x = x166 * x154 := ⟨_, rfl⟩
  obtain ⟨x235, h235⟩ : ∃ x : ℝ, x = x233 - x234 := ⟨_, rfl⟩
  obtain ⟨x236, h236⟩ : ∃ x : ℝ, x = x179 * x191 := ⟨_, rfl⟩
  obtain ⟨x237, h237⟩ : ∃ x : ℝ, x = x188 * x186 := ⟨_, rfl⟩
  obtain ⟨x238, h238⟩ : ∃ x : ℝ, x = x236 - x237 := ⟨_, rfl⟩
  obtain ⟨x239, h239⟩ : ∃ x : ℝ, x = x166 * x186 := ⟨_, rfl⟩
  obtain ⟨x240, h240⟩ : ∃ x : ℝ, x = x188 * x154 := ⟨_, rfl⟩
  obtain ⟨x241, h241⟩ : ∃ x : ℝ, x = x239 + x240 := ⟨_, rfl⟩
  obtain ⟨x242, h242⟩ : ∃ x : ℝ, x = x158 * x191 := ⟨_, rfl⟩
  obtain ⟨x243, h243⟩ : ∃ x : ℝ, x = x241 - x242 := ⟨_, rfl⟩
  obtain ⟨x244, h244⟩ : ∃ x : ℝ, x = x179 * x153 := ⟨_, rfl⟩
  obtain ⟨x245, h245⟩ : ∃ x : ℝ, x = x243 - x244 := ⟨_, rfl⟩
  obtain ⟨x246, h246⟩ : ∃ x : ℝ, x = x153 * x164 := ⟨_, rfl⟩
  obtain ⟨x247, h247⟩ : ∃ x : ℝ, x = x165 * x167 := ⟨_, rfl⟩
  obtain ⟨x248, h248⟩ : ∃ x : ℝ, x = x246 - x247 := ⟨_, rfl⟩
  obtain ⟨x249, h249⟩ : ∃ x : ℝ, x = x191 * x185 := ⟨_, rfl⟩
  obtain ⟨x250, h250⟩ : ∃ x : ℝ, x = x187 * x189 := ⟨_, rfl⟩
  obtain ⟨x251, h251⟩ : ∃ x : ℝ, x = x249 - x250 := ⟨_, rfl⟩
  obtain ⟨x252, h252⟩ : ∃ x : ℝ, x = x165 * x189 := ⟨_, rfl⟩
  obtain ⟨x253, h253⟩ : ∃ x : ℝ, x = x187 * x167 := ⟨_, rfl⟩
  obtain ⟨x254, h254⟩ : ∃ x : ℝ, x = x252 + x253 := ⟨_, rfl⟩
  obtain ⟨x255, h255⟩ : ∃ x : ℝ, x = x153 * x185 := ⟨_, rfl⟩
  obtain ⟨x256, h256⟩ : ∃ x : ℝ, x = x254 - x255 := ⟨_, rfl⟩
  obtain ⟨x257, h257⟩ : ∃ x : ℝ, x = x191 * x164 := ⟨_, rfl⟩
  obtain ⟨x258, h258⟩ : ∃ x : ℝ, x = x256 - x257 := ⟨_, rfl⟩
  obtain ⟨x259, h259⟩ : ∃ x : ℝ, x = x235 * x251 := ⟨_, rfl⟩
  obtain ⟨x260, h260⟩ : ∃ x : ℝ, x = x245 * x258 := ⟨_, rfl⟩
  obtain ⟨x261, h261⟩ : ∃ x : ℝ, x = x259 + x260 := ⟨_, rfl⟩
  obtain ⟨x262, h262⟩ : ∃ x : ℝ, x = x238 * x248 := ⟨_, rfl⟩
  obtain ⟨x263, h263⟩ : ∃ x : ℝ, x = x261 + x262 := ⟨_, rfl⟩
  obtain ⟨x264, h264⟩ : ∃ x : ℝ, x = x245 * x251 := ⟨_, rfl⟩
  obtain ⟨x265, h265⟩ : ∃ x : ℝ, x = x238 * x258 := ⟨_, rfl⟩
  obtain ⟨x266, h266⟩ : ∃ x : ℝ, x = x264 + x265 := ⟨_, rfl⟩
  obtain ⟨x267, h267⟩ : ∃ x : ℝ, x = x238 * x251 := ⟨_, rfl⟩
  obtain ⟨x268, h268⟩ : ∃ x : ℝ, x = x263 * -(1) := ⟨_, rfl⟩
  obtain ⟨x269, h269⟩ : ∃ x : ℝ, x = x268 + x228 := ⟨_, rfl⟩
  obtain ⟨x270, h270⟩ : ∃ x : ℝ, x = x266 * -(1) := ⟨_, rfl⟩
  obtain ⟨x271, h271⟩ : ∃ x : ℝ, x = x270 + x230 := ⟨_, rfl⟩
  obtain ⟨x272, h272⟩ : ∃ x : ℝ, x = x267 * -(1) := ⟨_, rfl⟩
  obtain ⟨x273, h273⟩ : ∃ x : ℝ, x = x272 + x232 := ⟨_, rfl⟩
  obtain ⟨x274, h274⟩ : ∃ x : ℝ, x = x158 * x167 := ⟨_, rfl⟩
  obtain ⟨x275, h275⟩ : ∃ x : ℝ, x = x153 * x154 := ⟨_, rfl⟩
  obtain ⟨x276, h276⟩ : ∃ x : ℝ, x = x274 - x275 := ⟨_, rfl⟩
  obtain ⟨x277, h277⟩ : ∃ x : ℝ, x = x179 * x189 := ⟨_, rfl⟩
  obtain ⟨x278, h278⟩ : ∃ x : ℝ, x = x190 * x186 := ⟨_, rfl⟩
  obtain ⟨x279, h279⟩ : ∃ x : ℝ, x = x277 - x278 := ⟨_, rfl⟩
  obtain ⟨x280, h280⟩ : ∃ x : ℝ, x = x153 * x186 := ⟨_, rfl⟩
  obtain ⟨x281, h281⟩ : ∃ x : ℝ, x = x190 * x154 := ⟨_, rfl⟩
  obtain ⟨x282, h282⟩ : ∃ x : ℝ, x = x280 + x281 := ⟨_, rfl⟩
  obtain ⟨x283, h283⟩ : ∃ x : ℝ, x = x158 * x189 := ⟨_, rfl⟩
  obtain ⟨x284, h284⟩ : ∃ x : ℝ, x = x282 - x283 := ⟨_, rfl⟩
  obtain ⟨x285, h285⟩ : ∃ x : ℝ, x = x179 * x167 := ⟨_, rfl⟩
  obtain ⟨x286, h286⟩ : ∃ x : ℝ, x = x284 - x285 := ⟨_, rfl⟩
  obtain ⟨x287, h287⟩ : ∃ x : ℝ, x = x153 * x165 := ⟨_, rfl⟩
  obtain ⟨x288, h288⟩ : ∃ x : ℝ, x = x162 * x167 := ⟨_, rfl⟩
  obtain ⟨x289, h289⟩ : ∃ x : ℝ, x = x287 - x288 := ⟨_, rfl⟩
  obtain ⟨x290, h290⟩ : ∃ x : ℝ, x = x191 * x187 := ⟨_, rfl⟩
  obtain ⟨x291, h291⟩ : ∃ x : ℝ, x = x183 * x189 := ⟨_, rfl⟩
  obtain ⟨x292, h292⟩ : ∃ x : ℝ, x = x290 - x291 := ⟨_, rfl⟩
  obtain ⟨x293, h293⟩ : ∃ x : ℝ, x = x162 * x189 := ⟨_, rfl⟩
  obtain ⟨x294, h294⟩ : ∃ x : ℝ, x = x183 * x167 := ⟨_, rfl⟩
  obtain ⟨x295, h295⟩ : ∃ x : ℝ, x = x293 + x294 := ⟨_, rfl⟩
  obtain ⟨x296, h296⟩ : ∃ x : ℝ, x = x153 * x187 := ⟨_, rfl⟩
  obtain ⟨x297, h297⟩ : ∃ x : ℝ, x = x295 - x296 := ⟨_, rfl⟩
  obtain ⟨x298, h298⟩ : ∃ x : ℝ, x = x191 * x165 := ⟨_, rfl⟩
  obtain ⟨x299, h299⟩ : ∃ x : ℝ, x = x297 - x298 := ⟨_, rfl⟩
  obtain ⟨x300, h300⟩ : ∃ x : ℝ, x = x276 * x292 := ⟨_, rfl⟩
  obtain ⟨x301, h301⟩ : ∃ x : ℝ, x = x286 * x299 := ⟨_, rfl⟩
  obtain ⟨x302, h302⟩ : ∃ x : ℝ, x = x300 + x301 := ⟨_, rfl⟩
  obtain ⟨x303, h303⟩ : ∃ x : ℝ, x = x279 * x289 := ⟨_, rfl⟩
  obtain ⟨x304, h304⟩ : ∃ x : ℝ, x = x302 + x303 := ⟨_, rfl⟩
  obtain ⟨x305, h305⟩ : ∃ x : ℝ, x = x286 * x292 := ⟨_, rfl⟩
  obtain ⟨x306, h306⟩ : ∃ x : ℝ, x = x279 * x299 := ⟨_, rfl⟩
  obtain ⟨x307, h307⟩ : ∃ x : ℝ, x = x305 + x306 := ⟨_, rfl⟩
  obtain ⟨x308, h308⟩ : ∃ x : ℝ, x = x279 * x292 := ⟨_, rfl⟩
  obtain ⟨x309, h309⟩ : ∃ x : ℝ, x = x304 * (1) := ⟨_, rfl⟩
  obtain ⟨x310, h310⟩ : ∃ x : ℝ, x = x309 + x269 := ⟨_, rfl⟩
  obtain ⟨x311, h311⟩ : ∃ x : ℝ, x = x307 * (1) := ⟨_, rfl⟩
  obtain ⟨x312, h312⟩ : ∃ x : ℝ, x = x311 + x271 := ⟨_, rfl⟩
  obtain ⟨x313, h313⟩ : ∃ x : ℝ, x = x308 * (1) := ⟨_, rfl⟩
  obtain ⟨x314, h314⟩ : ∃ x : ℝ, x = x313 + x273 := ⟨_, rfl⟩
  obtain ⟨x315, h315⟩ : ∃ x : ℝ, x = x154 * x153 := ⟨_, rfl⟩
  obtain ⟨x316, h316⟩ : ∃ x : ℝ, x = x166 * x160 := ⟨_, rfl⟩
  obtain ⟨x317, h317⟩ : ∃ x : ℝ, x = x315 - x316 := ⟨_, rfl⟩
  obtain ⟨x318, h318⟩ : ∃ x : ℝ, x = x186 * x191 := ⟨_, rfl⟩
  obtain ⟨x319, h319⟩ : ∃ x : ℝ, x = x188 * x181 := ⟨_, rfl⟩
  obtain ⟨x320, h320⟩ : ∃ x : ℝ, x = x318 - x319 := ⟨_, rfl⟩
  obtain ⟨x321, h321⟩ : ∃ x : ℝ, x = x166 * x181 := ⟨_, rfl⟩
  obtain ⟨x322, h322⟩ : ∃ x : ℝ, x = x188 * x160 := ⟨_, rfl⟩
  obtain ⟨x323, h323⟩ : ∃ x : ℝ, x = x321 + x322 := ⟨_, rfl⟩
  obtain ⟨x324, h324⟩ : ∃ x : ℝ, x = x154 * x191 := ⟨_, rfl⟩
  obtain ⟨x325, h325⟩ : ∃ x : ℝ, x = x323 - x324 := ⟨_, rfl⟩
  obtain ⟨x326, h326⟩ : ∃ x : ℝ, x = x186 * x153 := ⟨_, rfl⟩
  obtain ⟨x327, h327⟩ : ∃ x : ℝ, x = x325 - x326 := ⟨_, rfl⟩
  obtain ⟨x328, h328⟩ : ∃ x : ℝ, x = x166 * x164 := ⟨_, rfl⟩
  obtain ⟨x329, h329⟩ : ∃ x : ℝ, x = x165 * x153 := ⟨_, rfl⟩
  obtain ⟨x330, h330⟩ : ∃ x : ℝ, x = x328 - x329 := ⟨_, rfl⟩
  obtain ⟨x331, h331⟩ : ∃ x : ℝ, x = x188 * x185 := ⟨_, rfl⟩
  obtain ⟨x332, h332⟩ : ∃ x : ℝ, x = x187 * x190 := ⟨_, rfl⟩
  obtain ⟨x333, h333⟩ : ∃ x : ℝ, x = x331 - x332 := ⟨_, rfl⟩
  obtain ⟨x334, h334⟩ : ∃ x : ℝ, x = x165 * x190 := ⟨_, rfl⟩
  obtain ⟨x335, h335⟩ : ∃ x : ℝ, x = x187 * x153 := ⟨_, rfl⟩
  obtain ⟨x336, h336⟩ : ∃ x : ℝ, x = x334 + x335 := ⟨_, rfl⟩
  obtain ⟨x337, h337⟩ : ∃ x : ℝ, x = x166 * x185 := ⟨_, rfl⟩
  obtain ⟨x338, h338⟩ : ∃ x : ℝ, x = x336 - x337 := ⟨_, rfl⟩
  obtain ⟨x339, h339⟩ : ∃ x : ℝ, x = x188 * x164 := ⟨_, rfl⟩
  obtain ⟨x340, h340⟩ : ∃ x : ℝ, x = x338 - x339 := ⟨_, rfl⟩
  obtain ⟨x341, h341⟩ : ∃ x : ℝ, x = x317 * x333 := ⟨_, rfl⟩
  obtain ⟨x342, h342⟩ : ∃ x : ℝ, x = x327 * x340 := ⟨_, rfl⟩
  obtain ⟨x343, h343⟩ : ∃ x : ℝ, x = x341 + x342 := ⟨_, rfl⟩
  obtain ⟨x344, h344⟩ : ∃ x : ℝ, x = x320 * x330 := ⟨_, rfl⟩
  obtain ⟨x345, h345⟩ : ∃ x : ℝ, x = x343 + x344 := ⟨_, rfl⟩
  obtain ⟨x346, h346⟩ : ∃ x : ℝ, x = x327 * x333 := ⟨_, rfl⟩
  obtain ⟨x347, h347⟩ : ∃ x : ℝ, x = x320 * x340 := ⟨_, rfl⟩
  obtain ⟨x348, h348⟩ : ∃ x : ℝ, x = x346 + x347 := ⟨_, rfl⟩
  obtain ⟨x349, h349⟩ : ∃ x : ℝ, x = x320 * x333 := ⟨_, rfl⟩
  obtain ⟨x350, h350⟩ : ∃ x : ℝ, x = x345 * (1) := ⟨_, rfl⟩
  obtain ⟨x351, h351⟩ : ∃ x : ℝ, x = x350 + x310 := ⟨_, rfl⟩
  obtain ⟨x352, h352⟩ : ∃ x : ℝ, x = x348 * (1) := ⟨_, rfl⟩
  obtain ⟨x353, h353⟩ : ∃ x : ℝ, x = x352 + x312 := ⟨_, rfl⟩
  obtain ⟨x354, h354⟩ : ∃ x : ℝ, x = x349 * (1) := ⟨_, rfl⟩
  obtain ⟨x355, h355⟩ : ∃ x : ℝ, x = x354 + x314 := ⟨_, rfl⟩
  obtain ⟨x356, h356⟩ : ∃ x : ℝ, x = x154 * x167 := ⟨_, rfl⟩
  obtain ⟨x357, h357⟩ : ∃ x : ℝ, x = x153 * x160 := ⟨_, rfl⟩
  obtain ⟨x358, h358⟩ : ∃ x : ℝ, x = x356 - x357 := ⟨_, rfl⟩
  obtain ⟨x359, h359⟩ : ∃ x : ℝ, x = x186 * x189 := ⟨_, rfl⟩
  obtain ⟨x360, h360⟩ : ∃ x : ℝ, x = x190 * x181 := ⟨_, rfl⟩
  obtain ⟨x361, h361⟩ : ∃ x : ℝ, x = x359 - x360 := ⟨_, rfl⟩
  obtain ⟨x362, h362⟩ : ∃ x : ℝ, x = x153 * x181 := ⟨_, rfl⟩
  obtain ⟨x363, h363⟩ : ∃ x : ℝ, x = x190 * x160 := ⟨_, rfl⟩
  obtain ⟨x364, h364⟩ : ∃ x : ℝ, x = x362 + x363 := ⟨_, rfl⟩
  obtain ⟨x365, h365⟩ : ∃ x : ℝ, x = x154 * x189 := ⟨_, rfl⟩
  obtain ⟨x366, h366⟩ : ∃ x : ℝ, x = x364 - x365 := ⟨_, rfl⟩
  obtain ⟨x367, h367⟩ : ∃ x : ℝ, x = x186 * x167 := ⟨_, rfl⟩
  obtain ⟨x368, h368⟩ : ∃ x : ℝ, x = x366 - x367 := ⟨_, rfl⟩
  obtain ⟨x369, h369⟩ : ∃ x : ℝ, x = x166 * x165 := ⟨_, rfl⟩
  obtain ⟨x370, h370⟩ : ∃ x : ℝ, x = x162 * x153 := ⟨_, rfl⟩
  obtain ⟨x371, h371⟩ : ∃ x : ℝ, x = x369 - x370 := ⟨_, rfl⟩
  obtain ⟨x372, h372⟩ : ∃ x : ℝ, x = x188 * x187 := ⟨_, rfl⟩
  obtain ⟨x373, h373⟩ : ∃ x : ℝ, x = x183 * x190 := ⟨_, rfl⟩
  obtain ⟨x374, h374⟩ : ∃ x : ℝ, x = x372 - x373 := ⟨_, rfl⟩
  obtain ⟨x375, h375⟩ : ∃ x : ℝ, x = x162 * x190 := ⟨_, rfl⟩
  obtain ⟨x376, h376⟩ : ∃ x : ℝ, x = x183 * x153 := ⟨_, rfl⟩
  obtain ⟨x377, h377⟩ : ∃ x : ℝ, x = x375 + x376 := ⟨_, rfl⟩
  obtain ⟨x378, h378⟩ : ∃ x : ℝ, x = x166 * x187 := ⟨_, rfl⟩
  obtain ⟨x379, h379⟩ : ∃ x : ℝ, x = x377 - x378 := ⟨_, rfl⟩
  obtain ⟨x380, h380⟩ : ∃ x : ℝ, x = x188 * x165 := ⟨_, rfl⟩
  obtain ⟨x381, h381⟩ : ∃ x : ℝ, x = x379 - x380 := ⟨_, rfl⟩
  obtain ⟨x382, h382⟩ : ∃ x : ℝ, x = x358 * x374 := ⟨_, rfl⟩
  obtain ⟨x383, h383⟩ : ∃ x : ℝ, x = x368 * x381 := ⟨_, rfl⟩
  obtain ⟨x384, h384⟩ : ∃ x : ℝ, x = x382 + x383 := ⟨_, rfl⟩
  obtain ⟨x385, h385⟩ : ∃ x : ℝ, x = x361 * x371 := ⟨_, rfl⟩
  obtain ⟨x386, h386⟩ : ∃ x : ℝ, x = x384 + x385 := ⟨_, rfl⟩
  obtain ⟨x387, h387⟩ : ∃ x : ℝ, x = x368 * x374 := ⟨_, rfl⟩
  obtain ⟨x388, h388⟩ : ∃ x : ℝ, x = x361 * x381 := ⟨_, rfl⟩
  obtain ⟨x389, h389⟩ : ∃ x : ℝ, x = x387 + x388 := ⟨_, rfl⟩
  obtain ⟨x390, h390⟩ : ∃ x : ℝ, x = x361 * x374 := ⟨_, rfl⟩
  obtain ⟨x391, h391⟩ : ∃ x : ℝ, x = x386 * -(1) := ⟨_, rfl⟩
  obtain ⟨x392, h392⟩ : ∃ x : ℝ, x = x391 + x351 := ⟨_, rfl⟩
  obtain ⟨x393, h393⟩ : ∃ x : ℝ, x = x389 * -(1) := ⟨_, rfl⟩
  obtain ⟨x394, h394⟩ : ∃ x : ℝ, x = x393 + x353 := ⟨_, rfl⟩
  obtain ⟨x395, h395⟩ : ∃ x : ℝ, x = x390 * -(1) := ⟨_, rfl⟩
  obtain ⟨x396, h396⟩ : ∃ x : ℝ, x = x395 + x355 := ⟨_, rfl⟩
  obtain ⟨x397, h397⟩ : ∃ x : ℝ, x = x166 * x167 := ⟨_, rfl⟩
  obtain ⟨x398, h398⟩ : ∃ x : ℝ, x = x153 * x153 := ⟨_, rfl⟩
  obtain ⟨x399, h399⟩ : ∃ x : ℝ, x = x397 - x398 := ⟨_, rfl⟩
  obtain ⟨x400, h400⟩ : ∃ x : ℝ, x = x188 * x189 := ⟨_, rfl⟩
  obtain ⟨x401, h401⟩ : ∃ x : ℝ, x = x190 * x191 := ⟨_, rfl⟩
  obtain ⟨x402, h402⟩ : ∃ x : ℝ, x = x400 - x401 := ⟨_, rfl⟩
  obtain ⟨x403, h403⟩ : ∃ x : ℝ, x = x153 * x191 := ⟨_, rfl⟩
  obtain ⟨x404, h404⟩ : ∃ x : ℝ, x = x190 * x153 := ⟨_, rfl⟩
  obtain ⟨x405, h405⟩ : ∃ x : ℝ, x = x403 + x404 := ⟨_, rfl⟩
  obtain ⟨x406, h406⟩ : ∃ x : ℝ, x = x166 * x189 := ⟨_, rfl⟩
  obtain ⟨x407, h407⟩ : ∃ x : ℝ, x = x405 - x406 := ⟨_, rfl⟩
  obtain ⟨x408, h408⟩ : ∃ x : ℝ, x = x188 * x167 := ⟨_, rfl⟩
  obtain ⟨x409, h409⟩ : ∃ x : ℝ, x = x407 - x408 := ⟨_, rfl⟩
  obtain ⟨x410, h410⟩ : ∃ x : ℝ, x = x166 * x167 := ⟨_, rfl⟩
  obtain ⟨x411, h411⟩ : ∃ x : ℝ, x = x153 * x153 := ⟨_, rfl⟩
  obtain ⟨x412, h412⟩ : ∃ x : ℝ, x = x410 - x411 := ⟨_, rfl⟩
  obtain ⟨x413, h413⟩ : ∃ x : ℝ, x = x188 * x189 := ⟨_, rfl⟩
  obtain ⟨x414, h414⟩ : ∃ x : ℝ, x = x191 * x190 := ⟨_, rfl⟩
  obtain ⟨x415, h415⟩ : ∃ x : ℝ, x = x413 - x414 := ⟨_, rfl⟩
  obtain ⟨x416, h416⟩ : ∃ x : ℝ, x = x153 * x190 := ⟨_, rfl⟩
  obtain ⟨x417, h417⟩ : ∃ x : ℝ, x = x191 * x153 := ⟨_, rfl⟩
  obtain ⟨x418, h418⟩ : ∃ x : ℝ, x = x416 + x417 := ⟨_, rfl⟩
  obtain ⟨x419, h419⟩ : ∃ x : ℝ, x = x166 * x189 := ⟨_, rfl⟩
  obtain ⟨x420, h420⟩ : ∃ x : ℝ, x = x418 - x419 := ⟨_, rfl⟩
  obtain ⟨x421, h421⟩ : ∃ x : ℝ, x = x188 * x167 := ⟨_, rfl⟩
  obtain ⟨x422, h422⟩ : ∃ x : ℝ, x = x420 - x421 := ⟨_, rfl⟩
  obtain ⟨x423, h423⟩ : ∃ x : ℝ, x = x399 * x415 := ⟨_, rfl⟩
  obtain ⟨x424, h424⟩ : ∃ x : ℝ, x = x409 * x422 := ⟨_, rfl⟩
  obtain ⟨x425, h425⟩ : ∃ x : ℝ, x = x423 + x424 := ⟨_, rfl⟩
  obtain ⟨x426, h426⟩ : ∃ x : ℝ, x = x402 * x412 := ⟨_, rfl⟩
  obtain ⟨x427, h427⟩ : ∃ x : ℝ, x = x425 + x426 := ⟨_, rfl⟩
  obtain ⟨x428, h428⟩ : ∃ x : ℝ, x = x409 * x415 := ⟨_, rfl⟩
  obtain ⟨x429, h429⟩ : ∃ x : ℝ, x = x402 * x422 := ⟨_, rfl⟩
  obtain ⟨x430, h430⟩ : ∃ x : ℝ, x = x428 + x429 := ⟨_, rfl⟩
  obtain ⟨x431, h431⟩ : ∃ x : ℝ, x = x402 * x415 := ⟨_, rfl⟩
  obtain ⟨x432, h432⟩ : ∃ x : ℝ, x = x427 * (1) := ⟨_, rfl⟩
  obtain ⟨x433, h433⟩ : ∃ x : ℝ, x = x432 + x392 := ⟨_, rfl⟩
  obtain ⟨x434, h434⟩ : ∃ x : ℝ, x = x430 * (1) := ⟨_, rfl⟩
  obtain ⟨x435, h435⟩ : ∃ x : ℝ, x = x434 + x394 := ⟨_, rfl⟩
  obtain ⟨x436, h436⟩ : ∃ x : ℝ, x = x431 * (1) := ⟨_, rfl⟩
  obtain ⟨x437, h437⟩ : ∃ x : ℝ, x = x436 + x396 := ⟨_, rfl⟩
  obtain ⟨x438, h438⟩ : ∃ x : ℝ, x = x58 * x34 := ⟨_, rfl⟩
  obtain ⟨x439, h439⟩ : ∃ x : ℝ, x = x438 * (64) := ⟨_, rfl⟩
  obtain ⟨x440, h440⟩ : ∃ x : ℝ, x = x439 - x150 := ⟨_, rfl⟩
  obtain ⟨x441, h441⟩ : ∃ x : ℝ, x = x66 * x437 := ⟨_, rfl⟩
  obtain ⟨x442, h442⟩ : ∃ x : ℝ, x = x435 + x441 := ⟨_, rfl⟩
  obtain ⟨x443, h443⟩ : ∃ x : ℝ, x = x66 * x442 := ⟨_, rfl⟩
  obtain ⟨x444, h444⟩ : ∃ x : ℝ, x = x433 + x443 := ⟨_, rfl⟩
  obtain ⟨x445, h445⟩ : ∃ x : ℝ, x = x66 * x444 := ⟨_, rfl⟩
  obtain ⟨x446, h446⟩ : ∃ x : ℝ, x = x440 + x445 := ⟨_, rfl⟩
  have goal1 : coreV x22 x23 x25 x28 x8 x7 x31 x21 x3 x4 x34 false = x446 := by
    have e_al : x35 = x3 * 2 := by simp only [h35] <;> ring
    have e_w : x38 = √(x3 ^ 2 + 1) := by rw [h38]; congr 1 <;> simp only [h37, h36] <;> ring
    have e_iw : x40 = x38⁻¹ := h40
    have e_q : x39 = x38 * (2 * √2) := by simp only [h39] <;> ring
    have e_c : x42 = x3 * x38⁻¹ * √2 := by rw [← e_iw]; simp only [h42, h41] <;> ring
    have e_S : x43 = x4 * x38⁻¹ := by rw [← e_iw]; simp only [h43] <;> ring
    have e_br : x48 = x39 * 3 - x4 * 2 - x3 * (2 * √2) := by simp only [h48, h47, h46, h45, h44] <;> ring
    have e_qp : x50 = x39 + x35 + 2 := by simp only [h50, h49] <;> ring
    have i_S0 : x57 = (x39 * 16)⁻¹ := by rw [h57]; congr 1 <;> simp only [h56] <;> ring
    have e_S0 : x58 = x50 * x48 * ((x3 + 1) / 2) ^ 2 * (x39 * 16)⁻¹ := by rw [← i_S0]; simp only [h58, h55, h54, h53, h52, h51] <;> ring
    have i_sig : x65 = (x50 * x48)⁻¹ := by rw [h65]; congr 1 <;> simp only [h64] <;> ring
    have e_sig : x66 = x39 * 16 * (1 - x3) ^ 2 * (x50 * x48)⁻¹ := by rw [← i_sig]; simp only [h66, h63, h62, h61, h60, h59] <;> ring
    have e_kXI : x67 = x42 * (1 / √2) / 4 := by simp only [h67] <;> ring
    have e_kZI : x68 = x42 * (1 / √2) * x31 / 4 := by simp only [h68, e_kXI] <;> ring
    have e_kIX : x70 = x42 * x21 / 4 := by simp only [h70, h69] <;> ring
    have e_kXX : x71 = (1 / √2) * x21 / 4 := by simp only [h71] <;> ring
    have e_kZX : x73 = (1 / √2) * x31 * x21 / 4 := by simp only [h73, h72] <;> ring
    have e_kXZ : x74 = x43 * (1 / √2) * 1 / 4 := by simp only [h74] <;> ring
    have e_kZZ : x76 = -(x43 * (1 / √2) * x31 * 1 / 4) := by simp only [h76, h75, e_kXZ] <;> ring
    have e_kYY : x79 = x43 * x31 * x21 / 4 := by simp only [h79, h78, h77] <;> ring
    have e_lin : linF x35 x39 x22 x23 x25 x28 x8 x7 x67 x68 x70 x71 x73 x74 x76 x79 = x150 := by simp only [linF, h150, h149, h148, h147, h146, h145, h144, h143, h142, h141, h140, h139, h138, h137, h136, h135, h134, h133, h132, h131, h130, h129, h128, h127, h126, h125, h124, h123, h122, h121, h120, h119, h118, h117, h116, h115, h114, h113, h112, h111, h110, h109, h108, h107, h106, h105, h104, h103, h102, h101, h100, h99, h98, h97, h96, h95, h94, h93, h92, h91, h90, h89, h88, h87, h86, h85, h84, h83, h82, h81, h80] <;> ring
    have hV : coreV x22 x23 x25 x28 x8 x7 x31 x21 x3 x4 x34 false = coreF (matM x35 x39 x22 x23 x8 x7) (matG x67 x68 x70 x71 x73 x74 x76 x79) x58 x34 x150 x66 := by
      rw [← e_lin]; exact coreV_eq e_al e_w e_q e_c e_S e_br e_qp e_S0 e_sig e_kXI e_kZI e_kIX e_kXX e_kZX e_kXZ e_kZZ e_kYY
    rw [hV]
    generalize hM : matM x35 x39 x22 x23 x8 x7 = M
    generalize hG : matG x67 x68 x70 x71 x73 x74 x76 x79 = G
    have M00 : M 0 0 = x158 := by rw [← hM]; simp only [matM, mat4, Matrix.of_apply, Matrix.cons_val, h158, h157, h156, h152, h90, h89, h88, h81] <;> ring
    have M01 : M 0 1 = x154 := by rw [← hM]; simp only [matM, mat4, Matrix.of_apply, Matrix.cons_val, h154, h87, h86] <;> ring
    have M02 : M 0 2 = x166 := by rw [← hM]; simp only [matM, mat4, Matrix.of_apply, Matrix.cons_val, h166, h155, h151, h85, h84, h80] <;> ring
    have M03 : M 0 3 = x153 := by rw [← hM]; simp only [matM, mat4, Matrix.of_apply, Matrix.cons_val, h153, h83, h82] <;> ring
    have M10 : M 1 0 = x154 := by rw [← hM]; simp only [matM, mat4, Matrix.of_apply, Matrix.cons_val, h154, h87, h86] <;> ring
    have M11 : M 1 1 = x160 := by rw [← hM]; simp only [matM, mat4, Matrix.of_apply, Matrix.cons_val, h160, h159, h156, h152, h90, h89, h88, h81] <;> ring
    have M12 : M 1 2 = x153 := by rw [← hM]; simp only [matM, mat4, Matrix.of_apply, Matrix.cons_val, h153, h83, h82] <;> ring
    have M13 : M 1 3 = x167 := by rw [← hM]; simp only [matM, mat4, Matrix.of_apply, Matrix.cons_val, h167, h155, h151, h85, h84, h80] <;> ring
    have M20 : M 2 0 = x166 := by rw [← hM]; simp only [matM, mat4, Matrix.of_apply, Matrix.cons_val, h166, h155, h151, h85, h84, h80] <;> ring
    have M21 : M 2 1 = x153 := by rw [← hM]; simp only [matM, mat4, Matrix.of_apply, Matrix.cons_val, h153, h83, h82] <;> ring
    have M22 : M 2 2 = x162 := by rw [← hM]; simp only [matM, mat4, Matrix.of_apply, Matrix.cons_val, h162, h161, h156, h152, h90, h89, h88, h81] <;> ring
    have M23 : M 2 3 = x165 := by rw [← hM]; simp only [matM, mat4, Matrix.of_apply, Matrix.cons_val, h165, h154, h87, h86] <;> ring
    have M30 : M 3 0 = x153 := by rw [← hM]; simp only [matM, mat4, Matrix.of_apply, Matrix.cons_val, h153, h83, h82] <;> ring
    have M31 : M 3 1 = x167 := by rw [← hM]; simp only [matM, mat4, Matrix.of_apply, Matrix.cons_val, h167, h155, h151, h85, h84, h80] <;> ring
    have M32 : M 3 2 = x165 := by rw [← hM]; simp only [matM, mat4, Matrix.of_apply, Matrix.cons_val, h165, h154, h87, h86] <;> ring
    have M33 : M 3 3 = x164 := by rw [← hM]; simp only [matM, mat4, Matrix.of_apply, Matrix.cons_val, h164, h163, h156, h152, h90, h89, h88, h81] <;> ring
    have G00 : G 0 0 = x179 := by rw [← hG]; simp only [matG, mat4, Matrix.of_apply, Matrix.cons_val, h179, h178, h176, h171, h169, h168] <;> ring
    have G01 : G 0 1 = x186 := by rw [← hG]; simp only [matG, mat4, Matrix.of_apply, Matrix.cons_val, h186, h174, h172] <;> ring
    have G02 : G 0 2 = x188 := by rw [← hG]; simp only [matG, mat4, Matrix.of_apply, Matrix.cons_val, h188, h175, h170] <;> ring
    have G03 : G 0 3 = x190 := by rw [← hG]; simp only [matG, mat4, Matrix.of_apply, Matrix.cons_val, h190, h177, h173] <;> ring
    have G10 : G 1 0 = x186 := by rw [← hG]; simp only [matG, mat4, Matrix.of_apply, Matrix.cons_val, h186, h174, h172] <;> ring
    have G11 : G 1 1 = x181 := by rw [← hG]; simp only [matG, mat4, Matrix.of_apply, Matrix.cons_val, h181, h180, h176, h171, h169, h168] <;> ring
    have G12 : G 1 2 = x191 := by rw [← hG]; simp only [matG, mat4, Matrix.of_apply, Matrix.cons_val, h191, h177, h173] <;> ring
    have G13 : G 1 3 = x189 := by rw [← hG]; simp only [matG, mat4, Matrix.of_apply, Matrix.cons_val, h189, h175, h170] <;> ring
    have G20 : G 2 0 = x188 := by rw [← hG]; simp only [matG, mat4, Matrix.of_apply, Matrix.cons_val, h188, h175, h170] <;> ring
    have G21 : G 2 1 = x191 := by rw [← hG]; simp only [matG, mat4, Matrix.of_apply, Matrix.cons_val, h191, h177, h173] <;> ring
    have G22 : G 2 2 = x183 := by rw [← hG]; simp only [matG, mat4, Matrix.of_apply, Matrix.cons_val, h183, h182, h176, h171, h169, h168] <;> ring
    have G23 : G 2 3 = x187 := by rw [← hG]; simp only [matG, mat4, Matrix.of_apply, Matrix.cons_val, h187, h174, h172] <;> ring
    have G30 : G 3 0 = x190 := by rw [← hG]; simp only [matG, mat4, Matrix.of_apply, Matrix.cons_val, h190, h177, h173] <;> ring
    have G31 : G 3 1 = x189 := by rw [← hG]; simp only [matG, mat4, Matrix.of_apply, Matrix.cons_val, h189, h175, h170] <;> ring
    have G32 : G 3 2 = x187 := by rw [← hG]; simp only [matG, mat4, Matrix.of_apply, Matrix.cons_val, h187, h174, h172] <;> ring
    have G33 : G 3 3 = x185 := by rw [← hG]; simp only [matG, mat4, Matrix.of_apply, Matrix.cons_val, h185, h184, h176, h171, h169, h168] <;> ring
    have m2M_0101 : m2 M 0 1 0 1 = x194 := by simp only [m2, M00, M01, M10, M11, h194, h193, h192] <;> ring
    have m1_0101 : m1 M G 0 1 0 1 = x204 := by simp only [m1, M00, M01, M10, M11, G00, G01, G10, G11, h204, h203, h202, h201, h200, h199, h198] <;> ring
    have m2G_0101 : m2 G 0 1 0 1 = x197 := by simp only [m2, G00, G01, G10, G11, h197, h196, h195] <;> ring
    have m2M_2323 : m2 M 2 3 2 3 = x207 := by simp only [m2, M22, M23, M32, M33, h207, h206, h205] <;> ring
    have m1_2323 : m1 M G 2 3 2 3 = x217 := by simp only [m1, M22, M23, M32, M33, G22, G23, G32, G33, h217, h216, h215, h214, h213, h212, h211] <;> ring
    have m2G_2323 : m2 G 2 3 2 3 = x210 := by simp only [m2, G22, G23, G32, G33, h210, h209, h208] <;> ring
    have m2M_0102 : m2 M 0 1 0 2 = x235 := by simp only [m2, M00, M02, M10, M12, h235, h234, h233] <;> ring
    have m1_0102 : m1 M G 0 1 0 2 = x245 := by simp only [m1, M00, M02, M10, M12, G00, G02, G10, G12, h245, h244, h243, h242, h241, h240, h239] <;> ring
    have m2G_0102 : m2 G 0 1 0 2 = x238 := by simp only [m2, G00, G02, G10, G12, h238, h237, h236] <;> ring
    have m2M_2313 : m2 M 2 3 1 3 = x248 := by simp only [m2, M21, M23, M31, M33, h248, h247, h246] <;> ring
    have m1_2313 : m1 M G 2 3 1 3 = x258 := by simp only [m1, M21, M23, M31, M33, G21, G23, G31, G33, h258, h257, h256, h255, h254, h253, h252] <;> ring
    have m2G_2313 : m2 G 2 3 1 3 = x251 := by simp only [m2, G21, G23, G31, G33, h251, h250, h249] <;> ring
    have m2M_0103 : m2 M 0 1 0 3 = x276 := by simp only [m2, M00, M03, M10, M13, h276, h275, h274] <;> ring
    have m1_0103 : m1 M G 0 1 0 3 = x286 := by simp only [m1, M00, M03, M10, M13, G00, G03, G10, G13, h286, h285, h284, h283, h282, h281, h280] <;> ring
    have m2G_0103 : m2 G 0 1 0 3 = x279 := by simp only [m2, G00, G03, G10, G13, h279, h278, h277] <;> ring
    have m2M_2312 : m2 M 2 3 1 2 = x289 := by simp only [m2, M21, M22, M31, M32, h289, h288, h287] <;> ring
    have m1_2312 : m1 M G 2 3 1 2 = x299 := by simp only [m1, M21, M22, M31, M32, G21, G22, G31, G32, h299, h298, h297, h296, h295, h294, h293] <;> ring
    have m2G_2312 : m2 G 2 3 1 2 = x292 := by simp only [m2, G21, G22, G31, G32, h292, h291, h290] <;> ring
    have m2M_0112 : m2 M 0 1 1 2 = x317 := by simp only [m2, M01, M02, M11, M12, h317, h316, h315] <;> ring
    have m1_0112 : m1 M G 0 1 1 2 = x327 := by simp only [m1, M01, M02, M11, M12, G01, G02, G11, G12, h327, h326, h325, h324, h323, h322, h321] <;> ring
    have m2G_0112 : m2 G 0 1 1 2 = x320 := by simp only [m2, G01, G02, G11, G12, h320, h319, h318] <;> ring
    have m2M_2303 : m2 M 2 3 0 3 = x330 := by simp only [m2, M20, M23, M30, M33, h330, h329, h328] <;> ring
    have m1_2303 : m1 M G 2 3 0 3 = x340 := by simp only [m1, M20, M23, M30, M33, G20, G23, G30, G33, h340, h339, h338, h337, h336, h335, h334] <;> ring
    have m2G_2303 : m2 G 2 3 0 3 = x333 := by simp only [m2, G20, G23, G30, G33, h333, h332, h331] <;> ring
    have m2M_0113 : m2 M 0 1 1 3 = x358 := by simp only [m2, M01, M03, M11, M13, h358, h357, h356] <;> ring
    have m1_0113 : m1 M G 0 1 1 3 = x368 := by simp only [m1, M01, M03, M11, M13, G01, G03, G11, G13, h368, h367, h366, h365, h364, h363, h362] <;> ring
    have m2G_0113 : m2 G 0 1 1 3 = x361 := by simp only [m2, G01, G03, G11, G13, h361, h360, h359] <;> ring
    have m2M_2302 : m2 M 2 3 0 2 = x371 := by simp only [m2, M20, M22, M30, M32, h371, h370, h369] <;> ring
    have m1_2302 : m1 M G 2 3 0 2 = x381 := by simp only [m1, M20, M22, M30, M32, G20, G22, G30, G32, h381, h380, h379, h378, h377, h376, h375] <;> ring
    have m2G_2302 : m2 G 2 3 0 2 = x374 := by simp only [m2, G20, G22, G30, G32, h374, h373, h372] <;> ring
    have m2M_0123 : m2 M 0 1 2 3 = x399 := by simp only [m2, M02, M03, M12, M13, h399, h398, h397] <;> ring
    have m1_0123 : m1 M G 0 1 2 3 = x409 := by simp only [m1, M02, M03, M12, M13, G02, G03, G12, G13, h409, h408, h407, h406, h405, h404, h403] <;> ring
    have m2G_0123 : m2 G 0 1 2 3 = x402 := by simp only [m2, G02, G03, G12, G13, h402, h401, h400] <;> ring
    have m2M_2301 : m2 M 2 3 0 1 = x412 := by simp only [m2, M20, M21, M30, M31, h412, h411, h410] <;> ring
    have m1_2301 : m1 M G 2 3 0 1 = x422 := by simp only [m1, M20, M21, M30, M31, G20, G21, G30, G31, h422, h421, h420, h419, h418, h417, h416] <;> ring
    have m2G_2301 : m2 G 2 3 0 1 = x415 := by simp only [m2, G20, G21, G30, G31, h415, h414, h413] <;> ring
    simp only [coreF, lap, m2M_0101, m1_0101, m2G_0101, m2M_2323, m1_2323, m2G_2323, m2M_0102, m1_0102, m2G_0102, m2M_2313, m1_2313, m2G_2313, m2M_0103, m1_0103, m2G_0103, m2M_2312, m1_2312, m2G_2312, m2M_0112, m1_0112, m2G_0112, m2M_2303, m1_2303, m2G_2303, m2M_0113, m1_0113, m2G_0113, m2M_2302, m1_2302, m2G_2302, m2M_0123, m1_0123, m2G_0123, m2M_2301, m1_2301, m2G_2301, h446, h445, h444, h443, h442, h441, h440, h439, h438, h437, h436, h435, h434, h433, h432, h431, h430, h429, h428, h427, h426, h425, h424, h423, h396, h395, h394, h393, h392, h391, h390, h389, h388, h387, h386, h385, h384, h383, h382, h355, h354, h353, h352, h351, h350, h349, h348, h347, h346, h345, h344, h343, h342, h341, h314, h313, h312, h311, h310, h309, h308, h307, h306, h305, h304, h303, h302, h301, h300, h273, h272, h271, h270, h269, h268, h267, h266, h265, h264, h263, h262, h261, h260, h259, h232, h231, h230, h229, h228, h227, h226, h225, h224, h223, h222, h221, h220, h219, h218] <;> ring
  have goal2 : chartIIBt a y g = x446 := by
    rw [← goal1]; unfold chartIIBt; dsimp only
    congr 1 <;> simp only [h34, h33, h32, h31, h30, h29, h28, h27, h26, h25, h24, h23, h22, h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3] <;> ring_nf
  rw [goal2]; unfold progIIBt
  refine .cons (.cos' rfl h3) ?_
  refine .cons (.sin' rfl h4) ?_
  refine .cons (.scale' (r := (1 / √2)) cr0 rfl h5) ?_
  refine .cons (.asin' rfl h6) ?_
  refine .cons (.cos' rfl h7) ?_
  refine .cons (.sin' rfl h8) ?_
  refine .cons (.inv' rfl h9) ?_
  refine .cons (.mul' rfl rfl h10) ?_
  refine .cons (.mul' rfl rfl h11) ?_
  refine .cons (.scale' (r := (π / 4)) cpi4 rfl h12) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h13) ?_
  refine .cons (.addc' (r := (π / 2)) cpi2 rfl h14) ?_
  refine .cons (.inv' rfl h15) ?_
  refine .cons (.mul' rfl rfl h16) ?_
  refine .cons (.cos' rfl h17) ?_
  refine .cons (.sin' rfl h18) ?_
  refine .cons (.add' rfl rfl h19) ?_
  refine .cons (.addc' (r := (1)) (by norm_num) rfl h20) ?_
  refine .cons (.scale' (r := (1 + √2)) cK2 rfl h21) ?_
  refine .cons (.cos' rfl h22) ?_
  refine .cons (.sin' rfl h23) ?_
  refine .cons (.mul' rfl rfl h24) ?_
  refine .cons (.scale' (r := (2)) (by norm_num) rfl h25) ?_
  refine .cons (.sub' rfl rfl h26) ?_
  refine .cons (.add' rfl rfl h27) ?_
  refine .cons (.mul' rfl rfl h28) ?_
  refine .cons (.add' rfl rfl h29) ?_
  refine .cons (.addc' (r := (1)) (by norm_num) rfl h30) ?_
  refine .cons (.scale' (r := (1 + √2)) cK2 rfl h31) ?_
  refine .cons (.scale' (r := (18)) (by norm_num) rfl h32) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h33) ?_
  refine .cons (.addc' (r := (10)) (by norm_num) rfl h34) ?_
  refine .cons (.scale' (r := (2)) (by norm_num) rfl h35) ?_
  refine .cons (.mul' rfl rfl h36) ?_
  refine .cons (.addc' (r := (1)) (by norm_num) rfl h37) ?_
  refine .cons (.sqrt' rfl h38) ?_
  refine .cons (.scale' (r := (2 * √2)) c2r2 rfl h39) ?_
  refine .cons (.inv' rfl h40) ?_
  refine .cons (.mul' rfl rfl h41) ?_
  refine .cons (.scale' (r := √2) cr2 rfl h42) ?_
  refine .cons (.mul' rfl rfl h43) ?_
  refine .cons (.scale' (r := (3)) (by norm_num) rfl h44) ?_
  refine .cons (.scale' (r := (2)) (by norm_num) rfl h45) ?_
  refine .cons (.sub' rfl rfl h46) ?_
  refine .cons (.scale' (r := (2 * √2)) c2r2 rfl h47) ?_
  refine .cons (.sub' rfl rfl h48) ?_
  refine .cons (.add' rfl rfl h49) ?_
  refine .cons (.addc' (r := (2)) (by norm_num) rfl h50) ?_
  refine .cons (.mul' rfl rfl h51) ?_
  refine .cons (.addc' (r := (1)) (by norm_num) rfl h52) ?_
  refine .cons (.scale' (r := (1 / 2)) (by norm_num) rfl h53) ?_
  refine .cons (.mul' rfl rfl h54) ?_
  refine .cons (.mul' rfl rfl h55) ?_
  refine .cons (.scale' (r := (16)) (by norm_num) rfl h56) ?_
  refine .cons (.inv' rfl h57) ?_
  refine .cons (.mul' rfl rfl h58) ?_
  refine .cons (.scale' (r := (16)) (by norm_num) rfl h59) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h60) ?_
  refine .cons (.addc' (r := (1)) (by norm_num) rfl h61) ?_
  refine .cons (.mul' rfl rfl h62) ?_
  refine .cons (.mul' rfl rfl h63) ?_
  refine .cons (.mul' rfl rfl h64) ?_
  refine .cons (.inv' rfl h65) ?_
  refine .cons (.mul' rfl rfl h66) ?_
  refine .cons (.scale' (r := (1 / √2 / 4)) ci4 rfl h67) ?_
  refine .cons (.mul' rfl rfl h68) ?_
  refine .cons (.mul' rfl rfl h69) ?_
  refine .cons (.scale' (r := (1 / 4)) (by norm_num) rfl h70) ?_
  refine .cons (.scale' (r := (1 / √2 / 4)) ci4 rfl h71) ?_
  refine .cons (.mul' rfl rfl h72) ?_
  refine .cons (.scale' (r := (1 / √2 / 4)) ci4 rfl h73) ?_
  refine .cons (.scale' (r := (1 / √2 / 4)) ci4 rfl h74) ?_
  refine .cons (.mul' rfl rfl h75) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h76) ?_
  refine .cons (.mul' rfl rfl h77) ?_
  refine .cons (.mul' rfl rfl h78) ?_
  refine .cons (.scale' (r := (1 / 4)) (by norm_num) rfl h79) ?_
  refine .cons (.mul' rfl rfl h80) ?_
  refine .cons (.mul' rfl rfl h81) ?_
  refine .cons (.mul' rfl rfl h82) ?_
  refine .cons (.scale' (r := (2)) (by norm_num) rfl h83) ?_
  refine .cons (.mul' rfl rfl h84) ?_
  refine .cons (.scale' (r := (2)) (by norm_num) rfl h85) ?_
  refine .cons (.mul' rfl rfl h86) ?_
  refine .cons (.scale' (r := (2)) (by norm_num) rfl h87) ?_
  refine .cons (.mul' rfl rfl h88) ?_
  refine .cons (.scale' (r := (2)) (by norm_num) rfl h89) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h90) ?_
  refine .cons (.mul' rfl rfl h91) ?_
  refine .cons (.addc' (r := (4)) (by norm_num) rfl h92) ?_
  refine .cons (.mul' rfl rfl h93) ?_
  refine .cons (.scale' (r := (4)) (by norm_num) rfl h94) ?_
  refine .cons (.mul' rfl rfl h95) ?_
  refine .cons (.mul' rfl rfl h96) ?_
  refine .cons (.scale' (r := (4)) (by norm_num) rfl h97) ?_
  refine .cons (.mul' rfl rfl h98) ?_
  refine .cons (.mul' rfl rfl h99) ?_
  refine .cons (.scale' (r := (8)) (by norm_num) rfl h100) ?_
  refine .cons (.scale' (r := (3 / 4)) (by norm_num) rfl h101) ?_
  refine .cons (.mul' rfl rfl h102) ?_
  refine .cons (.sub' rfl rfl h103) ?_
  refine .cons (.mul' rfl rfl h104) ?_
  refine .cons (.sub' rfl rfl h105) ?_
  refine .cons (.mul' rfl rfl h106) ?_
  refine .cons (.mul' rfl rfl h107) ?_
  refine .cons (.add' rfl rfl h108) ?_
  refine .cons (.mul' rfl rfl h109) ?_
  refine .cons (.add' rfl rfl h110) ?_
  refine .cons (.mul' rfl rfl h111) ?_
  refine .cons (.mul' rfl rfl h112) ?_
  refine .cons (.mul' rfl rfl h113) ?_
  refine .cons (.add' rfl rfl h114) ?_
  refine .cons (.mul' rfl rfl h115) ?_
  refine .cons (.add' rfl rfl h116) ?_
  refine .cons (.mul' rfl rfl h117) ?_
  refine .cons (.add' rfl rfl h118) ?_
  refine .cons (.mul' rfl rfl h119) ?_
  refine .cons (.mul' rfl rfl h120) ?_
  refine .cons (.add' rfl rfl h121) ?_
  refine .cons (.mul' rfl rfl h122) ?_
  refine .cons (.sub' rfl rfl h123) ?_
  refine .cons (.mul' rfl rfl h124) ?_
  refine .cons (.add' rfl rfl h125) ?_
  refine .cons (.mul' rfl rfl h126) ?_
  refine .cons (.mul' rfl rfl h127) ?_
  refine .cons (.add' rfl rfl h128) ?_
  refine .cons (.mul' rfl rfl h129) ?_
  refine .cons (.add' rfl rfl h130) ?_
  refine .cons (.mul' rfl rfl h131) ?_
  refine .cons (.add' rfl rfl h132) ?_
  refine .cons (.mul' rfl rfl h133) ?_
  refine .cons (.mul' rfl rfl h134) ?_
  refine .cons (.add' rfl rfl h135) ?_
  refine .cons (.mul' rfl rfl h136) ?_
  refine .cons (.add' rfl rfl h137) ?_
  refine .cons (.mul' rfl rfl h138) ?_
  refine .cons (.add' rfl rfl h139) ?_
  refine .cons (.mul' rfl rfl h140) ?_
  refine .cons (.mul' rfl rfl h141) ?_
  refine .cons (.add' rfl rfl h142) ?_
  refine .cons (.mul' rfl rfl h143) ?_
  refine .cons (.sub' rfl rfl h144) ?_
  refine .cons (.mul' rfl rfl h145) ?_
  refine .cons (.add' rfl rfl h146) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h147) ?_
  refine .cons (.mul' rfl rfl h148) ?_
  refine .cons (.add' rfl rfl h149) ?_
  refine .cons (.scale' (r := (4)) (by norm_num) rfl h150) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h151) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h152) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h153) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h154) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h155) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h156) ?_
  refine .cons (.add' rfl rfl h157) ?_
  refine .cons (.add' rfl rfl h158) ?_
  refine .cons (.add' rfl rfl h159) ?_
  refine .cons (.sub' rfl rfl h160) ?_
  refine .cons (.sub' rfl rfl h161) ?_
  refine .cons (.sub' rfl rfl h162) ?_
  refine .cons (.sub' rfl rfl h163) ?_
  refine .cons (.add' rfl rfl h164) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h165) ?_
  refine .cons (.add' rfl rfl h166) ?_
  refine .cons (.sub' rfl rfl h167) ?_
  refine .cons (.scale' (r := (0)) (by norm_num) rfl h168) ?_
  refine .cons (.addc' (r := (3 / 4)) (by norm_num) rfl h169) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h170) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h171) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h172) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h173) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h174) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h175) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h176) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h177) ?_
  refine .cons (.add' rfl rfl h178) ?_
  refine .cons (.add' rfl rfl h179) ?_
  refine .cons (.add' rfl rfl h180) ?_
  refine .cons (.sub' rfl rfl h181) ?_
  refine .cons (.sub' rfl rfl h182) ?_
  refine .cons (.sub' rfl rfl h183) ?_
  refine .cons (.sub' rfl rfl h184) ?_
  refine .cons (.add' rfl rfl h185) ?_
  refine .cons (.add' rfl rfl h186) ?_
  refine .cons (.sub' rfl rfl h187) ?_
  refine .cons (.add' rfl rfl h188) ?_
  refine .cons (.sub' rfl rfl h189) ?_
  refine .cons (.sub' rfl rfl h190) ?_
  refine .cons (.add' rfl rfl h191) ?_
  refine .cons (.mul' rfl rfl h192) ?_
  refine .cons (.mul' rfl rfl h193) ?_
  refine .cons (.sub' rfl rfl h194) ?_
  refine .cons (.mul' rfl rfl h195) ?_
  refine .cons (.mul' rfl rfl h196) ?_
  refine .cons (.sub' rfl rfl h197) ?_
  refine .cons (.mul' rfl rfl h198) ?_
  refine .cons (.mul' rfl rfl h199) ?_
  refine .cons (.add' rfl rfl h200) ?_
  refine .cons (.mul' rfl rfl h201) ?_
  refine .cons (.sub' rfl rfl h202) ?_
  refine .cons (.mul' rfl rfl h203) ?_
  refine .cons (.sub' rfl rfl h204) ?_
  refine .cons (.mul' rfl rfl h205) ?_
  refine .cons (.mul' rfl rfl h206) ?_
  refine .cons (.sub' rfl rfl h207) ?_
  refine .cons (.mul' rfl rfl h208) ?_
  refine .cons (.mul' rfl rfl h209) ?_
  refine .cons (.sub' rfl rfl h210) ?_
  refine .cons (.mul' rfl rfl h211) ?_
  refine .cons (.mul' rfl rfl h212) ?_
  refine .cons (.add' rfl rfl h213) ?_
  refine .cons (.mul' rfl rfl h214) ?_
  refine .cons (.sub' rfl rfl h215) ?_
  refine .cons (.mul' rfl rfl h216) ?_
  refine .cons (.sub' rfl rfl h217) ?_
  refine .cons (.mul' rfl rfl h218) ?_
  refine .cons (.mul' rfl rfl h219) ?_
  refine .cons (.add' rfl rfl h220) ?_
  refine .cons (.mul' rfl rfl h221) ?_
  refine .cons (.add' rfl rfl h222) ?_
  refine .cons (.mul' rfl rfl h223) ?_
  refine .cons (.mul' rfl rfl h224) ?_
  refine .cons (.add' rfl rfl h225) ?_
  refine .cons (.mul' rfl rfl h226) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h227) ?_
  refine .cons (.addc' (r := (0)) (by norm_num) rfl h228) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h229) ?_
  refine .cons (.addc' (r := (0)) (by norm_num) rfl h230) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h231) ?_
  refine .cons (.addc' (r := (0)) (by norm_num) rfl h232) ?_
  refine .cons (.mul' rfl rfl h233) ?_
  refine .cons (.mul' rfl rfl h234) ?_
  refine .cons (.sub' rfl rfl h235) ?_
  refine .cons (.mul' rfl rfl h236) ?_
  refine .cons (.mul' rfl rfl h237) ?_
  refine .cons (.sub' rfl rfl h238) ?_
  refine .cons (.mul' rfl rfl h239) ?_
  refine .cons (.mul' rfl rfl h240) ?_
  refine .cons (.add' rfl rfl h241) ?_
  refine .cons (.mul' rfl rfl h242) ?_
  refine .cons (.sub' rfl rfl h243) ?_
  refine .cons (.mul' rfl rfl h244) ?_
  refine .cons (.sub' rfl rfl h245) ?_
  refine .cons (.mul' rfl rfl h246) ?_
  refine .cons (.mul' rfl rfl h247) ?_
  refine .cons (.sub' rfl rfl h248) ?_
  refine .cons (.mul' rfl rfl h249) ?_
  refine .cons (.mul' rfl rfl h250) ?_
  refine .cons (.sub' rfl rfl h251) ?_
  refine .cons (.mul' rfl rfl h252) ?_
  refine .cons (.mul' rfl rfl h253) ?_
  refine .cons (.add' rfl rfl h254) ?_
  refine .cons (.mul' rfl rfl h255) ?_
  refine .cons (.sub' rfl rfl h256) ?_
  refine .cons (.mul' rfl rfl h257) ?_
  refine .cons (.sub' rfl rfl h258) ?_
  refine .cons (.mul' rfl rfl h259) ?_
  refine .cons (.mul' rfl rfl h260) ?_
  refine .cons (.add' rfl rfl h261) ?_
  refine .cons (.mul' rfl rfl h262) ?_
  refine .cons (.add' rfl rfl h263) ?_
  refine .cons (.mul' rfl rfl h264) ?_
  refine .cons (.mul' rfl rfl h265) ?_
  refine .cons (.add' rfl rfl h266) ?_
  refine .cons (.mul' rfl rfl h267) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h268) ?_
  refine .cons (.add' rfl rfl h269) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h270) ?_
  refine .cons (.add' rfl rfl h271) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h272) ?_
  refine .cons (.add' rfl rfl h273) ?_
  refine .cons (.mul' rfl rfl h274) ?_
  refine .cons (.mul' rfl rfl h275) ?_
  refine .cons (.sub' rfl rfl h276) ?_
  refine .cons (.mul' rfl rfl h277) ?_
  refine .cons (.mul' rfl rfl h278) ?_
  refine .cons (.sub' rfl rfl h279) ?_
  refine .cons (.mul' rfl rfl h280) ?_
  refine .cons (.mul' rfl rfl h281) ?_
  refine .cons (.add' rfl rfl h282) ?_
  refine .cons (.mul' rfl rfl h283) ?_
  refine .cons (.sub' rfl rfl h284) ?_
  refine .cons (.mul' rfl rfl h285) ?_
  refine .cons (.sub' rfl rfl h286) ?_
  refine .cons (.mul' rfl rfl h287) ?_
  refine .cons (.mul' rfl rfl h288) ?_
  refine .cons (.sub' rfl rfl h289) ?_
  refine .cons (.mul' rfl rfl h290) ?_
  refine .cons (.mul' rfl rfl h291) ?_
  refine .cons (.sub' rfl rfl h292) ?_
  refine .cons (.mul' rfl rfl h293) ?_
  refine .cons (.mul' rfl rfl h294) ?_
  refine .cons (.add' rfl rfl h295) ?_
  refine .cons (.mul' rfl rfl h296) ?_
  refine .cons (.sub' rfl rfl h297) ?_
  refine .cons (.mul' rfl rfl h298) ?_
  refine .cons (.sub' rfl rfl h299) ?_
  refine .cons (.mul' rfl rfl h300) ?_
  refine .cons (.mul' rfl rfl h301) ?_
  refine .cons (.add' rfl rfl h302) ?_
  refine .cons (.mul' rfl rfl h303) ?_
  refine .cons (.add' rfl rfl h304) ?_
  refine .cons (.mul' rfl rfl h305) ?_
  refine .cons (.mul' rfl rfl h306) ?_
  refine .cons (.add' rfl rfl h307) ?_
  refine .cons (.mul' rfl rfl h308) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h309) ?_
  refine .cons (.add' rfl rfl h310) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h311) ?_
  refine .cons (.add' rfl rfl h312) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h313) ?_
  refine .cons (.add' rfl rfl h314) ?_
  refine .cons (.mul' rfl rfl h315) ?_
  refine .cons (.mul' rfl rfl h316) ?_
  refine .cons (.sub' rfl rfl h317) ?_
  refine .cons (.mul' rfl rfl h318) ?_
  refine .cons (.mul' rfl rfl h319) ?_
  refine .cons (.sub' rfl rfl h320) ?_
  refine .cons (.mul' rfl rfl h321) ?_
  refine .cons (.mul' rfl rfl h322) ?_
  refine .cons (.add' rfl rfl h323) ?_
  refine .cons (.mul' rfl rfl h324) ?_
  refine .cons (.sub' rfl rfl h325) ?_
  refine .cons (.mul' rfl rfl h326) ?_
  refine .cons (.sub' rfl rfl h327) ?_
  refine .cons (.mul' rfl rfl h328) ?_
  refine .cons (.mul' rfl rfl h329) ?_
  refine .cons (.sub' rfl rfl h330) ?_
  refine .cons (.mul' rfl rfl h331) ?_
  refine .cons (.mul' rfl rfl h332) ?_
  refine .cons (.sub' rfl rfl h333) ?_
  refine .cons (.mul' rfl rfl h334) ?_
  refine .cons (.mul' rfl rfl h335) ?_
  refine .cons (.add' rfl rfl h336) ?_
  refine .cons (.mul' rfl rfl h337) ?_
  refine .cons (.sub' rfl rfl h338) ?_
  refine .cons (.mul' rfl rfl h339) ?_
  refine .cons (.sub' rfl rfl h340) ?_
  refine .cons (.mul' rfl rfl h341) ?_
  refine .cons (.mul' rfl rfl h342) ?_
  refine .cons (.add' rfl rfl h343) ?_
  refine .cons (.mul' rfl rfl h344) ?_
  refine .cons (.add' rfl rfl h345) ?_
  refine .cons (.mul' rfl rfl h346) ?_
  refine .cons (.mul' rfl rfl h347) ?_
  refine .cons (.add' rfl rfl h348) ?_
  refine .cons (.mul' rfl rfl h349) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h350) ?_
  refine .cons (.add' rfl rfl h351) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h352) ?_
  refine .cons (.add' rfl rfl h353) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h354) ?_
  refine .cons (.add' rfl rfl h355) ?_
  refine .cons (.mul' rfl rfl h356) ?_
  refine .cons (.mul' rfl rfl h357) ?_
  refine .cons (.sub' rfl rfl h358) ?_
  refine .cons (.mul' rfl rfl h359) ?_
  refine .cons (.mul' rfl rfl h360) ?_
  refine .cons (.sub' rfl rfl h361) ?_
  refine .cons (.mul' rfl rfl h362) ?_
  refine .cons (.mul' rfl rfl h363) ?_
  refine .cons (.add' rfl rfl h364) ?_
  refine .cons (.mul' rfl rfl h365) ?_
  refine .cons (.sub' rfl rfl h366) ?_
  refine .cons (.mul' rfl rfl h367) ?_
  refine .cons (.sub' rfl rfl h368) ?_
  refine .cons (.mul' rfl rfl h369) ?_
  refine .cons (.mul' rfl rfl h370) ?_
  refine .cons (.sub' rfl rfl h371) ?_
  refine .cons (.mul' rfl rfl h372) ?_
  refine .cons (.mul' rfl rfl h373) ?_
  refine .cons (.sub' rfl rfl h374) ?_
  refine .cons (.mul' rfl rfl h375) ?_
  refine .cons (.mul' rfl rfl h376) ?_
  refine .cons (.add' rfl rfl h377) ?_
  refine .cons (.mul' rfl rfl h378) ?_
  refine .cons (.sub' rfl rfl h379) ?_
  refine .cons (.mul' rfl rfl h380) ?_
  refine .cons (.sub' rfl rfl h381) ?_
  refine .cons (.mul' rfl rfl h382) ?_
  refine .cons (.mul' rfl rfl h383) ?_
  refine .cons (.add' rfl rfl h384) ?_
  refine .cons (.mul' rfl rfl h385) ?_
  refine .cons (.add' rfl rfl h386) ?_
  refine .cons (.mul' rfl rfl h387) ?_
  refine .cons (.mul' rfl rfl h388) ?_
  refine .cons (.add' rfl rfl h389) ?_
  refine .cons (.mul' rfl rfl h390) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h391) ?_
  refine .cons (.add' rfl rfl h392) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h393) ?_
  refine .cons (.add' rfl rfl h394) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h395) ?_
  refine .cons (.add' rfl rfl h396) ?_
  refine .cons (.mul' rfl rfl h397) ?_
  refine .cons (.mul' rfl rfl h398) ?_
  refine .cons (.sub' rfl rfl h399) ?_
  refine .cons (.mul' rfl rfl h400) ?_
  refine .cons (.mul' rfl rfl h401) ?_
  refine .cons (.sub' rfl rfl h402) ?_
  refine .cons (.mul' rfl rfl h403) ?_
  refine .cons (.mul' rfl rfl h404) ?_
  refine .cons (.add' rfl rfl h405) ?_
  refine .cons (.mul' rfl rfl h406) ?_
  refine .cons (.sub' rfl rfl h407) ?_
  refine .cons (.mul' rfl rfl h408) ?_
  refine .cons (.sub' rfl rfl h409) ?_
  refine .cons (.mul' rfl rfl h410) ?_
  refine .cons (.mul' rfl rfl h411) ?_
  refine .cons (.sub' rfl rfl h412) ?_
  refine .cons (.mul' rfl rfl h413) ?_
  refine .cons (.mul' rfl rfl h414) ?_
  refine .cons (.sub' rfl rfl h415) ?_
  refine .cons (.mul' rfl rfl h416) ?_
  refine .cons (.mul' rfl rfl h417) ?_
  refine .cons (.add' rfl rfl h418) ?_
  refine .cons (.mul' rfl rfl h419) ?_
  refine .cons (.sub' rfl rfl h420) ?_
  refine .cons (.mul' rfl rfl h421) ?_
  refine .cons (.sub' rfl rfl h422) ?_
  refine .cons (.mul' rfl rfl h423) ?_
  refine .cons (.mul' rfl rfl h424) ?_
  refine .cons (.add' rfl rfl h425) ?_
  refine .cons (.mul' rfl rfl h426) ?_
  refine .cons (.add' rfl rfl h427) ?_
  refine .cons (.mul' rfl rfl h428) ?_
  refine .cons (.mul' rfl rfl h429) ?_
  refine .cons (.add' rfl rfl h430) ?_
  refine .cons (.mul' rfl rfl h431) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h432) ?_
  refine .cons (.add' rfl rfl h433) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h434) ?_
  refine .cons (.add' rfl rfl h435) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h436) ?_
  refine .cons (.add' rfl rfl h437) ?_
  refine .cons (.mul' rfl rfl h438) ?_
  refine .cons (.scale' (r := (64)) (by norm_num) rfl h439) ?_
  refine .cons (.sub' rfl rfl h440) ?_
  refine .cons (.mul' rfl rfl h441) ?_
  refine .cons (.add' rfl rfl h442) ?_
  refine .cons (.mul' rfl rfl h443) ?_
  refine .cons (.add' rfl rfl h444) ?_
  refine .cons (.mul' rfl rfl h445) ?_
  refine .cons (.add' rfl rfl h446) ?_
  exact .nil
end TCHSH
#print axioms TCHSH.runIIBt
