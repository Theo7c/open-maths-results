import TCHSH.ProgC3dE
import TCHSH.CornerDef
/-! The straight-line program computes the readable corner formula. Generated file. -/
open Real
noncomputable section
namespace TCHSH
open Eval
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem runC3dE (a y g : ℝ) : Run [g, y, a] progC3dE (bl3 a y g).dE := by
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
  obtain ⟨x43, h43⟩ : ∃ x : ℝ, x = x4 * x4 := ⟨_, rfl⟩
  obtain ⟨x44, h44⟩ : ∃ x : ℝ, x = x6 * (1 / 2) := ⟨_, rfl⟩
  obtain ⟨x45, h45⟩ : ∃ x : ℝ, x = Real.sinc x44 := ⟨_, rfl⟩
  obtain ⟨x46, h46⟩ : ∃ x : ℝ, x = x45 * x45 := ⟨_, rfl⟩
  obtain ⟨x47, h47⟩ : ∃ x : ℝ, x = x43 * x46 := ⟨_, rfl⟩
  obtain ⟨x48, h48⟩ : ∃ x : ℝ, x = x47 * (1 / 2) := ⟨_, rfl⟩
  obtain ⟨x49, h49⟩ : ∃ x : ℝ, x = Real.sinc x5 := ⟨_, rfl⟩
  obtain ⟨x50, h50⟩ : ∃ x : ℝ, x = x3 * x49 := ⟨_, rfl⟩
  obtain ⟨x51, h51⟩ : ∃ x : ℝ, x = Real.sinc x6 := ⟨_, rfl⟩
  obtain ⟨x52, h52⟩ : ∃ x : ℝ, x = x4 * x51 := ⟨_, rfl⟩
  obtain ⟨x53, h53⟩ : ∃ x : ℝ, x = a * x42 := ⟨_, rfl⟩
  obtain ⟨x54, h54⟩ : ∃ x : ℝ, x = x50 - x53 := ⟨_, rfl⟩
  obtain ⟨x55, h55⟩ : ∃ x : ℝ, x = x54 * (1 + √2) := ⟨_, rfl⟩
  obtain ⟨x56, h56⟩ : ∃ x : ℝ, x = x4 * (π / 4) := ⟨_, rfl⟩
  obtain ⟨x57, h57⟩ : ∃ x : ℝ, x = x34⁻¹ := ⟨_, rfl⟩
  obtain ⟨x58, h58⟩ : ∃ x : ℝ, x = x56 * x57 := ⟨_, rfl⟩
  obtain ⟨x59, h59⟩ : ∃ x : ℝ, x = a * x58 := ⟨_, rfl⟩
  obtain ⟨x60, h60⟩ : ∃ x : ℝ, x = Real.sinc x59 := ⟨_, rfl⟩
  obtain ⟨x61, h61⟩ : ∃ x : ℝ, x = x58 * x60 := ⟨_, rfl⟩
  obtain ⟨x62, h62⟩ : ∃ x : ℝ, x = x58 * x58 := ⟨_, rfl⟩
  obtain ⟨x63, h63⟩ : ∃ x : ℝ, x = x59 * (1 / 2) := ⟨_, rfl⟩
  obtain ⟨x64, h64⟩ : ∃ x : ℝ, x = Real.sinc x63 := ⟨_, rfl⟩
  obtain ⟨x65, h65⟩ : ∃ x : ℝ, x = x64 * x64 := ⟨_, rfl⟩
  obtain ⟨x66, h66⟩ : ∃ x : ℝ, x = x62 * x65 := ⟨_, rfl⟩
  obtain ⟨x67, h67⟩ : ∃ x : ℝ, x = x66 * (1 / 2) := ⟨_, rfl⟩
  obtain ⟨x68, h68⟩ : ∃ x : ℝ, x = a * x67 := ⟨_, rfl⟩
  obtain ⟨x69, h69⟩ : ∃ x : ℝ, x = x61 - x68 := ⟨_, rfl⟩
  obtain ⟨x70, h70⟩ : ∃ x : ℝ, x = x69 * (1 + √2) := ⟨_, rfl⟩
  obtain ⟨x71, h71⟩ : ∃ x : ℝ, x = x42 + x48 := ⟨_, rfl⟩
  obtain ⟨x72, h72⟩ : ∃ x : ℝ, x = a * a := ⟨_, rfl⟩
  obtain ⟨x73, h73⟩ : ∃ x : ℝ, x = x72 * x42 := ⟨_, rfl⟩
  obtain ⟨x74, h74⟩ : ∃ x : ℝ, x = x73 * x48 := ⟨_, rfl⟩
  obtain ⟨x75, h75⟩ : ∃ x : ℝ, x = x71 - x74 := ⟨_, rfl⟩
  obtain ⟨x76, h76⟩ : ∃ x : ℝ, x = x9 * x42 := ⟨_, rfl⟩
  obtain ⟨x77, h77⟩ : ∃ x : ℝ, x = x75 * (2) := ⟨_, rfl⟩
  obtain ⟨x78, h78⟩ : ∃ x : ℝ, x = x76 + x77 := ⟨_, rfl⟩
  obtain ⟨x79, h79⟩ : ∃ x : ℝ, x = x32 * x78 := ⟨_, rfl⟩
  obtain ⟨x80, h80⟩ : ∃ x : ℝ, x = x75 * (2) := ⟨_, rfl⟩
  obtain ⟨x81, h81⟩ : ∃ x : ℝ, x = x9 * x42 := ⟨_, rfl⟩
  obtain ⟨x82, h82⟩ : ∃ x : ℝ, x = x80 - x81 := ⟨_, rfl⟩
  obtain ⟨x83, h83⟩ : ∃ x : ℝ, x = x32 * x82 := ⟨_, rfl⟩
  obtain ⟨x84, h84⟩ : ∃ x : ℝ, x = x32 * x13 := ⟨_, rfl⟩
  obtain ⟨x85, h85⟩ : ∃ x : ℝ, x = x84 + -(3 / 4) := ⟨_, rfl⟩
  obtain ⟨x86, h86⟩ : ∃ x : ℝ, x = x16 * (1 / √2 / 4) := ⟨_, rfl⟩
  obtain ⟨x87, h87⟩ : ∃ x : ℝ, x = x17 * -(1) := ⟨_, rfl⟩
  obtain ⟨x88, h88⟩ : ∃ x : ℝ, x = x87 + (1) := ⟨_, rfl⟩
  obtain ⟨x89, h89⟩ : ∃ x : ℝ, x = x88 * (1 / √2) := ⟨_, rfl⟩
  obtain ⟨x90, h90⟩ : ∃ x : ℝ, x = x16 + x89 := ⟨_, rfl⟩
  obtain ⟨x91, h91⟩ : ∃ x : ℝ, x = x90 * (11 / 4) := ⟨_, rfl⟩
  obtain ⟨x92, h92⟩ : ∃ x : ℝ, x = x79 + x91 := ⟨_, rfl⟩
  obtain ⟨x93, h93⟩ : ∃ x : ℝ, x = x7 * x32 := ⟨_, rfl⟩
  obtain ⟨x94, h94⟩ : ∃ x : ℝ, x = x93 * (4) := ⟨_, rfl⟩
  obtain ⟨x95, h95⟩ : ∃ x : ℝ, x = x16 * (1 / 4) := ⟨_, rfl⟩
  obtain ⟨x96, h96⟩ : ∃ x : ℝ, x = x94 - x95 := ⟨_, rfl⟩
  obtain ⟨x97, h97⟩ : ∃ x : ℝ, x = x7 * x14 := ⟨_, rfl⟩
  obtain ⟨x98, h98⟩ : ∃ x : ℝ, x = x97 * (1 / 2) := ⟨_, rfl⟩
  obtain ⟨x99, h99⟩ : ∃ x : ℝ, x = x96 - x98 := ⟨_, rfl⟩
  obtain ⟨x100, h100⟩ : ∃ x : ℝ, x = x99 * (11) := ⟨_, rfl⟩
  obtain ⟨x101, h101⟩ : ∃ x : ℝ, x = x83 + x100 := ⟨_, rfl⟩
  obtain ⟨x102, h102⟩ : ∃ x : ℝ, x = x16 * (1 / 4) := ⟨_, rfl⟩
  obtain ⟨x103, h103⟩ : ∃ x : ℝ, x = x32 * x35 := ⟨_, rfl⟩
  obtain ⟨x104, h104⟩ : ∃ x : ℝ, x = x103 * x36 := ⟨_, rfl⟩
  obtain ⟨x105, h105⟩ : ∃ x : ℝ, x = x104 * (2) := ⟨_, rfl⟩
  obtain ⟨x106, h106⟩ : ∃ x : ℝ, x = x105 * -(1) := ⟨_, rfl⟩
  obtain ⟨x107, h107⟩ : ∃ x : ℝ, x = x106 + (1 / √2 / 4) := ⟨_, rfl⟩
  obtain ⟨x108, h108⟩ : ∃ x : ℝ, x = x32 * x9 := ⟨_, rfl⟩
  obtain ⟨x109, h109⟩ : ∃ x : ℝ, x = x108 * x35 := ⟨_, rfl⟩
  obtain ⟨x110, h110⟩ : ∃ x : ℝ, x = x86 - x109 := ⟨_, rfl⟩
  obtain ⟨x111, h111⟩ : ∃ x : ℝ, x = x85 - x110 := ⟨_, rfl⟩
  obtain ⟨x112, h112⟩ : ∃ x : ℝ, x = x111 + x102 := ⟨_, rfl⟩
  obtain ⟨x113, h113⟩ : ∃ x : ℝ, x = x112 - x107 := ⟨_, rfl⟩
  obtain ⟨x114, h114⟩ : ∃ x : ℝ, x = x85 + x110 := ⟨_, rfl⟩
  obtain ⟨x115, h115⟩ : ∃ x : ℝ, x = x114 - x102 := ⟨_, rfl⟩
  obtain ⟨x116, h116⟩ : ∃ x : ℝ, x = x115 - x107 := ⟨_, rfl⟩
  obtain ⟨x117, h117⟩ : ∃ x : ℝ, x = x86 * x55 := ⟨_, rfl⟩
  obtain ⟨x118, h118⟩ : ∃ x : ℝ, x = x32 * x9 := ⟨_, rfl⟩
  obtain ⟨x119, h119⟩ : ∃ x : ℝ, x = x118 * x50 := ⟨_, rfl⟩
  obtain ⟨x120, h120⟩ : ∃ x : ℝ, x = x117 - x119 := ⟨_, rfl⟩
  obtain ⟨x121, h121⟩ : ∃ x : ℝ, x = x55 * (1 / √2 / 4) := ⟨_, rfl⟩
  obtain ⟨x122, h122⟩ : ∃ x : ℝ, x = x32 * x50 := ⟨_, rfl⟩
  obtain ⟨x123, h123⟩ : ∃ x : ℝ, x = x122 * x36 := ⟨_, rfl⟩
  obtain ⟨x124, h124⟩ : ∃ x : ℝ, x = x123 * (2) := ⟨_, rfl⟩
  obtain ⟨x125, h125⟩ : ∃ x : ℝ, x = x121 - x124 := ⟨_, rfl⟩
  obtain ⟨x126, h126⟩ : ∃ x : ℝ, x = x17 * x70 := ⟨_, rfl⟩
  obtain ⟨x127, h127⟩ : ∃ x : ℝ, x = x126 * (1 / √2 / 4) := ⟨_, rfl⟩
  obtain ⟨x128, h128⟩ : ∃ x : ℝ, x = x32 * x35 := ⟨_, rfl⟩
  obtain ⟨x129, h129⟩ : ∃ x : ℝ, x = x128 * x52 := ⟨_, rfl⟩
  obtain ⟨x130, h130⟩ : ∃ x : ℝ, x = x129 * (2) := ⟨_, rfl⟩
  obtain ⟨x131, h131⟩ : ∃ x : ℝ, x = x127 - x130 := ⟨_, rfl⟩
  obtain ⟨x132, h132⟩ : ∃ x : ℝ, x = x32 * x50 := ⟨_, rfl⟩
  obtain ⟨x133, h133⟩ : ∃ x : ℝ, x = x132 * x52 := ⟨_, rfl⟩
  obtain ⟨x134, h134⟩ : ∃ x : ℝ, x = x133 * (2) := ⟨_, rfl⟩
  obtain ⟨x135, h135⟩ : ∃ x : ℝ, x = x17 * x55 := ⟨_, rfl⟩
  obtain ⟨x136, h136⟩ : ∃ x : ℝ, x = x135 * x70 := ⟨_, rfl⟩
  obtain ⟨x137, h137⟩ : ∃ x : ℝ, x = x136 * (1 / √2 / 4) := ⟨_, rfl⟩
  obtain ⟨x138, h138⟩ : ∃ x : ℝ, x = x134 - x137 := ⟨_, rfl⟩
  obtain ⟨x139, h139⟩ : ∃ x : ℝ, x = x17 * x55 := ⟨_, rfl⟩
  obtain ⟨x140, h140⟩ : ∃ x : ℝ, x = x139 * x70 := ⟨_, rfl⟩
  obtain ⟨x141, h141⟩ : ∃ x : ℝ, x = x140 * (1 / 4) := ⟨_, rfl⟩
  obtain ⟨x142, h142⟩ : ∃ x : ℝ, x = x120 + x125 := ⟨_, rfl⟩
  obtain ⟨x143, h143⟩ : ∃ x : ℝ, x = x131 * -(1) := ⟨_, rfl⟩
  obtain ⟨x144, h144⟩ : ∃ x : ℝ, x = x120 - x125 := ⟨_, rfl⟩
  obtain ⟨x145, h145⟩ : ∃ x : ℝ, x = x138 - x141 := ⟨_, rfl⟩
  obtain ⟨x146, h146⟩ : ∃ x : ℝ, x = x138 + x141 := ⟨_, rfl⟩
  obtain ⟨x147, h147⟩ : ∃ x : ℝ, x = a * a := ⟨_, rfl⟩
  obtain ⟨x148, h148⟩ : ∃ x : ℝ, x = x146 * x147 := ⟨_, rfl⟩
  obtain ⟨x149, h149⟩ : ∃ x : ℝ, x = x113 * x116 := ⟨_, rfl⟩
  obtain ⟨x150, h150⟩ : ∃ x : ℝ, x = x148 * x148 := ⟨_, rfl⟩
  obtain ⟨x151, h151⟩ : ∃ x : ℝ, x = x149 - x150 := ⟨_, rfl⟩
  obtain ⟨x152, h152⟩ : ∃ x : ℝ, x = x92 * x151 := ⟨_, rfl⟩
  obtain ⟨x153, h153⟩ : ∃ x : ℝ, x = x142 * x142 := ⟨_, rfl⟩
  obtain ⟨x154, h154⟩ : ∃ x : ℝ, x = x153 * x116 := ⟨_, rfl⟩
  obtain ⟨x155, h155⟩ : ∃ x : ℝ, x = x131 * x131 := ⟨_, rfl⟩
  obtain ⟨x156, h156⟩ : ∃ x : ℝ, x = x155 * x113 := ⟨_, rfl⟩
  obtain ⟨x157, h157⟩ : ∃ x : ℝ, x = x154 + x156 := ⟨_, rfl⟩
  obtain ⟨x158, h158⟩ : ∃ x : ℝ, x = x142 * x131 := ⟨_, rfl⟩
  obtain ⟨x159, h159⟩ : ∃ x : ℝ, x = x131 * x142 := ⟨_, rfl⟩
  obtain ⟨x160, h160⟩ : ∃ x : ℝ, x = x158 + x159 := ⟨_, rfl⟩
  obtain ⟨x161, h161⟩ : ∃ x : ℝ, x = x160 * x148 := ⟨_, rfl⟩
  obtain ⟨x162, h162⟩ : ∃ x : ℝ, x = x157 - x161 := ⟨_, rfl⟩
  obtain ⟨x163, h163⟩ : ∃ x : ℝ, x = x152 - x162 := ⟨_, rfl⟩
  obtain ⟨x164, h164⟩ : ∃ x : ℝ, x = x101 * x151 := ⟨_, rfl⟩
  obtain ⟨x165, h165⟩ : ∃ x : ℝ, x = x143 * x143 := ⟨_, rfl⟩
  obtain ⟨x166, h166⟩ : ∃ x : ℝ, x = x165 * x116 := ⟨_, rfl⟩
  obtain ⟨x167, h167⟩ : ∃ x : ℝ, x = x144 * x144 := ⟨_, rfl⟩
  obtain ⟨x168, h168⟩ : ∃ x : ℝ, x = x167 * x113 := ⟨_, rfl⟩
  obtain ⟨x169, h169⟩ : ∃ x : ℝ, x = x166 + x168 := ⟨_, rfl⟩
  obtain ⟨x170, h170⟩ : ∃ x : ℝ, x = x143 * x144 := ⟨_, rfl⟩
  obtain ⟨x171, h171⟩ : ∃ x : ℝ, x = x144 * x143 := ⟨_, rfl⟩
  obtain ⟨x172, h172⟩ : ∃ x : ℝ, x = x170 + x171 := ⟨_, rfl⟩
  obtain ⟨x173, h173⟩ : ∃ x : ℝ, x = x172 * x148 := ⟨_, rfl⟩
  obtain ⟨x174, h174⟩ : ∃ x : ℝ, x = x169 - x173 := ⟨_, rfl⟩
  obtain ⟨x175, h175⟩ : ∃ x : ℝ, x = x164 - x174 := ⟨_, rfl⟩
  obtain ⟨x176, h176⟩ : ∃ x : ℝ, x = x145 * x151 := ⟨_, rfl⟩
  obtain ⟨x177, h177⟩ : ∃ x : ℝ, x = x142 * x143 := ⟨_, rfl⟩
  obtain ⟨x178, h178⟩ : ∃ x : ℝ, x = x177 * x116 := ⟨_, rfl⟩
  obtain ⟨x179, h179⟩ : ∃ x : ℝ, x = x131 * x144 := ⟨_, rfl⟩
  obtain ⟨x180, h180⟩ : ∃ x : ℝ, x = x179 * x113 := ⟨_, rfl⟩
  obtain ⟨x181, h181⟩ : ∃ x : ℝ, x = x178 + x180 := ⟨_, rfl⟩
  obtain ⟨x182, h182⟩ : ∃ x : ℝ, x = x142 * x144 := ⟨_, rfl⟩
  obtain ⟨x183, h183⟩ : ∃ x : ℝ, x = x131 * x143 := ⟨_, rfl⟩
  obtain ⟨x184, h184⟩ : ∃ x : ℝ, x = x182 + x183 := ⟨_, rfl⟩
  obtain ⟨x185, h185⟩ : ∃ x : ℝ, x = x184 * x148 := ⟨_, rfl⟩
  obtain ⟨x186, h186⟩ : ∃ x : ℝ, x = x181 - x185 := ⟨_, rfl⟩
  obtain ⟨x187, h187⟩ : ∃ x : ℝ, x = x176 - x186 := ⟨_, rfl⟩
  obtain ⟨x188, h188⟩ : ∃ x : ℝ, x = x163 * x175 := ⟨_, rfl⟩
  obtain ⟨x189, h189⟩ : ∃ x : ℝ, x = x187 * x187 := ⟨_, rfl⟩
  obtain ⟨x190, h190⟩ : ∃ x : ℝ, x = x188 - x189 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : At, A = cAt (Real.arcsin (Real.sin g * (1 / √2))) a y g := ⟨_, rfl⟩
  have a_cg : A.cg = x7 := by rw [hA]; simp only [cAt, vq, h7] <;> ring_nf
  have a_al : A.al = x9 := by rw [hA]; simp only [cAt, vq, h9, h7] <;> ring_nf
  have a_iw : A.iw = x14 := by rw [hA]; simp only [cAt, vq, h14, h12, h11, h10, h7] <;> ring_nf
  have a_c : A.c = x16 := by rw [hA]; simp only [cAt, vq, h16, h15, h14, h12, h11, h10, h7] <;> ring_nf
  have a_S : A.S = x17 := by rw [hA]; simp only [cAt, vq, h17, h14, h12, h11, h10, h8, h7] <;> ring_nf
  have a_s : A.s = x32 := by rw [hA]; simp only [cAt, vq, h32, h31, h30, h29, h28, h27, h26, h25, h24, h23, h22, h21, h20, h19, h18, h13, h12, h11, h10, h9, h8, h7] <;> ring_nf
  have a_q : A.q = x13 := by rw [hA]; simp only [cAt, vq, h13, h12, h11, h10, h7] <;> ring_nf
  have a_r : A.r = a := by rw [hA]; rfl
  have a_saR : A.saR = x50 := by rw [hA]; simp only [cAt, vq, h50, h49, h5, h3] <;> ring_nf
  have a_sdR : A.sdR = x52 := by rw [hA]; simp only [cAt, vq, h52, h51, h6, h4] <;> ring_nf
  have a_ca : A.ca = x35 := by rw [hA]; simp only [cAt, vq, h35, h5, h3] <;> ring_nf
  have a_cd : A.cd = x36 := by rw [hA]; simp only [cAt, vq, h36, h6, h4] <;> ring_nf
  have a_qa : A.qa = x42 := by rw [hA]; simp only [cAt, vq, h42, h41, h40, h39, h38, h37, h5, h3] <;> ring_nf
  have a_qd : A.qd = x48 := by rw [hA]; simp only [cAt, vq, h48, h47, h46, h45, h44, h43, h6, h4] <;> ring_nf
  have a_gaR : A.gaR = x55 := by rw [hA]; simp only [cAt, vq, h55, h54, h53, h50, h49, h42, h41, h40, h39, h38, h37, h5, h3] <;> ring_nf
  have a_gbR : A.gbR = x70 := by rw [hA]; simp only [cAt, vq, h70, h69, h68, h67, h66, h65, h64, h63, h62, h61, h60, h59, h58, h57, h56, h34, h33, h8, h4] <;> ring_nf
  obtain ⟨B, hB⟩ : ∃ B : Bl, B = A.bl3 11 := ⟨_, rfl⟩
  have b_l11 : B.l11 = x92 := by rw [hB]; simp only [At.bl3, At.l11, At.l22, At.mix, At.base, At.e3a, At.e3b, At.e2b, At.ZI, At.ZX3, At.XZ3, At.ZZ3, At.YY, At.ZZ2, At.IX2, At.XX2, At.ZX2, a_cg, a_al, a_iw, a_c, a_S, a_s, a_q, a_r, a_saR, a_sdR, a_ca, a_cd, a_qa, a_qd, a_gaR, a_gbR, h92, h91, h90, h89, h88, h87, h79, h78, h77, h76, h75, h74, h73, h72, h71] <;> ring
  have b_l22 : B.l22 = x101 := by rw [hB]; simp only [At.bl3, At.l11, At.l22, At.mix, At.base, At.e3a, At.e3b, At.e2b, At.ZI, At.ZX3, At.XZ3, At.ZZ3, At.YY, At.ZZ2, At.IX2, At.XX2, At.ZX2, a_cg, a_al, a_iw, a_c, a_S, a_s, a_q, a_r, a_saR, a_sdR, a_ca, a_cd, a_qa, a_qd, a_gaR, a_gbR, h101, h100, h99, h98, h97, h96, h95, h94, h93, h83, h82, h81, h80, h75, h74, h73, h72, h71] <;> ring
  have b_l12 : B.l12 = x145 := by rw [hB]; simp only [At.bl3, At.l11, At.l22, At.mix, At.base, At.e3a, At.e3b, At.e2b, At.ZI, At.ZX3, At.XZ3, At.ZZ3, At.YY, At.ZZ2, At.IX2, At.XX2, At.ZX2, a_cg, a_al, a_iw, a_c, a_S, a_s, a_q, a_r, a_saR, a_sdR, a_ca, a_cd, a_qa, a_qd, a_gaR, a_gbR, h145, h141, h140, h139, h138, h137, h136, h135, h134, h133, h132] <;> ring
  have b_h1 : B.h1 = x113 := by rw [hB]; simp only [At.bl3, At.l11, At.l22, At.mix, At.base, At.e3a, At.e3b, At.e2b, At.ZI, At.ZX3, At.XZ3, At.ZZ3, At.YY, At.ZZ2, At.IX2, At.XX2, At.ZX2, a_cg, a_al, a_iw, a_c, a_S, a_s, a_q, a_r, a_saR, a_sdR, a_ca, a_cd, a_qa, a_qd, a_gaR, a_gbR, h113, h112, h111, h110, h109, h108, h107, h106, h105, h104, h103, h102, h86, h85, h84] <;> ring
  have b_h2 : B.h2 = x116 := by rw [hB]; simp only [At.bl3, At.l11, At.l22, At.mix, At.base, At.e3a, At.e3b, At.e2b, At.ZI, At.ZX3, At.XZ3, At.ZZ3, At.YY, At.ZZ2, At.IX2, At.XX2, At.ZX2, a_cg, a_al, a_iw, a_c, a_S, a_s, a_q, a_r, a_saR, a_sdR, a_ca, a_cd, a_qa, a_qd, a_gaR, a_gbR, h116, h115, h114, h110, h109, h108, h107, h106, h105, h104, h103, h102, h86, h85, h84] <;> ring
  have b_h12 : B.h12 = x148 := by rw [hB]; simp only [At.bl3, At.l11, At.l22, At.mix, At.base, At.e3a, At.e3b, At.e2b, At.ZI, At.ZX3, At.XZ3, At.ZZ3, At.YY, At.ZZ2, At.IX2, At.XX2, At.ZX2, a_cg, a_al, a_iw, a_c, a_S, a_s, a_q, a_r, a_saR, a_sdR, a_ca, a_cd, a_qa, a_qd, a_gaR, a_gbR, h148, h147, h146, h141, h140, h139, h138, h137, h136, h135, h134, h133, h132] <;> ring
  have b_c11 : B.c11 = x142 := by rw [hB]; simp only [At.bl3, At.l11, At.l22, At.mix, At.base, At.e3a, At.e3b, At.e2b, At.ZI, At.ZX3, At.XZ3, At.ZZ3, At.YY, At.ZZ2, At.IX2, At.XX2, At.ZX2, a_cg, a_al, a_iw, a_c, a_S, a_s, a_q, a_r, a_saR, a_sdR, a_ca, a_cd, a_qa, a_qd, a_gaR, a_gbR, h142, h125, h124, h123, h122, h121, h120, h119, h118, h117, h86] <;> ring
  have b_c12 : B.c12 = x131 := by rw [hB]; simp only [At.bl3, At.l11, At.l22, At.mix, At.base, At.e3a, At.e3b, At.e2b, At.ZI, At.ZX3, At.XZ3, At.ZZ3, At.YY, At.ZZ2, At.IX2, At.XX2, At.ZX2, a_cg, a_al, a_iw, a_c, a_S, a_s, a_q, a_r, a_saR, a_sdR, a_ca, a_cd, a_qa, a_qd, a_gaR, a_gbR, h131, h130, h129, h128, h127, h126] <;> ring
  have b_c21 : B.c21 = x143 := by rw [hB]; simp only [At.bl3, At.l11, At.l22, At.mix, At.base, At.e3a, At.e3b, At.e2b, At.ZI, At.ZX3, At.XZ3, At.ZZ3, At.YY, At.ZZ2, At.IX2, At.XX2, At.ZX2, a_cg, a_al, a_iw, a_c, a_S, a_s, a_q, a_r, a_saR, a_sdR, a_ca, a_cd, a_qa, a_qd, a_gaR, a_gbR, h143, h131, h130, h129, h128, h127, h126] <;> ring
  have b_c22 : B.c22 = x144 := by rw [hB]; simp only [At.bl3, At.l11, At.l22, At.mix, At.base, At.e3a, At.e3b, At.e2b, At.ZI, At.ZX3, At.XZ3, At.ZZ3, At.YY, At.ZZ2, At.IX2, At.XX2, At.ZX2, a_cg, a_al, a_iw, a_c, a_S, a_s, a_q, a_r, a_saR, a_sdR, a_ca, a_cd, a_qa, a_qd, a_gaR, a_gbR, h144, h125, h124, h123, h122, h121, h120, h119, h118, h117, h86] <;> ring
  have b_dH : B.dH = x151 := by simp only [Bl.dH, b_l11, b_l22, b_l12, b_h1, b_h2, b_h12, b_c11, b_c12, b_c21, b_c22, h151, h150, h149] <;> ring
  have b_E11 : B.E11 = x163 := by simp only [Bl.E11, b_l11, b_l22, b_l12, b_h1, b_h2, b_h12, b_c11, b_c12, b_c21, b_c22, b_dH, h163, h162, h161, h160, h159, h158, h157, h156, h155, h154, h153, h152] <;> ring
  have b_E22 : B.E22 = x175 := by simp only [Bl.E22, b_l11, b_l22, b_l12, b_h1, b_h2, b_h12, b_c11, b_c12, b_c21, b_c22, b_dH, b_E11, h175, h174, h173, h172, h171, h170, h169, h168, h167, h166, h165, h164] <;> ring
  have b_E12 : B.E12 = x187 := by simp only [Bl.E12, b_l11, b_l22, b_l12, b_h1, b_h2, b_h12, b_c11, b_c12, b_c21, b_c22, b_dH, b_E11, b_E22, h187, h186, h185, h184, h183, h182, h181, h180, h179, h178, h177, h176] <;> ring
  have b_dE : B.dE = x190 := by simp only [Bl.dE, b_E11, b_E22, b_E12, h190, h189, h188] <;> ring
  have e : (bl3 a y g).dE = x190 := by rw [← b_dE, hB, hA]; rfl
  rw [e]; unfold progC3dE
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
  refine .cons (.mul' rfl rfl h43) ?_
  refine .cons (.scale' (r := (1 / 2)) (by norm_num) rfl h44) ?_
  refine .cons (.sinc' rfl h45) ?_
  refine .cons (.mul' rfl rfl h46) ?_
  refine .cons (.mul' rfl rfl h47) ?_
  refine .cons (.scale' (r := (1 / 2)) (by norm_num) rfl h48) ?_
  refine .cons (.sinc' rfl h49) ?_
  refine .cons (.mul' rfl rfl h50) ?_
  refine .cons (.sinc' rfl h51) ?_
  refine .cons (.mul' rfl rfl h52) ?_
  refine .cons (.mul' rfl rfl h53) ?_
  refine .cons (.sub' rfl rfl h54) ?_
  refine .cons (.scale' (r := (1 + √2)) cK2 rfl h55) ?_
  refine .cons (.scale' (r := (π / 4)) cpi4 rfl h56) ?_
  refine .cons (.inv' rfl h57) ?_
  refine .cons (.mul' rfl rfl h58) ?_
  refine .cons (.mul' rfl rfl h59) ?_
  refine .cons (.sinc' rfl h60) ?_
  refine .cons (.mul' rfl rfl h61) ?_
  refine .cons (.mul' rfl rfl h62) ?_
  refine .cons (.scale' (r := (1 / 2)) (by norm_num) rfl h63) ?_
  refine .cons (.sinc' rfl h64) ?_
  refine .cons (.mul' rfl rfl h65) ?_
  refine .cons (.mul' rfl rfl h66) ?_
  refine .cons (.scale' (r := (1 / 2)) (by norm_num) rfl h67) ?_
  refine .cons (.mul' rfl rfl h68) ?_
  refine .cons (.sub' rfl rfl h69) ?_
  refine .cons (.scale' (r := (1 + √2)) cK2 rfl h70) ?_
  refine .cons (.add' rfl rfl h71) ?_
  refine .cons (.mul' rfl rfl h72) ?_
  refine .cons (.mul' rfl rfl h73) ?_
  refine .cons (.mul' rfl rfl h74) ?_
  refine .cons (.sub' rfl rfl h75) ?_
  refine .cons (.mul' rfl rfl h76) ?_
  refine .cons (.scale' (r := (2)) (by norm_num) rfl h77) ?_
  refine .cons (.add' rfl rfl h78) ?_
  refine .cons (.mul' rfl rfl h79) ?_
  refine .cons (.scale' (r := (2)) (by norm_num) rfl h80) ?_
  refine .cons (.mul' rfl rfl h81) ?_
  refine .cons (.sub' rfl rfl h82) ?_
  refine .cons (.mul' rfl rfl h83) ?_
  refine .cons (.mul' rfl rfl h84) ?_
  refine .cons (.addc' (r := (3 / 4)) (by norm_num) rfl h85) ?_
  refine .cons (.scale' (r := (1 / √2 / 4)) (ci4.trans (by norm_num)) rfl h86) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h87) ?_
  refine .cons (.addc' (r := (1)) (by norm_num) rfl h88) ?_
  refine .cons (.scale' (r := (1 / √2)) cr0 rfl h89) ?_
  refine .cons (.add' rfl rfl h90) ?_
  refine .cons (.scale' (r := (11 / 4)) (by norm_num) rfl h91) ?_
  refine .cons (.add' rfl rfl h92) ?_
  refine .cons (.mul' rfl rfl h93) ?_
  refine .cons (.scale' (r := (4)) (by norm_num) rfl h94) ?_
  refine .cons (.scale' (r := (1 / 4)) (by norm_num) rfl h95) ?_
  refine .cons (.sub' rfl rfl h96) ?_
  refine .cons (.mul' rfl rfl h97) ?_
  refine .cons (.scale' (r := (1 / 2)) (by norm_num) rfl h98) ?_
  refine .cons (.sub' rfl rfl h99) ?_
  refine .cons (.scale' (r := (11)) (by norm_num) rfl h100) ?_
  refine .cons (.add' rfl rfl h101) ?_
  refine .cons (.scale' (r := (1 / 4)) (by norm_num) rfl h102) ?_
  refine .cons (.mul' rfl rfl h103) ?_
  refine .cons (.mul' rfl rfl h104) ?_
  refine .cons (.scale' (r := (2)) (by norm_num) rfl h105) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h106) ?_
  refine .cons (.addc' (r := (1 / √2 / 4)) (ci4.trans (by norm_num)) rfl h107) ?_
  refine .cons (.mul' rfl rfl h108) ?_
  refine .cons (.mul' rfl rfl h109) ?_
  refine .cons (.sub' rfl rfl h110) ?_
  refine .cons (.sub' rfl rfl h111) ?_
  refine .cons (.add' rfl rfl h112) ?_
  refine .cons (.sub' rfl rfl h113) ?_
  refine .cons (.add' rfl rfl h114) ?_
  refine .cons (.sub' rfl rfl h115) ?_
  refine .cons (.sub' rfl rfl h116) ?_
  refine .cons (.mul' rfl rfl h117) ?_
  refine .cons (.mul' rfl rfl h118) ?_
  refine .cons (.mul' rfl rfl h119) ?_
  refine .cons (.sub' rfl rfl h120) ?_
  refine .cons (.scale' (r := (1 / √2 / 4)) (ci4.trans (by norm_num)) rfl h121) ?_
  refine .cons (.mul' rfl rfl h122) ?_
  refine .cons (.mul' rfl rfl h123) ?_
  refine .cons (.scale' (r := (2)) (by norm_num) rfl h124) ?_
  refine .cons (.sub' rfl rfl h125) ?_
  refine .cons (.mul' rfl rfl h126) ?_
  refine .cons (.scale' (r := (1 / √2 / 4)) (ci4.trans (by norm_num)) rfl h127) ?_
  refine .cons (.mul' rfl rfl h128) ?_
  refine .cons (.mul' rfl rfl h129) ?_
  refine .cons (.scale' (r := (2)) (by norm_num) rfl h130) ?_
  refine .cons (.sub' rfl rfl h131) ?_
  refine .cons (.mul' rfl rfl h132) ?_
  refine .cons (.mul' rfl rfl h133) ?_
  refine .cons (.scale' (r := (2)) (by norm_num) rfl h134) ?_
  refine .cons (.mul' rfl rfl h135) ?_
  refine .cons (.mul' rfl rfl h136) ?_
  refine .cons (.scale' (r := (1 / √2 / 4)) (ci4.trans (by norm_num)) rfl h137) ?_
  refine .cons (.sub' rfl rfl h138) ?_
  refine .cons (.mul' rfl rfl h139) ?_
  refine .cons (.mul' rfl rfl h140) ?_
  refine .cons (.scale' (r := (1 / 4)) (by norm_num) rfl h141) ?_
  refine .cons (.add' rfl rfl h142) ?_
  refine .cons (.scale' (r := (1)) (by norm_num) rfl h143) ?_
  refine .cons (.sub' rfl rfl h144) ?_
  refine .cons (.sub' rfl rfl h145) ?_
  refine .cons (.add' rfl rfl h146) ?_
  refine .cons (.mul' rfl rfl h147) ?_
  refine .cons (.mul' rfl rfl h148) ?_
  refine .cons (.mul' rfl rfl h149) ?_
  refine .cons (.mul' rfl rfl h150) ?_
  refine .cons (.sub' rfl rfl h151) ?_
  refine .cons (.mul' rfl rfl h152) ?_
  refine .cons (.mul' rfl rfl h153) ?_
  refine .cons (.mul' rfl rfl h154) ?_
  refine .cons (.mul' rfl rfl h155) ?_
  refine .cons (.mul' rfl rfl h156) ?_
  refine .cons (.add' rfl rfl h157) ?_
  refine .cons (.mul' rfl rfl h158) ?_
  refine .cons (.mul' rfl rfl h159) ?_
  refine .cons (.add' rfl rfl h160) ?_
  refine .cons (.mul' rfl rfl h161) ?_
  refine .cons (.sub' rfl rfl h162) ?_
  refine .cons (.sub' rfl rfl h163) ?_
  refine .cons (.mul' rfl rfl h164) ?_
  refine .cons (.mul' rfl rfl h165) ?_
  refine .cons (.mul' rfl rfl h166) ?_
  refine .cons (.mul' rfl rfl h167) ?_
  refine .cons (.mul' rfl rfl h168) ?_
  refine .cons (.add' rfl rfl h169) ?_
  refine .cons (.mul' rfl rfl h170) ?_
  refine .cons (.mul' rfl rfl h171) ?_
  refine .cons (.add' rfl rfl h172) ?_
  refine .cons (.mul' rfl rfl h173) ?_
  refine .cons (.sub' rfl rfl h174) ?_
  refine .cons (.sub' rfl rfl h175) ?_
  refine .cons (.mul' rfl rfl h176) ?_
  refine .cons (.mul' rfl rfl h177) ?_
  refine .cons (.mul' rfl rfl h178) ?_
  refine .cons (.mul' rfl rfl h179) ?_
  refine .cons (.mul' rfl rfl h180) ?_
  refine .cons (.add' rfl rfl h181) ?_
  refine .cons (.mul' rfl rfl h182) ?_
  refine .cons (.mul' rfl rfl h183) ?_
  refine .cons (.add' rfl rfl h184) ?_
  refine .cons (.mul' rfl rfl h185) ?_
  refine .cons (.sub' rfl rfl h186) ?_
  refine .cons (.sub' rfl rfl h187) ?_
  refine .cons (.mul' rfl rfl h188) ?_
  refine .cons (.mul' rfl rfl h189) ?_
  refine .cons (.sub' rfl rfl h190) ?_
  exact .nil
end TCHSH
#print axioms TCHSH.runC3dE
