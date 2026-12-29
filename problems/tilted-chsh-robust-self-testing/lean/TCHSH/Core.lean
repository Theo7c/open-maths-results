import TCHSH.Det
import TCHSH.Funcs3
/-! The bounded formula in terms of angles, and the constants of the programs. -/
open Real
noncomputable section
namespace TCHSH
open Eval

def coreV (ca sa s2a c2a cb sb ga gb cg sn first : ℝ) (L : Bool) : ℝ :=
  let al := cg * 2
  let w := √(cg ^ 2 + 1)
  let q := w * (2 * √2)
  let c := cg * w⁻¹ * √2
  let S := sn * w⁻¹
  let br := q * 3 - sn * 2 - cg * (2 * √2)
  let qp := q + al + 2
  let x := if L then 1 else gb
  let z := if L then gb else 1
  let kXI := c * (1 / √2) / 4
  let kZI := c * (1 / √2) * ga / 4
  let kIX := c * x / 4
  let kXX := (1 / √2) * x / 4
  let kZX := (1 / √2) * ga * x / 4
  let kXZ := S * (1 / √2) * z / 4
  let kZZ := -(S * (1 / √2) * ga * z / 4)
  let kYY := S * ga * gb / 4
  coreF (matM al q ca sa cb sb) (matG kXI kZI kIX kXX kZX kXZ kZZ kYY) (qp * br * ((cg + 1) / 2) ^ 2 * (q * 16)⁻¹) first
    (linF al q ca sa s2a c2a cb sb kXI kZI kIX kXX kZX kXZ kZZ kYY) (q * 16 * (1 - cg) ^ 2 * (qp * br)⁻¹)

theorem coreV_eq {ca sa s2a c2a cb sb ga gb cg sn first : ℝ} {L : Bool} {al w q c S br qp S0 sig kXI kZI kIX kXX kZX kXZ kZZ kYY : ℝ}
    (h1 : al = cg * 2) (h2 : w = √(cg ^ 2 + 1)) (h3 : q = w * (2 * √2)) (h4 : c = cg * w⁻¹ * √2) (h5 : S = sn * w⁻¹)
    (h6 : br = q * 3 - sn * 2 - cg * (2 * √2)) (h7 : qp = q + al + 2) (h8 : S0 = qp * br * ((cg + 1) / 2) ^ 2 * (q * 16)⁻¹)
    (h9 : sig = q * 16 * (1 - cg) ^ 2 * (qp * br)⁻¹)
    (k1 : kXI = c * (1 / √2) / 4) (k2 : kZI = c * (1 / √2) * ga / 4) (k3 : kIX = c * (if L then 1 else gb) / 4)
    (k4 : kXX = (1 / √2) * (if L then 1 else gb) / 4) (k5 : kZX = (1 / √2) * ga * (if L then 1 else gb) / 4)
    (k6 : kXZ = S * (1 / √2) * (if L then gb else 1) / 4) (k7 : kZZ = -(S * (1 / √2) * ga * (if L then gb else 1) / 4))
    (k8 : kYY = S * ga * gb / 4) :
    coreV ca sa s2a c2a cb sb ga gb cg sn first L = coreF (matM al q ca sa cb sb) (matG kXI kZI kIX kXX kZX kXZ kZZ kYY) S0 first
      (linF al q ca sa s2a c2a cb sb kXI kZI kIX kXX kZX kXZ kZZ kYY) sig := by
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 k1 k2 k3 k4 k5 k6 k7 k8; rfl

section
variable {env : List ℝ} {i j h : ℕ} {X Y V r : ℝ} {n : Bool} {m d : ℕ}
theorem Sem.add' (h1 : env[i]? = some X) (h2 : env[j]? = some Y) (e : V = X + Y) : Sem env (.add i j) V := e ▸ .add h1 h2
theorem Sem.sub' (h1 : env[i]? = some X) (h2 : env[j]? = some Y) (e : V = X - Y) : Sem env (.sub i j) V := e ▸ .sub h1 h2
theorem Sem.mul' (h1 : env[i]? = some X) (h2 : env[j]? = some Y) (e : V = X * Y) : Sem env (.mul i j) V := e ▸ .mul h1 h2
theorem Sem.scale' (hr : |r * 2 ^ 60 - m| ≤ (d : ℝ)) (h1 : env[i]? = some X) (e : V = X * sg n r) : Sem env (.scale i n m d) V := e ▸ .scale r hr h1
theorem Sem.addc' (hr : |r * 2 ^ 60 - m| ≤ (d : ℝ)) (h1 : env[i]? = some X) (e : V = X + sg n r) : Sem env (.addc i n m d) V := e ▸ .addc r hr h1
theorem Sem.sin' (h1 : env[i]? = some X) (e : V = Real.sin X) : Sem env (.sin i) V := e ▸ .sin h1
theorem Sem.cos' (h1 : env[i]? = some X) (e : V = Real.cos X) : Sem env (.cos i) V := e ▸ .cos h1
theorem Sem.sinc' (h1 : env[i]? = some X) (e : V = Real.sinc X) : Sem env (.sinc i) V := e ▸ .sinc h1
theorem Sem.inv' (h1 : env[i]? = some X) (e : V = X⁻¹) : Sem env (.inv i) V := e ▸ .inv h1
theorem Sem.sqrt' (h1 : env[i]? = some X) (e : V = √X) : Sem env (.sqrt i h) V := e ▸ .sqrt h1
theorem Sem.asin' (h1 : env[i]? = some X) (e : V = Real.arcsin X) : Sem env (.asin i h) V := e ▸ .asin h1
end

theorem sqrt2_lo : 1.414213562373095048801 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
theorem sqrt2_hi : √2 < 1.414213562373095048802 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
theorem half2 : 1 / √2 = √2 / 2 := by rw [div_eq_div_iff (by positivity) (by norm_num)]; nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
theorem cr0 : |(1 / √2) * 2 ^ 60 - ((815238614083298816 : ℕ) : ℝ)| ≤ ((1152 : ℕ) : ℝ) := by
  rw [half2, abs_le]; push_cast; constructor <;> nlinarith [sqrt2_lo, sqrt2_hi]
theorem cK2 : |(1 + √2) * 2 ^ 60 - ((2783398732773444864 : ℕ) : ℝ)| ≤ ((1792 : ℕ) : ℝ) := by
  rw [abs_le]; push_cast; constructor <;> nlinarith [sqrt2_lo, sqrt2_hi]
theorem cr2 : |√2 * 2 ^ 60 - ((1630477228166597888 : ℕ) : ℝ)| ≤ ((768 : ℕ) : ℝ) := by
  rw [abs_le]; push_cast; constructor <;> nlinarith [sqrt2_lo, sqrt2_hi]
theorem c2r2 : |(2 * √2) * 2 ^ 60 - ((3260954456333195776 : ℕ) : ℝ)| ≤ ((3072 : ℕ) : ℝ) := by
  rw [abs_le]; push_cast; constructor <;> nlinarith [sqrt2_lo, sqrt2_hi]
theorem ci4 : |(1 / √2 / 4) * 2 ^ 60 - ((203809653520824704 : ℕ) : ℝ)| ≤ ((288 : ℕ) : ℝ) := by
  rw [half2, abs_le]; push_cast; constructor <;> nlinarith [sqrt2_lo, sqrt2_hi]
theorem cpi4 : |(π / 4) * 2 ^ 60 - ((905502432259640384 : ℕ) : ℝ)| ≤ ((448 : ℕ) : ℝ) := by
  rw [abs_le]; push_cast; constructor <;> nlinarith [Real.pi_gt_d20, Real.pi_lt_d20]
theorem cpi2 : |(π / 2) * 2 ^ 60 - ((1811004864519280768 : ℕ) : ℝ)| ≤ ((896 : ℕ) : ℝ) := by
  rw [abs_le]; push_cast; constructor <;> nlinarith [Real.pi_gt_d20, Real.pi_lt_d20]
end TCHSH
