import TCHSH.Jet
/-! Single steps of programs with fixed constants. -/
noncomputable section
namespace TCHSH
open Eval
section
variable {env : List ℝ} {i j h : ℕ} {X Y V r : ℝ} {n : Bool} {m d : ℕ}
theorem SemC.add' (h1 : env[i]? = some X) (h2 : env[j]? = some Y) (e : V = X + Y) : SemC env (.add i j, r) V := e ▸ .add h1 h2
theorem SemC.sub' (h1 : env[i]? = some X) (h2 : env[j]? = some Y) (e : V = X - Y) : SemC env (.sub i j, r) V := e ▸ .sub h1 h2
theorem SemC.mul' (h1 : env[i]? = some X) (h2 : env[j]? = some Y) (e : V = X * Y) : SemC env (.mul i j, r) V := e ▸ .mul h1 h2
theorem SemC.scale' (hr : |r * 2 ^ 60 - m| ≤ (d : ℝ)) (h1 : env[i]? = some X) (e : V = X * sg n r) : SemC env (.scale i n m d, r) V := e ▸ .scale hr h1
theorem SemC.addc' (hr : |r * 2 ^ 60 - m| ≤ (d : ℝ)) (h1 : env[i]? = some X) (e : V = X + sg n r) : SemC env (.addc i n m d, r) V := e ▸ .addc hr h1
theorem SemC.sin' (h1 : env[i]? = some X) (e : V = Real.sin X) : SemC env (.sin i, r) V := e ▸ .sin h1
theorem SemC.cos' (h1 : env[i]? = some X) (e : V = Real.cos X) : SemC env (.cos i, r) V := e ▸ .cos h1
theorem SemC.sinc' (h1 : env[i]? = some X) (e : V = Real.sinc X) : SemC env (.sinc i, r) V := e ▸ .sinc h1
theorem SemC.inv' (h1 : env[i]? = some X) (e : V = X⁻¹) : SemC env (.inv i, r) V := e ▸ .inv h1
theorem SemC.sqrt' (h1 : env[i]? = some X) (e : V = √X) : SemC env (.sqrt i h, r) V := e ▸ .sqrt h1
theorem SemC.asin' (h1 : env[i]? = some X) (e : V = Real.arcsin X) : SemC env (.asin i h, r) V := e ▸ .asin h1
end
end TCHSH
