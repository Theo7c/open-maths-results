import Mathlib
/-! Rational polynomial certificates for the sector of angle `32/27` (`t = r²`). Found numerically; the
kernel checks the identities. -/
namespace Neumann

/-- Riccati function for the odd modes: approximates `r ψ'/ψ`, `ψ = J_ν(kr)`. -/
noncomputable def qo (t : ℝ) : ℝ := (5301/2000) + (-1238/625)*t^1 + (-4039/10000)*t^2 + (-269/1250)*t^3 + (569/10000)*t^4 + (-63/625)*t^5
noncomputable def qo' (t : ℝ) : ℝ := (-1238/625) + (-4039/5000)*t^1 + (-807/1250)*t^2 + (569/2500)*t^3 + (-63/125)*t^4
lemma qo_deriv (t : ℝ) : HasDerivAt qo (qo' t) t := by
  unfold qo qo'
  refine HasDerivAt.congr_deriv (by
    repeat' first | exact hasDerivAt_const _ _ | exact hasDerivAt_pow _ _ | apply HasDerivAt.fun_add | apply HasDerivAt.const_mul) ?_
  norm_num; ring
lemma qo_one : 0 ≤ qo 1 := by norm_num [qo]
lemma qo_cert {t : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) :
    2*t*qo' t + qo t^2 + 361/25*t ≤ 3513/500 := by
  obtain ⟨s, hs⟩ : ∃ s, s = 1 - t := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by linarith
  have h : 0 ≤ (3399/4000000)*(t^0*s^10) + (303183/10000000)*(t^1*s^9) + (6773121/100000000)*(t^2*s^8) + (4803073/12500000)*(t^3*s^7) + (138903827/100000000)*(t^4*s^6) + (102298161/50000000)*(t^5*s^5) + (26872871/20000000)*(t^6*s^4) + (13458677/25000000)*(t^7*s^3) + (35652497/100000000)*(t^8*s^2) + (8811453/50000000)*(t^9*s^1) + (715511/100000000)*(t^10*s^0) := by positivity
  have e : 3513/500 - (2*t*qo' t + qo t^2 + 361/25*t) = (3399/4000000)*(t^0*s^10) + (303183/10000000)*(t^1*s^9) + (6773121/100000000)*(t^2*s^8) + (4803073/12500000)*(t^3*s^7) + (138903827/100000000)*(t^4*s^6) + (102298161/50000000)*(t^5*s^5) + (26872871/20000000)*(t^6*s^4) + (13458677/25000000)*(t^7*s^3) + (35652497/100000000)*(t^8*s^2) + (8811453/50000000)*(t^9*s^1) + (715511/100000000)*(t^10*s^0) := by
    subst hs; unfold qo qo'; ring
  linarith

/-- `ψ(t) = t p(t)` approximates `r J₁(kr)`. -/
noncomputable def pp (t : ℝ) : ℝ := (1) + (-183/100)*t^1 + (11163/10000)*t^2 + (-42559/125000)*t^3 + (31153/500000)*t^4 + (-7601/1000000)*t^5
noncomputable def psi (t : ℝ) : ℝ := (1)*t^1 + (-183/100)*t^2 + (11163/10000)*t^3 + (-42559/125000)*t^4 + (31153/500000)*t^5 + (-7601/1000000)*t^6
noncomputable def psi1 (t : ℝ) : ℝ := (1) + (-183/50)*t^1 + (33489/10000)*t^2 + (-42559/31250)*t^3 + (31153/100000)*t^4 + (-22803/500000)*t^5
noncomputable def psi2 (t : ℝ) : ℝ := (-183/50) + (33489/5000)*t^1 + (-127677/31250)*t^2 + (31153/25000)*t^3 + (-22803/100000)*t^4
lemma psi_pp (t : ℝ) : psi t = t * pp t := by unfold psi pp; ring
lemma psi_deriv (t : ℝ) : HasDerivAt psi (psi1 t) t := by
  unfold psi psi1
  refine HasDerivAt.congr_deriv (by
    repeat' first | exact hasDerivAt_const _ _ | exact hasDerivAt_pow _ _ | apply HasDerivAt.fun_add | apply HasDerivAt.const_mul) ?_
  norm_num; ring
lemma psi1_deriv (t : ℝ) : HasDerivAt psi1 (psi2 t) t := by
  unfold psi1 psi2
  refine HasDerivAt.congr_deriv (by
    repeat' first | exact hasDerivAt_const _ _ | exact hasDerivAt_pow _ _ | apply HasDerivAt.fun_add | apply HasDerivAt.const_mul) ?_
  norm_num; ring
lemma pp_pos {t : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) : 0 < pp t := by
  obtain ⟨s, hs⟩ : ∃ s, s = 1 - t := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by linarith
  have h : 0 ≤ (9999/10000)*(t^0*s^5) + (6339/2000)*(t^1*s^4) + (37953/10000)*(t^2*s^3) + (506857/250000)*(t^3*s^2) + (204881/500000)*(t^4*s^1) + (433/1000000)*(t^5*s^0) := by positivity
  have e : pp t - 1/10000 = (9999/10000)*(t^0*s^5) + (6339/2000)*(t^1*s^4) + (37953/10000)*(t^2*s^3) + (506857/250000)*(t^3*s^2) + (204881/500000)*(t^4*s^1) + (433/1000000)*(t^5*s^0) := by
    subst hs; unfold pp; ring
  linarith
lemma psi_cert {t : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) : 4*t*psi2 t + 73/5*psi t ≤ 0 := by
  obtain ⟨s, hs⟩ : ∃ s, s = 1 - t := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by linarith
  have h : 0 ≤ (1/25)*(t^1*s^5) + (317/2500)*(t^2*s^4) + (37969/250000)*(t^3*s^3) + (101549/1250000)*(t^4*s^2) + (41257/2500000)*(t^5*s^1) + (556571/5000000)*(t^6*s^0) := by positivity
  have e : -(4*t*psi2 t + 73/5*psi t) = (1/25)*(t^1*s^5) + (317/2500)*(t^2*s^4) + (37969/250000)*(t^3*s^3) + (101549/1250000)*(t^4*s^2) + (41257/2500000)*(t^5*s^1) + (556571/5000000)*(t^6*s^0) := by
    subst hs; unfold psi psi2; ring
  linarith

/-- Approximate minimiser of the radial functional. -/
noncomputable def U (r : ℝ) : ℝ := (-1489483/280000) + (27/16)*r^1 + (87491/5000)*r^2 + (697/1000)*r^3 + (-266109/10000)*r^4 + (162717/10000)*r^5 + (-24483/10000)*r^6
noncomputable def U1 (r : ℝ) : ℝ := (27/16) + (87491/2500)*r^1 + (2091/1000)*r^2 + (-266109/2500)*r^3 + (162717/2000)*r^4 + (-73449/5000)*r^5
noncomputable def U2 (r : ℝ) : ℝ := (87491/2500) + (2091/500)*r^1 + (-798327/2500)*r^2 + (162717/500)*r^3 + (-73449/1000)*r^4
noncomputable def rho (r : ℝ) : ℝ := (-989039/560000) + (122967/4000)*r^1 + (-344101/2000)*r^2 + (416899/1000)*r^3 + (-9479937/20000)*r^4 + (4718793/20000)*r^5 + (-710007/20000)*r^6
lemma U_deriv (r : ℝ) : HasDerivAt U (U1 r) r := by
  unfold U U1
  refine HasDerivAt.congr_deriv (by
    repeat' first | exact hasDerivAt_const _ _ | exact hasDerivAt_pow _ _ | exact hasDerivAt_id' _ | apply HasDerivAt.fun_add | apply HasDerivAt.const_mul) ?_
  norm_num; ring
lemma U1_deriv (r : ℝ) : HasDerivAt U1 (U2 r) r := by
  unfold U1 U2
  refine HasDerivAt.congr_deriv (by
    repeat' first | exact hasDerivAt_const _ _ | exact hasDerivAt_pow _ _ | exact hasDerivAt_id' _ | apply HasDerivAt.fun_add | apply HasDerivAt.const_mul) ?_
  norm_num; ring
lemma U_ode (r : ℝ) : U1 r + r * U2 r + 29/2*(r * U r) - 27/16 = r * ((-43/8) + rho r) := by
  unfold U U1 U2 rho; ring
lemma U1_one : U1 1 = -1 := by norm_num [U1]

/-- Polynomials as coefficient lists, to integrate them. -/
noncomputable def ev : List ℝ → ℝ → ℝ
  | [], _ => 0
  | a :: l, x => a + x * ev l x
noncomputable def mom : ℕ → List ℝ → ℝ
  | _, [] => 0
  | k, a :: l => a / (k+1) + mom (k+1) l
lemma ev_cont : ∀ l, Continuous (ev l)
  | [] => continuous_const
  | a :: l => continuous_const.add (continuous_id.mul (ev_cont l))
lemma int_ev' : ∀ (l : List ℝ) (k : ℕ), ∫ x in (0:ℝ)..1, x^k * ev l x = mom k l
  | [], k => by simp [ev, mom]
  | a :: l, k => by
    have h := int_ev' l (k+1)
    have c := ev_cont l
    have e : ∀ x : ℝ, x^k * ev (a::l) x = a * x^k + x^(k+1) * ev l x := fun x => by simp only [ev]; ring
    simp_rw [e]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), h, intervalIntegral.integral_const_mul, integral_pow]
    simp [mom]; ring
lemma int_ev (l : List ℝ) : ∫ x in (0:ℝ)..1, ev l x = mom 0 l := by simpa using int_ev' l 0

lemma U_mean : ∫ r in (0:ℝ)..1, r * U r = 0 := by
  have e : ∀ r, r * U r = ev [(0), (-1489483/280000), (27/16), (87491/5000), (697/1000), (-266109/10000), (162717/10000), (-24483/10000)] r := fun r => by
    simp only [ev, U]; ring
  simp_rw [e]; rw [int_ev]; norm_num [mom]
noncomputable def G0 : ℝ := (7329/10000)
lemma U_value : -G0 ≤ (∫ r in (0:ℝ)..1, (r * U1 r^2 - 29/2*(r*U r^2) + 27/8*U r - 10*(r*rho r^2))) + 2*U 1 := by
  have e : ∀ r, r * U1 r^2 - 29/2*(r*U r^2) + 27/8*U r - 10*(r*rho r^2) =
      ev [(-40216041/2240000), (-33944840914493/78400000000), (85309373619/56000000), (-4072454493161/350000000), (33448021783933/280000000), (-818686662958123/1400000000), (2440154971633027/1400000000), (-4889400153413317/1400000000), (29755580334579/6250000), (-216787767492651/50000000), (31786382078259/12500000), (-89872900740567/100000000), (8433705258387/50000000), (-1268966400813/100000000)] r := fun r => by
    simp only [ev, U, U1, rho]; ring
  simp_rw [e]; rw [int_ev]; norm_num [mom, U, G0]
/-- The numbers fit: this is `F(29/2) > 0`. -/
lemma final_num : (29/2:ℝ) * (32/27*G0 + 32/81*((206639681/286745112))) ≤ (86/27)^2/(16/27) := by norm_num [G0]

end Neumann
