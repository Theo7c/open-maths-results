import B301RateHalf
open Filter OMA.S_mo_485413_large_power

theorem rate_half (d : ℕ) (hd : 1 ≤ d) :
    limsup (fun s : ℕ => failProb d s) atTop ≤
      ENNReal.ofReal (4700000 * (1 + Real.log d) * (d : ℝ) ^ (-(1/2) : ℝ)) :=
  B301Rate.failProb_limsup_rate_half d hd

#check @B301Rate.failProb_limsup_rate_half
#check @B301Rate.failProb_limsup_rate_third
#print OMA.S_mo_485413_large_power.failProb
#print axioms rate_half
#print axioms B301Rate.failProb_limsup_rate_third
