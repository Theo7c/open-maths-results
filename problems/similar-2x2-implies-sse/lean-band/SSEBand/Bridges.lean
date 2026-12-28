import SSEBand.Basic

/-!
The two bridges of section 4 of the note: `neg` (4.1, one negative diagonal entry, three moves) and
`fam` (4.2, the ten-step family), with `thmF` (Theorem F).
-/

namespace SSEBand

/-- Section 4.1: with `W = [[α, β], [γ, η]]`, `T = [[-n, B], [Q, H]]`, the products `T W` and `W T`. -/
theorem neg (α β γ η n B Q H : ℤ) (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hη : 0 ≤ η)
    (hW : α*η - β*γ = 1) (hn : 0 ≤ n) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (h1 : 0 ≤ -n*α+B*γ) (h2 : 0 ≤ -n*β+B*η) (h3 : 0 ≤ α*(-n)+β*Q) :
    SS ⟨-n*α+B*γ, -n*β+B*η, Q*α+H*γ, Q*β+H*η⟩ ⟨α*(-n)+β*Q, α*B+β*H, γ*(-n)+η*Q, γ*B+η*H⟩ := by
  obtain ⟨j, hj0, hj1⟩ : ∃ j : ℤ, 0 ≤ j*β - n*α ∧ j*β - n*α < β := by
    refine ⟨-((-(n*α)) / β), ?_, ?_⟩
    · have := Int.ediv_mul_le (-(n*α)) hβ.ne'
      linarith
    · have := Int.lt_ediv_add_one_mul_self (-(n*α)) hβ
      linarith
  have hnα := mul_nonneg hn hα
  have hj : 0 ≤ j := by
    by_contra h
    have : j*β ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hβ.le
    rcases eq_or_lt_of_le hnα with h0 | h0
    · have : j*β ≤ -1*β := mul_le_mul_of_nonneg_right (by omega) hβ.le
      linarith
    · linarith
  have hr2 : 0 ≤ j*η - n*γ := by
    have e : β*(j*η - n*γ) = η*(j*β-n*α) + n := by linear_combination n*hW
    have : 0 ≤ β*(j*η - n*γ) := by rw [e]; positivity
    exact nonneg_of_mul_nonneg_right this hβ
  have hjQ : 0 ≤ Q - j := by
    by_contra h
    have : (Q - j)*β ≤ -1*β := mul_le_mul_of_nonneg_right (by omega) hβ.le
    linarith
  have hr3 : 0 ≤ j*(-n*β+B*η) - n*(-n*α+B*γ) := by
    have e : β*(j*(-n*β+B*η) - n*(-n*α+B*γ)) = (j*β-n*α)*(-n*β+B*η) + B*n := by
      linear_combination B*n*hW
    have : 0 ≤ β*(j*(-n*β+B*η) - n*(-n*α+B*γ)) := by rw [e]; positivity
    exact nonneg_of_mul_nonneg_right this hβ
  have p1 := mul_nonneg hjQ hα
  have p2 := mul_nonneg hjQ hβ.le
  have p3 := mul_nonneg hH hγ
  have p4 := mul_nonneg hH hη
  have p5 := mul_nonneg hjQ hj0
  have p6 := mul_nonneg hH hr2
  refine SZ.cons !![0, 0, 1; 1, j, 0]
    !![(Q-j)*α+H*γ, (Q-j)*β+H*η; α, β; -n*α+B*γ, -n*β+B*η] (by nneg) (by nneg) (by meq) ?_
  refine SZ.cons !![(Q-j)*β+H*η, (Q-j)*(j*β-n*α)+H*(j*η-n*γ), (Q-j)*α+H*γ; β, j*β-n*α, α;
      -n*β+B*η, j*(-n*β+B*η)-n*(-n*α+B*γ), -n*α+B*γ]
    !![1, 0, 0; 0, 1, 0; 0, n, 1] (by nneg) (by nneg) (by meq) ?_
  exact SZ.step !![Q-j, H; 1, 0; 0, B] !![β, j*β-n*α, α; η, j*η-n*γ, γ] (by nneg) (by nneg)
    (by meq) (by meq)

set_option maxHeartbeats 4000000 in
/-- The ten-step family of section 4.2, in the variables `P_i`, `U_i`, `V_i`. -/
theorem fam_core (m N P1 P2 P3 U1 U2 U3 V1 V2 V3 : ℤ) (hm : 0 ≤ m) (hN : 0 ≤ N)
    (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hP3 : 0 ≤ P3) (hU1 : 0 ≤ U1) (hU2 : 0 ≤ U2) (hU3 : 0 ≤ U3)
    (hV1 : 0 ≤ V1) (hV2 : 0 ≤ V2) (hV3 : 0 ≤ V3)
    (hx1 : 0 ≤ m*P1-U1) (hx2 : 0 ≤ m*P2-U2) (hx3 : 0 ≤ m*P3-U3)
    (hy1 : 0 ≤ (m+1)*P1-V1) (hy2 : 0 ≤ (m+1)*P2-V2) (hy3 : 0 ≤ (m+1)*P3-V3)
    (h0 : 0 ≤ ((m+1)*P2-U2-V2))
    (h1 : 0 ≤ (U1+V1-m*P1))
    (h2 : 0 ≤ (U2+V2-m*P2))
    (h3 : 0 ≤ N*((m+1)*P3-U3-V3)+((m+1)*P1-U1-V1))
    (h4 : 0 ≤ N*((m+1)*P3-U3-V3)+((m+1)*P2-U2-V2))
    (h5 : 0 ≤ N*(U3+V3-m*P3)+(U1+V1-m*P1))
    (h6 : 0 ≤ N*(U3+V3-m*P3)+(U2+V2-m*P2)) :
    SS ⟨((m+1)*P3-U3-V3)*(N*m)+(U3+V3-m*P3)*(N*(m+1)), ((m+1)*P3-U3-V3)+(U3+V3-m*P3), (m*((m+1)*P1-U1-V1)+(m+1)*((m+1)*P2-U2-V2))*(N*m)+(m*(U1+V1-m*P1)+(m+1)*(U2+V2-m*P2))*(N*(m+1)), (m*((m+1)*P1-U1-V1)+(m+1)*((m+1)*P2-U2-V2))+(m*(U1+V1-m*P1)+(m+1)*(U2+V2-m*P2))⟩
      ⟨N*m*((m+1)*P3-U3-V3)+(m*((m+1)*P1-U1-V1)+(m+1)*((m+1)*P2-U2-V2)), N*m*(U3+V3-m*P3)+(m*(U1+V1-m*P1)+(m+1)*(U2+V2-m*P2)), N*(m+1)*((m+1)*P3-U3-V3)+(m*((m+1)*P1-U1-V1)+(m+1)*((m+1)*P2-U2-V2)), N*(m+1)*(U3+V3-m*P3)+(m*(U1+V1-m*P1)+(m+1)*(U2+V2-m*P2))⟩ := by
  have q0 := mul_nonneg hN hU1
  have q1 := mul_nonneg hN hV1
  have q2 := mul_nonneg hm hP1
  have q3 := mul_nonneg hN hx1
  have q4 := mul_nonneg hN hy1
  have q5 := mul_nonneg hN hP1
  have q6 := mul_nonneg hN hU2
  have q7 := mul_nonneg hN hV2
  have q8 := mul_nonneg hm hP2
  have q9 := mul_nonneg hN hx2
  have q10 := mul_nonneg hN hy2
  have q11 := mul_nonneg hN hP2
  have q12 := mul_nonneg hN hU3
  have q13 := mul_nonneg hN hV3
  have q14 := mul_nonneg hm hP3
  have q15 := mul_nonneg hN hx3
  have q16 := mul_nonneg hN hy3
  have q17 := mul_nonneg hN hP3
  have q18 := mul_nonneg hm h1
  have q19 := mul_nonneg hm h2
  have q20 := mul_nonneg hm h3
  have q21 := mul_nonneg hm h4
  have q22 := mul_nonneg hm h5
  have q23 := mul_nonneg hm h6
  refine SZ.cons !![0, 0, 1; 1, m, 0]
    !![N*(U2+V2), P2; N*((U1+V1)+(U2+V2)), P1+P2; N*(U3+V3), P3] (by nneg) (by nneg) (by meq) ?_
  refine SZ.cons !![0, 1, 0; 1, 1, 0; 0, 0, 1]
    !![P1, m*P1, N*(U1+V1); P2, m*P2, N*(U2+V2); P3, m*P3, N*(U3+V3)] (by nneg) (by nneg) (by meq) ?_
  refine SZ.cons !![N*U1, N*V1, m*P1, (m+1)*P1; N*U2, N*V2, m*P2, (m+1)*P2; N*U3, N*V3, m*P3, (m+1)*P3]
    !![0, 0, 1; 0, 0, 1; 1, 0, 0; 0, 1, 0] (by nneg) (by nneg) (by meq) ?_
  refine SZ.cons !![((m+1)*P3-V3), N*U3, m*P3, V3; ((m+1)*P3-V3), N*U3, m*P3, V3; ((m+1)*P1-V1), N*U1, m*P1, V1; ((m+1)*P2-V2), N*U2, m*P2, V2]
    !![0, 0, 0, 1; 1, 0, 0, 0; 0, 0, 1, 0; 0, N, 0, 1] (by nneg) (by nneg) (by meq) ?_
  refine SZ.cons !![(m*P2-U2), ((m+1)*P2-V2), U2, V2; (m*P3-U3), ((m+1)*P3-V3), U3, V3; (m*P1-U1), ((m+1)*P1-V1), U1, V1; N*(m*P3-U3)+(m*P2-U2), N*((m+1)*P3-V3)+((m+1)*P2-V2), N*U3+U2, N*V3+V2]
    !![0, 0, 1, 0; 1, 0, 0, 0; 0, N, 1, 0; 0, 0, 0, 1] (by nneg) (by nneg) (by meq) ?_
  refine SZ.cons !![((m+1)*P1-V1), U1, (U1+V1-m*P1), (m*P1-U1); ((m+1)*P2-V2), U2, (U2+V2-m*P2), (m*P2-U2); N*((m+1)*P3-V3)+((m+1)*P1-V1), N*U3+U1, N*(U3+V3-m*P3)+(U1+V1-m*P1), N*(m*P3-U3)+(m*P1-U1); N*((m+1)*P3-V3)+((m+1)*P2-V2), N*U3+U2, N*(U3+V3-m*P3)+(U2+V2-m*P2), N*(m*P3-U3)+(m*P2-U2)]
    !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 1] (by nneg) (by nneg) (by meq) ?_
  refine SZ.cons !![((m+1)*P2-U2-V2), U2, (U2+V2-m*P2), (m*P2-U2); N*((m+1)*P3-U3-V3)+((m+1)*P1-U1-V1), N*U3+U1, N*(U3+V3-m*P3)+(U1+V1-m*P1), N*(m*P3-U3)+(m*P1-U1); N*((m+1)*P3-U3-V3)+((m+1)*P2-U2-V2), N*U3+U2, N*(U3+V3-m*P3)+(U2+V2-m*P2), N*(m*P3-U3)+(m*P2-U2); N*((m+1)*P3-U3-V3)+((m+1)*P1-U1-V1)+((m+1)*P2-U2-V2), N*U3+U1+U2, N*(U3+V3-m*P3)+(U1+V1-m*P1)+(U2+V2-m*P2), N*(m*P3-U3)+(m*P1-U1)+(m*P2-U2)]
    !![1, 0, 0, 0; 1, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] (by nneg) (by nneg) (by meq) ?_
  refine SZ.cons !![1, 0, 0; 0, 1, 0; 0, 0, 1; 0, 1, 0]
    !![((m+1)*P2-U2-V2), U2, (U2+V2-m*P2), (m*P2-U2); N*((m+1)*P3-U3-V3)+((m+1)*P1-U1-V1)+((m+1)*P2-U2-V2), N*U3+U1+U2, N*(U3+V3-m*P3)+(U1+V1-m*P1)+(U2+V2-m*P2), N*(m*P3-U3)+(m*P1-U1)+(m*P2-U2); N*((m+1)*P3-U3-V3)+((m+1)*P2-U2-V2), N*U3+U2, N*(U3+V3-m*P3)+(U2+V2-m*P2), N*(m*P3-U3)+(m*P2-U2)] (by nneg) (by nneg) (by meq) ?_
  refine SZ.cons !![(U2+V2-m*P2), m*(U2+V2-m*P2), ((m+1)*P2-U2-V2); N*(U3+V3-m*P3)+(U1+V1-m*P1)+(U2+V2-m*P2), m*(N*(U3+V3-m*P3)+(U1+V1-m*P1)+(U2+V2-m*P2)), N*((m+1)*P3-U3-V3)+((m+1)*P1-U1-V1)+((m+1)*P2-U2-V2); N*(U3+V3-m*P3)+(U2+V2-m*P2), m*(N*(U3+V3-m*P3)+(U2+V2-m*P2)), N*((m+1)*P3-U3-V3)+((m+1)*P2-U2-V2)]
    !![0, 0, 1; 0, 1, 0; 1, m, 0] (by nneg) (by nneg) (by meq) ?_
  exact SZ.step !![N*((m+1)*P3-U3-V3)+((m+1)*P2-U2-V2), N*(U3+V3-m*P3)+(U2+V2-m*P2); N*((m+1)*P3-U3-V3)+((m+1)*P1-U1-V1)+((m+1)*P2-U2-V2), N*(U3+V3-m*P3)+(U1+V1-m*P1)+(U2+V2-m*P2); m*(N*((m+1)*P3-U3-V3)+((m+1)*P1-U1-V1)+((m+1)*P2-U2-V2))+((m+1)*P2-U2-V2), m*(N*(U3+V3-m*P3)+(U1+V1-m*P1)+(U2+V2-m*P2))+(U2+V2-m*P2)]
    !![0, 0, 1; 1, m, 0] (by nneg) (by nneg) (by meq) (by meq)

/-- The ten-step family of section 4.2: `A = M K` and `B = K M`. -/
theorem fam (m N a1 a2 a3 b1 b2 b3 : ℤ) (hm : 0 ≤ m) (hN : 0 ≤ N)
    (h0 : 0 ≤ a2) (h1 : 0 ≤ b1) (h2 : 0 ≤ b2)
    (h3 : 0 ≤ N*a3+a1) (h4 : 0 ≤ N*a3+a2) (h5 : 0 ≤ N*b3+b1) (h6 : 0 ≤ N*b3+b2)
    (hP1 : 0 ≤ a1+b1) (hP2 : 0 ≤ a2+b2) (hP3 : 0 ≤ a3+b3)
    (hs1 : 0 ≤ m*a1+(m+1)*b1) (hs2 : 0 ≤ m*a2+(m+1)*b2) (hs3 : 0 ≤ m*a3+(m+1)*b3)
    (hu1 : m*a1+(m+1)*b1 ≤ (2*m+1)*(a1+b1)) (hu2 : m*a2+(m+1)*b2 ≤ (2*m+1)*(a2+b2))
    (hu3 : m*a3+(m+1)*b3 ≤ (2*m+1)*(a3+b3)) :
    SS ⟨a3*(N*m)+b3*(N*(m+1)), a3+b3, (m*a1+(m+1)*a2)*(N*m)+(m*b1+(m+1)*b2)*(N*(m+1)), (m*a1+(m+1)*a2)+(m*b1+(m+1)*b2)⟩
      ⟨N*m*a3+(m*a1+(m+1)*a2), N*m*b3+(m*b1+(m+1)*b2), N*(m+1)*a3+(m*a1+(m+1)*a2), N*(m+1)*b3+(m*b1+(m+1)*b2)⟩ := by
  have key : ∀ P s : ℤ, 0 ≤ P → 0 ≤ s → s ≤ (2*m+1)*P →
      ∃ U V, U + V = s ∧ 0 ≤ U ∧ 0 ≤ V ∧ 0 ≤ m*P-U ∧ 0 ≤ (m+1)*P-V := by
    intro P s hP hs h
    have := mul_nonneg hm hP
    rcases le_total s (m*P) with h' | h'
    · exact ⟨s, 0, by ring, hs, le_rfl, by linarith, by linarith⟩
    · exact ⟨m*P, s-m*P, by ring, this, by linarith, by linarith, by linarith⟩
  obtain ⟨U1, V1, e1, c1, d1, x1, y1⟩ := key _ _ hP1 hs1 hu1
  obtain ⟨U2, V2, e2, c2, d2, x2, y2⟩ := key _ _ hP2 hs2 hu2
  obtain ⟨U3, V3, e3, c3, d3, x3, y3⟩ := key _ _ hP3 hs3 hu3
  have A1 : (m+1)*(a1+b1)-U1-V1 = a1 := by linear_combination -e1
  have A2 : (m+1)*(a2+b2)-U2-V2 = a2 := by linear_combination -e2
  have A3 : (m+1)*(a3+b3)-U3-V3 = a3 := by linear_combination -e3
  have B1 : U1+V1-m*(a1+b1) = b1 := by linear_combination e1
  have B2 : U2+V2-m*(a2+b2) = b2 := by linear_combination e2
  have B3 : U3+V3-m*(a3+b3) = b3 := by linear_combination e3
  have := fam_core m N (a1+b1) (a2+b2) (a3+b3) U1 U2 U3 V1 V2 V3 hm hN hP1 hP2 hP3 c1 c2 c3 d1 d2 d3
    x1 x2 x3 y1 y2 y3
  rw [A1, A2, A3, B1, B2, B3] at this
  exact this h0 h1 h2 h3 h4 h5 h6

/-- Theorem F of section 4.2, with `W = [[1, m], [1, m+1]]` and `T = [[-n, B], [Q, -H]]`. The condition
`m Q ≥ (m+1) H` of the note is `hQH`. -/
theorem thmF (m n H B Q h q b1 b2 : ℤ) (hm : 1 ≤ m) (hH : 1 ≤ H)
    (hQH : (m+1)*H ≤ m*Q) (hh : 0 ≤ h) (hq : 1 ≤ q)
    (hq1 : m*q = n + (m+1)*h) (hq2 : q ≤ Q) (hB : m*b1+(m+1)*b2 = B) (hb2 : H ≤ b2) (hb1 : H ≤ b1)
    (hqb : (m+1)*q ≤ m*b1) (hX : 0 ≤ -n+B) (hX' : 0 ≤ -n*m+B*(m+1)) (hX'' : 0 ≤ Q-H) (hX3 : 0 ≤ Q*m-H*(m+1)) :
    SS ⟨-n+B, -n*m+B*(m+1), Q-H, Q*m-H*(m+1)⟩ ⟨-n+m*Q, B-m*H, -n+(m+1)*Q, B-(m+1)*H⟩ := by
  have hqb' : q ≤ b1 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_left (show b1 ≤ q by omega) (show 0 ≤ m by linarith)
    linarith
  have hmh := mul_nonneg (show 0 ≤ m by linarith) hh
  have hmH := mul_nonneg (show 0 ≤ m by linarith) (show 0 ≤ H by linarith)
  have hmb1 := mul_nonneg (show 0 ≤ m by linarith) (show 0 ≤ b1 by linarith)
  have hmb2 := mul_nonneg (show 0 ≤ m by linarith) (show 0 ≤ b2 by linarith)
  have hmq := mul_nonneg (show 0 ≤ m by linarith) (show 0 ≤ q by linarith)
  have hmQ := mul_nonneg (show 0 ≤ m by linarith) (show 0 ≤ Q by linarith)
  have key := fam m 1 (-q) h Q b1 b2 (-H) (by linarith) (by linarith) hh (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have sw := SS.swap ⟨-n+B, -n*m+B*(m+1), Q-H, Q*m-H*(m+1)⟩ ⟨hX, hX', hX'', hX3⟩
  refine sw.trans ?_
  have e1 : m*(-q)+(m+1)*h = -n := by linarith
  rw [hB, e1] at key
  convert key using 2 <;> simp [M2.P] <;> ring

end SSEBand
