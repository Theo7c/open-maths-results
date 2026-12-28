import SSEBand.Bridges
import SSEBand.Chains
import SSEBand.Jeandel
import SSEBand.River

/-!
A checker for the finite census `t ≤ 21` (section 7 of the note), with its soundness proof `tcheck_sound`.

For every nonnegative matrix `M` of trace `t` with `3t < -det ≤ 4t` whose forward neighbour is not
nonnegative, `tcheck` follows the river to the next nonnegative matrix `N` (if there is one) and wants a reason
for `M ~ N`: a bridge with at most one negative entry, tried automatically, or a certificate, a list of `Hint`s.
-/

namespace SSEBand

namespace M2
def eqb (M N : M2) : Bool := decide (M.a = N.a) && decide (M.b = N.b) && decide (M.c = N.c) && decide (M.d = N.d)
theorem eqb_eq {M N : M2} (h : eqb M N = true) : M = N := by
  obtain ⟨a, b, c, d⟩ := M
  obtain ⟨a', b', c', d'⟩ := N
  simp only [eqb, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
  rfl
def nnb (M : M2) : Bool := decide (0 ≤ M.a) && decide (0 ≤ M.b) && decide (0 ≤ M.c) && decide (0 ≤ M.d)
theorem nnb_iff {M : M2} : nnb M = true ↔ M.NN := by
  simp [nnb, NN, Bool.and_eq_true, and_assoc]
end M2

/-- A reason for a strong shift equivalence between two explicit 2×2 matrices. -/
inductive Hint
  | fac (p q r s x y z w : ℤ)
  | neg (α β γ η n B Q H : ℤ)
  | fam (m N a1 a2 a3 b1 b2 b3 : ℤ)
  | thm1 (t : ℤ) | thm2 (t : ℤ) | thm3
  | jea (x y z : ℤ)
  | f0 | f1 | f2 | f3
  | tr (h : Hint)
  | rev (h : Hint)

namespace Hint

/-- The two ends. -/
def ends : Hint → M2 × M2
  | fac p q r s x y z w => (⟨p*x+q*z, p*y+q*w, r*x+s*z, r*y+s*w⟩, ⟨x*p+y*r, x*q+y*s, z*p+w*r, z*q+w*s⟩)
  | neg α β γ η n B Q H =>
    (⟨-n*α+B*γ, -n*β+B*η, Q*α+H*γ, Q*β+H*η⟩, ⟨α*(-n)+β*Q, α*B+β*H, γ*(-n)+η*Q, γ*B+η*H⟩)
  | fam m N a1 a2 a3 b1 b2 b3 =>
    (⟨a3*(N*m)+b3*(N*(m+1)), a3+b3, (m*a1+(m+1)*a2)*(N*m)+(m*b1+(m+1)*b2)*(N*(m+1)), (m*a1+(m+1)*a2)+(m*b1+(m+1)*b2)⟩,
      ⟨N*m*a3+(m*a1+(m+1)*a2), N*m*b3+(m*b1+(m+1)*b2), N*(m+1)*a3+(m*a1+(m+1)*a2), N*(m+1)*b3+(m*b1+(m+1)*b2)⟩)
  | thm1 t => (⟨0, 1, 3*t+7, t⟩, ⟨1, 2, 2*t+3, t-1⟩)
  | thm2 t => (⟨0, 1, 3*t+11, t⟩, ⟨1, 2, 2*t+5, t-1⟩)
  | thm3 => (⟨1, 2, 8, 3⟩, ⟨1, 4, 4, 3⟩)
  | jea x y z => (⟨x+z, x+4*z, y+3*z, y+z⟩, ⟨x+z, (x+4*z)*(y+3*z), 1, y+z⟩)
  | f0 => (⟨2, 5, 5, 3⟩, ⟨0, 1, 19, 5⟩)
  | f1 => (⟨1, 8, 3, 5⟩, ⟨0, 1, 19, 6⟩)
  | f2 => (⟨1, 4, 7, 5⟩, ⟨0, 1, 23, 6⟩)
  | f3 => (⟨3, 7, 5, 4⟩, ⟨0, 1, 23, 7⟩)
  | tr h => (h.ends.1.T, h.ends.2.T)
  | rev h => (h.ends.2, h.ends.1)

/-- The side conditions. -/
def ok : Hint → Bool
  | fac p q r s x y z w => decide (0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w)
  | neg α β γ η n B Q H => decide (0 ≤ α ∧ 0 < β ∧ 0 ≤ γ ∧ 0 ≤ η ∧ α*η - β*γ = 1 ∧ 0 ≤ n ∧ 0 ≤ B ∧
      0 ≤ H ∧ 0 ≤ -n*α+B*γ ∧ 0 ≤ -n*β+B*η ∧ 0 ≤ α*(-n)+β*Q)
  | fam m N a1 a2 a3 b1 b2 b3 => decide (0 ≤ m ∧ 0 ≤ N ∧ 0 ≤ a2 ∧ 0 ≤ b1 ∧ 0 ≤ b2 ∧
      0 ≤ N*a3+a1 ∧ 0 ≤ N*a3+a2 ∧ 0 ≤ N*b3+b1 ∧ 0 ≤ N*b3+b2 ∧
      0 ≤ a1+b1 ∧ 0 ≤ a2+b2 ∧ 0 ≤ a3+b3 ∧
      0 ≤ m*a1+(m+1)*b1 ∧ 0 ≤ m*a2+(m+1)*b2 ∧ 0 ≤ m*a3+(m+1)*b3 ∧
      m*a1+(m+1)*b1 ≤ (2*m+1)*(a1+b1) ∧ m*a2+(m+1)*b2 ≤ (2*m+1)*(a2+b2) ∧
      m*a3+(m+1)*b3 ≤ (2*m+1)*(a3+b3))
  | thm1 t => decide (8 ≤ t)
  | thm2 t => decide (11 ≤ t)
  | jea x y z => decide (0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z)
  | thm3 | f0 | f1 | f2 | f3 => true
  | tr h => h.ok
  | rev h => h.ok

theorem sound : ∀ h : Hint, h.ok = true → SS h.ends.1 h.ends.2
  | fac .., h => SS.fac _ _ _ _ _ _ _ _ (of_decide_eq_true h)
  | neg .., h => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := of_decide_eq_true h
    exact SSEBand.neg _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  | fam .., h => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ :=
      of_decide_eq_true h
    exact SSEBand.fam _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  | thm1 _, h => SSEBand.thm1 _ (of_decide_eq_true h)
  | thm2 _, h => SSEBand.thm2 _ (of_decide_eq_true h)
  | thm3, _ => SSEBand.thm3
  | jea .., h => by
    obtain ⟨h1, h2, h3⟩ := of_decide_eq_true h
    exact jeandel _ _ _ h1 h2 h3
  | f0, _ => found0
  | f1, _ => found1
  | f2, _ => found2
  | f3, _ => found3
  | tr h, hh => (sound h hh).T
  | rev h, hh => (sound h hh).symm

end Hint

def mem (M : M2) : List M2 → Bool
  | [] => false
  | N :: K => if M.eqb N then true else mem M K

theorem mem_sound {M : M2} : ∀ {K : List M2}, mem M K = true → M ∈ K
  | N :: K, h => by
    unfold mem at h
    split at h
    · rename_i h'; rw [M2.eqb_eq h']; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_sound h)

/-- Follow the hints from the matrices already reached, then check the wanted pairs. -/
def grow (pairs : List (M2 × M2)) : List Hint → List M2 → Bool
  | [], K => pairs.all fun q => mem q.1 K && mem q.2 K
  | h :: hs, K => if h.ok && mem h.ends.1 K then grow pairs hs (h.ends.2 :: K) else false

theorem grow_sound {pairs : List (M2 × M2)} {r : M2} : ∀ {hs : List Hint} {K : List M2},
    grow pairs hs K = true → (∀ M ∈ K, SS r M) → ∀ q ∈ pairs, SS q.1 q.2
  | [], K, h, hK, q, hq => by
    have := List.all_eq_true.1 h q hq
    rw [Bool.and_eq_true] at this
    exact (hK _ (mem_sound this.1)).symm.trans (hK _ (mem_sound this.2))
  | h :: hs, K, hh, hK, q, hq => by
    unfold grow at hh
    split at hh
    · rename_i h'
      rw [Bool.and_eq_true] at h'
      refine grow_sound (r := r) hh (fun M hM => ?_) q hq
      rcases List.mem_cons.1 hM with rfl | hM
      · exact (hK _ (mem_sound h'.2)).trans (h.sound h'.1)
      · exact hK M hM
    · simp at hh

/-- A certificate group: a root, hints reaching other matrices from it, and the pairs it settles. -/
structure Group where
  root : M2
  hints : List Hint
  pairs : List (M2 × M2)

def look (M N : M2) (D : List Group) : Bool :=
  D.any fun g => g.pairs.any fun q => M.eqb q.1 && N.eqb q.2

/-- Is `M ~ N` settled by a hint with these ends? -/
def byHint (h : Hint) (M N : M2) : Bool := h.ok && h.ends.1.eqb M && h.ends.2.eqb N

theorem byHint_sound {h : Hint} {M N : M2} (hh : byHint h M N = true) : SS M N := by
  simp only [byHint, Bool.and_eq_true] at hh
  rw [← M2.eqb_eq hh.1.2, ← M2.eqb_eq hh.2]
  exact h.sound hh.1.1

/-- `N = g⁻¹ M g` with `g = [[x, y], [z, w]]`; put `T = g⁻¹ M` and try `T ≥ 0` or one negative entry. -/
def auto (x y z w : ℤ) (M N : M2) : Bool :=
  let T : M2 := ⟨w*M.a-y*M.c, w*M.b-y*M.d, x*M.c-z*M.a, x*M.d-z*M.b⟩
  if T.nnb then byHint (.fac x y z w T.a T.b T.c T.d) M N
  else if byHint (.neg x y z w (-T.a) T.b T.c T.d) N M then true
  else byHint (.neg w z y x (-T.d) T.c T.b T.a) N.P M.P

theorem auto_sound {x y z w : ℤ} {M N : M2} (hM : M.NN) (hN : N.NN) (h : auto x y z w M N = true) :
    SS M N := by
  unfold auto at h
  simp only at h
  split at h
  · exact byHint_sound h
  · split at h
    · rename_i h'; exact (byHint_sound h').symm
    · exact (SS.PP hN.P hM.P (byHint_sound h)).symm

/-- Follow the river from `G` to the first nonnegative matrix and want it settled. -/
def run (D : List Group) (M : M2) : ℕ → M2 → ℤ → ℤ → ℤ → ℤ → Bool
  | 0, _, _, _, _, _ => false
  | n+1, G, x, y, z, w =>
    if G.nnb then (if auto x y z w M G then true else look M G D)
    else if decide (G.a + G.b < G.c + G.d) then run D M n (nxt G) (x+y) y (z+w) w
    else if decide (G.c + G.d < G.a + G.b) then run D M n (nxt G) x (x+y) z (z+w)
    else true

theorem run_sound {D : List Group} (hD : ∀ g ∈ D, ∀ q ∈ g.pairs, SS q.1 q.2) {M : M2} (hM : M.NN) :
    ∀ (n : ℕ) (G : M2) (x y z w : ℤ), run D M n G x y z w = true → Br M G
  | 0, _, _, _, _, _, h => by simp [run] at h
  | n+1, G, x, y, z, w, h => by
    unfold run at h
    split at h
    · rename_i h1
      have hG := M2.nnb_iff.1 h1
      refine Br.done hG ?_
      split at h
      · rename_i h2; exact auto_sound hM hG h2
      · obtain ⟨g, hg, h2⟩ := List.any_eq_true.1 h
        obtain ⟨q, hq, h3⟩ := List.any_eq_true.1 h2
        rw [Bool.and_eq_true] at h3
        rw [M2.eqb_eq h3.1, M2.eqb_eq h3.2]
        exact hD g hg q hq
    · rename_i h1
      have hG : ¬ G.NN := fun h => h1 (M2.nnb_iff.2 h)
      split at h
      · exact Br.step hG (run_sound hD hM n _ _ _ _ _ h)
      · split at h
        · exact Br.step hG (run_sound hD hM n _ _ _ _ _ h)
        · rename_i h2 h3
          refine Br.stuck hG ?_
          have h2' := of_decide_eq_false (Bool.eq_false_iff.2 h2)
          have h3' := of_decide_eq_false (Bool.eq_false_iff.2 h3)
          simp [nxt, h2', h3']

/-- `f k` for all `k < n`. -/
def allLt (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun k ih => if f k then ih else false) n

theorem allLt_sound {f : ℕ → Bool} {n : ℕ} (h : allLt n f = true) : ∀ k < n, f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    have h' : (if f n then allLt n f else false) = true := h
    split at h'
    · rename_i h1
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h2 | rfl
      · exact ih h' k h2
      · exact h1
    · simp at h'

/-- One nonnegative matrix. -/
def one (D : List Group) (M : M2) : Bool :=
  if (nxt M).nnb then true
  else if decide (M.a + M.b < M.c + M.d) then run D M 80 (nxt M) 1 0 1 1 else run D M 80 (nxt M) 1 1 0 1

/-- The whole check for one trace `t`: matrices `[[a, b], [c, d]]` with `a ≤ d`, `-det = 3t + 1 + e`, `e < t`. -/
def tcheck (t : ℕ) (D : List Group) : Bool :=
  if D.all fun g => grow g.pairs g.hints [g.root] then
    allLt (t / 2 + 1) fun a => allLt t fun e =>
      let q := a * (t - a) + (3 * t + 1 + e)
      allLt q fun b' => if q % (b' + 1) = 0 then
        one D ⟨a, ((b' + 1 : ℕ) : ℤ), ((q / (b' + 1) : ℕ) : ℤ), ((t - a : ℕ) : ℤ)⟩ else true
  else false

theorem tcheck_sound {t : ℕ} {D : List Group} (h : tcheck t D = true) {p : ℤ} (hp1 : 3*(t:ℤ) < p)
    (hp2 : p ≤ 4*(t:ℤ)) (M : M2) (hR : Riv t p M) (hM : M.NN) : Br M (nxt M) := by
  unfold tcheck at h
  split at h
  swap
  · simp at h
  rename_i hD
  have hD' : ∀ g ∈ D, ∀ q ∈ g.pairs, SS q.1 q.2 := fun g hg =>
    grow_sound (r := g.root) (List.all_eq_true.1 hD g hg) (by simp [SS.refl])
  have main : ∀ M : M2, Riv t p M → M.NN → M.a ≤ M.d → Br M (nxt M) := by
    intro M hR hM had
    by_cases hN : (nxt M).NN
    · exact Br.done hN (SS.shear (by linarith [Int.natCast_nonneg t]) hR hM hN)
    obtain ⟨a, b, c, d⟩ := M
    obtain ⟨h1, h2, h3, h4⟩ := id hR
    obtain ⟨k1, k2, k3, k4⟩ := id hM
    simp only at h1 h2 h3 h4 k1 k2 k3 k4 had
    lift a to ℕ using k1
    lift b to ℕ using k2
    lift c to ℕ using k3
    lift d to ℕ using k4
    have hd : d = t - a := by omega
    obtain ⟨e, he⟩ : ∃ e : ℕ, p = 3*t+1+e := ⟨(p-(3*t+1)).toNat, by omega⟩
    have hq : a * (t - a) + (3 * t + 1 + e) = b * c := by
      have : ((a * d + (3 * t + 1 + e) : ℕ) : ℤ) = ((b * c : ℕ) : ℤ) := by push_cast; linarith
      rw [← hd]; exact_mod_cast this
    have s := allLt_sound (allLt_sound (allLt_sound h a (by omega)) e (by omega)) (b-1) (by
      show b - 1 < _
      rw [hq]
      have := Nat.le_mul_of_pos_right b (show 0 < c by omega)
      omega)
    simp only [hq, show b - 1 + 1 = b by omega] at s
    rw [ite_eq_left (Nat.mul_mod_right b c), Nat.mul_div_cancel_left c (by omega), ← hd] at s
    unfold one at s
    split at s
    · rename_i h'; exact absurd (M2.nnb_iff.1 h') hN
    · split at s <;> exact run_sound hD' hM _ _ _ _ _ _ s
  rcases le_total M.a M.d with had | had
  · exact main M hR hM had
  · have := (main M.P hR.P hM.P had).P hM.P
    rw [nxt_P] at this
    exact this

end SSEBand
