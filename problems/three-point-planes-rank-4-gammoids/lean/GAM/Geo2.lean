import GAM.Geo1

/-! # Steps 3 and 4: one or two long lines through `v`. -/

namespace GAM
open Submodule Module

variable {V Q Q' : Type*} [AddCommGroup Q] [Module ℝ Q] [AddCommGroup Q'] [Module ℝ Q']

theorem mem_of_smul_add {W : Submodule ℝ Q} {w y : Q} (hw : w ∉ W) (hy : y ∈ W) {t : ℝ}
    (h : t • w + y ∈ W) : t = 0 := by
  by_contra ht
  exact hw ((smul_mem_iff _ ht).1 ((W.add_mem_iff_left hy).1 h))

/-- The plane through `w ∈ F` and a line `ab` of `Π` meets `Π` in `ab` and `F` in `w`. -/
theorem cone {q : V → Q} {S : Finset V} (hS : Simple q S) {F P : Submodule ℝ Q} {v w a b x : V}
    (hF : F ⊓ P = span ℝ {q v}) (hw : w ∈ S) (hwF : q w ∈ F) (hwP : q w ∉ P) (ha : q a ∈ P) (hb : q b ∈ P)
    (hv : q v ∉ span ℝ {q a, q b}) (hx : x ∈ S) (hxl : q x ∈ span ℝ {q w, q a, q b}) :
    (q x ∈ P → q x ∈ span ℝ {q a, q b}) ∧ (q x ∈ F → x = w) := by
  obtain ⟨t, y, hy, hxy⟩ := mem_span_insert.1 hxl
  have hyP : y ∈ P := (span_le.2 (by rintro _ (rfl | rfl) <;> assumption) : span ℝ {q a, q b} ≤ P) hy
  constructor
  · intro h
    rw [hxy] at h
    rw [hxy, mem_of_smul_add hwP hyP h, zero_smul, zero_add]
    exact hy
  · intro h
    have hyF : y ∈ F := by
      have := sub_mem h (smul_mem _ t hwF)
      rwa [hxy, add_sub_cancel_left] at this
    have : y ∈ span ℝ {q v} := by rw [← hF]; exact ⟨hyF, hyP⟩
    obtain ⟨s, rfl⟩ := mem_span_singleton.1 this
    have hs : s = 0 := by
      by_contra hs
      exact hv ((smul_mem_iff _ hs).1 hy)
    refine hS.2 x hx w hw (mem_span_singleton.2 ⟨t, ?_⟩)
    rw [hxy, hs, zero_smul, add_zero]

variable [FiniteDimensional ℝ Q] [FiniteDimensional ℝ Q']

open Classical in
/-- Everything lies on a long line `F` and a plane `P` meeting in `v`, and the plane part minus `v` is not collinear. -/
theorem case_plane {q : V → Q} (hq : Ineq q) {S : Finset V} (hS : Simple q S) {F P : Submodule ℝ Q} {v w : V}
    (hv : v ∈ S) (hF : F ⊓ P = span ℝ {q v}) (hw : w ∈ S) (hwF : q w ∈ F) (hwP : q w ∉ P)
    (hcov : ∀ x ∈ S, q x ∈ F ∨ q x ∈ P)
    (hr : 3 ≤ finrank ℝ (span ℝ (q '' ((on q S P).erase v : Finset V)))) : ThreePt q S := by
  have hvP : q v ∈ P := by
    have : q v ∈ F ⊓ P := by rw [hF]; exact mem_span_singleton_self _
    exact this.2
  have hvU : v ∈ on q S P := mem_on.2 ⟨hv, hvP⟩
  have hsub : on q S P ⊆ S := fun x hx => (mem_on.1 hx).1
  obtain ⟨a, ha, b, hb, hab, h⟩ := ordinary hq (hS.mono hsub) (Finset.erase_subset v _) hr
    (by rw [Finset.card_erase_of_mem hvU]; omega)
  obtain ⟨hav, ha⟩ := Finset.mem_erase.1 ha
  obtain ⟨hbv, hb⟩ := Finset.mem_erase.1 hb
  have hvab : q v ∉ span ℝ {q a, q b} := fun hh => (h v hvU hh).elim (fun e => hav e.symm) fun e => hbv e.symm
  rw [mem_on] at ha hb
  have hle : span ℝ {q a, q b} ≤ P := span_le.2 (by rintro _ (rfl | rfl); exacts [ha.2, hb.2])
  refine ⟨a, ha.1, b, hb.1, w, hw, hab, fun hh => hwP (hle hh), fun x hx hxl => ?_⟩
  obtain ⟨h1, h2⟩ := cone hS hF hw hwF hwP ha.2 hb.2 hvab hx hxl
  rcases hcov x hx with hh | hh
  · exact Or.inr (Or.inr (h2 hh))
  · rcases h x (mem_on.2 ⟨hx, hh⟩) (h1 hh) with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)

theorem exists_other {q : V → Q} {S : Finset V} {L : Submodule ℝ Q} (h : 3 ≤ (on q S L).card) (v : V) :
    ∃ a ∈ S, ∃ b ∈ S, q a ∈ L ∧ q b ∈ L ∧ a ≠ v ∧ b ≠ v ∧ a ≠ b := by
  classical
  have : 1 < ((on q S L).erase v).card := by
    have := Finset.pred_card_le_card_erase (s := on q S L) (a := v)
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 this
  obtain ⟨h1, ha⟩ := Finset.mem_erase.1 ha
  obtain ⟨h2, hb⟩ := Finset.mem_erase.1 hb
  rw [mem_on] at ha hb
  exact ⟨a, ha.1, b, hb.1, ha.2, hb.2, h1, h2, hab⟩

/-- Step 3: exactly one long line through `v`. -/
theorem one_heavy {q : V → Q} (hq : Ineq q) {S : Finset V} (hS : Simple q S)
    (hr : 4 ≤ finrank ℝ (span ℝ (q '' (S : Set V)))) {v : V} (hv : v ∈ S) {F : Submodule ℝ Q}
    (hF2 : finrank ℝ F = 2) (hvF : q v ∈ F) (hF3 : 3 ≤ (on q S F).card) {T : Set V} (hTS : T ⊆ S) (hvT : v ∉ T)
    (hP : finrank ℝ (span ℝ (insert (q v) (q '' T))) ≤ 3) (hcov : ∀ x ∈ S, q x ∈ F ∨ x ∈ T) :
    ThreePt q S ∨ TwoLines q S := by
  classical
  set P := span ℝ (insert (q v) (q '' T)) with hPdef
  have hvP : q v ∈ P := subset_span (Set.mem_insert _ _)
  have hTP : ∀ x ∈ T, q x ∈ P := fun x hx => subset_span (Set.mem_insert_of_mem _ ⟨x, hx, rfl⟩)
  have hsup : 4 ≤ finrank ℝ (F ⊔ P : Submodule ℝ Q) := by
    refine hr.trans (finrank_mono (span_le.2 ?_))
    rintro _ ⟨x, hx, rfl⟩
    rcases hcov x hx with h | h
    · exact mem_sup_left h
    · exact mem_sup_right (hTP x h)
  have h1 := finrank_sup_add_finrank_inf_eq F P
  have hvle : span ℝ {q v} ≤ F ⊓ P := (span_singleton_le_iff_mem _ _).2 ⟨hvF, hvP⟩
  have hinf : F ⊓ P = span ℝ {q v} := by
    symm
    refine eq_of_le_of_finrank_le hvle ?_
    rw [finrank_span_singleton (hS.1 v hv)]
    omega
  have h2 : finrank ℝ (F ⊓ P : Submodule ℝ Q) = 1 := by rw [hinf, finrank_span_singleton (hS.1 v hv)]
  obtain ⟨w, hw, -, -, hwF, -, hwv, -, -⟩ := exists_other hF3 v
  have hwP : q w ∉ P := by
    intro h
    have : q w ∈ F ⊓ P := ⟨hwF, h⟩
    rw [hinf] at this
    exact hwv (hS.2 w hw v hv this)
  set U := (on q S P).erase v with hU
  by_cases hUr : 3 ≤ finrank ℝ (span ℝ (q '' (U : Set V)))
  · exact Or.inl (case_plane hq hS hv hinf hw hwF hwP (fun x hx => (hcov x hx).imp_right (hTP x)) hUr)
  set K := span ℝ (q '' (U : Set V)) with hK
  have hUm : ∀ x, x ∈ U ↔ x ≠ v ∧ x ∈ S ∧ q x ∈ P := fun x => by rw [hU, Finset.mem_erase, mem_on]
  have hTU : ∀ x ∈ T, x ∈ U := fun x hx => (hUm x).2 ⟨fun h => hvT (h ▸ hx), hTS hx, hTP x hx⟩
  have hPK : P ≤ span ℝ (insert (q v) (q '' (U : Set V))) :=
    span_mono (Set.insert_subset_insert (Set.image_mono fun x hx => hTU x hx))
  have hvK : q v ∉ K := by
    intro h
    have : P ≤ K := hPK.trans (span_le.2 (Set.insert_subset h subset_span))
    have := finrank_mono this
    omega
  have hK2 : finrank ℝ K = 2 := by
    have := finrank_mono hPK
    rw [fr_insert hvK, ← hK] at this
    omega
  by_cases hc : 3 ≤ U.card
  · refine Or.inr ⟨F, K, hF2, hK2, hF3, hc.trans (Finset.card_le_card fun x hx => mem_on.2
      ⟨((hUm x).1 hx).2.1, subset_span ⟨x, hx, rfl⟩⟩), fun x hx => (hcov x hx).imp_right fun h => ?_⟩
    exact subset_span ⟨x, hTU x h, rfl⟩
  · left
    have h3 : finrank ℝ K ≤ U.card := by
      rw [hK, ← Finset.coe_image]
      exact (finrank_span_finset_le_card _).trans Finset.card_image_le
    obtain ⟨a, b, hab, hUab⟩ := Finset.card_eq_two.1 (by omega : U.card = 2)
    have ha := (hUm a).1 (by simp [hUab])
    have hb := (hUm b).1 (by simp [hUab])
    refine ⟨a, ha.2.1, b, hb.2.1, v, hv, hab, fun h => hvK ?_, fun x hx hxl => ?_⟩
    · rw [hK, hUab]
      simpa [Set.image_pair] using h
    · have hxP : q x ∈ P := (span_le.2 (by
        rintro _ (rfl | rfl | rfl)
        exacts [hvP, ha.2.2, hb.2.2]) : span ℝ {q v, q a, q b} ≤ P) hxl
      by_cases hxv : x = v
      · exact Or.inr (Or.inr hxv)
      · have : x ∈ U := (hUm x).2 ⟨hxv, hx, hxP⟩
        rw [hUab] at this
        simp at this
        tauto

end GAM
