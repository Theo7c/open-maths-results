import BAND67.Finite
import BAND67.LocFin
import BAND67.Ultra

/-! The theorem. -/

universe w

namespace BAND67

instance : Countable Word :=
  Function.Injective.countable (f := fun v : Word => (v.head, v.tail)) fun _ _ h =>
    FreeSemigroup.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Every finite semigroup that embeds in `T` lies in `K`. -/
theorem finite_mem_K {S : Type*} [Semigroup S] [Finite S] (ι : S →ₙ* Amb)
    (hι : Function.Injective ι) (hT : ∀ s, ι s ∈ T) : InVariety (bandIncl uu VV) S := by
  rw [inVariety_bandIncl]
  exact ⟨fun x => hι (by rw [map_mul]; exact T_band (hT x)), finite_satisfies ι hι hT⟩

theorem T_notin_K : ¬ InVariety (bandIncl uu VV) T := fun h =>
  T_not_satisfies ((inVariety_bandIncl _ _ _).1 h).2

theorem not_elementary : ¬ IsElementary.{w} (bandIncl uu VV) := by
  intro h
  refine T_notin_K (mem_of_chain h (fun n => (TN n).comap (MulMemClass.subtype T)) ?_ ?_ ?_ ?_)
  · exact fun m n hmn x hx => TN_mono hmn hx
  · exact fun a => mem_TN a.2
  · exact fun n => ⟨⟨⟨pt .e, pt_mem _⟩, Or.inl ⟨.e, Nat.zero_le _, rfl⟩⟩⟩
  · intro n
    have := TN_finite n
    let ι : (TN n).comap (MulMemClass.subtype T) →ₙ* Amb := ⟨fun x => x.1.1, fun _ _ => rfl⟩
    have hι : Function.Injective ι := fun a b h => Subtype.ext (Subtype.ext h)
    have : Finite ((TN n).comap (MulMemClass.subtype T)) :=
      Finite.of_injective (fun x => (⟨x.1.1, x.2⟩ : TN n)) fun a b h => by
        have h' : a.1.1 = b.1.1 := congrArg (fun y : TN n => y.1) h
        exact hι h'
    exact finite_mem_K ι hι fun s => s.1.2

/-- **Main theorem**: a nonelementary inclusive variety of bands. -/
theorem main : MainStatement.{w} := by
  refine ⟨uu, VV, VV.to_countable, VV_infinite, not_elementary, T, inferInstance, T_countable,
    fun x => Subtype.ext (T_band x.2), T_notin_K, fun S _ => ?_⟩
  exact finite_mem_K (S := S) ⟨fun x => x.1.1, fun _ _ => rfl⟩
    (fun a b h => Subtype.ext (Subtype.ext h)) fun s => s.1.2

/-- The same with arbitrary sets with a multiplication in place of semigroups: no set of
first-order sentences has exactly the members of `K` as its nonempty models. -/
theorem not_axiomatizable_among_magmas :
    ¬ ∃ Θ : Lmul.Theory, ∀ (S : Type w) [Mul S] [Nonempty S],
      ((∀ a b c : S, a * b * c = a * (b * c)) ∧ InVariety (bandIncl uu VV) S) ↔ Models S Θ := by
  rintro ⟨Θ, h⟩
  exact not_elementary.{w} ⟨Θ, fun S _ _ => by
    rw [← h S]; exact ⟨fun hS => ⟨mul_assoc, hS⟩, fun hS => hS.2⟩⟩

end BAND67

#print axioms BAND67.main
#print axioms BAND67.not_axiomatizable_among_magmas
#print axioms BAND67.T_eq_closure
