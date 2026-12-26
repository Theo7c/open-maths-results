import B303Plane
open MeasureTheory OMA.S_floating_body_homothety_conjecture

-- The registry's own theorem is this family of statements, one for each dimension `n`.
example : (type_of% @OMA.S_floating_body_homothety_conjecture.main) = (∀ n : ℕ, RegistryAt n) := rfl

/-- The registry statement at `n = 2`, proved. -/
theorem registry_at_two : RegistryAt 2 := B303

#check @B303
#print OMA.S_floating_body_homothety_conjecture.floatingBody
#print axioms B303
#print axioms registry_at_two
