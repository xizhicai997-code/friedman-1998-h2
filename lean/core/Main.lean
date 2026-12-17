import Reduction
import Tail
import Mathlib.NumberTheory.Bertrand
set_option autoImplicit false
namespace Friedman

theorem primeInput : Bertrand := by
  intro n h
  obtain ⟨p,pr,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  exact ⟨p, ⟨pr.one_lt, fun d hd => pr.eq_one_or_self_of_dvd d hd⟩, lo, hi⟩

theorem layersVerified : ∀ j, Supply j := allSupply primeInput

/-- Conditional on the two finite statements. Neither hypothesis is postulated as an axiom. -/
theorem fromFinite (S : Small) (R : Rectangles) : Conjecture :=
  reduction layersVerified S R

#print Small
#print Rectangles
#print Conjecture
#check fromFinite
#print axioms primeInput
#print axioms layersVerified
#print axioms fromFinite
end Friedman
