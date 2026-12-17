import Main
import CheckedSmall
import Grid
import WidthGoal
import Family
set_option autoImplicit false
namespace Friedman

/-- The remaining hypothesis is the entire finite rectangle coverage claim. -/
theorem fromRectangles (R : Rectangles) : Conjecture := fromFinite allSmall R

theorem fullGridIfRectangles (R : Rectangles) (n : Nat) (hn : 22 ≤ n) :
    ∃ L, Valid n n AnySide L ∧ ∀ x y, x < n → y < n → hits L x y = 1 := by
  obtain ⟨L,v⟩ := fromRectangles R n hn
  exact ⟨L,v,fun _ _ hx hy => v.cover hx hy⟩

theorem smallGrid (n : Nat) (lo : 22 ≤ n) (hi : n < 8000000) :
    ∃ L, Valid n n AnySide L ∧ ∀ x y, x < n → y < n → hits L x y = 1 := by
  obtain ⟨L,v⟩ := allSmall n lo hi
  exact ⟨L,v,fun _ _ hx hy => v.cover hx hy⟩

theorem throughEightMillion (n : Nat) (lo : 22 ≤ n) (hi : n ≤ 8000000) : Square n := by
  by_cases b : n = 8000000
  · subst n; exact Test.square8M
  · exact allSmall n lo (by omega)

theorem fromWidthCoverage (h : WidthCoverage) : Conjecture :=
  fromRectangles (widthsToRectangles h)

#print WidthCoverage
#check fromWidthCoverage
#print axioms fromWidthCoverage
#print Small
#print Rectangles
#print Conjecture
#check allSmall
#check smallGrid
#check throughEightMillion
#print axioms throughEightMillion
#check fromRectangles
#check fullGridIfRectangles
#print axioms allSmall
#print axioms fromRectangles
#print axioms fullGridIfRectangles
end Friedman
