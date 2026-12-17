import Init
set_option autoImplicit false
namespace Friedman

/-- Bézout coefficients, by the same Euclidean recursion as Nat.gcd. -/
private theorem bezout (a b : Nat) :
    ∃ x y : Int, (a : Int)*x + (b : Int)*y = (Nat.gcd a b : Int) := by
  by_cases ha : a = 0
  · subst a
    exact ⟨0,1,by simp⟩
  obtain ⟨x,y,h⟩ := bezout (b % a) a
  refine ⟨y - (b / a : Nat) * x, x, ?_⟩
  rw [Nat.gcd_rec, ← h]
  have hm : (b : Int) = (↑(b % a) : Int) + (a : Int)*↑(b/a) :=
    congrArg Int.ofNat (Nat.mod_add_div b a).symm
  calc
    _ = (a : Int)*(y - ↑(b/a)*x) + (↑(b%a) + (a : Int)*↑(b/a))*x := by rw [← hm]
    _ = _ := by grind
termination_by a
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero ha)

def Near (A D i : Nat) : Prop := A ≤ 2*i+D ∧ 2*i ≤ A+D

/-- One balanced cut, with both divisibility conditions and both error bounds. -/
theorem splitAtMid {a b D A : Nat} (cop : Nat.Coprime a b) (hd : a*b = D)
    (pos : 0 < D) (small : D < A) :
    ∃ i k : Nat, i+k = A ∧ a ∣ i ∧ b ∣ k ∧ Near A D i ∧ Near A D k := by
  obtain ⟨u,v,hu⟩ := bezout a b
  rw [show Nat.gcd a b = 1 from cop] at hu
  change (a : Int)*u + (b : Int)*v = 1 at hu
  let L : Int := ((A : Int) - D + 1) / 2
  let X : Int := (a : Int)*u*A
  let z : Int := X-L
  let I : Int := L + z % D
  have hp : 0 < (D : Int) := by omega
  have hr := Int.emod_nonneg z (show (D:Int) ≠ 0 by omega)
  have ht := Int.emod_lt_of_pos z hp
  have eq : I = X - z / D * D := by
    have e := Int.emod_add_ediv_mul z D
    unfold I
    have hz : z = X - L := rfl
    omega
  have lo : A ≤ 2*I+(D:Int) := by unfold I L; omega
  have hi : 2*I ≤ (A:Int)+D := by unfold I L; omega
  have ci : (I.toNat : Int) = I := by omega
  have ck : (((A:Int)-I).toNat : Int) = (A:Int)-I := by omega
  refine ⟨I.toNat, ((A:Int)-I).toNat, by omega, ?_, ?_, ?_, ?_⟩
  · apply Int.ofNat_dvd.mp
    rw [ci, eq]
    refine ⟨u*A - z/D*b, ?_⟩
    unfold X
    have ed : (D:Int) = (a:Int)*b := congrArg Int.ofNat hd.symm
    rw [ed]
    grind
  · apply Int.ofNat_dvd.mp
    rw [ck, eq]
    refine ⟨v*A + z/D*a, ?_⟩
    have ep : (A:Int) = X + (b:Int)*v*A := by
      unfold X
      rw [← Int.add_mul, hu, Int.one_mul]
    have ed : (D:Int) = (a:Int)*b := congrArg Int.ofNat hd.symm
    rw [ed]
    grind
  · unfold Near
    omega
  · unfold Near
    omega

end Friedman
