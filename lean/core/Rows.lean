import Strips
set_option autoImplicit false
namespace Friedman

private theorem addDivisor {a b m : Nat} (d : m ∣ b) : (a+b)%m = a%m := by
  obtain ⟨x,rfl⟩ := d
  exact Nat.add_mul_mod_self_left _ _ _

private theorem crtSame {a b u v : Nat} (cop : Nat.Coprime a b)
    (h : u%a = v%a) (k : u%b = v%b) : u%(a*b) = v%(a*b) := by
  have f {x y : Nat} (xy : x ≤ y) (e : y%a = x%a) (g : y%b = x%b) :
      y%(a*b) = x%(a*b) := by
    have d : a*b ∣ y-x := cop.mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq e))
      (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq g))
    simpa [Nat.add_sub_of_le xy] using addDivisor (a := x) d
  cases Nat.le_total v u with
  | inl le => exact f le h k
  | inr le => exact (f le h.symm k.symm).symm

/-- Uniform row guarantee. The complementary divisor is kept explicit. -/
def Reach (w a d cap : Nat) (P : Nat → Prop) : Prop :=
  ∀ H : Nat, ∃ z, z ≤ cap ∧ z%a = H%a ∧ d ∣ z ∧ Tiled w z P

def Menu (a M : Nat) (P : Nat → Prop) : Prop :=
  ∀ r, 0 < r → r < a → ∃ h, h ≤ M ∧ h%a = r ∧ Tiled a h P

/-- A single residue row after scaling. The case of residue zero is empty. -/
theorem menuReach {a d M : Nat} {P : Nat → Prop} (pa : 0 < a) (pd : 0 < d)
    (cop : Nat.Coprime d a) (menu : Menu a M P) :
    Reach (d*a) a d (d*M) (Scaled d P) := by
  intro H
  have pos := Nat.mul_pos pd pa
  obtain ⟨i,k,eq,di,ak,_,_⟩ := splitAtMid cop rfl pos
    (show d*a < H + a*(d+1) by rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm a d]; omega)
  have e : i%a = H%a := by
    rw [← addDivisor (a := i) ak,eq,Nat.add_mul_mod_self_left]
  obtain ⟨x,hx⟩ := di
  rw [hx] at e
  have one (u : Nat) (r : u%a = x%a) : (d*u)%a = H%a := by
    rw [← e,Nat.mul_mod d u a,r,← Nat.mul_mod]
  by_cases z : x%a = 0
  · have ez := one 0 (by simp [z])
    simp only [Nat.mul_zero] at ez
    refine ⟨0, Nat.zero_le _,ez,Nat.dvd_zero _,[],by simp,by simp,?_,?_,by simp⟩
    · simp [area]
    · simp [freq]
  · obtain ⟨h,hi,hr,t⟩ := menu (x%a) (by omega) (Nat.mod_lt _ pa)
    exact ⟨d*h,Nat.mul_le_mul_left _ hi,one _ hr,Nat.dvd_mul_right _ _,t.scale pd⟩

theorem mergeReach {a b w d M N : Nat} {P Q : Nat → Prop} (cop : Nat.Coprime a b)
    (aRow : Reach w a (b*d) M P) (bRow : Reach w b (a*d) N Q)
    (dis : ∀ k, P k → Q k → False) : Reach w (a*b) d (M+N) (fun k => P k ∨ Q k) := by
  intro H
  obtain ⟨x,hx,ex,dx,tx⟩ := aRow H
  obtain ⟨y,hy,ey,dy,ty⟩ := bRow H
  have ax := Nat.dvd_trans (Nat.dvd_mul_right a d) dy
  have by' := Nat.dvd_trans (Nat.dvd_mul_right b d) dx
  have d₁ := Nat.dvd_trans (Nat.dvd_mul_left d b) dx
  have d₂ := Nat.dvd_trans (Nat.dvd_mul_left d a) dy
  refine ⟨x+y,Nat.add_le_add hx hy,crtSame cop ?_ ?_,Nat.dvd_add d₁ d₂,tx.above ty dis⟩
  · exact (addDivisor ax).trans ex
  · rw [Nat.add_comm]
    exact (addDivisor by').trans ey

theorem stripTheorem {w lo hi cap m : Nat} {P Q : Nat → Prop}
    (p : 0 < w) (tall : w < lo) (small : cap < lo+w)
    (rows : Reach w w 1 cap P) (spares : Capacity w m Q) (enough : hi/w ≤ 2+m)
    (dis : ∀ x, P x → Q x → False) (np : ¬P w) (nq : ¬Q w) :
    ∀ h, lo ≤ h → h ≤ hi → Tiled w h (fun x => (P x ∨ Q x) ∨ x=w) := by
  intro h hl hh
  obtain ⟨z,bound,residue,_,t⟩ := rows h
  exact finishStrip p (by omega) hh (by omega) residue t spares enough dis np nq

#print axioms menuReach
#print axioms mergeReach
#print axioms stripTheorem
#print axioms rectanglesOfPlans
end Friedman
