import WidthGoal
set_option autoImplicit false
namespace Friedman.Test

def tableCheck (a M : Nat) := (List.range (a-1)).all fun r =>
  rows.any fun z => decide (z.w = a ∧ z.r = r+1 ∧ z.h ≤ M)

theorem tableOK {a M : Nat} (h : tableCheck a M = true) : HeightTable a M := by
  intro r pr lt
  have e := List.all_eq_true.mp h (r-1) (List.mem_range.mpr (by omega))
  obtain ⟨z,m,f⟩ := List.any_eq_true.mp e
  obtain ⟨a,b,c⟩ := of_decide_eq_true f
  exact ⟨z,m,a,by omega,c⟩

def apartCheck (A B : List Nat) : Bool := A.all fun k => decide (k ∉ B)
theorem apartOK {A B : List Nat} (h : apartCheck A B = true) : ApartSizes A B :=
  by
    simp only [apartCheck,List.all_eq_true,decide_eq_true_eq] at h
    exact h

theorem productOK (fs : List Nat) (h : fs.all certified = true) :
    ProductOK (fs.foldr Nat.mul 1) := ⟨fs,rfl,List.all_eq_true.mp h⟩

def single (a d : Nat) := (List.range (a-1)).map fun i => d*(i+1)

theorem leaf (a d M : Nat) (pa : 0 < a) (pd : 0 < d) (cop : Nat.Coprime d a)
    (clean : ProductOK d) (tab : HeightTable a M) :
    RowCode (d*a) a d (d*M) (single a d) := by
  refine RowCode.leaf rfl pa pd cop clean tab ?_
  intro t l h
  apply List.mem_map.mpr
  exact ⟨t-1,List.mem_range.mpr (by omega),by rw [show t-1+1=t by omega]⟩

def spareCheck (d u v : Nat) (B : List Nat) :=
  spares.any fun e => e.1 == (u,v) && e.2.all (fun t => decide (d*t.s ∈ B))

theorem addSpare {w m : Nat} {A : List Nat} (d u v : Nat) (B : List Nat)
    (old : ReserveCode w m A) (width : w = d*(u*v)) (pd : 0 < d) (clean : ProductOK d)
    (ok : spareCheck d u v B = true) (dis : ApartSizes A B) : ReserveCode w (m+1) (A++B) := by
  obtain ⟨⟨p,ts⟩,mem,h⟩ := List.any_eq_true.mp ok
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨rfl,upper⟩ := h
  exact ReserveCode.add old width pd clean mem upper dis

end Friedman.Test
