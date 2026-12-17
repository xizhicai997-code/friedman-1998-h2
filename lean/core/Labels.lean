import Balance
set_option autoImplicit false
namespace Friedman

def Prime (p : Nat) : Prop := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem copSmaller {p k : Nat} (pr : Prime p) (hk : 0 < k) (lt : k < p) :
    Nat.Coprime p k := by
  rcases pr.2 (Nat.gcd p k) (Nat.gcd_dvd_left p k) with h|h
  · exact h
  · have := Nat.gcd_le_right p hk
    omega

theorem copDistinct {p q : Nat} (a : Prime p) (b : Prime q) (lt : p < q) :
    Nat.Coprime p q := (copSmaller b (by have := a.1; omega) lt).symm

def stock (j : Nat) : Nat := ([
  97*101*103*107, 197*199*211*223, 401*409*419*421, 809*811*821*823,
  1601*1607*1609*1613, 3203*3209*3217*3221, 6421*6427*6449*6451,
  12421*12433*12437*12451, 24841*24847*24851*24859, 49667*49669*49681*49697
  ].drop j).foldr Nat.mul 1

def low (j : Nat) := 99328 * 16^(j-10)
def Safe (j k : Nat) : Prop :=
  Nat.Coprime (stock j) k ∧ ∀ p, low j < p → Prime p → Nat.Coprime p k

theorem safeMul {j a b : Nat} (ha : Safe j a) (hb : Safe j b) : Safe j (a*b) :=
  ⟨ha.1.mul_right hb.1, fun p l pr => (ha.2 p l pr).mul_right (hb.2 p l pr)⟩

theorem safeSmall {j k : Nat} (c : Nat.Coprime (stock j) k)
    (p : 0 < k) (l : k ≤ low j) : Safe j k :=
  ⟨c, fun _ lt pr => copSmaller pr p (by omega)⟩

structure Tag (j D r : Nat) : Prop where
  bound : SizeOK j D r
  next : Safe (j+1) r
  fresh : ∀ x, Safe j x → Nat.Coprime r x

structure Layer (j p q r s : Nat) : Prop where
  pq : Nat.Coprime p q
  pr : Nat.Coprime p r
  ps : Nat.Coprime p s
  qr : Nat.Coprime q r
  qs : Nat.Coprime q s
  rs : Nat.Coprime r s
  first : Tag j (p*q*r*s) p
  second : Tag j (p*q*r*s) q
  third : Tag j (p*q*r*s) r
  fourth : Tag j (p*q*r*s) s
  step : ∀ x, Safe j x → Safe (j+1) x
  budget : Budget (den j) (den (j+1)) (p*q*r*s) (T j)

def Supply (j : Nat) := ∃ p q r s, Layer j p q r s

def Early (j D r : Nat) : Prop :=
  SizeOK j D r ∧ Nat.Coprime (stock (j+1)) r ∧ r ≤ low (j+1) ∧ r ∣ stock j

private theorem useEarly {j D r : Nat} (h : Early j D r) : Tag j D r :=
  ⟨h.1, safeSmall h.2.1 (Nat.lt_trans Nat.zero_lt_one h.1.1) h.2.2.1,
    fun _ hx => hx.1.coprime_dvd_left h.2.2.2⟩

private theorem fromTable (j p q r s : Nat)
    (ok : Nat.Coprime p q ∧ Nat.Coprime p r ∧ Nat.Coprime p s ∧
          Nat.Coprime q r ∧ Nat.Coprime q s ∧ Nat.Coprime r s ∧
          Early j (p*q*r*s) p ∧ Early j (p*q*r*s) q ∧
          Early j (p*q*r*s) r ∧ Early j (p*q*r*s) s ∧
          stock (j+1) ∣ stock j ∧ low j ≤ low (j+1) ∧
          Budget (den j) (den (j+1)) (p*q*r*s) (T j)) : Supply j := by
  obtain ⟨a,b,c,d,e,f,u,v,w,z,dv,le,cost⟩ := ok
  exact ⟨p,q,r,s,a,b,c,d,e,f,useEarly u,useEarly v,useEarly w,useEarly z,
    fun _ hx => ⟨hx.1.coprime_dvd_left dv, fun t ht => hx.2 t (Nat.lt_of_le_of_lt le ht)⟩,cost⟩

set_option maxRecDepth 4096 in
theorem earlySupply (j : Nat) (h : j < 10) : Supply j := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply fromTable 0 97 101 103 107
    unfold Early SizeOK Budget
    decide +kernel
  · apply fromTable 1 197 199 211 223
    unfold Early SizeOK Budget
    decide +kernel
  · apply fromTable 2 401 409 419 421
    unfold Early SizeOK Budget
    decide +kernel
  · apply fromTable 3 809 811 821 823
    unfold Early SizeOK Budget
    decide +kernel
  · apply fromTable 4 1601 1607 1609 1613
    unfold Early SizeOK Budget
    decide +kernel
  · apply fromTable 5 3203 3209 3217 3221
    unfold Early SizeOK Budget
    decide +kernel
  · apply fromTable 6 6421 6427 6449 6451
    unfold Early SizeOK Budget
    decide +kernel
  · apply fromTable 7 12421 12433 12437 12451
    unfold Early SizeOK Budget
    decide +kernel
  · apply fromTable 8 24841 24847 24851 24859
    unfold Early SizeOK Budget
    decide +kernel
  · apply fromTable 9 49667 49669 49681 49697
    unfold Early SizeOK Budget
    decide +kernel

end Friedman
