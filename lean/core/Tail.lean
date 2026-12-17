import Labels
set_option autoImplicit false
namespace Friedman

def Bertrand : Prop := ∀ n : Nat, 0 < n → ∃ p, Prime p ∧ n < p ∧ p ≤ 2*n

private theorem stockGone (j : Nat) (h : 10 ≤ j) : stock j = 1 := by
  unfold stock
  rw [List.drop_eq_nil_of_le (by exact h)]
  rfl

private theorem lowBound (j : Nat) : 99328 ≤ low j := by
  have h : 0 < 16^(j-10) := Nat.pow_pos (by decide)
  unfold low
  omega

private theorem lowStep (j : Nat) (h : 10 ≤ j) : low (j+1) = low j * 16 := by
  unfold low
  rw [show j+1-10 = j-10+1 by omega, Nat.pow_succ, Nat.mul_assoc]

private theorem bigStep (j : Nat) (h : 10 ≤ j) : T (j+1) = T j * 131072 := by
  rw [Tstep, if_neg (by omega)]

private theorem denStep (j : Nat) (h : 10 ≤ j) : den (j+1) = den j * 2 := by
  obtain ⟨k,rfl⟩ : ∃ k, j = k+3 := ⟨j-3,by omega⟩
  change 4000*2^(k+1) = 4000*2^k*2
  rw [Nat.pow_succ, Nat.mul_assoc]

private def cap (j : Nat) := low (j+1)*low (j+1)*low (j+1)*low (j+1)

private theorem capStep (j : Nat) (h : 10 ≤ j) : cap (j+1) = cap j * 65536 := by
  unfold cap
  rw [lowStep (j+1) (by omega)]
  change _ = _ * (16*16*16*16)
  ac_rfl

private theorem capBounds (j : Nat) (h : 10 ≤ j) :
    2*den j*cap j ≤ T j ∧ 16000000*low (j+1) + cap j ≤ T j := by
  obtain ⟨n,rfl⟩ : ∃ n, j = 10+n := ⟨j-10,by omega⟩
  clear h
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    let j := 10+n
    have h : 10 ≤ j := by unfold j; omega
    change 2*den (j+1)*cap (j+1) ≤ T (j+1) ∧ 16000000*low (j+1+1) + cap (j+1) ≤ T (j+1)
    change 2*den j*cap j ≤ T j ∧ 16000000*low (j+1) + cap j ≤ T j at ih
    rw [denStep j h, capStep j h, lowStep (j+1) (by omega), bigStep j h]
    constructor
    · have e : 2*(den j*2)*(cap j*65536) = 2*den j*cap j*131072 := by
        change _ = _ * (2*65536)
        ac_rfl
      rw [e]
      exact Nat.mul_le_mul_right _ ih.1
    · omega

private theorem tailBudget {j D : Nat} (h : 10 ≤ j) (hd : D ≤ cap j) :
    Budget (den j) (den (j+1)) D (T j) := by
  have bd := (capBounds j h).1
  have est := Nat.le_trans (Nat.mul_le_mul_left (2*den j) hd) bd
  have hmul := Nat.mul_le_mul_left (den j) est
  unfold Budget
  rw [denStep j h]
  have eq : den j * (den j * 2) * D = den j * (2 * den j * D) := by ac_rfl
  have eq' : den j * 2 * T j = 2 * (den j*T j) := by ac_rfl
  rw [eq, eq']
  omega

private theorem tailTag {j D r : Nat} (h : 10 ≤ j) (bd : D ≤ cap j)
    (p : Prime r) (lo : low j < r) (hi : r ≤ low (j+1)) : Tag j D r := by
  have bounds := capBounds j h
  have large := lowBound j
  have cost : 16000000*r + D ≤ T j := by omega
  refine ⟨⟨p.1,cost,?_⟩, safeSmall ?_ (by omega) hi, fun _ hx => hx.2 r lo p⟩
  · rw [bigStep j h]
    have hi' := Nat.mul_le_mul_right (T j) (show 131073 ≤ 2*r by omega)
    omega
  · rw [stockGone _ (by omega)]
    exact Nat.gcd_one_left _

theorem allSupply (bt : Bertrand) (j : Nat) : Supply j := by
  by_cases early : j < 10
  · exact earlySupply j early
  have hj : 10 ≤ j := by omega
  have pos := lowBound j
  obtain ⟨p,hp,lp,up⟩ := bt (low j) (by omega)
  obtain ⟨q,hq,lq,uq⟩ := bt (2*low j) (by omega)
  obtain ⟨r,hr,lr,ur⟩ := bt (4*low j) (by omega)
  obtain ⟨s,hs,ls,us⟩ := bt (8*low j) (by omega)
  have next := lowStep j hj
  have pu : p ≤ low (j+1) := by omega
  have qu : q ≤ low (j+1) := by omega
  have ru : r ≤ low (j+1) := by omega
  have su : s ≤ low (j+1) := by omega
  have bd : p*q*r*s ≤ cap j :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul pu qu) ru) su
  refine ⟨p,q,r,s,copDistinct hp hq (by omega),copDistinct hp hr (by omega),
    copDistinct hp hs (by omega),copDistinct hq hr (by omega),copDistinct hq hs (by omega),
    copDistinct hr hs (by omega),tailTag hj bd hp lp pu,tailTag hj bd hq (by omega) qu,
    tailTag hj bd hr (by omega) ru,tailTag hj bd hs (by omega) su,?_,tailBudget hj bd⟩
  intro x hx
  exact ⟨by rw [stockGone _ (by omega)]; exact Nat.gcd_one_left _,
    fun t ht => hx.2 t (by omega)⟩

end Friedman
