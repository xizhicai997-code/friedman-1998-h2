import Geometry
import Labels
set_option autoImplicit false
namespace Friedman

def Small : Prop := ∀ n : Nat, 22 ≤ n → n < 8000000 → Square n

def Rectangles : Prop := ∀ X Y : Nat, 8000000 ≤ X → X ≤ Y → Y ≤ 2116000000 →
  20*Y ≤ 23*X → Tiled X Y (Safe 0)

def Level (j : Nat) : Prop := ∀ A B : Nat, 8000000 ≤ A → 8000000 ≤ B →
  (A < T j ∨ B < T j) → Bal (den j) A B → Bal (den j) B A → Tiled A B (Safe j)

theorem baseLevel (R : Rectangles) : Level 0 := by
  intro A B la lb small ab ba
  change A < 1840000000 ∨ B < 1840000000 at small
  change 15*A ≤ 15*B + (A+B) at ab
  change 15*B ≤ 15*A + (B+A) at ba
  by_cases h : A ≤ B
  · exact R A B la h (by omega) (by omega)
  · exact (R B A lb (by omega) (by omega) (by omega)).flip

private theorem loosen {d e A B : Nat} (le : d ≤ e) (h : Bal e A B) : Bal d A B := by
  unfold Bal at *
  by_cases lt : A ≤ B
  · exact Nat.le_trans (Nat.mul_le_mul_left d lt) (Nat.le_add_right _ _)
  · have hh := Nat.mul_le_mul_right (A-B) le
    rw [Nat.mul_sub, Nat.mul_sub] at hh
    omega

private theorem disjoint {j D a b : Nat} (ha : Tag j D a) (c : Nat.Coprime a b)
    (k : Nat) (hp : Scaled a (Safe j) k) (hq : Scaled b (Safe j) k) : False := by
  obtain ⟨x,_,hx⟩ := hp
  obtain ⟨y,hy,ey⟩ := hq
  have co : Nat.Coprime a k := ey.symm ▸ c.mul_right (ha.fresh y hy)
  have := co.eq_one_of_dvd ⟨x,hx⟩
  have := ha.bound.1
  omega

private theorem carry {j D a : Nat} (ha : Tag j D a)
    (step : ∀ k, Safe j k → Safe (j+1) k) (k : Nat) (hk : Scaled a (Safe j) k) :
    Safe (j+1) k := by
  obtain ⟨x,hx,rfl⟩ := hk
  exact safeMul ha.next (step _ hx)

private theorem subRect {j D A B : Nat} (ih : Level j)
    (la : T j ≤ A) (lb : T j ≤ B) (lt : A < T (j+1) ∨ B < T (j+1))
    (ab : Bal (den (j+1)) A B) (ba : Bal (den (j+1)) B A)
    (cost : Budget (den j) (den (j+1)) D (T j))
    {r X Y : Nat} (tag : Tag j D r) (x : Near A D X) (y : Near B D Y)
    (dx : r ∣ X) (dy : r ∣ Y) : Tiled X Y (Scaled r (Safe j)) := by
  have pos := Nat.lt_trans Nat.zero_lt_one tag.bound.1
  have small : X/r < T j ∨ Y/r < T j :=
    lt.imp (fun h => shrinkHi tag.bound h x dx) (fun h => shrinkHi tag.bound h y dy)
  have xy := cutBal (denPos j) (denMono j) cost la lb ab x y
  have yx := cutBal (denPos j) (denMono j) cost lb la ba y x
  have rect := ih (X/r) (Y/r) (shrinkLo tag.bound la x dx) (shrinkLo tag.bound lb y dy)
    small (unscaleBal pos xy dx dy) (unscaleBal pos yx dy dx)
  have full := rect.scale pos
  rw [Nat.mul_div_cancel' dx, Nat.mul_div_cancel' dy] at full
  exact full

set_option maxHeartbeats 800000 in
theorem raiseLevel {j : Nat} (supply : Supply j) (ih : Level j) : Level (j+1) := by
  intro A B la lb lt ab ba
  obtain ⟨p,q,r,s,g⟩ := supply
  by_cases h : A < T j ∨ B < T j
  · exact (ih A B la lb h (loosen (denMono j) ab) (loosen (denMono j) ba)).weaken g.step
  have bigA : T j ≤ A := by omega
  have bigB : T j ≤ B := by omega
  have pw := g.first.bound.1
  have qw := g.second.bound.1
  have rw' := g.third.bound.1
  have sw := g.fourth.bound.1
  let D := p*q*r*s
  have pos : 0 < D := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
    (by omega)) (by omega)
  have tiny : D < T j := by
    have e : 16000000*p + D ≤ T j := g.first.bound.2.1
    omega
  have ac : Nat.Coprime (p*q) (r*s) :=
    (g.pr.mul_right g.ps).mul_left (g.qr.mul_right g.qs)
  have bc : Nat.Coprime (p*r) (q*s) :=
    (g.pq.mul_right g.ps).mul_left (g.qr.symm.mul_right g.rs)
  obtain ⟨a,c,ea,da,dc,na,nc⟩ :=
    splitAtMid ac (show (p*q)*(r*s) = D by unfold D; ac_rfl) pos (by omega : D < A)
  obtain ⟨b,d,eb,db,dd,nb,nd⟩ :=
    splitAtMid bc (show (p*r)*(q*s) = D by unfold D; ac_rfl) pos (by omega : D < B)
  have sub := @subRect j D A B ih bigA bigB lt ab ba g.budget
  have ap : p ∣ a := Nat.dvd_trans (Nat.dvd_mul_right p q) da
  have aq : q ∣ a := Nat.dvd_trans (Nat.dvd_mul_left q p) da
  have cr : r ∣ c := Nat.dvd_trans (Nat.dvd_mul_right r s) dc
  have cs : s ∣ c := Nat.dvd_trans (Nat.dvd_mul_left s r) dc
  have bp : p ∣ b := Nat.dvd_trans (Nat.dvd_mul_right p r) db
  have br : r ∣ b := Nat.dvd_trans (Nat.dvd_mul_left r p) db
  have dq : q ∣ d := Nat.dvd_trans (Nat.dvd_mul_right q s) dd
  have ds : s ∣ d := Nat.dvd_trans (Nat.dvd_mul_left s q) dd
  have tl := sub g.first na nb ap bp
  have bl := sub g.second na nd aq dq
  have tr := sub g.third nc nb cr br
  have btm := sub g.fourth nc nd cs ds
  have left := tl.above bl (disjoint g.first g.pq)
  have right := tr.above btm (disjoint g.third g.rs)
  rw [← ea, ← eb]
  refine (left.beside right ?_).weaken ?_
  · intro k hk hl
    rcases hk with h₁|h₂ <;> rcases hl with h₃|h₄
    · exact disjoint g.first g.pr k h₁ h₃
    · exact disjoint g.first g.ps k h₁ h₄
    · exact disjoint g.second g.qr k h₂ h₃
    · exact disjoint g.second g.qs k h₂ h₄
  · intro k hk
    rcases hk with (h₁|h₂)|(h₃|h₄)
    · exact carry g.first g.step k h₁
    · exact carry g.second g.step k h₂
    · exact carry g.third g.step k h₃
    · exact carry g.fourth g.step k h₄

theorem reduction (labels : ∀ j, Supply j) (S : Small) (R : Rectangles) : Conjecture := by
  have levels : ∀ j, Level j := by
    intro j
    induction j with
    | zero => exact baseLevel R
    | succ j ih => exact raiseLevel (labels j) ih
  intro n hn
  by_cases h : n < 8000000
  · exact S n hn h
  · have le : 8000000 ≤ n := by omega
    have bal : Bal (den n) n n := Nat.le_add_right _ _
    exact (levels n n n le le (Or.inl (Tlarge n)) bal bal).weaken (fun _ _ => trivial)

end Friedman
