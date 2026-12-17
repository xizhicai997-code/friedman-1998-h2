import Split
set_option autoImplicit false
namespace Friedman

def T : Nat → Nat
  | 0 => 1840000000
  | j+1 => T j * (if j < 10 then 150 else 131072)
def den : Nat → Nat
  | 0 => 15
  | 1 => 126
  | 2 => 1000
  | j+3 => 4000 * 2^j

def Bal (d A B : Nat) := d*A ≤ d*B + (A+B)
def Budget (d e D t : Nat) := d*e*D + d*t ≤ e*t

theorem denPos (j : Nat) : 0 < den j := by
  match j with
  | 0 | 1 | 2 => decide
  | j+3 => exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

theorem denMono (j : Nat) : den j ≤ den (j+1) := by
  match j with
  | 0 | 1 | 2 => decide
  | j+3 =>
    change 4000*2^j ≤ 4000*2^(j+1)
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    omega

theorem Tstep (j : Nat) : T (j+1) = T j * (if j < 10 then 150 else 131072) := by
  rw [T]

theorem Tlarge (j : Nat) : j < T j := by
  induction j with
  | zero => decide
  | succ j ih => rw [Tstep]; split <;> omega

private theorem charge {d e t D A : Nat} (hd : d ≤ e)
    (cost : Budget d e D t) (ha : t ≤ A) : d*e*D + d*A ≤ e*A := by
  have ex := Nat.mul_le_mul_right (A-t) hd
  rw [Nat.mul_sub, Nat.mul_sub] at ex
  have h₁ := Nat.mul_le_mul_left d ha
  have h₂ := Nat.mul_le_mul_left e ha
  unfold Budget at cost
  omega

theorem cutBal {d e t D A B X Y : Nat} (pd : 0 < d) (hd : d ≤ e)
    (cost : Budget d e D t) (ha : t ≤ A) (hb : t ≤ B)
    (par : Bal e A B) (hx : Near A D X) (hy : Near B D Y) : Bal d X Y := by
  have mid : d*A + d*D + d*D ≤ d*B + (A+B) := by
    apply Nat.le_of_mul_le_mul_left (c := e) _ (by omega)
    have ea := charge hd cost ha
    have eb := charge hd cost hb
    have h := Nat.mul_le_mul_left d (show e*A ≤ e*B+(A+B) from par)
    simp only [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm] at ea eb h ⊢
    omega
  cases d with
  | zero => omega
  | succ k =>
    have x := Nat.mul_le_mul_left k hx.2
    have y := Nat.mul_le_mul_left (k+2) hy.1
    unfold Bal
    simp only [Nat.mul_add,
      Nat.succ_mul] at mid x y ⊢
    omega

theorem unscaleBal {d X Y r : Nat} (hr : 0 < r) (b : Bal d X Y)
    (x : r ∣ X) (y : r ∣ Y) : Bal d (X/r) (Y/r) := by
  unfold Bal at *
  apply Nat.le_of_mul_le_mul_left (c := r) _ hr
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm r d, Nat.mul_left_comm r d,
      Nat.mul_div_cancel' x, Nat.mul_div_cancel' y]
  exact b

/-- Size conditions on each of the four labels of layer j. -/
def SizeOK (j D r : Nat) : Prop :=
  1 < r ∧ 16000000*r + D ≤ T j ∧ T (j+1) + D ≤ 2 * r * T j

theorem shrinkLo {j D r A X : Nat} (sz : SizeOK j D r)
    (big : T j ≤ A) (h : Near A D X) (dv : r ∣ X) : 8000000 ≤ X/r := by
  obtain ⟨p,h1,_⟩ := sz
  apply Nat.le_of_mul_le_mul_right _ (show 0 < r by omega)
  rw [Nat.div_mul_cancel dv]
  unfold Near at h
  omega

theorem shrinkHi {j D r A X : Nat} (sz : SizeOK j D r)
    (big : A < T (j+1)) (h : Near A D X) (dv : r ∣ X) : X/r < T j := by
  obtain ⟨p,_,h1⟩ := sz
  rw [Nat.mul_assoc] at h1
  apply Nat.lt_of_mul_lt_mul_left (a := r)
  rw [Nat.mul_div_cancel' dv]
  unfold Near at h
  omega

end Friedman
