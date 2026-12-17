import Geometry
set_option autoImplicit false
namespace Friedman

/-- The value is one exactly when i belongs to [a,a+s). -/
def mark (a s i : Nat) := if a ≤ i ∧ i < a+s then 1 else 0

def hit (a : Tile) (x y : Nat) := mark a.x a.s x * mark a.y a.s y
def hits : List Tile → Nat → Nat → Nat
  | [], _, _ => 0
  | a::L, x, y => hit a x y + hits L x y

private def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => total n f + f n

private theorem addTotal (n : Nat) (f g : Nat → Nat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

private theorem mulTotal (n k : Nat) (f : Nat → Nat) :
    total n (fun i => k * f i) = k * total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih,Nat.mul_add]

private theorem totalMark (a s n : Nat) : total n (mark a s) = min (n-a) s := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih]
    unfold mark
    split <;> omega

private theorem totalHit {a : Tile} {w h : Nat} (inb : Fits w h a) :
    total w (fun x => total h (hit a x)) = a.s * a.s := by
  unfold Fits at inb
  have eq (x : Nat) : total h (hit a x) = a.s * mark a.x a.s x := by
    unfold hit
    rw [mulTotal h _ (mark a.y a.s), totalMark, Nat.min_eq_right (by omega),Nat.mul_comm]
  simp only [eq]
  rw [mulTotal w _ (mark a.x a.s), totalMark, Nat.min_eq_right (by omega)]

private theorem totalHits {w h : Nat} {L : List Tile} (inb : ∀ a ∈ L, Fits w h a) :
    total w (fun x => total h (hits L x)) = area L := by
  induction L with
  | nil =>
    have z (n : Nat) : total n (fun _ => 0) = 0 := by
      induction n <;> simp_all [total]
    simp [hits,z,area]
  | cons a L ih =>
    have e (x : Nat) : total h (hits (a::L) x) =
        total h (hit a x) + total h (hits L x) := addTotal h _ _
    simp only [e]
    rw [addTotal w (fun x => total h (hit a x)) (fun x => total h (hits L x)),
        totalHit (inb a (by simp)), ih (fun b hb => inb b (by simp [hb]))]
    simp [area]

private theorem apartHit {a b : Tile} {x y : Nat} (dis : Apart a b)
    (ha : hit a x y ≠ 0) : hit b x y = 0 := by
  unfold Apart at dis
  simp only [hit,mark] at ha ⊢
  split at ha <;> split at ha <;> simp_all only [Nat.zero_mul, Nat.mul_zero, ne_eq, not_true_eq_false]
  split <;> split <;> first | rfl | omega

private theorem atMost {L : List Tile} (dis : L.Pairwise Apart) (x y : Nat) :
    hits L x y ≤ 1 := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons a L ih =>
    obtain ⟨h,p⟩ := List.pairwise_cons.mp dis
    rw [hits]
    by_cases hz : hit a x y = 0
    · rw [hz, Nat.zero_add]
      exact ih p
    have z : ∀ b ∈ L, hit b x y = 0 := fun b hb => apartHit (h b hb) hz
    have empty : hits L x y = 0 := by
      clear p h ih dis
      induction L with
      | nil => rfl
      | cons b K ik =>
        rw [hits,z b (by simp),ik (fun c hc => z c (by simp [hc]))]
    rw [empty,Nat.add_zero]
    unfold hit mark
    split <;> split <;> decide

private theorem bounded {n b : Nat} {f : Nat → Nat} (h : ∀ i, i < n → f i ≤ b) :
    total n f ≤ n*b := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => h _ (by omega))) (h n (by omega))

private theorem saturated {n b : Nat} {f : Nat → Nat}
    (h : ∀ i, i < n → f i ≤ b) (eq : total n f = n*b) :
    ∀ i, i < n → f i = b := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have h' : ∀ i, i < n → f i ≤ b := fun i hi => h _ (by omega)
    have hn := h n (by omega)
    have t := bounded h'
    rw [total, Nat.succ_mul] at eq
    intro i hi
    by_cases he : i = n
    · subst i; omega
    · exact ih h' (by omega) i (by omega)

/-- Exact coverage of every unit cell follows from the certificate predicate. -/
theorem Valid.cover {w h : Nat} {P : Nat → Prop} {L : List Tile}
    (v : Valid w h P L) {x y : Nat} (hx : x < w) (hy : y < h) : hits L x y = 1 := by
  have t := (totalHits v.inside).trans v.mass
  have col (i : Nat) (_ : i < w) : total h (hits L i) ≤ h := by
    have e := bounded (n := h) (b := 1) (f := hits L i) (fun k _ => atMost v.sep i k)
    simpa using e
  have eq := saturated col t x hx
  exact saturated (n := h) (b := 1) (f := hits L x) (fun k _ => atMost v.sep x k)
    (by simpa using eq) y hy
end Friedman
