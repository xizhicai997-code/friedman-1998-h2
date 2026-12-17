import Small
set_option autoImplicit false
namespace Friedman
namespace Batch

/-- All choices made in this decoder are untrusted. sqTest rechecks the final coordinates. -/
def orient (a b u : Nat) (L : List Tile) : List Tile :=
  let corner := (L.find? (fun z => z.s == u)).getD ⟨0,0,0⟩
  L.map fun z => ⟨if corner.x == 0 then z.x else a-z.x-z.s,
                  if corner.y == 0 then z.y else b-z.y-z.s, z.s⟩

def extend : Nat → Nat → Nat → Nat → List Tile → List Tile
  | 0, _, _, _, L => L
  | reps+1, n, u, v, L =>
    let d := n-u
    let m := n+d
    let rest := L.filterMap fun z =>
      if z.x == 0 && z.y == 0 then none
      else some (⟨n-z.x-z.s,n-z.y-z.s,z.s⟩ : Tile)
    extend reps m v n (⟨d,d,n⟩::⟨0,n,d⟩::⟨n,0,d⟩::rest)

def reconstruct (s : String) : List Tile :=
  match (s.splitOn " ").map String.toNat! with
  | a::b::u::v::reps::ns =>
    let L := parseTiles ns
    let n := a+b
    let first := orient a b u L
    let last := (orient a b v L).map fun z => (⟨n-z.y-z.s,n-z.x-z.s,z.s⟩ : Tile)
    extend reps n u v (⟨a,0,b⟩::⟨0,b,a⟩::(first ++ last))
  | _ => []

def one (n : Nat) (s : String) : Bool :=
  if s.isEmpty then decide (n ∈ gapList) else
  match s.toNat? with
  | some d => decide (1 < d ∧ d < n ∧ d ∣ n)
  | none => sqTest n (reconstruct s)

theorem one_ok {n : Nat} {s : String} (h : one n s = true) (p : Prime n)
    (g : n ∉ gapList) : Square n := by
  unfold one at h
  split at h
  · exact False.elim (g (of_decide_eq_true h))
  · split at h
    · obtain ⟨a,b,c⟩ := of_decide_eq_true h
      have e := p.2 _ c
      omega
    · exact sqTest_ok h

def holds (lo hi : Nat) := ∀ n, lo ≤ n → n < hi → Prime n → n ∉ gapList → Square n

def inspect (i : Nat) (hi : Nat) : List String → Bool
  | [] => i == hi
  | s::ss => if one i s then inspect (i+1) hi ss else false

theorem inspect_ok {lo hi : Nat} {ss : List String} (h : inspect lo hi ss = true) :
    holds lo hi := by
  induction ss generalizing lo with
  | nil =>
    simp [inspect] at h
    intro n l t
    omega
  | cons s ss ih =>
    rw [inspect] at h
    split at h
    · rename_i ok
      intro n l t p g
      by_cases eq : lo = n
      · subst n
        exact one_ok ok p g
      · exact ih h n (by omega) t p g
    · contradiction

theorem combine {lo mid hi : Nat} (a : holds lo mid) (b : holds mid hi) : holds lo hi := by
  intro n l h
  by_cases e : n < mid
  · exact a n l e
  · exact b n (by omega) h

def verify (lo hi : Nat) (cert : String) : Bool := inspect lo hi (cert.splitOn "|")

theorem result {lo hi : Nat} {cert : String} (h : verify lo hi cert = true) : holds lo hi :=
  inspect_ok (ss := cert.splitOn "|") h

theorem interval {hi : Nat} (all : holds 500 hi) :
    ∀ n : Nat, 22 ≤ n → n < hi → Square n := by
  intro n hn hhi
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 500
    · exact first478 n hn h
    by_cases g : n ∈ gapList
    · exact gapSquares n g
    by_cases pr : Prime n
    · exact all n (by omega) hhi pr g
    have notall : ¬ ∀ d, d ∣ n → d = 1 ∨ d = n := fun hh => pr ⟨by omega,hh⟩
    obtain ⟨d,hd⟩ := Classical.not_forall.mp notall
    have dvd : d ∣ n := Classical.byContradiction (fun no => hd (fun he => (no he).elim))
    have nd := fun e : d = 1 => hd (fun _ => Or.inl e)
    have ne := fun e : d = n => hd (fun _ => Or.inr e)
    have dl := Nat.le_of_dvd (by omega : 0 < n) dvd
    by_cases large : 22 ≤ d
    · exact enlarge (ih d (by omega) large (by omega)) (by omega) dvd
    obtain ⟨k,hk⟩ := dvd
    have dk : k ∣ n := ⟨d,by rw [hk,Nat.mul_comm]⟩
    have pk : 0 < k := by
      by_cases z : k = 0
      · simp [z] at hk; omega
      · omega
    have pd : 0 < d := by
      by_cases z : d = 0
      · simp [z] at hk; omega
      · omega
    have lt : k < n := by
      have := Nat.mul_lt_mul_of_pos_right (show 1 < d by omega) pk
      rw [Nat.one_mul] at this
      omega
    have big : 22 ≤ k := by
      by_cases small : k ≤ 21
      · have := Nat.mul_le_mul (show d ≤ 21 by omega) small
        omega
      · omega
    exact enlarge (ih k lt big (by omega)) (by omega) dk
end Batch
end Friedman
