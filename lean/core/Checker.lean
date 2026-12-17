import Geometry
set_option autoImplicit false
namespace Friedman

instance (w h : Nat) (a : Tile) : Decidable (Fits w h a) := by
  unfold Fits
  infer_instance

instance (a b : Tile) : Decidable (Apart a b) := by
  unfold Apart
  infer_instance

def separated : List Tile → Bool
  | [] => true
  | a::L => L.all (fun b => decide (Apart a b)) && separated L

theorem separated_ok {L : List Tile} (e : separated L = true) : L.Pairwise Apart := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a L ih =>
    simp only [separated, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at e
    exact List.pairwise_cons.mpr ⟨e.1, ih e.2⟩

def test (w h : Nat) (ok : Nat → Bool) (L : List Tile) : Bool :=
  decide (area L = w*h) && separated L &&
    L.all (fun a => decide (Fits w h a) && decide (freq a.s L ≤ 2) && ok a.s)

theorem test_ok {w h : Nat} {ok : Nat → Bool} {L : List Tile}
    (e : test w h ok L = true) : Valid w h (fun s => ok s = true) L := by
  simp only [test, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at e
  refine ⟨fun a ha => (e.2 a ha).1.1, separated_ok e.1.2, e.1.1, ?_,
    fun a ha => (e.2 a ha).2⟩
  intro k
  by_cases hx : k ∈ L.map Tile.s
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact (e.2 a ha).1.2
  · unfold freq
    rw [List.count_eq_zero_of_not_mem hx]
    exact Nat.zero_le _

def sqTest (n : Nat) (L : List Tile) := test n n (fun _ => true) L
theorem sqTest_ok {n : Nat} {L : List Tile} (e : sqTest n L = true) : Square n :=
  Tiled.weaken (P := fun _ => true = true) ⟨L, test_ok e⟩ (fun _ _ => trivial)

def parseTiles : List Nat → List Tile
  | x::y::s::L => ⟨x,y,s⟩ :: parseTiles L
  | _ => []

def decode (str : String) : List Tile :=
  parseTiles ((str.splitOn " ").map String.toNat!)

def ex22 : List Tile :=
  [⟨0,0,12⟩,⟨12,0,6⟩,⟨18,0,4⟩,⟨18,4,4⟩,⟨12,6,3⟩,⟨15,6,2⟩,⟨17,6,1⟩,
   ⟨17,7,1⟩,⟨15,8,7⟩,⟨12,9,3⟩,⟨0,12,10⟩,⟨10,12,5⟩,⟨15,15,7⟩,⟨10,17,5⟩]

set_option maxRecDepth 4096 in
theorem square22 : Square 22 := sqTest_ok (L := ex22) (by decide +kernel)

-- Shift one tile one unit to the right. The area and the counts remain unchanged.
set_option maxRecDepth 4096 in
theorem damaged22 : sqTest 22 (⟨1,0,12⟩ :: ex22.tail) = false := by decide +kernel

end Friedman
