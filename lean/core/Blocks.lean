import ExtraData
import Labels
set_option autoImplicit false
namespace Friedman

def gapTiles := (gapCoordinates.splitOn "|").map decode
def gapTable := gapList.zip gapTiles

theorem gapSquares (n : Nat) (hn : n ∈ gapList) : Square n := by
  have h : gapTable.map Prod.fst = gapList ∧ gapList.length = 12 ∧
      gapTable.all (fun t => sqTest t.1 t.2) = true := by native_decide
  rw [← h.1] at hn
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hn
  exact sqTest_ok (List.all_eq_true.mp h.2.2 t ht)

structure Row where
  w : Nat
  r : Nat
  h : Nat
  tiles : List Tile

def readRow (s : String) : Row :=
  match (s.splitOn " ").map String.toNat! with
  | w::r::h::t => ⟨w,r,h,parseTiles t⟩
  | _ => ⟨0,0,0,[]⟩

def rows := (rowCoordinates.splitOn "|").map readRow
def certified (s : Nat) := decide (0 < s ∧ s < 12416 ∧ Nat.Coprime (stock 0) s)
theorem certifiedSafe {s : Nat} (h : certified s = true) : Safe 0 s := by
  obtain ⟨a,b,c⟩ := of_decide_eq_true h
  exact safeSmall c a (Nat.le_trans (Nat.le_of_lt b) (by decide))

def rowOK (z : Row) : Bool :=
  decide (0 < z.h ∧ z.h % z.w = z.r) &&
  test z.w z.h (fun s => decide (s < z.w) && certified s) z.tiles

def hasResidues (w : Nat) : Bool :=
  (List.range (w-1)).all fun r => rows.any (fun z => z.w == w && z.r == r+1)

theorem rowEvidence :
    widths.length = 63 ∧ rows.length = 3323 ∧ rows.all rowOK = true ∧
      widths.all hasResidues = true := by native_decide

theorem allResidues {w r : Nat} (hw : w ∈ widths) (p : 0 < r) (lt : r < w) :
    ∃ h, 0 < h ∧ h % w = r ∧ Tiled w h (fun s => s < w ∧ Safe 0 s) := by
  have ex := List.all_eq_true.mp rowEvidence.2.2.2 w hw
  unfold hasResidues at ex
  have a := List.all_eq_true.mp ex (r-1) (List.mem_range.mpr (by omega))
  obtain ⟨z,hz,e⟩ := List.any_eq_true.mp a
  simp only [Bool.and_eq_true, beq_iff_eq] at e
  have he : z.r = r := by omega
  have ze := List.all_eq_true.mp rowEvidence.2.2.1 z hz
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at ze
  rw [← e.1, ← he]
  refine ⟨z.h,ze.1.1,ze.1.2,?_⟩
  have t : Tiled z.w z.h (fun s => (decide (s < z.w) && certified s) = true) :=
    ⟨_,test_ok ze.2⟩
  apply t.weaken
  intro s hs
  have ee := Bool.and_eq_true_iff.mp hs
  exact ⟨of_decide_eq_true ee.1,certifiedSafe ee.2⟩

def readReserve (s : String) : (Nat × Nat) × List Tile :=
  match (s.splitOn " ").map String.toNat! with
  | u::v::t => ((u,v),parseTiles t)
  | _ => ((0,0),[])

def spares := (reserveCoordinates.splitOn "|").map readReserve
def keys := spares.map Prod.fst
def spareOK (t : (Nat × Nat) × List Tile) : Bool :=
  let u := t.1.1
  let v := t.1.2
  test (u*v) (u*v) (fun s => decide (¬u ∣ s ∧ ¬v ∣ s) && certified s) t.2

theorem reserveEvidence :
    keys.length = 1077 ∧ keys.Nodup ∧ spares.all spareOK = true := by native_decide

theorem reserveSquare {u v : Nat} (h : (u,v) ∈ keys) :
    Tiled (u*v) (u*v) (fun s => (¬u ∣ s ∧ ¬v ∣ s) ∧ Safe 0 s) := by
  obtain ⟨⟨⟨a,b⟩,ts⟩,ht,he⟩ := List.mem_map.mp h
  change (a,b) = (u,v) at he
  cases he
  have hz := List.all_eq_true.mp reserveEvidence.2.2 _ ht
  have t : Tiled (u*v) (u*v) (fun s => (decide (¬u ∣ s ∧ ¬v ∣ s) && certified s) = true) :=
    ⟨ts,test_ok hz⟩
  apply t.weaken
  intro s hs
  have ee := Bool.and_eq_true_iff.mp hs
  exact ⟨of_decide_eq_true ee.1,certifiedSafe ee.2⟩
end Friedman
