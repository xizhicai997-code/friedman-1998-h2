import Examples
import Blocks
import Reduction
set_option autoImplicit false
namespace Friedman

theorem enlarge {m n : Nat} (v : Square m) (p : 0 < n) (d : m ∣ n) : Square n := by
  obtain ⟨k,hk⟩ := d
  have pos : 0 < k := by
    by_cases e : k = 0
    · simp [e] at hk; omega
    · omega
  have scaled := Tiled.scale (P := AnySide) (w := m) (h := m) v pos
  rw [Nat.mul_comm k m, ← hk] at scaled
  exact scaled.weaken (fun _ _ => trivial)

def PrimeCases : Prop := ∀ n, 500 ≤ n → n < 8000000 → Prime n →
  n ∉ gapList → Square n

theorem smallOfPrimes (s : PrimeCases) : Small := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro lo hi
    by_cases h : n < 500
    · exact first478 n lo h
    by_cases g : n ∈ gapList
    · exact gapSquares n g
    by_cases pr : Prime n
    · exact s n (by omega) hi pr g
    have notall : ¬ ∀ d, d ∣ n → d = 1 ∨ d = n :=
      fun hh => pr ⟨by omega,hh⟩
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
end Friedman
