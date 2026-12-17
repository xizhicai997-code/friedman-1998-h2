import Fast
import WidthGoal
set_option autoImplicit false
namespace Fast
open Friedman

/-- A valid vertex realizes a strip, and every accepted edge has disjoint supports. -/
def CertifiedGraph (lo hi : Nat) (g : Graph) : Prop :=
  ∃ S : Nat → List Nat,
   (∀ i, valid g i = true → StripCode lo hi (vertex g i).1 (S i)) ∧
   (∀ i j, valid g i = true → valid g j = true → edge g i j = true → ApartSizes (S i) (S j))

private theorem allowSound {i m : Nat} (sm : i < 2^64) (h : allowed (words m) i = true) :
    m.testBit i = false := by
  have nat (a : Nat) : a.toUInt64.toNat = a % 2^64 := UInt64.toNat_ofNat'
  have e : i.toUInt64.toNat = i := (nat i).trans (Nat.mod_eq_of_lt sm)
  have j : (i.toUInt64 >>> 6).toNat = i / 64 := by
    rw [UInt64.toNat_shiftRight,e,Nat.shiftRight_eq_div_pow]
    rfl
  have k : (i.toUInt64 &&& 63).toNat = i % 64 := by
    rw [UInt64.toNat_and,e]
    exact Nat.and_two_pow_sub_one_eq_mod _ 6
  unfold allowed at h
  simp only [j] at h
  split at h
  · simp only [words,Array.getElem_map,Array.getElem_range,beq_iff_eq] at h
    have hn := congrArg UInt64.toNat h
    rw [UInt64.toNat_and,UInt64.toNat_shiftRight,k,nat,Nat.mod_mod] at hn
    have hb : (((m >>> (i/64*64)) % 2^64).testBit (i%64)) = false := by
      unfold Nat.testBit
      change (1 &&& (((m >>> (i / 64 * 64)) % 2^64) >>> (i%64)) : Nat) = 0 at hn
      rw [hn]
      rfl
    rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
      show i/64*64+i%64=i from Nat.div_add_mod' _ _] at hb
    simpa [Nat.mod_lt i (by decide : 0<64)] using hb
  · contradiction

private theorem appendWeight (g : Graph) (a b : List Nat) :
    weight g (a++b) = weight g a + weight g b := by
  induction a with
  | nil => simp [weight]
  | cons _ _ ih => simp [weight,ih,Nat.add_assoc]

private theorem joinClique {g : Graph} {a b : List Nat} (ha : clique g a = true)
    (hb : clique g b = true) (ok : ∀ j ∈ b, (forbidden g a).testBit j = false) :
    clique g (a++b) = true := by
  induction a with
  | nil => exact hb
  | cons t ts ih =>
    simp only [forbidden,Nat.testBit_or,Bool.or_eq_false_iff] at ok
    simp only [clique,List.cons_append,List.all_append,Bool.and_eq_true] at ha ⊢
    exact ⟨⟨ha.1.1,ha.1.2,List.all_eq_true.mpr (fun j hj => by simp [edge,(ok j hj).1])⟩,
      ih ha.2 (fun j hj => (ok j hj).2)⟩

private theorem tailEntry {g : Graph} {base : Nat} {t : Array Nat} {n : Nat}
    (ok : tailOK g base t n = true) (i : Nat) (il : i < n) (it : i < t.size)
    (nz : t[i] ≠ 0) : clique g (triple t[i]) = true ∧ weight g (triple t[i]) = base+i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tailOK] at ok
    split at ok
    · dsimp only at ok
      split at ok
      · rename_i entry
        by_cases e : i = n
        · subst i
          simpa [nz] using entry
        · exact ih ok (by omega)
      · contradiction
    · contradiction

private theorem joinHit {g : Graph} {base w : Nat} {t : Array Nat}
    (ok : tailOK g base t t.size = true) {ps : List Nat} (cl : clique g ps = true)
    (i : Nat) (ht : i < t.size) (he : weight g ps + base + i = w)
    (hh : hit t[i] (words (forbidden g ps)) = true) :
    ∃ ids, clique g ids = true ∧ weight g ids = w := by
  simp only [hit,Bool.and_eq_true,bne_iff_ne] at hh
  obtain ⟨⟨⟨hn,ha⟩,hb⟩,hc⟩ := hh
  obtain ⟨tc,tw⟩ := tailEntry ok i ht ht hn
  refine ⟨ps ++ triple t[i],joinClique cl tc ?_,?_⟩
  · intro j hj
    simp only [triple,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl
    · exact allowSound (UInt64.toNat_lt _) ha
    · exact allowSound (UInt64.toNat_lt _) hb
    · exact allowSound (UInt64.toNat_lt _) hc
  · rw [appendWeight,tw,← Nat.add_assoc,he]


def Realized (g : Graph) (w : Nat) := ∃ ids, clique g ids = true ∧ weight g ids = w

private theorem seekSound {g : Graph} {base w : Nat} {t : Array Nat}
    (ok : tailOK g base t t.size = true) (ps : List (List Nat))
    (c : ps.all (clique g) = true) (s : seek t w (ps.map (pack g base)) = true) :
    Realized g w := by
  induction ps with
  | nil => simp [seek] at s
  | cons p rest ih =>
    obtain ⟨cl,more⟩ := Bool.and_eq_true_iff.mp c
    rw [List.map_cons, seek] at s
    dsimp only [pack] at s
    split at s
    · rename_i validIdx
      split at s
      · rename_i found
        simp only [Bool.and_eq_true,decide_eq_true_eq] at found
        exact joinHit ok cl _ validIdx (by omega) found.1
      · exact ih more s
    · exact ih more s

private theorem checkSound {g : Graph} {base lo n : Nat} {t : Array Nat}
    (ok : tailOK g base t t.size = true) (ps : List (List Nat))
    (c : ps.all (clique g) = true) (s : check t (ps.map (pack g base)) lo n = true) :
    ∀ w, lo ≤ w → w < lo+n → Realized g w := by
  induction n with
  | zero => intro w l h; omega
  | succ n ih =>
    intro w l h
    rw [check] at s
    split at s
    · rename_i found
      by_cases e : w = lo+n
      · subst w; exact seekSound ok ps c found
      · exact ih s w l (by omega)
    · contradiction

theorem chunksSound {g : Graph} {base stop start : Nat} {t : Array Nat}
    (ok : tailOK g base t t.size = true) {xs : List Chunk}
    (ch : chunksOK g base t stop start xs = true) :
    ∀ w, start ≤ w → w < stop → Realized g w := by
  induction xs generalizing start with
  | nil =>
    simp [chunksOK] at ch
    intro w l h
    omega
  | cons a rest ih =>
    obtain ⟨n,ps⟩ := a
    rw [chunksOK] at ch
    split at ch
    · rename_i done
      obtain ⟨c,s⟩ := Bool.and_eq_true_iff.mp done
      intro w l h
      by_cases e : w < start+n
      · exact checkSound ok ps c s w l e
      · exact ih ch w (by omega) h
    · contradiction

private theorem cliqueSound {lo hi : Nat} {g : Graph} (cert : CertifiedGraph lo hi g)
    {ids : List Nat} (h : clique g ids = true) :
    ∃ sizes, WidthSum lo hi (weight g ids) sizes := by
  obtain ⟨S,strip,dis⟩ := cert
  suffices ∃ sizes, WidthSum lo hi (weight g ids) sizes ∧
      ∀ s ∈ sizes, ∃ i ∈ ids, valid g i = true ∧ s ∈ S i by
    obtain ⟨ss,v,_⟩ := this
    exact ⟨ss,v⟩
  induction ids with
  | nil => exact ⟨[], WidthSum.zero,by simp⟩
  | cons i is ih =>
    simp only [clique,Bool.and_eq_true,List.all_eq_true] at h
    obtain ⟨ss,v,sup⟩ := ih h.2
    refine ⟨S i ++ ss, WidthSum.add (strip i h.1.1) v ?_, ?_⟩
    · intro k hk hl
      obtain ⟨j,hj,hv,hs⟩ := sup k hl
      exact dis i j h.1.1 hv (h.1.2 j hj) k hk hs
    · intro k hk
      rcases List.mem_append.mp hk with ha|hb
      · exact ⟨i,by simp,h.1.1,ha⟩
      · obtain ⟨j,hj,hv,hs⟩ := sup k hb
        exact ⟨j,List.mem_cons.mpr (Or.inr hj),hv,hs⟩

def BandOK (lo hi : Nat) := ∀ w, 20*lo/23 ≤ w → w ≤ hi → ∃ S, WidthSum lo hi w S

theorem replaySound {lo hi base : Nat} {gs ts ps : String}
    (cert : CertifiedGraph lo hi (graph gs))
    (run : replay (20*lo/23) hi base gs ts ps = true) : BandOK lo hi := by
  intro w low high
  unfold replay at run
  obtain ⟨ok,ch⟩ := Bool.and_eq_true_iff.mp run
  obtain ⟨ids,c,eq⟩ := chunksSound ok ch w low (by omega)
  rw [← eq]
  exact cliqueSound cert c

#print axioms replaySound
end Fast

