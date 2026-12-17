import Rows
import Blocks
set_option autoImplicit false
namespace Friedman

/- The remaining problem is expressed without Tiled, Valid or any geometric oracle.
   Each row height and each reserve size is taken from the checked tables. -/
def ProductOK (n : Nat) := ∃ fs : List Nat,
  fs.foldr Nat.mul 1 = n ∧ ∀ f ∈ fs, certified f = true

theorem productSafe {n : Nat} (h : ProductOK n) : Safe 0 n := by
  obtain ⟨fs,rfl,h⟩ := h
  induction fs with
  | nil => exact certifiedSafe (s := 1) (by decide +kernel)
  | cons a fs ih =>
    exact safeMul (certifiedSafe (h a (by simp))) (ih fun b hb => h b (by simp [hb]))

def ApartSizes (A B : List Nat) := ∀ k, k ∈ A → k ∈ B → False
def Allowed (A : List Nat) (k : Nat) := k ∈ A ∧ Safe 0 k

def HeightTable (a M : Nat) : Prop :=
  ∀ r : Nat, 0 < r → r < a → ∃ z ∈ rows, z.w = a ∧ z.r = r ∧ z.h ≤ M

theorem heightMenu {a M : Nat} (ht : HeightTable a M) :
    Menu a M (fun s => 0 < s ∧ s < a ∧ Safe 0 s) := by
  intro r p l
  obtain ⟨z,hz,eq,er,b⟩ := ht r p l
  have ok := List.all_eq_true.mp rowEvidence.2.2.1 z hz
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  rw [← eq]
  have v := test_ok ok.2
  refine ⟨z.h,b,ok.1.2.trans er,z.tiles, v.inside,v.sep,v.mass,v.few,?_⟩
  intro t mem
  have e := Bool.and_eq_true_iff.mp (v.sizes t mem)
  exact ⟨(v.inside t mem).1,of_decide_eq_true e.1,certifiedSafe e.2⟩

/-- Each leaf is an entry of the small row table after scaling. -/
inductive RowCode (w : Nat) : Nat → Nat → Nat → List Nat → Prop
  | leaf {a d M : Nat} {A : List Nat} (width : w = d*a) (pa : 0 < a) (pd : 0 < d)
      (cop : Nat.Coprime d a) (clean : ProductOK d) (tab : HeightTable a M)
      (upper : ∀ t : Nat, 0 < t → t < a → d*t ∈ A) : RowCode w a d (d*M) A
  | join {a b d M N : Nat} {A B : List Nat} (cop : Nat.Coprime a b)
      (x : RowCode w a (b*d) M A) (y : RowCode w b (a*d) N B)
      (dis : ApartSizes A B) : RowCode w (a*b) d (M+N) (A++B)

theorem RowCode.sound {w a d M : Nat} {A : List Nat} (c : RowCode w a d M A) :
    Reach w a d M (Allowed A) := by
  induction c with
  | leaf width pa pd cop clean tab upper =>
    intro H
    obtain ⟨z,b,r,dv,t⟩ := menuReach pa pd cop (heightMenu tab) H
    rw [width]
    refine ⟨z,b,r,dv,t.weaken ?_⟩
    intro s hs
    obtain ⟨k,⟨p,lt,safe⟩,rfl⟩ := hs
    exact ⟨upper k p lt,safeMul (productSafe clean) safe⟩
  | join cop _ _ dis ih ik =>
    intro H
    obtain ⟨z,b,r,dv,t⟩ := mergeReach cop ih ik (fun k x y => dis k x.1 y.1) H
    refine ⟨z,b,r,dv,t.weaken ?_⟩
    intro k hk
    rcases hk with l|r
    · exact ⟨List.mem_append.mpr (Or.inl l.1),l.2⟩
    · exact ⟨List.mem_append.mpr (Or.inr r.1),r.2⟩

inductive ReserveCode (w : Nat) : Nat → List Nat → Prop
  | zero : ReserveCode w 0 []
  | add {m d u v : Nat} {A B : List Nat} {ts : List Tile} (old : ReserveCode w m A)
      (width : w = d*(u*v)) (pd : 0 < d) (clean : ProductOK d)
      (lookup : ((u,v),ts) ∈ spares) (upper : ∀ t ∈ ts, d*t.s ∈ B)
      (dis : ApartSizes A B) : ReserveCode w (m+1) (A++B)

theorem ReserveCode.sound {w m : Nat} {A : List Nat} (c : ReserveCode w m A) :
    Capacity w m (Allowed A) := by
  induction c with
  | zero => exact zeroCapacity _ _
  | @add m d u v A B ts old width pd clean lookup upper dis ih =>
    have ok := List.all_eq_true.mp reserveEvidence.2.2 _ lookup
    have good : Valid (u*v) (u*v)
        (fun s => (decide (¬ u ∣ s ∧ ¬ v ∣ s) && certified s) = true) ts := test_ok ok
    have raw : Tiled (u*v) (u*v) (fun s => d*s ∈ B ∧ Safe 0 s) := by
      refine ⟨ts,good.inside,good.sep,good.mass,good.few,?_⟩
      intro t ht
      exact ⟨upper _ ht,certifiedSafe (Bool.and_eq_true_iff.mp (good.sizes _ ht)).2⟩
    have extra : Tiled w w (Allowed B) := by
      rw [width]
      apply (raw.scale pd).weaken
      intro k hk
      obtain ⟨s,⟨hb,hs⟩,rfl⟩ := hk
      exact ⟨hb,safeMul (productSafe clean) hs⟩
    intro k hk
    apply (extendCapacity ih extra (fun s l r => dis s l.1 r.1) k hk).weaken
    intro t ht
    rcases ht with l|r
    · exact ⟨List.mem_append.mpr (Or.inl l.1),l.2⟩
    · exact ⟨List.mem_append.mpr (Or.inr r.1),r.2⟩

def StripCode (lo hi w : Nat) (S : List Nat) : Prop :=
  ∃ cap m A B, RowCode w w 1 cap A ∧ ReserveCode w m B ∧
    0 < w ∧ w < lo ∧ cap < lo+w ∧ hi/w ≤ 2+m ∧ ProductOK w ∧
    ApartSizes A B ∧ w ∉ A ∧ w ∉ B ∧ S = w::(A++B)

theorem stripSound {lo hi w h : Nat} {S : List Nat} (c : StripCode lo hi w S)
    (hl : lo ≤ h) (hh : h ≤ hi) : Tiled w h (Allowed S) := by
  obtain ⟨cap,m,A,B,x,y,p,lt,bound,enough,clean,dis,na,nb,rfl⟩ := c
  have t := stripTheorem p lt bound x.sound y.sound enough
    (fun k hk hl' => dis k hk.1 hl'.1) (fun e => na e.1) (fun e => nb e.1) h hl hh
  apply t.weaken
  intro k hk
  rcases hk with (a|b)|rfl
  · exact ⟨List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl a.1))),a.2⟩
  · exact ⟨List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr b.1))),b.2⟩
  · exact ⟨by simp,productSafe clean⟩

inductive WidthSum (lo hi : Nat) : Nat → List Nat → Prop
  | zero : WidthSum lo hi 0 []
  | add {w x : Nat} {A B : List Nat} (c : StripCode lo hi w A)
      (tail : WidthSum lo hi x B) (dis : ApartSizes A B) : WidthSum lo hi (w+x) (A++B)

theorem widthSound {lo hi x h : Nat} {S : List Nat} (c : WidthSum lo hi x S)
    (hl : lo ≤ h) (hh : h ≤ hi) : Tiled x h (Allowed S) := by
  induction c with
  | zero =>
    refine ⟨[],by simp,by simp,by simp [area],by simp [freq],by simp⟩
  | add a _ dis ih =>
    apply ((stripSound a hl hh).beside ih (fun k l r => dis k l.1 r.1)).weaken
    intro k hk
    rcases hk with l|r
    · exact ⟨List.mem_append.mpr (Or.inl l.1),l.2⟩
    · exact ⟨List.mem_append.mpr (Or.inr r.1),r.2⟩
end Friedman
