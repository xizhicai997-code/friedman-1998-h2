import Init
set_option autoImplicit false
namespace Friedman

structure Tile where
  x : Nat
  y : Nat
  s : Nat
  deriving Repr, DecidableEq

def Fits (w h : Nat) (a : Tile) : Prop :=
  0 < a.s ∧ a.x + a.s ≤ w ∧ a.y + a.s ≤ h ∧ (a.s < w ∨ a.s < h)

def Apart (a b : Tile) : Prop :=
  a.x + a.s ≤ b.x ∨ b.x + b.s ≤ a.x ∨ a.y + a.s ≤ b.y ∨ b.y + b.s ≤ a.y

def area (L : List Tile) := (L.map fun a => a.s * a.s).sum
def freq (k : Nat) (L : List Tile) := (L.map Tile.s).count k
def AnySide (_ : Nat) : Prop := True

structure Valid (w h : Nat) (P : Nat → Prop) (L : List Tile) : Prop where
  inside : ∀ a ∈ L, Fits w h a
  sep : L.Pairwise Apart
  mass : area L = w * h
  few : ∀ k, freq k L ≤ 2
  sizes : ∀ a ∈ L, P a.s

def Tiled (w h : Nat) (P : Nat → Prop) : Prop := ∃ L, Valid w h P L
def Square (n : Nat) := Tiled n n AnySide
def Conjecture := ∀ n : Nat, 22 ≤ n → Square n

theorem Tiled.weaken {w h : Nat} {P Q : Nat → Prop}
    (v : Tiled w h P) (f : ∀ s, P s → Q s) : Tiled w h Q := by
  obtain ⟨L, v⟩ := v
  exact ⟨L, { v with sizes := fun a ha => f _ (v.sizes a ha) }⟩

private theorem pairMap {L : List Tile} (f : Tile → Tile)
    (s : L.Pairwise Apart) (hf : ∀ a b, Apart a b → Apart (f a) (f b)) :
    (L.map f).Pairwise Apart := by
  rw [List.pairwise_map]
  exact s.imp (fun {a b} => hf a b)

private theorem sameFreq (f : Tile → Tile) (hf : ∀ a, (f a).s = a.s)
    (k : Nat) (L : List Tile) : freq k (L.map f) = freq k L := by
  simp [freq, List.map_map, Function.comp_def, hf]

private theorem sameArea (f : Tile → Tile) (hf : ∀ a, (f a).s = a.s)
    (L : List Tile) : area (L.map f) = area L := by
  simp [area, List.map_map, Function.comp_def, hf]

def flipT (a : Tile) : Tile := ⟨a.y, a.x, a.s⟩
theorem Tiled.flip {w h : Nat} {P : Nat → Prop}
    (v : Tiled w h P) : Tiled h w P := by
  obtain ⟨L,v⟩ := v
  refine ⟨L.map flipT, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    have hb' := v.inside _ hb
    simp only [Fits, flipT] at hb' ⊢
    omega
  · apply pairMap _ v.sep
    intro a b ab
    simp only [Apart, flipT] at ab ⊢
    omega
  · rw [sameArea flipT (fun _ => rfl), v.mass, Nat.mul_comm]
  · intro k
    rw [sameFreq flipT (fun _ => rfl)]
    exact v.few k
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact v.sizes b hb

def shift (d : Nat) (a : Tile) : Tile := ⟨d+a.x, a.y, a.s⟩

private theorem freqZero {P : Nat → Prop} {k : Nat} {L : List Tile}
    (sizes : ∀ a ∈ L, P a.s) (bad : ¬ P k) : freq k L = 0 := by
  apply List.count_eq_zero_of_not_mem
  intro hk
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hk
  exact bad (sizes a ha)

theorem Tiled.beside {w u h : Nat} {P Q : Nat → Prop}
    (l : Tiled w h P) (r : Tiled u h Q) (dis : ∀ k, P k → Q k → False) :
    Tiled (w+u) h (fun k => P k ∨ Q k) := by
  obtain ⟨L,l⟩ := l
  obtain ⟨R,r⟩ := r
  refine ⟨L ++ R.map (shift w), ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · have hin := l.inside _ ha
      unfold Fits at *
      omega
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      have hin := r.inside _ hb
      simp only [Fits, shift] at hin ⊢
      omega
  · apply List.pairwise_append.mpr
    refine ⟨l.sep, pairMap _ r.sep ?_, ?_⟩
    · intro a b ab
      simp only [Apart, shift] at ab ⊢
      omega
    · intro a ha b hb
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
      exact Or.inl (Nat.le_trans (l.inside _ ha).2.1 (Nat.le_add_right _ _))
  · have eq : ∀ K M, area (K ++ M) = area K + area M := by
      intros
      simp [area]
    rw [eq, sameArea (shift w) (fun _ => rfl), l.mass, r.mass, Nat.add_mul]
  · intro k
    have eq : ∀ K M, freq k (K ++ M) = freq k K + freq k M := by
      intros
      simp [freq]
    rw [eq, sameFreq (shift w) (fun _ => rfl)]
    by_cases hk : P k
    · rw [freqZero r.sizes (dis k hk), Nat.add_zero]
      exact l.few k
    · rw [freqZero l.sizes hk, Nat.zero_add]
      exact r.few k
  · intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact Or.inl (l.sizes _ ha)
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact Or.inr (r.sizes b hb)

theorem Tiled.above {w h u : Nat} {P Q : Nat → Prop}
    (l : Tiled w h P) (r : Tiled w u Q) (dis : ∀ k, P k → Q k → False) :
    Tiled w (h+u) (fun k => P k ∨ Q k) :=
  (l.flip.beside r.flip dis).flip

def zoom (d : Nat) (a : Tile) : Tile := ⟨d*a.x, d*a.y, d*a.s⟩
def Scaled (d : Nat) (P : Nat → Prop) (s : Nat) := ∃ t, P t ∧ s = d*t

private theorem zoomArea (d : Nat) (L : List Tile) :
    area (L.map (zoom d)) = (d*d)*area L := by
  induction L with
  | nil => simp [area]
  | cons a L ih =>
    simp only [List.map_cons, area, List.sum_cons, zoom] at ih ⊢
    rw [ih, Nat.mul_add]
    ac_rfl

private theorem zoomCount (d t : Nat) (hd : 0 < d) (L : List Tile) :
    freq (d*t) (L.map (zoom d)) = freq t L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons, freq, List.count_cons, zoom] at ih ⊢
    rw [ih]
    have inj : d * a.s = d * t ↔ a.s = t := by
      exact ⟨Nat.eq_of_mul_eq_mul_left hd, fun e => congrArg (d * ·) e⟩
    simp only [beq_iff_eq, inj]

theorem Tiled.scale {w h d : Nat} {P : Nat → Prop}
    (v : Tiled w h P) (hd : 0 < d) : Tiled (d*w) (d*h) (Scaled d P) := by
  obtain ⟨L,v⟩ := v
  have sizes : ∀ a ∈ L.map (zoom d), Scaled d P a.s := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact ⟨_, v.sizes b hb, rfl⟩
  refine ⟨L.map (zoom d), ?_, ?_, ?_, ?_, sizes⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨p,x,y,s⟩ := v.inside _ hb
    simp only [Fits, zoom, ← Nat.mul_add]
    exact ⟨Nat.mul_pos hd p, Nat.mul_le_mul_left d x, Nat.mul_le_mul_left d y,
      s.imp (Nat.mul_lt_mul_of_pos_left · hd) (Nat.mul_lt_mul_of_pos_left · hd)⟩
  · apply pairMap _ v.sep
    intro a b ab
    simp only [Apart, zoom, ← Nat.mul_add]
    rcases ab with e|e|e|e
    · exact Or.inl (Nat.mul_le_mul_left _ e)
    · exact Or.inr (Or.inl (Nat.mul_le_mul_left _ e))
    · exact Or.inr (Or.inr (Or.inl (Nat.mul_le_mul_left _ e)))
    · exact Or.inr (Or.inr (Or.inr (Nat.mul_le_mul_left _ e)))
  · rw [zoomArea, v.mass]
    ac_rfl
  · intro k
    by_cases hk : Scaled d P k
    · obtain ⟨t,_,rfl⟩ := hk
      rw [zoomCount d t hd]
      exact v.few t
    · rw [freqZero sizes hk]
      exact Nat.zero_le _

end Friedman
