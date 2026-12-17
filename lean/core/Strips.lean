import Reduction
set_option autoImplicit false
namespace Friedman

/-- A divisible leftover. The strict inequality is essential. -/
theorem slots {w z h : Nat} (p : 0 < w) (modEq : z % w = h % w) (bound : z < h+w) :
    ∃ k, z + w*k = h ∧ k ≤ h/w := by
  have ez := Nat.mod_add_div z w
  have eh := Nat.mod_add_div h w
  have le : z/w ≤ h/w := by
    by_cases e : h/w+1 ≤ z/w
    · have hh := Nat.mul_le_mul_left w e
      rw [Nat.mul_add,Nat.mul_one] at hh
      omega
    · omega
  refine ⟨h/w-z/w, ?_, Nat.sub_le _ _⟩
  have hh := Nat.mul_le_mul_left w le
  rw [Nat.mul_sub]
  omega

private theorem emptyRow (w : Nat) (P : Nat → Prop) : Tiled w 0 P := by
  refine ⟨[],by simp,by simp,?_,?_,by simp⟩
  · simp [area]
  · simp [freq]

private theorem fullPair (w : Nat) (p : 0 < w) :
    Tiled w (w+w) (fun x => x=w) := by
  refine ⟨[⟨0,0,w⟩,⟨0,w,w⟩],?_,?_,?_,?_,?_⟩
  · simp [Fits,p] <;> omega
  · simp [Apart]
  · simp [area,Nat.mul_add]
  · intro k
    by_cases eq : w=k <;> simp [freq,eq]
  · simp

private theorem oneMore {w z : Nat} {P : Nat → Prop}
    (v : Tiled w z P) (p : 0 < w) (q : 0 < z) (fresh : ¬P w) :
    Tiled w (z+w) (fun x => P x ∨ x=w) := by
  obtain ⟨L,v⟩ := v
  let top : Tile := ⟨0,z,w⟩
  refine ⟨top::L,?_,?_,?_,?_,?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · unfold Fits top
      simp only
      omega
    · have hv := v.inside _ h
      unfold Fits at *
      omega
  · refine List.pairwise_cons.mpr ⟨?_,v.sep⟩
    intro a ha
    exact Or.inr (Or.inr (Or.inr (v.inside _ ha).2.2.1))
  · change w*w + area L = _
    rw [v.mass,Nat.mul_add,Nat.add_comm]
  · intro k
    have few := v.few k
    by_cases he : w=k
    · subst k
      have none : w ∉ L.map Tile.s := by
        intro h
        obtain ⟨a,ha,e⟩ := List.mem_map.mp h
        exact fresh (e ▸ v.sizes a ha)
      simp [freq,top,List.count_eq_zero_of_not_mem none]
    · simpa [freq,top,List.count_cons,he] using few
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact Or.inr rfl
    · exact Or.inl (v.sizes _ h)

def Capacity (w m : Nat) (Q : Nat → Prop) := ∀ k, k ≤ m → Tiled w (w*k) Q

theorem zeroCapacity (w : Nat) (Q : Nat → Prop) : Capacity w 0 Q := by
  intro k hk
  rw [show k=0 by omega,Nat.mul_zero]
  exact emptyRow _ _

theorem extendCapacity {w m : Nat} {P Q : Nat → Prop} (c : Capacity w m P)
    (extra : Tiled w w Q) (dis : ∀ x, P x → Q x → False) :
    Capacity w (m+1) (fun x => P x ∨ Q x) := by
  intro k hk
  cases k with
  | zero => rw [Nat.mul_zero]; exact emptyRow _ _
  | succ k =>
    rw [Nat.mul_succ]
    exact (c k (by omega)).above extra dis

/-- Completion of the strip once its residue rows and disjoint reserve supply are known. -/
theorem finishStrip {w z h upper m : Nat} {P Q : Nat → Prop}
    (p : 0 < w) (tall : w < h) (high : h ≤ upper) (bound : z < h+w)
    (residue : z % w = h % w) (rows : Tiled w z P)
    (spares : Capacity w m Q) (enough : upper/w ≤ 2+m)
    (dis : ∀ x, P x → Q x → False) (np : ¬P w) (nq : ¬Q w) :
    Tiled w h (fun x => (P x ∨ Q x) ∨ x=w) := by
  obtain ⟨k,e,le⟩ := slots p residue bound
  have kk : h/w ≤ upper/w := Nat.div_le_div_right high
  cases k with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero] at e
    rw [←e]
    exact rows.weaken (fun _ hx => Or.inl (Or.inl hx))
  | succ k =>
    cases k with
    | zero =>
      rw [Nat.mul_one] at e
      rw [←e]
      exact (oneMore rows p (by omega) np).weaken
        (fun _ hx => hx.imp (fun u => Or.inl u) id)
    | succ k =>
      have til := (rows.above (spares k (by omega)) dis).above (fullPair w p)
        (by
          intro a ha he
          change a = w at he
          subst a
          exact ha.elim np nq)
      rw [Nat.mul_succ,Nat.mul_succ] at e
      rw [show h = z+w*k+(w+w) by omega]
      exact til

/-- A certified list of side-disjoint strips gives an admissible rectangle. -/
inductive Across (h : Nat) : Nat → (Nat → Prop) → Prop
  | nil : Across h 0 (fun _ => False)
  | cons {w x : Nat} {P Q : Nat → Prop} (one : Tiled w h P)
      (safe : ∀ s, P s → Safe 0 s) (tail : Across h x Q)
      (dis : ∀ s, P s → Q s → False) : Across h (w+x) (fun s => P s ∨ Q s)

theorem Across.realize {X Y : Nat} {P : Nat → Prop} (plan : Across Y X P) :
    Tiled X Y P ∧ (∀ s, P s → Safe 0 s) := by
  induction plan with
  | nil => exact ⟨(emptyRow _ _).flip,fun _ e => e.elim⟩
  | cons one safe _ dis ih =>
    exact ⟨one.beside ih.1 dis,fun s hs => hs.elim (safe s) (ih.2 s)⟩

def WidthPlans : Prop := ∀ X Y : Nat, 8000000 ≤ X → X ≤ Y → Y ≤ 2116000000 →
  20*Y ≤ 23*X → ∃ P, Across Y X P

theorem rectanglesOfPlans (h : WidthPlans) : Rectangles := by
  intro X Y a b c d
  obtain ⟨_,plan⟩ := h X Y a b c d
  exact plan.realize.1.weaken plan.realize.2

end Friedman
