import ArithmeticBands
set_option autoImplicit false
namespace Friedman

def bands : List (Nat × Nat) :=
  [(8000000, 8800000),
   (8800001, 9680001),
   (9680002, 10648002),
   (10648003, 12884083),
   (12884084, 15589741),
   (15589742, 18863587),
   (18863588, 22824941),
   (22824942, 27618179),
   (27618180, 33417997),
   (33417998, 40435777),
   (40435778, 48927291),
   (48927292, 59202023),
   (59202024, 71634449),
   (71634450, 86677684),
   (86677685, 104879998),
   (104879999, 115367998),
   (115367999, 126904798),
   (126904799, 139595278),
   (139595279, 153554806),
   (153554807, 168910287),
   (168910288, 185801316),
   (185801317, 204381448),
   (204381449, 224819593),
   (224819594, 247301553),
   (247301554, 272031709),
   (272031710, 329158369),
   (329158370, 398281627),
   (398281628, 481920769),
   (481920770, 583124131),
   (583124132, 705580199),
   (705580200, 853752042),
   (853752043, 1033039972),
   (1033039973, 1249978367),
   (1249978368, 1512473825),
   (1512473826, 1830093329),
   (1830093330, 2116000000)]

def contiguous : Nat → List (Nat × Nat) → Bool
  | start, [] => decide (2116000000 < start)
  | start, (lo,hi)::tail =>
    decide (lo = start ∧ lo ≤ hi) && contiguous (hi+1) tail

private theorem containsBand {start : Nat} {xs : List (Nat × Nat)}
    (cert : contiguous start xs = true) (y : Nat) (hy : start ≤ y) (top : y ≤ 2116000000) :
    ∃ lo hi, (lo,hi) ∈ xs ∧ lo ≤ y ∧ y ≤ hi := by
  induction xs generalizing start with
  | nil =>
    simp [contiguous] at cert
    omega
  | cons p xs ih =>
    obtain ⟨lo,hi⟩ := p
    simp only [contiguous,Bool.and_eq_true,decide_eq_true_eq] at cert
    by_cases e : y ≤ hi
    · exact ⟨lo,hi,by simp,by omega,e⟩
    · obtain ⟨a,b,c,d,f⟩ := ih cert.2 (by omega)
      exact ⟨a,b,List.mem_cons.mpr (Or.inr c),d,f⟩

def goals (b : Nat × Nat) : Nat := b.2 + 1 - (20*b.1)/23
theorem bandStats : bands.length = 36 ∧ contiguous 8000000 bands = true ∧
    (bands.map goals).sum = 3594455040 := by decide +kernel

/-- OPEN. Each width needs an exact sum of compatible certified strips. -/
def WidthCoverage : Prop :=
  ∀ lo hi, (lo,hi) ∈ bands → ∀ x, (20*lo)/23 ≤ x → x ≤ hi →
    ∃ sizes, WidthSum lo hi x sizes

theorem widthsToRectangles (coverage : WidthCoverage) : Rectangles := by
  intro x y pos xy top ratio
  obtain ⟨lo,hi,mem,l,h⟩ := containsBand bandStats.2.1 y (by omega) top
  obtain ⟨_,cert⟩ := coverage lo hi mem x (by omega) (by omega)
  exact (widthSound cert l h).weaken (fun _ t => t.2)

#print WidthCoverage
#print axioms bandStats
#print axioms widthsToRectangles
end Friedman
