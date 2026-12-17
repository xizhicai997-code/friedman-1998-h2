import Fast
set_option autoImplicit false
namespace Catalog
open Fast

abbrev Sizes := List Nat
abbrev Spares := Array (Nat × Nat × Sizes)
abbrev Heights := Array Nat

def lookup {α : Type} (a : Array α) (i : Nat) (fallback : α) : α :=
  if h : i < a.size then a[i] else fallback

def apart (A B : Sizes) : Bool := A.all fun k => !(B.contains k)
def prod (fs : List Nat) := fs.foldr Nat.mul 1
def small (fs : List Nat) : Bool := fs.all (fun a => decide (0 < a ∧ a ≤ 92))

structure RowResult where
  ok : Bool
  cap : Nat
  sizes : Sizes

def leaf (H : Heights) (w a d : Nat) : RowResult :=
  let h := lookup H a 0
  ⟨decide (w = d*a ∧ 0 < a ∧ 0 < d ∧ Nat.Coprime d a ∧ 0 < h),
   d*h, (List.range (a-1)).map (fun i => d*(i+1))⟩
def join (a b : Nat) (u v : RowResult) : RowResult :=
  ⟨(decide (Nat.Coprime a b) && u.ok && v.ok) && apart u.sizes v.sizes,
   u.cap+v.cap,u.sizes++v.sizes⟩
def makeRows (H : Heights) (w d a : Nat) : List Nat → RowResult
  | [] => leaf H w a d
  | b::bs =>
    let k := prod (b::bs)
    join a k (leaf H w a (k*d)) (makeRows H w (a*d) b bs)

structure Reserve where
  ok : Bool
  sizes : Sizes
def other (fs : List Nat) (u v : Nat) := fs.filter (fun a => a != u && a != v)
def attach (fs : List Nat) (w : Nat) (old : Reserve) (r : Nat × Nat × Sizes) : Reserve :=
  let u := r.1
  let v := r.2.1
  let d := prod (other fs u v)
  let sides := r.2.2.map (d*·)
  ⟨(old.ok && decide (w = d*(u*v) ∧ 0 < d ∧ 0 < u)) && apart old.sizes sides,
    old.sizes++sides⟩
def makeSpares (B : Spares) (fs : List Nat) (w : Nat) : List Nat → Reserve
  | [] => ⟨true, []⟩
  | i::is => attach fs w (makeSpares B fs w is) (lookup B i (0,0,[]))

structure Strip where
  ok : Bool
  w : Nat
  sizes : Sizes

def failed : Strip := ⟨false,0,[]⟩
def assemble (H : Heights) (B : Spares) (lo hi a : Nat) (as ids : List Nat) : Strip :=
  let fs := a::as
  let w := prod fs
  let r := makeRows H w 1 a as
  let b := makeSpares B fs w ids
  ⟨(small fs && r.ok && b.ok) &&
   (decide (0 < w ∧ w < lo ∧ r.cap < lo+w ∧ hi/w ≤ 2+ids.length) &&
    apart r.sizes b.sizes && !(r.sizes.contains w) && !(b.sizes.contains w)),
   w,w::(r.sizes++b.sizes)⟩

-- Build an inverse index. Bucket collisions only increase work, never exclusions.
abbrev Owners := Array (List (Nat × Nat))
def key (s : Nat) := s % 1048576
def insert (a : Owners) (s i : Nat) : Owners :=
  a.modify (key s) (fun xs => (s,i)::xs)
def owner (a : Owners) (s : Nat) := lookup a (key s) []
def indices (g : Graph) := (List.range (g.size-1)).map Nat.succ
def entry (vs : Array Strip) (i : Nat) := lookup vs i failed
def includeStrip (vs : Array Strip) (a : Owners) (i : Nat) : Owners :=
  (entry vs i).sizes.foldl (fun acc s => insert acc s i) a
def indexAll (g : Graph) (vs : Array Strip) : Owners :=
  (indices g).foldl (includeStrip vs) (Array.replicate 1048576 [])
def respects (g : Graph) (a : Owners) (i s : Nat) : Bool :=
  (owner a s).all (fun q => if q.1 == s then !(edge g i q.2) else true)
def agrees (g : Graph) (vs : Array Strip) (a : Owners) (i : Nat) : Bool :=
  let v := entry vs i
  v.ok && (v.w == (vertex g i).1) && v.sizes.all (respects g a i)
def validate (g : Graph) (vs : Array Strip) :=
  let a := indexAll g vs
  (indices g).all (agrees g vs a)

def parse (s : String) : List Nat := if s.isEmpty then [] else
    (s.splitOn " ").map (fun x => x.toNat?.getD 0)
def desc (H : Heights) (B : Spares) (lo hi : Nat) (s : String) : Strip :=
  match s.splitOn "/" with
  | [f,r] =>
    match parse f with
    | [] => failed
    | a::as => assemble H B lo hi a as (parse r)
  | _ => failed
def catalog (H : Heights) (B : Spares) (lo hi : Nat) (s : String) : Array Strip :=
  (failed::(s.splitOn "|").map (desc H B lo hi)).toArray

def audit (H : Heights) (B : Spares) (lo hi : Nat) (gs recipes : String) : Bool :=
  validate (graph gs) (catalog H B lo hi recipes)
end Catalog
