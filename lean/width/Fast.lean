import Init
set_option autoImplicit false
namespace Fast

abbrev Graph := Array (Nat × Nat)
def vertex (g : Graph) (i : Nat) := if h : i < g.size then g[i] else (0,0)
def valid (g : Graph) (i : Nat) := decide (0 < i ∧ i < g.size)
def edge (g : Graph) (a b : Nat) := !((vertex g a).2.testBit b)
def clique (g : Graph) : List Nat → Bool
  | [] => true
  | a::as => valid g a && as.all (edge g a) && clique g as
def weight (g : Graph) : List Nat → Nat
  | [] => 0
  | a::as => (vertex g a).1 + weight g as
def forbidden (g : Graph) : List Nat → Nat
  | [] => 0
  | a::as => (vertex g a).2 ||| forbidden g as

structure Prefix where
  off : Nat
  ban : Array UInt64

def words (m : Nat) : Array UInt64 :=
  (Array.range 64).map (fun i => (m >>> (i*64)).toUInt64)
def pack (g : Graph) (base : Nat) (ps : List Nat) : Prefix :=
  ⟨weight g ps + base, words (forbidden g ps)⟩

@[inline] def allowed (m : Array UInt64) (i : Nat) : Bool :=
  let j := (i.toUInt64 >>> 6).toNat
  if h : j < m.size then (1 &&& (m[j] >>> (i.toUInt64 &&& 63))) == 0 else false
@[inline] def x (v : Nat) := (v.toUInt64 &&& 4095).toNat
@[inline] def y (v : Nat) := ((v.toUInt64 >>> 12) &&& 4095).toNat
@[inline] def z (v : Nat) := ((v.toUInt64 >>> 24) &&& 4095).toNat
def triple (v : Nat) := [x v, y v, z v]

@[inline] def hit (v : Nat) (m : Array UInt64) : Bool :=
  v != 0 && allowed m (x v) && allowed m (y v) && allowed m (z v)

def seek (table : Array Nat) (w : Nat) (ps : List Prefix) : Bool :=
  match ps with
  | [] => false
  | p :: more =>
    let i := w - p.off
    if h : i < table.size then
      if hit table[i] p.ban && p.off ≤ w then true else seek table w more
    else seek table w more

def check (table : Array Nat) (ps : List Prefix) (lo : Nat) : Nat → Bool
  | 0 => true
  | n+1 =>
    if seek table (lo+n) ps then check table ps lo n else false

def tailOK (g : Graph) (base : Nat) (table : Array Nat) : Nat → Bool
  | 0 => true
  | i+1 =>
    if h : i < table.size then
      let v := table[i]
      if v == 0 || (clique g (triple v) && weight g (triple v) == base+i)
      then tailOK g base table i else false
    else false

abbrev Chunk := Nat × List (List Nat)
def chunksOK (g : Graph) (base : Nat) (table : Array Nat) (stop : Nat) (start : Nat) :
    List Chunk → Bool
  | [] => start == stop
  | (n,ps)::rest =>
    if ps.all (clique g) && check table (ps.map (pack g base)) start n
    then chunksOK g base table stop (start+n) rest else false

-- Decoding is separate from all mathematical checks. Invalid entries must never
-- serve as witnesses. In particular vertex 0 is reserved and triple 0 is absent.
@[inline] def digit (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then b[i].toNat - 48 else 0
@[inline] def pair (b : ByteArray) (i : Nat) := digit b i + 64*digit b (i+1)
def readTail (s : String) : Array Nat := Id.run do
  let b := s.toUTF8
  let mut r := Array.emptyWithCapacity (b.size/6)
  for j in [:b.size/6] do
    let i := 6*j
    r := r.push (pair b i + 4096*pair b (i+2) + 16777216*pair b (i+4))
  return r
def readPrefix (s : String) : List Nat :=
  let b := s.toUTF8
  (List.range (b.size/2)).map (fun j => pair b (2*j))
def readChunks (s : String) : List Chunk :=
  (s.splitOn "!").map fun block =>
    match block.splitOn "#" with
    | [] => (0,[])
    | len::ps => (len.toNat?.getD 0,ps.map readPrefix)
def readVertex (s : String) : Nat × Nat := Id.run do
  let b := s.toUTF8
  let w := pair b 0 + 4096*pair b 2 + 16777216*pair b 4
  let mut m := 0
  for j in [6:b.size] do
    m := (m <<< 6) + digit b j
  return (w,m)
def graph (s : String) : Graph := ((0,0)::(s.splitOn "!").map readVertex).toArray

def replay (lo hi base : Nat) (gs ts ps : String) : Bool :=
  let g := graph gs
  let table := readTail ts
  tailOK g base table table.size &&
    chunksOK g base table (hi+1) lo (readChunks ps)
end Fast
