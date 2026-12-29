module
public import Std
@[expose] public section
namespace ThreeTosses
structure Atom where
  x : Int
  y : Int
  pos : Nat
  neg : Nat
abbrev Laws := List Atom
def mass (L : Laws) := (L.map Atom.pos).sum
def diff (L : Laws) (g : Atom → Int) : Int :=
  (L.map fun z => ((z.pos : Int) - z.neg) * g z).sum
def coord (i : Bool) (z : Atom) : Int := if i then z.x else z.y
def valid (d : Int) (L : Laws) : Prop :=
  0 < d ∧ 0 < mass L ∧ mass L = (L.map Atom.neg).sum ∧
  (∀ z ∈ L, -d ≤ 2*z.x ∧ 2*z.x ≤ d ∧ -d ≤ 2*z.y ∧ 2*z.y ≤ d) ∧
  ∀ i : Bool, ∀ f : Int → Int, diff L (fun z => f (coord i z)) = 0
structure Plan where
  first : Bool
  second : Bool → Bool
  last : Bool → Bool → Bool
def fixed (i j k : Bool) : Plan := ⟨i, fun _ => j, fun _ _ => k⟩
def face (d : Int) (i a : Bool) (z : Atom) : Int :=
  if a then d + coord i z else d - coord i z
def gap (d : Int) (L : Laws) (i j k a b c : Bool) : Int :=
  diff L (fun z => face d i a z * face d j b z * face d k c z)
def mag (x : Int) := max x (-x)
def pair (d : Int) (L : Laws) (i j k a b : Bool) : Int :=
  mag (gap d L i j k a b true) + mag (gap d L i j k a b false)
def score (d : Int) (L : Laws) (p : Plan) : Int :=
  pair d L p.first (p.second true) (p.last true true) true true +
  pair d L p.first (p.second true) (p.last true false) true false +
  (pair d L p.first (p.second false) (p.last false true) false true +
  pair d L p.first (p.second false) (p.last false false) false false)
def denominator (d : Int) (L : Laws) : Int := 2 * (mass L : Int) * (2*d)^3
def grid : Laws :=
  [⟨-1,-1,9,0⟩, ⟨-1,0,0,24⟩, ⟨-1,1,15,0⟩,
   ⟨0,-1,0,24⟩, ⟨0,0,64,0⟩, ⟨0,1,0,40⟩,
   ⟨1,-1,15,0⟩, ⟨1,0,0,40⟩, ⟨1,1,25,0⟩]
def heads : Plan := ⟨true, fun _ => false, fun a b => a || !b⟩
def flip (a : Bool) (x : Int) := if a then x else -x
def third (m r : Int) (a b c : Bool) :=
  flip b (flip a m + flip c m + flip a (flip c r))
def cont (m r : Int) (a : Bool) := max (mag m) (mag (m + flip a r))
def cross (d : Int) (L : Laws) (i : Bool) :=
  diff L (fun z => d * coord i z * coord (!i) z)
def skew (L : Laws) (i : Bool) :=
  diff L (fun z => coord i z * coord i z * coord (!i) z)
def value (d : Int) (L : Laws) (i a : Bool) :=
  cont (cross d L i) (skew L i) a
theorem branch (m r : Int) (a b : Bool) :
    mag (third m r a b true) + mag (third m r a b false) = 2 * cont m r a := by sorry

theorem rangeThree (m r : Int) (a : Bool) :
    cont m r a ≤ 3 * cont m r (!a) := by sorry

theorem fourBound (u v x y : Int)
    (hu : u ≤ 3*v) (hv : v ≤ 3*u) (hx : x ≤ 3*y) (hy : y ≤ 3*x) :
    2 * (max u x + max u y + (max v x + max v y)) ≤ 5 * max (u+v) (x+y) := by sorry

theorem splitDiff (L : Laws) (f g : Atom → Int) :
    diff L (fun z => f z + g z) = diff L f + diff L g := by sorry

theorem flipDiff (L : Laws) (a : Bool) (f : Atom → Int) :
    diff L (fun z => flip a (f z)) = flip a (diff L f) := by sorry

theorem expand (d x y : Int) (a b c : Bool) :
    (d + flip a x) * (d + flip b y) * (d + flip c x) =
    (d + flip a x) * d * (d + flip c x) + d * flip b y * d +
    third (d*x*y) (x*x*y) a b c := by sorry

theorem faceEq (d : Int) (i a : Bool) (z : Atom) :
    face d i a z = d + flip a (coord i z) := by sorry

theorem mixed (d : Int) (L : Laws) (h : valid d L) (i a b c : Bool) :
    gap d L i (!i) i a b c = third (cross d L i) (skew L i) a b c := by sorry

theorem pureGap (d : Int) (L : Laws) (h : valid d L) (i a b c : Bool) :
    gap d L i i i a b c = 0 := by sorry

theorem firstSwap (d : Int) (L : Laws) (i j k a b c : Bool) :
    gap d L i j k a b c = gap d L j i k b a c := by sorry

theorem lastSwap (d : Int) (L : Laws) (i j k a b c : Bool) :
    gap d L i j k a b c = gap d L i k j a c b := by sorry

theorem extendFirst (d : Int) (L : Laws) (h : valid d L) (i a b : Bool) :
    pair d L i (!i) i a b = 2 * value d L i a := by sorry

theorem extendSecond (d : Int) (L : Laws) (h : valid d L) (i a b : Bool) :
    pair d L i (!i) (!i) a b = 2 * value d L (!i) b := by sorry

theorem repeated (d : Int) (L : Laws) (h : valid d L) (i a b : Bool) :
    pair d L i i (!i) a b =
    2 * mag (third (cross d L i) (skew L i) a true b) := by sorry

theorem purePair (d : Int) (L : Laws) (h : valid d L) (i a b : Bool) :
    pair d L i i i a b = 0 := by sorry

theorem repeatBound (d : Int) (L : Laws) (h : valid d L) (i k a b : Bool) :
    pair d L i i k a b ≤ 2 * mag (third (cross d L i) (skew L i) a true b) := by sorry

theorem switchBound (d : Int) (L : Laws) (h : valid d L) (i k a b : Bool) :
    pair d L i (!i) k a b ≤ 2 * max (value d L i a) (value d L (!i) b) := by sorry

def rowMax (d : Int) (L : Laws) (i a : Bool) :=
  2 * (max (value d L i a) (value d L (!i) true) +
       max (value d L i a) (value d L (!i) false))
theorem rowBound (d : Int) (L : Laws) (h : valid d L) (i j k l a : Bool) :
    pair d L i j k a true + pair d L i j l a false ≤ rowMax d L i a := by sorry

def both (d : Int) (L : Laws) (i : Bool) := value d L i true + value d L i false
theorem scale (d : Int) (L : Laws) (i : Bool) :
    value d L i true ≤ 3 * value d L i false ∧
    value d L i false ≤ 3 * value d L i true := by sorry

theorem policyBound (d : Int) (L : Laws) (h : valid d L) (p : Plan) :
    4 * score d L p ≤ 5 * (4 * max (both d L p.first) (both d L (!p.first))) := by sorry

theorem fixedScore (d : Int) (L : Laws) (h : valid d L) (i : Bool) :
    score d L (fixed i (!i) i) = 4 * both d L i := by sorry

theorem upper (d : Int) (L : Laws) (h : valid d L) :
    ∃ i j k : Bool, ∀ p : Plan, 4 * score d L p ≤ 5 * score d L (fixed i j k) := by sorry

theorem gridValid : valid 2 grid := by sorry

set_option maxHeartbeats 1500000 in
theorem gridScores :
    denominator 2 grid = 16384 ∧ score 2 grid heads = 160 ∧
    score 2 grid (fixed true false true) = 128 ∧
    (∀ i j k : Bool, score 2 grid (fixed i j k) ≤ 128) := by sorry

theorem sharp :
    valid 2 grid ∧ 0 < denominator 2 grid ∧
    128 * score 2 grid (fixed true false true) = denominator 2 grid ∧
    (∀ i j k : Bool, score 2 grid (fixed i j k) ≤ score 2 grid (fixed true false true)) ∧
    512 * score 2 grid heads = 5 * denominator 2 grid ∧
    (∀ p : Plan, score 2 grid p ≤ score 2 grid heads) := by sorry

end ThreeTosses
