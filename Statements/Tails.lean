import Std
namespace Tails

def choose : Nat → Nat → Nat
  | _,0 => 1
  | 0,_+1 => 0
  | a+1,b+1 => choose a b + choose a (b+1)

def fall (s : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => fall s k * (s-k)

theorem adjacent (s k : Nat) :
    (k+1) * choose (s+1) (k+1) = (s+1) * choose s k := by sorry

theorem memoryTail (s l k : Nat) (hl : k ≤ l) (hs : l ≤ s) :
    fall s k * choose (s-k) (l-k) = choose s l * fall l k := by sorry

abbrev Pair := Int × Int
def total (s : List Pair) (f : Pair → Int) := (s.map f).sum
def xx (a : Pair) := a.1*a.1
def yy (a : Pair) := a.2*a.2
def xy (a : Pair) := a.1*a.2
def cross (a b : Pair) := a.1*b.2+a.2*b.1

theorem intensityRow (a : Pair) (s : List Pair) :
    total s (fun b => cross a b * cross a b) =
    xx a * total s yy + yy a * total s xx +
    xy a * total s xy + xy a * total s xy := by sorry

theorem intensityFrob (s t : List Pair) :
    total s (fun a => total t (fun b => cross a b * cross a b)) =
    total s xx * total t yy + total s yy * total t xx +
    total s xy * total t xy + total s xy * total t xy := by sorry

theorem nonnegativeSquare (x : Int) : 0 ≤ x*x := by sorry

theorem totalWeighted (s : List Pair) (a : Int) (f : Pair → Int) :
    total s (fun p => a*f p) = a*total s f := by sorry

theorem totalMonotone (s : List Pair) (f g : Pair → Int) (h : ∀ p, f p ≤ g p) :
    total s f ≤ total s g := by sorry

theorem pairCS (p q : Pair) : (4*xy p)*xy q ≤ cross p q * cross p q := by sorry

theorem finiteCS (s : List Pair) : total s xy * total s xy ≤ total s xx * total s yy := by sorry

theorem tailEnergy (s : List Pair) (M T u g E : Int)
    (mass : total s xx + T = M) (hg : 0 ≤ g)
    (poincare : g * (M * total s yy - total s xy * total s xy) ≤ u * E) :
    g * (T * total s yy) ≤ u * E := by sorry

end Tails
