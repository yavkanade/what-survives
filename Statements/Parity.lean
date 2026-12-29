import Std

namespace Parity

def choose : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, j+1 => choose n (j+1) + choose n j

def weight (n j : Nat) : Int := (-1 : Int)^j * (choose n j : Int)

def prefixSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k+1 => prefixSum f k + f k

def diff : Nat → (Nat → Int) → Nat → Int
  | 0, f, x => f x
  | n+1, f, x => diff n f x - diff n f (x+1)

theorem chooseAbove (n j : Nat) (hj : n < j) : choose n j = 0 := by sorry

theorem weightZero (n : Nat) : weight n 0 = 1 := by sorry

theorem weightNext (n j : Nat) :
    weight (n+1) (j+1) = weight n (j+1) - weight n j := by sorry

theorem shiftSum (n : Nat) (f : Nat → Int) (k : Nat) :
    prefixSum (fun j => weight (n+1) j * f j) (k+1) =
      prefixSum (fun j => weight n j * f j) (k+1) -
      prefixSum (fun j => weight n j * f (j+1)) k := by sorry

theorem binomialDifference (n : Nat) (f : Nat → Int) (x : Nat) :
    prefixSum (fun j => weight n j * f (x+j)) (n+1) = diff n f x := by sorry

theorem diffAdd (n : Nat) (f g : Nat → Int) (x : Nat) :
    diff n (fun j => f j + g j) x = diff n f x + diff n g x := by sorry

theorem diffScale (n : Nat) (a : Int) (f : Nat → Int) (x : Nat) :
    diff n (fun j => a * f j) x = a * diff n f x := by sorry

theorem diffIndex (n : Nat) (f : Nat → Int) (x : Nat) :
    diff (n+1) (fun j => (j:Int) * f j) x =
    (x:Int) * diff (n+1) f x - ((n:Int)+1) * diff n f (x+1) := by sorry

def Gone (n : Nat) (f : Nat → Int) : Prop := ∀ x, diff n f x = 0

theorem goneLater {m n : Nat} {f : Nat → Int} (h : Gone m f)
    (hm : m ≤ n) : Gone n f := by sorry

theorem goneIndex {m : Nat} {f : Nat → Int} (h : Gone m f) :
    Gone (m+1) (fun j => (j:Int) * f j) := by sorry

def eval : List Int → Nat → Int
  | [], _ => 0
  | a::p, j => a + (j:Int) * eval p j

theorem polynomialOrder (p : List Int) : Gone p.length (eval p) := by sorry

theorem goneProduct {m : Nat} {f : Nat → Int} (hf : Gone m f)
    (N : Nat) (q : List Int) (hq : q.length ≤ N+1) :
    Gone (N+m) (fun j => eval q j * f j) := by sorry

theorem alternatingKernel (N h : Nat) (p q : List Int)
    (hp : p.length ≤ h) (hq : q.length ≤ N+1) :
    prefixSum (fun j => weight (N+h) j * eval p j * eval q j) (N+h+1) = 0 := by sorry

def perturb (n : Nat) (p : List Int) (base : Nat → Int) (j : Nat) : Int :=
  base j + weight n j * eval p j

theorem prefixAdd (f g : Nat → Int) (n : Nat) :
    prefixSum (fun j => f j + g j) n = prefixSum f n + prefixSum g n := by sorry

theorem preserveTests (N h : Nat) (p q : List Int) (base : Nat → Int)
    (hp : p.length ≤ h) (hq : q.length ≤ N+1) :
    prefixSum (fun j => perturb (N+h) p base j * eval q j) (N+h+1) =
      prefixSum (fun j => base j * eval q j) (N+h+1) := by sorry

theorem weightNonzero (n j : Nat) (hj : j ≤ n) : weight n j ≠ 0 := by sorry

theorem leadingDifference (p : List Int) (a : Int) (ha : a ≠ 0) (x : Nat) :
    diff p.length (eval (p ++ [a])) x ≠ 0 := by sorry

theorem vanishingBlock (f : Nat → Int) (n x : Nat)
    (hz : ∀ j, x ≤ j → j ≤ x+n → f j = 0) : diff n f x = 0 := by sorry

theorem dropTrailing (p : List Int) (j : Nat) : eval (p ++ [0]) j = eval p j := by sorry

theorem noRelation (N h : Nat) (p : List Int) (hp : p.length ≤ h)
    (hz : ∀ j, j < h → weight (N+h) j * eval p j = 0) :
    ∀ c ∈ p, c = 0 := by sorry

def combine (a : Int) : List Int → List Int → List Int
  | [], _ => []
  | x::p, [] => x::p
  | x::p, y::q => (x+a*y) :: combine a p q

theorem combineSpec (a : Int) (p q : List Int) (hq : q.length ≤ p.length) (x : Nat) :
    (combine a p q).length = p.length ∧
    eval (combine a p q) x = eval p x + a * eval q x := by sorry

def timesRoot (r : Nat) (q : List Int) := combine (-(r:Int)) (0::q) q

theorem timesRootSpec (r : Nat) (q : List Int) (x : Nat) :
    (timesRoot r q).length = q.length+1 ∧
    eval (timesRoot r q) x = ((x:Int)-(r:Int)) * eval q x := by sorry

def annihilates (N h : Nat) (v : Nat → Int) : Prop :=
  ∀ q : List Int, q.length ≤ N+1 →
    prefixSum (fun j => v j * eval q j) (N+h+1) = 0

theorem lastZero (N h : Nat) (v : Nat → Int)
    (hv : annihilates N h v) (hz : ∀ j, j < N+h → v j = 0) : v (N+h) = 0 := by sorry

theorem firstCoordinates (N h : Nat) (v : Nat → Int)
    (hv : annihilates N h v) (hz : ∀ j, j < h → v j = 0) :
    ∀ j, j ≤ N+h → v j = 0 := by sorry

def nodePoly : Nat → List Int
  | 0 => [1]
  | n+1 => timesRoot n (nodePoly n)

theorem nodeLength (n : Nat) : (nodePoly n).length = n+1 := by sorry

theorem nodeRoot (n x : Nat) (hx : x < n) : eval (nodePoly n) x = 0 := by sorry

theorem nodeNonzero (n x : Nat) (hx : n ≤ x) : eval (nodePoly n) x ≠ 0 := by sorry

theorem scaledEval (p : List Int) (a : Int) (x : Nat) :
    eval (p.map (fun c => a*c)) x = a * eval p x := by sorry

theorem interpolate (T n : Nat) (v : Nat → Int) (hn : n ≤ T+1) :
    ∃ (d : Int) (p : List Int), d ≠ 0 ∧ p.length ≤ n ∧
      ∀ j, j < n → d * v j = weight T j * eval p j := by sorry

theorem residualSum (n : Nat) (v w : Nat → Int) (d : Int) (q : List Int) :
    prefixSum (fun j => (d * v j - w j) * eval q j) n =
    d * prefixSum (fun j => v j * eval q j) n -
      prefixSum (fun j => w j * eval q j) n := by sorry

theorem zeroPrefix (n : Nat) (f : Nat → Int) (hf : ∀ j, j < n → f j = 0) :
    prefixSum f n = 0 := by sorry

theorem kernelClassification (N h : Nat) (v : Nat → Int) :
    annihilates N h v ↔
    ∃ (d : Int) (p : List Int), d ≠ 0 ∧ p.length ≤ h ∧
      ∀ j, j ≤ N+h → d * v j = weight (N+h) j * eval p j := by sorry

theorem positiveKernel (N h : Nat) (v : Nat → Int) (hv : annihilates N h v) :
    ∃ (d : Int) (p : List Int), 0 < d ∧ p.length ≤ h ∧
      ∀ j, j ≤ N+h → d * v j = weight (N+h) j * eval p j := by sorry

theorem signPower (j : Nat) :
    (-1:Int)^j = if j % 2 = 0 then 1 else -1 := by sorry

def parityBound (T j : Nat) (d b z : Int) : Prop :=
  if j % 2 = 0 then -(d*b) ≤ (choose T j : Int) * z
  else (choose T j : Int) * z ≤ d*b

theorem signConstraint (T j : Nat) (d b v z : Int)
    (hd : 0 < d) (fit : d*v = weight T j * z) :
    0 ≤ b+v ↔ parityBound T j d b z := by sorry

theorem feasibleKernel (N h : Nat) (base v : Nat → Int) :
    (annihilates N h v ∧ ∀ j, j ≤ N+h → 0 ≤ base j + v j) ↔
    ∃ (d : Int) (p : List Int), 0 < d ∧ p.length ≤ h ∧
      ∀ j, j ≤ N+h → d * v j = weight (N+h) j * eval p j ∧
        parityBound (N+h) j d (base j) (eval p j) := by sorry

end Parity

namespace FixedSites
open Parity

def factor (m : Nat) (b : Bool) : List Int :=
  if b then [1,1] else [(m:Int)+1,-1]

theorem coin (m j : Nat) (hj : j ≤ m) :
    eval (factor m true) j = (j:Int)+1 ∧
    eval (factor m false) j = (m:Int)+1-j ∧
    0 < eval (factor m true) j ∧ 0 < eval (factor m false) j ∧
    eval (factor m true) j + eval (factor m false) j = (m:Int)+2 := by sorry

def word (m : Nat) : List Bool → Nat → Int
  | [], _ => 1
  | b :: bs, j => eval (factor m b) j * word m bs j

theorem wordOrder (m : Nat) (w : List Bool) : Gone (w.length+1) (word m w) := by sorry

def mass (m : Nat) (t : Int) (j : Nat) :=
  (choose m j : Int) + 1 + t * weight m j

theorem positive (m j : Nat) (t : Int) (ht : -1 ≤ t) (hu : t ≤ 1) :
    0 < mass m t j := by sorry

theorem distinct (m : Nat) (s t : Int) (h : mass m s 0 = mass m t 0) : s = t := by sorry

def block (m : Nat) (t : Int) (w : List Bool) :=
  prefixSum (fun j => mass m t j * word m w j) (m+1)

theorem scale (t : Int) (f : Nat → Int) (k : Nat) :
    prefixSum (fun j => t * f j) k = t * prefixSum f k := by sorry

theorem affine (m : Nat) (t : Int) (w : List Bool) :
    block m t w = block m 0 w + t * diff m (word m w) 0 := by sorry

theorem short (m : Nat) (t : Int) (w : List Bool) (len : w.length < m) :
    block m t w = block m 0 w := by sorry

theorem equalMass (m : Nat) (hm : 0 < m) (t : Int) :
    prefixSum (mass m t) (m+1) = prefixSum (mass m 0) (m+1) := by sorry

theorem normalizer (m : Nat) : 0 < prefixSum (mass m 0) (m+1) := by sorry

abbrev Leaf := List (List Bool)
def longCount (m : Nat) : Leaf → Nat
  | [] => 0
  | w::ws => (if w.length < m then 0 else 1) + longCount m ws

def likelihood (m : Nat) (t : Int) : Leaf → Int
  | [] => 1
  | w::ws => block m t w * likelihood m t ws

theorem unchanged (m : Nat) (t : Int) (ws : Leaf) (h : longCount m ws = 0) :
    likelihood m t ws = likelihood m 0 ws := by sorry

theorem midpoint (m : Nat) (ws : Leaf) (h : longCount m ws ≤ 1) :
    likelihood m (-1) ws + likelihood m 1 ws =
      likelihood m 0 ws + likelihood m 0 ws := by sorry

def score (m : Nat) (t : Int) : List (Int × Leaf) → Int
  | [] => 0
  | p::ps => p.1 * likelihood m t p.2 + score m t ps

theorem midpointScore (m : Nat) (ps : List (Int × Leaf))
    (h : ∀ p ∈ ps, longCount m p.2 ≤ 1) :
    score m (-1) ps + score m 1 ps = score m 0 ps + score m 0 ps := by sorry

theorem hidden (m : Nat) (ps : List (Int × Leaf))
    (h : ∀ p ∈ ps, longCount m p.2 ≤ 1) :
    score m 0 ps ≤ max (score m (-1) ps) (score m 1 ps) := by sorry

end FixedSites

namespace FixedSites

theorem threeSites :
    let hh := [true,true]
    let v (t : Int) := likelihood 2 t [hh,hh]
    (∀ t : Int, Parity.prefixSum (mass 2 t) (2+1) = 7) ∧
    ([mass 2 (-1) 0,mass 2 (-1) 1,mass 2 (-1) 2] = [1,5,1]) ∧
    ([mass 2 0 0,mass 2 0 1,mass 2 0 2] = [2,3,2]) ∧
    ([mass 2 1 0,mass 2 1 1,mass 2 1 2] = [3,1,3]) ∧
    ([block 2 (-1) hh,block 2 0 hh,block 2 1 hh] = [30,32,34]) ∧
    3136 * ((v (-1) + v 1) - 2*v 0) = 2*(7*4^2)^2 := by sorry

end FixedSites
