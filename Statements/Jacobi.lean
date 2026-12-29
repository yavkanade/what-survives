import Std

namespace Jacobi

def walks (n : Nat) (t : Int) : Nat → Nat → Int
  | 0, i => if i = 0 then 1 else 0
  | k+1, i =>
    (if i = 0 then 0 else walks n t k (i-1)) +
    (if i = n then 4+t else 4) * walks n t k i +
    (if i = n then 0 else walks n t k (i+1))

theorem firstVisit (n : Nat) (t : Int) (k i : Nat) (hi : i ≤ n) (hk : k ≤ i) :
    walks n t k i = if k = i then 1 else 0 := by sorry

theorem perturbation (n : Nat) (t : Int) (k i : Nat)
    (hi : i ≤ n) (hk : k+i ≤ 2*n+1) :
    walks n t k i = walks n 0 k i + (if k+i = 2*n+1 then t else 0) := by sorry

def dot : Nat → (Nat → Int) → (Nat → Int) → Int
  | 0, _, _ => 0
  | k+1, f, g => dot k f g + f k * g k

def spot (i : Nat) (a : Int) (j : Nat) : Int :=
  if j = i then a else 0

def entry (n : Nat) (t : Int) (i j : Nat) : Int :=
  spot (i-1) (if i = 0 then 0 else 1) j +
  spot i (if i = n then 4+t else 4) j +
  spot (i+1) 1 j

def powerColumn (size : Nat) (M : Nat → Nat → Int) : Nat → Nat → Int
  | 0, i => if i = 0 then 1 else 0
  | k+1, i => dot size (M i) (powerColumn size M k)

theorem dotAdd (size : Nat) (f h g : Nat → Int) :
    dot size (fun x => f x + h x) g = dot size f g + dot size h g := by sorry

theorem dotSpot (size i : Nat) (a : Int) (g : Nat → Int) :
    dot size (spot i a) g = if i < size then a * g i else 0 := by sorry

theorem dotEntry (n : Nat) (t : Int) (i : Nat) (hi : i ≤ n) (g : Nat → Int) :
    dot (n+1) (entry n t i) g =
      (if i = 0 then 0 else g (i-1)) +
      (if i = n then 4+t else 4) * g i +
      (if i = n then 0 else g (i+1)) := by sorry

theorem powerEq (n : Nat) (t : Int) (k i : Nat) (hi : i ≤ n) :
    powerColumn (n+1) (entry n t) k i = walks n t k i := by sorry

def moment (r : Nat) (t : Int) (j : Nat) := walks (r-1) t j 0

theorem matrixMoment (r : Nat) (hr : 1 ≤ r) (t : Int) (j : Nat) :
    powerColumn r (entry (r-1) t) j 0 = moment r t j := by sorry

theorem firstMoment (r : Nat) (hr : 1 ≤ r) (t : Int) :
    (∀ j, j < 2*r-1 → moment r t j = moment r 0 j) ∧
    moment r t (2*r-1) = moment r 0 (2*r-1) + t := by sorry

theorem threeLaws (r : Nat) (hr : 1 ≤ r) :
    (∀ j, j < 2*r-1 →
      moment r (-1) j = moment r 0 j ∧ moment r 1 j = moment r 0 j) ∧
    moment r (-1) (2*r-1) + 1 = moment r 0 (2*r-1) ∧
    moment r 0 (2*r-1) + 1 = moment r 1 (2*r-1) := by sorry

def block (r : Nat) (t : Int) : List Bool → Nat → Int
  | [], j => moment r t j
  | true :: w, j => block r t w (j+1)
  | false :: w, j => 8 * block r t w j - block r t w (j+1)

def signed (t : Int) : List Bool → Int
  | [] => t
  | true :: w => signed t w
  | false :: w => -signed t w

theorem blockLaw (r : Nat) (hr : 1 ≤ r) (t : Int) (w : List Bool)
    (j : Nat) (size : j + w.length ≤ 2*r-1) :
    block r t w j = block r 0 w j +
      (if j + w.length = 2*r-1 then signed t w else 0) := by sorry

theorem blockConstant (r : Nat) (hr : 1 ≤ r) (t : Int) (w : List Bool)
    (short : w.length < 2*r-1) : block r t w 0 = block r 0 w 0 := by sorry

theorem blockPair (r : Nat) (hr : 1 ≤ r) (t : Int) (w : List Bool)
    (size : w.length ≤ 2*r-1) :
    block r (-t) w 0 + block r t w 0 = 2 * block r 0 w 0 := by sorry

abbrev Leaf := List (List Bool)

def leaf (r : Nat) (t : Int) : Leaf → Int
  | [] => 1
  | w :: ws => block r t w 0 * leaf r t ws

def critical (s : Nat) : Leaf → Nat
  | [] => 0
  | w :: ws => (if w.length = s then 1 else 0) + critical s ws

def fits (r : Nat) (ws : Leaf) : Prop :=
  (∀ w ∈ ws, w.length ≤ 2*r-1) ∧ critical (2*r-1) ws ≤ 1

theorem leafConstant (r : Nat) (hr : 1 ≤ r) (t : Int) (ws : Leaf)
    (bound : ∀ w ∈ ws, w.length ≤ 2*r-1)
    (none : critical (2*r-1) ws = 0) : leaf r t ws = leaf r 0 ws := by sorry

theorem leafPair (r : Nat) (hr : 1 ≤ r) (t : Int) (ws : Leaf)
    (admissible : fits r ws) :
    leaf r (-t) ws + leaf r t ws = 2 * leaf r 0 ws := by sorry

def score (r : Nat) (t : Int) : List (Int × Leaf) → Int
  | [] => 0
  | p :: ps => p.1 * leaf r t p.2 + score r t ps

theorem scorePair (r : Nat) (hr : 1 ≤ r) (t : Int) (ps : List (Int × Leaf))
    (bound : ∀ p ∈ ps, fits r p.2) :
    score r (-t) ps + score r t ps = 2 * score r 0 ps := by sorry

theorem hidden (r : Nat) (hr : 1 ≤ r) (ps : List (Int × Leaf))
    (bound : ∀ p ∈ ps, fits r p.2) :
    max (max (score r (-1) ps) (score r 1 ps)) (score r 0 ps) =
      max (score r (-1) ps) (score r 1 ps) := by sorry

theorem evenBefore (n : Nat) (t : Int) (k i : Nat)
    (hi : i ≤ n) (hk : k+i < 2*n+2) :
    walks n (-t) k i + walks n t k i = 2 * walks n 0 k i := by sorry

theorem evenArrival (n : Nat) (t : Int) (k i : Nat)
    (hi : i ≤ n) (hk : k+i = 2*n+2) :
    walks n (-t) k i + walks n t k i = 2 * walks n 0 k i + 2 * (t*t) := by sorry

theorem nextMoment (r : Nat) (hr : 1 ≤ r) (t : Int) :
    moment r (-t) (2*r) + moment r t (2*r) = 2 * moment r 0 (2*r) + 2 * (t*t) := by sorry

def shortScore (r : Nat) (t : Int) : Int :=
  let m := moment r t (2*r-1) - moment r 0 (2*r-1)
  (-(m*m))

def longScore (r : Nat) (t : Int) : Int :=
  (moment r 1 (2*r) - moment r (-1) (2*r)) * moment r t (2*r-1) -
    2 * moment r t (2*r)

theorem revealed (r : Nat) (hr : 1 ≤ r) :
    shortScore r 0 = 0 ∧ shortScore r (-1) = -1 ∧ shortScore r 1 = -1 ∧
    longScore r 0 = longScore r (-1) + 2 ∧
    longScore r 0 = longScore r 1 + 2 := by sorry

def allYes : Nat → List Bool
  | 0 => []
  | n+1 => true :: allYes n

theorem yesLength (n : Nat) : (allYes n).length = n := by sorry

theorem yesMoment (r : Nat) (t : Int) (n j : Nat) :
    block r t (allYes n) j = moment r t (j+n) := by sorry

def shortList (r : Nat) : List (Int × Leaf) :=
  let s := 2*r-1
  let q := moment r 0 s
  [(-1, [allYes s, allYes s]), (2*q, [allYes s]), (-(q*q), [])]

def longList (r : Nat) : List (Int × Leaf) :=
  [(moment r 1 (2*r) - moment r (-1) (2*r), [allYes (2*r-1)]),
   (-2, [allYes (2*r)])]

theorem scores (r : Nat) (t : Int) :
    score r t (shortList r) = shortScore r t ∧
    score r t (longList r) = longScore r t := by sorry

def cost : Leaf → Nat
  | [] => 0
  | w :: ws => w.length + cost ws

theorem lengthBounds (s : Nat) (ws : Leaf) :
    s * critical s ws ≤ cost ws ∧ ∀ w ∈ ws, w.length ≤ cost ws := by sorry

def legal (L T : Nat) (ps : List (Int × Leaf)) : Prop :=
  ∀ p ∈ ps, cost p.2 ≤ T ∧ ∀ w ∈ p.2, w.length ≤ L

theorem noCritical (s : Nat) (ws : Leaf) (h : ∀ w ∈ ws, w.length < s) :
    critical s ws = 0 := by sorry

theorem threshold (r L T : Nat) (hr : 1 ≤ r) :
    (∃ ps, legal L T ps ∧ score r (-1) ps < score r 0 ps ∧
      score r 1 ps < score r 0 ps) ↔
    (2*r-1 ≤ L ∧ 4*r-2 ≤ T) ∨ (2*r ≤ L ∧ 2*r ≤ T) := by sorry

end Jacobi
