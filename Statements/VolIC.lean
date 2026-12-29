import Std

namespace NewC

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

theorem intensityEqualNorm (s : List Pair) (n : Int)
    (hx : total s xx = n) (hy : total s yy = n) :
    total s (fun a => total s (fun b => cross a b * cross a b)) =
    2*(n*n + total s xy*total s xy) := by sorry

abbrev Poly := List Nat

def val (k : Nat) : Poly → Nat
  | [] => 0
  | b::bs => b + k * val k bs

def plus : Poly → Poly → Poly
  | [],v => v
  | p,[] => p
  | a::as',b::bs => (a+b)::plus as' bs

def times : Poly → Poly → Poly
  | [],_ => []
  | a::p,q => plus (q.map fun b => a*b) (0::times p q)

theorem valuePlus (k : Nat) (p q : Poly) : val k (plus p q) = val k p + val k q := by sorry

theorem valueScale (k a : Nat) (q : Poly) :
    val k (q.map fun b => a*b) = a * val k q := by sorry

theorem valueTimes (k : Nat) (p q : Poly) : val k (times p q) = val k p * val k q := by sorry

def rising (a : Nat) : Nat → Poly
  | 0 => [1]
  | i+1 => times [i+1,a] (rising a i)

def product (a : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => (a+(i+1)) * product a i

theorem valueRising (k a i : Nat) : val k (rising a i) = product (k*a) i := by sorry

def num (l i j : Nat) : Poly :=
  times [2^(l+i+j)] (times (rising 3 i) (rising 3 j))
def den (l i j : Nat) : Poly :=
  times [3^(i+j)] (times (rising 2 (l/2)) (rising 4 l))

def excess (l : Nat) : Poly :=
  match l with
  | 0 => [0]
  | 1 => [1]
  | 2 => [5,24,36]
  | _ => [13,36,36]

def divisor (l : Nat) : Poly :=
  match l with
  | 0 => [1]
  | 1 => times [3] [1,4]
  | 2 => times [27] (times (times [1,2] [1,2]) [1,4])
  | _ => times [81] (times (times [1,2] [1,2]) (times [1,4] [3,4]))

def blockOK (l i j : Nat) :=
  times (num l i j) (divisor l) == times (den l i j) (plus (divisor l) (excess l))

theorem blockChecks :
    blockOK 0 0 0 = true ∧ blockOK 1 0 1 = true ∧
    blockOK 2 1 2 = true ∧ blockOK 3 2 2 = true ∧ blockOK 4 3 3 = true := by sorry

theorem blockRatio (l i j k : Nat) (h : blockOK l i j = true) :
    (2^(l+i+j) * (product (k*3) i * product (k*3) j)) * val k (divisor l) =
    (3^(i+j) * (product (k*2) (l/2) * product (k*4) l)) *
      (val k (divisor l) + val k (excess l)) := by sorry

theorem monotoneBlock (k : Nat) :
    3^6 * (product (k*2) 2 * product (k*4) 4) <
    2^10 * (product (k*3) 3 * product (k*3) 3) := by sorry

theorem doublingEndpoints :
    2*6803477^2 < (962157*10)^2 ∧ (962164*10)^2 < 2*6803527^2 := by sorry

def chordExcess (s t d x : Int) :=
  22 * (t*d + 2*(s-t)*x) * (d*d-x*d-x*x) +
  11 * s * (x*d*d+x*x*d) + (8*t-5*s)*(3*x*d*d+5*x*x*d) - 22*t*d*d*d

theorem chordFactor (s t d x : Int) :
    chordExcess s t d x =
    2*x*(d-2*x)*(11*(s-t)*x + (20*s-21*t)*d) := by sorry

theorem chordBound (s t d x : Int) (ht : 0 < t) (hr : 21*t ≤ 20*s)
    (hx : 0 ≤ x) (hd : 2*x ≤ d) : 0 ≤ chordExcess s t d x := by sorry

theorem thresholdRound :
    4020732004397^3 * 12403444557582^2 < 10^64 ∧
    10^64 < 4020732004411^3 * 12403444557524^2 ∧
    21^2 < 2*20^2 := by sorry

theorem nonnegativeSquare (x : Int) : 0 ≤ x*x := by sorry

theorem oneTriangle (a b c : Int) :
    2*((a+b+c)*(a+b+c)) ≤ 5*(a*a+b*b+2*(c*c)) := by sorry

theorem allTriangles (a b c x y z : Int) :
    (a+b+x)*(a+b+x) + (a+c+y)*(a+c+y) + (b+c+z)*(b+c+z) ≤
    5*(a*a+b*b+c*c+x*x+y*y+z*z) := by sorry

theorem trianglesTight :
    (2+2+1)^2 + (2+2+1)^2 + (2+2+1)^2 = 5*(2^2+2^2+2^2+1+1+1) := by sorry

theorem scoreConstant (δsq J Q H E p : Int)
    (a : δsq ≤ 8*J) (b : Q ≤ 738*δsq - 2*H)
    (c : E ≤ 3*(δsq+22*Q)) (d : 4*1700000*p = 389688*J - 132*H) :
    E ≤ 6800000*p := by sorry

theorem effectBounds :
    429*389688 + 100*132*21 < 100*1700000 ∧ 26*389688 < 10*1700000 := by sorry

def D : Nat := 10^13
def lhs (C z : Nat) := C^2*z^3
def rhs (q z : Nat) := 4*q^2*10^14*D^2*(2*D-z)
def bracket (C q z : Nat) : Prop :=
    z+1 ≤ D ∧ lhs C z < rhs q z ∧ rhs q (z+1) < lhs C (z+1)

instance (C q z : Nat) : Decidable (bracket C q z) := by unfold bracket; infer_instance

theorem switchRoots :
    bracket 151573935 2 4737002246479 ∧ bracket 151573935 3 6027159895198 ∧
    bracket 151573936 2 4737002227597 ∧ bracket 151573936 3 6027159872021 := by sorry

def top (z : Nat) := 2*(D-z)^2
def bot (z : Nat) := D*(2*D-z)
def negativeBox (x y : Nat) : Prop :=
    4*top x * bot y < (bot y + 2*top (y+1)) * bot (x+1)
def positiveBox (x y : Nat) : Prop :=
    (bot (y+1) + 2*top y) * bot x < 4*top (x+1) * bot (y+1)

theorem switchSigns :
    negativeBox 4737002246479 6027159895198 ∧
    positiveBox 4737002227597 6027159872021 := by sorry

theorem cubicStrict (C q a b : Nat) (ha : lhs C a < rhs q a)
    (hb : rhs q b < lhs C b) : a < b := by sorry

theorem qOneEliminated (a b n : Nat) (h : 4*a < 4*b+n) (ha : a ≤ n) :
    5*n+6*a < 8*n+4*b := by sorry

theorem sixWitness :
    lhs 200000000 (2*D/5) = rhs 2 (2*D/5) ∧
    20*top (2*D/5) = 9*bot (2*D/5) ∧
    5*(8*20+4*9) = 49*20 ∧
    15*2^2 = 4*5*(5-2) ∧
    400*3 = 40*30 ∧ 4*5+12+17 = 49 ∧ 49-8*5 = 9 := by sorry

inductive Alloc (cap : Nat) : Nat → List Nat → Nat → Prop where
  | nil (b) : Alloc cap b [] 0
  | take {b w ws x y} : x ≤ cap → x ≤ b → Alloc cap (b-x) ws y →
      Alloc cap b (w::ws) (w*x+y)

def desc : Nat → List Nat → Prop
  | _,[] => True
  | m,w::ws => w ≤ m ∧ desc w ws

def greedy (cap : Nat) : Nat → List Nat → Nat
  | _,[] => 0
  | b,w::ws => w*(min cap b) + greedy cap (b-cap) ws

theorem greedyAttains (cap b : Nat) (ws : List Nat) :
    Alloc cap b ws (greedy cap b ws) := by sorry

theorem greedyComparison {cap t s : Nat} {ws : List Nat} (A : Alloc cap t ws s)
    (m b : Nat) (h : desc m ws) (hb : b ≤ t) : s ≤ greedy cap b ws + m*(t-b) := by sorry

theorem greedyMaximum {cap b s : Nat} {ws : List Nat}
    (m : Nat) (h : desc m ws) (A : Alloc cap b ws s) :
    s ≤ greedy cap b ws := by sorry

theorem firstSwitch (d t : Nat) :
    (9*d+2*t ≤ 8*d+4*t ↔ d ≤ 2*t) ∧
    (9*d+2*t = 8*d+4*t ↔ d = 2*t) := by sorry

def clipped (z : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => min z x + clipped z xs

def level (k : Nat) (caps : List Nat) (z : Nat) := k*z + clipped z caps

theorem clippedMonotone (caps : List Nat) (x y : Nat) (h : x ≤ y) :
    clipped x caps ≤ clipped y caps := by sorry

theorem levelStrict (k : Nat) (caps : List Nat) (hk : 0 < k)
    (x y : Nat) (h : x < y) : level k caps x < level k caps y := by sorry

theorem levelBracket (k : Nat) (caps : List Nat) (hk : 0 < k) (T : Nat) :
    ∃ x, level k caps x ≤ T ∧ T < level k caps (x+1) := by sorry

theorem interpolateMin (x d t c : Nat) (ht : t ≤ d) :
    min (d*x+t) (d*c) = (d-t)*min x c + t*min (x+1) c := by sorry

theorem interpolateClipped (x d t : Nat) (caps : List Nat) (ht : t ≤ d) :
    clipped (d*x+t) (caps.map fun c => d*c) =
      (d-t)*clipped x caps + t*clipped (x+1) caps := by sorry

theorem interpolateLevel (x d t k : Nat) (caps : List Nat) (ht : t ≤ d) :
    level k (caps.map fun c => d*c) (d*x+t) =
      (d-t)*level k caps x + t*level k caps (x+1) := by sorry

theorem waterLevel (k T : Nat) (caps : List Nat) (hk : 0 < k) :
    ∃ d z : Nat, 0 < d ∧ ∀ y, level k (caps.map fun c => d*c) y = d*T ↔ y=z := by sorry

def six {R : Type} [Mul R] (f : Nat → Nat → R) (w x y z : Nat) :=
  f x w * f y w * f z w * f y x * f z x * f z y

theorem sameCurve {R : Type} [Mul R]
    [Std.Associative (α:=R) (· * ·)] [Std.Commutative (α:=R) (· * ·)]
    (f : Nat → Nat → R)
    (ratio : ∀ w x y z, 0 < x → 0 < z → w*z=x*y → f w x = f y z)
    (d a e z : Nat) (hd : 0 < d) (ha : 0 < a) (he : 0 < e) (hz : 0 < z) :
    six f (d*d*d) (a*d*d) (a*e*d) (a*e*z) =
    six f (d*d*d) (z*d*d) (z*e*d) (z*e*a) := by sorry

theorem sharedPrediction (a b l u z : Nat) (hz : 0 < z)
    (hi : b*u ≤ a*z) (lo : b*z ≤ a*l) : b*b*u ≤ a*a*l := by sorry

theorem balancedPrediction (l u z : Nat) (eq : z*z = l*u)
    (a b p : Nat) (hp : 0 < p) (hi : b*u ≤ a*p) (lo : b*p ≤ a*l) :
    l*u = z*z ∧ l*z = z*l ∧ b*z ≤ a*l := by sorry

def h : Nat → Nat
  | 0 => 0
  | n+1 => h n + n

theorem hMonotone {a b : Nat} (cmp : a ≤ b) : h a ≤ h b := by sorry

def term (d g c D : Nat) (P : Nat → Nat) (r : Nat) :=
  g^(h d - h (d-r)) * c^(r-1) * D^(h (d-r)+(d-r)) * P (d-r)

theorem rankStep (d g c U : Nat) (P : Nat → Nat)
    (recurrence : ∀ s, U^(s+1) * P (s+1) ≤ c * g^s * P s)
    (r : Nat) (hr : 1 ≤ r) (lt : r < d) :
    term d g c U P r ≤ term d g c U P (r+1) := by sorry

theorem rankOne (d g c U : Nat) (P : Nat → Nat)
    (recurrence : ∀ s, U^(s+1) * P (s+1) ≤ c * g^s * P s)
    (r : Nat) (hr : 1 ≤ r) (le : r ≤ d) :
    term d g c U P 1 ≤ term d g c U P r := by sorry

theorem separatedSquare (d c j : Nat) (hd : 0 < d) (hj : j ≠ c) :
    2*d*c*j < d*(c*c) + d*(j*j) := by sorry

def winnerLine (d c j : Nat) :=
  c*j*(d-j) + (4*c-2*d)*(j*j/4)

theorem strictWinner (d c j : Nat) (lo : d < 2*c) (high : 3*c < 2*d)
    (even : ∃ a, c=2*a) (hj : j ≤ d) (ne : j ≠ c) :
    winnerLine d c j < winnerLine d c c := by sorry

theorem totalWeighted (s : List Pair) (a : Int) (f : Pair → Int) :
    total s (fun p => a*f p) = a*total s f := by sorry

theorem totalMonotone (s : List Pair) (f g : Pair → Int) (h : ∀ p, f p ≤ g p) :
    total s f ≤ total s g := by sorry

theorem pairCS (p q : Pair) : (4*xy p)*xy q ≤ cross p q * cross p q := by sorry

theorem finiteCS (s : List Pair) : total s xy * total s xy ≤ total s xx * total s yy := by sorry

def extrema (p : Pair) : Pair := (min p.1 p.2, max p.1 p.2)

theorem extremaPower (s : List Pair) :
    total (s.map extrema) xy = total s xy ∧
    total (s.map extrema) xx + total (s.map extrema) yy = total s xx + total s yy := by sorry

theorem amplitudeIntensity (s : List Pair) :
    total s xy * total s xy ≤ total (s.map extrema) xx * (total s xx+total s yy) := by sorry

theorem tailEnergy (s : List Pair) (M T u g E : Int)
    (mass : total s xx + T = M) (hg : 0 ≤ g)
    (poincare : g * (M * total s yy - total s xy * total s xy) ≤ u * E) :
    g * (T * total s yy) ≤ u * E := by sorry

theorem clippedBounds (z : Nat) (caps : List Nat) :
    clipped z caps ≤ caps.length*z := by sorry

theorem levelBounds (z k T : Nat) (caps : List Nat) (h : level k caps z = T) :
    k*z ≤ T ∧ T ≤ (k+caps.length)*z := by sorry

theorem rankOneFormula (d g c U : Nat) (P : Nat → Nat) :
    term (d+1) g c U P 1 = g^d * U^(h d+d) * P d := by sorry

end NewC
