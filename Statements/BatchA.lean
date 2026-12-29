import Std

namespace BatchA

def mass {X : Type} (f : X → Nat) : List X → Nat
  | [] => 0
  | x :: xs => f x + mass f xs

theorem saturation {X : Type} (f g : X → Nat) (h : ∀ x, f x ≤ g x) (xs : List X) :
    mass f xs ≤ mass g xs ∧
    (mass f xs = mass g xs → ∀ x ∈ xs, f x = g x) := by sorry

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem inv101 :
  ∀ n : Fin 101, n.val = 0 ∨ ((n.val : Int)^99 * (n.val : Int)) % 101 = 1 := by sorry

theorem cancel101 (a b : Int) (ha : a%101 ≠ 0) (hab : (a*b)%101 = 0) :
    b%101 = 0 := by sorry

def quad101 (a b x : Int) : Int := (x*x + a*x + b)%101

theorem partner101 (a b x y : Int) (h : quad101 a b x = quad101 a b y)
    (hxy : x%101 ≠ y%101) : (x+y+a)%101 = 0 := by sorry

theorem intersections101 (a b c d x y z : Int)
    (hx : quad101 a b x = (c*x+d)%101)
    (hy : quad101 a b y = (c*y+d)%101)
    (hz : quad101 a b z = (c*z+d)%101) :
    x%101 = y%101 ∨ x%101 = z%101 ∨ y%101 = z%101 := by sorry

def raiseLine (u v : Int) (p : Int × Int) : Int × Int :=
  ((p.1-u-v)%101, (p.2+u*v)%101)

def lowerQuad (u v : Int) (p : Int × Int) : Int × Int :=
  ((p.1+u+v)%101, (p.2-u*v)%101)

theorem inverse101 (u v c d : Int) (hc : c%101 = c) (hd : d%101 = d) :
    lowerQuad u v (raiseLine u v (c,d)) = (c,d) ∧
    raiseLine u v (lowerQuad u v (c,d)) = (c,d) := by sorry

theorem lift101 (u v c d x : Int) :
    quad101 (raiseLine u v (c,d)).1 (raiseLine u v (c,d)).2 x =
      (c*x+d + (x-u)*(x-v))%101 := by sorry

theorem exactCross (u v c d x : Int) :
    quad101 (raiseLine u v (c,d)).1 (raiseLine u v (c,d)).2 x = (c*x+d)%101
      ↔ x%101 = u%101 ∨ x%101 = v%101 := by sorry

theorem ternaryRow (a b c d e f n t q : Nat)
    (size : n = a+b+c+d+e+f)
    (hit : t = d+e+f)
    (rest : b+2*c+e+2*f+t = n)
    (rule : q = 4*a+b+10*d+6*e+4*f) :
    q ≤ 12*t+2*n ∧ 12*t ≤ q+2*n := by sorry

theorem oddLower (n a b c x y z : Nat) (blank : a+b+c=n) :
    n ≤ 3*(a+x) ∨ n ≤ 3*(b+y) ∨ n ≤ 3*(c+z) := by sorry

theorem evenLower (n a b c d e f x y z : Nat)
    (ab : a+b+x ≤ n) (ac : c+d+y ≤ n) (bc : e+f+z ≤ n) :
    2*a+2*c+x+y ≤ 2*n ∨ 2*b+2*e+x+z ≤ 2*n ∨ 2*d+2*f+y+z ≤ 2*n := by sorry

def oddCost {R : Type} (plus : R → R → R) (c : R) : Nat → R
  | 0 => c
  | n+1 => plus (plus (oddCost plus c n) c) c

def oddWalk {V : Type} (edge : V → V → Prop) : Nat → V → V → Prop
  | 0, x, y => edge x y
  | n+1, x, y => ∃ u v, oddWalk edge n x u ∧ edge u v ∧ edge v y

theorem oddPath {V R : Type} (near : R → V → V → Prop)
    (flip : V → V) (plus : R → R → R)
    (inv : ∀ x, flip (flip x) = x)
    (iso : ∀ a x y, near a (flip x) (flip y) ↔ near a x y)
    (join : ∀ a b x z, near (plus a b) x z ↔
      ∃ y, near a x y ∧ near b y z)
    (c : R) (n : Nat) (x z : V) :
    oddWalk (fun u v => near c u (flip v)) n x z ↔
      near (oddCost plus c n) x (flip z) := by sorry

theorem twoRows (a b c d e f n x y z : Nat)
    (u : a+b+c = n) (v : d+e+f = n)
    (hx : x ≤ a ∨ x ≤ d) (hy : y ≤ b ∨ y ≤ e) (hz : z ≤ c ∨ z ≤ f) :
    ((2*a ≤ n ∧ 2*d ≤ n) ∨ (2*b ≤ n ∧ 2*e ≤ n) ∨ (2*c ≤ n ∧ 2*f ≤ n)) ∧
    x+y+z ≤ 2*n := by sorry

def wins (n b : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => if n < b*x then wins n b xs + 1 else wins n b xs

theorem winsCost (n b : Nat) (row : List Nat) :
    (n+1)*wins n b row ≤ b*row.sum := by sorry

theorem rowQuota (n b : Nat) (hb : 0 < b) (row : List Nat) (hr : row.sum = n) :
    wins n b row ≤ b-1 := by sorry

theorem allQuotas (n b : Nat) (hb : 0 < b) (rows : List (List Nat))
    (hr : ∀ row ∈ rows, row.sum = n) :
    (rows.map (wins n b)).sum ≤ rows.length*(b-1) := by sorry

def column (t : Int) : Nat → Int × Int
  | 0 => (1, 0)
  | k+1 =>
    let p := column t k
    (4*p.1+p.2, p.1+(4+t)*p.2)

theorem moments (t : Int) :
    (column t 1).1 = 4 ∧ (column t 2).1 = 17 ∧
    (column t 3).1 = 76+t ∧ (column t 4).1 = 353+16*t+t*t := by sorry

theorem coinPenalties (t : Int) :
    ((column t 3).1 - 76)*((column t 3).1 - 76) = t*t ∧
    (column t 4).1 - 16*(column t 3).1 + 94*(column t 2).1 -
      240*(column t 1).1 + 225 = t*t := by sorry

def linearTest (a b c d t : Int) : Int :=
  a*(column t 1).1+b*(column t 2).1+c*(column t 3).1+d

theorem middleHidden (a b c d : Int) :
    linearTest a b c d 0 ≤ linearTest a b c d (-1) ∨
    linearTest a b c d 0 ≤ linearTest a b c d 1 := by sorry

theorem deletion {X D : Type} (far : X → X → Prop) (beats : D → X → X → Prop)
    (strict : ∀ d x, ¬ beats d x x) :
    (∀ C B : X → Prop, (∃ y, B y) →
      (∃ x, C x ∧ ∀ y, B y → far x y) →
      ∃ d z, C z ∧ ∀ y, B y → beats d z y) ↔
    (∀ x, (∃ y, far x y) →
      ∃ d z, (z = x ∨ far x z) ∧ ∀ y, far x y → beats d z y) := by sorry

theorem budgets (r L T : Nat) (hr : 1 ≤ r) :
    ((2*r-1 ≤ L ∧ 2*(2*r-1) ≤ T) ∨
      (2*r ≤ L ∧ 2*r ≤ T ∧ r-1 ≤ L ∧ 2*(r-1) ≤ T)) ↔
    ((L = 2*r-1 ∧ 4*r-2 ≤ T) ∨ (2*r ≤ L ∧ 2*r ≤ T)) := by sorry

end BatchA
