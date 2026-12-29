import Std

namespace BatchD

theorem rank3_max (a k u x : Nat) (hx : x ≤ k) :
    2*a + (if a ≤ x-u then a else x-u) ≤
    2*a + (if a ≤ k-u then a else k-u) := by sorry

theorem rank3_table (a k u : Nat) (hu : 0 < u) :
    (2*a + (if a ≤ k-u then a else k-u) = u) ↔
    ((k ≤ u → 2*a = u) ∧
     (u ≤ k ∧ 3*k ≤ 4*u → 2*a + k = 2*u) ∧
     (4*u ≤ 3*k → 3*a = u)) := by sorry

theorem rank3_solution (k u : Nat) (hu : 0 < u) :
    ∃ a : Nat, 2*a + (if a ≤ 6*k-6*u then a else 6*k-6*u) = 6*u ∧
      ∀ b : Nat, 2*b + (if b ≤ 6*k-6*u then b else 6*k-6*u) = 6*u → b = a := by sorry

def wordSum (f : Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, a, b => f a b
  | n+1, a, b => wordSum f n (a+1) b + wordSum f n a (b+1)

def diag (a _b : Nat) := a * (a+1)
def off (a b : Nat) := a * b

theorem diag_recurrence (a n : Nat) :
    (2*(a+1)+n)*(2*(a+1)+n) + 4*(a+1) + 3*n +
      ((2*a+n)*(2*a+n)+4*a+3*n) =
      2*((2*a+(n+1))*(2*a+(n+1))+4*a+3*(n+1)) := by sorry

theorem off_recurrence (a b n : Nat) :
    (2*(a+1)+n)*(2*b+n) + (2*a+n)*(2*(b+1)+n) + 2 =
      2*((2*a+(n+1))*(2*b+(n+1))) := by sorry

theorem diag_closed (n a b : Nat) :
    4*wordSum diag n a b = 2^n * ((2*a+n)*(2*a+n)+4*a+3*n) := by sorry

theorem off_closed (n a b : Nat) :
    4*wordSum off n a b + 2^n*n = 2^n*((2*a+n)*(2*b+n)) := by sorry

theorem word_flip (f : Nat → Nat → Nat) (n a b : Nat) :
    wordSum (fun x y => f y x) n a b = wordSum f n b a := by sorry

def delta4 (D x : Nat) := (4*x-D) + (D-4*x)

def previewDen (n : Nat) := 2^n * ((n+4)*(n+5))

def previewScaledL1 (n : Nat) :=
  delta4 (previewDen n) (wordSum diag n 2 2) +
  delta4 (previewDen n) (wordSum off n 2 2) +
  delta4 (previewDen n) (wordSum (fun x y => off y x) n 2 2) +
  delta4 (previewDen n) (wordSum (fun x y => diag y x) n 2 2)

theorem preview_joint (n : Nat) :
    4*wordSum diag n 2 2 = previewDen n + 2^n*(2*(n+2)) ∧
    4*wordSum off n 2 2 + 2^n*(2*(n+2)) = previewDen n := by sorry

theorem preview_tv (n : Nat) :
    previewScaledL1 n * ((n+4)*(n+5)) = (8 * previewDen n) * (n+2) := by sorry

def preview4 (f : Nat → Nat → Nat) : Nat :=
  f 2 6 + 4*f 3 5 + 6*f 4 4 + 4*f 5 3 + f 6 2

theorem preview4_joint :
    preview4 (fun a _ => a*(a+1)) = 336 ∧
    preview4 (fun a b => a*b) = 240 ∧
    preview4 (fun a b => b*a) = 240 ∧
    preview4 (fun _ b => b*(b+1)) = 336 ∧
    (2*(336-288) + 2*(288-240)) * (4+4)*(4+5) =
      2*(16*8*9)*(4+2) := by sorry

theorem bell_excess (v w b r : Nat) :
    (r+1)*(v+w+b+r*v)*(v+w) =
    (v+w+r*v)*(v+w+b+r*(v+w)) + r*w*b := by sorry

theorem antisym_excess (v w b s : Nat) :
    (v+w+(v+w))*(v+w+b+v) + s*(v+w)*(v+(v+w)) =
    (v+w+b+(s+1)*(v+w))*(v+(v+w)) + w*b := by sorry

theorem square_gap (a b : Nat) :
    a*a + b*b = a*b + b*a + (a-b)*(a-b) + (b-a)*(b-a) := by sorry

theorem filter_optimum (x y u v r : Nat) :
    (u+r*v)*(x*x*v+r*u*y*y) =
    u*v*(x+r*y)*(x+r*y) + r*((x*v-u*y)*(x*v-u*y)+(u*y-x*v)*(u*y-x*v)) := by sorry

theorem filter_equality (x y u v r : Nat) (hr : 0 < r) :
    (u+r*v)*(x*x*v+r*u*y*y) = u*v*(x+r*y)*(x+r*y) ↔ x*v = u*y := by sorry

theorem run_union (r i : Nat) (hr : 0 < r) :
    (i < r ∨ ∃ j : Nat, j < r ∧ i = j+1) ↔ i < r+1 := by sorry

def fits (L : Nat) : Nat → Nat → Prop
  | 0, r => r ≤ L
  | t+1, r => r ≤ L ∧ fits L t (r+1)

theorem run_horizon (L t r : Nat) :
    fits L t r ↔ r+t ≤ L := by sorry

theorem horizon_exact (L r : Nat) (hr : r ≤ L) :
    fits L (L-r) r ∧ (∀ t, fits L t r → t + 1 ≤ L-r+1) := by sorry

def steps20 (T : Nat) (p : Nat → Nat) :=
  ∀ i, i < T → p (i+1) = p i + 1 ∨ p i = p (i+1) + 1

theorem walk_bound {T : Nat} {p : Nat → Nat} (h : steps20 T p)
    {a b : Nat} (hab : a ≤ b) (hb : b ≤ T) :
    p b ≤ p a + (b-a) ∧ p a ≤ p b + (b-a) := by sorry

def tent20 (n i : Nat) := if i ≤ 2*n then i else 4*n-i

theorem first_walk {n T : Nat} {p : Nat → Nat} (h : steps20 T p)
    (h0 : p 0 = 0) (hT : p T = 0)
    (hit : ∃ j, j ≤ T ∧ p j = 2*n) :
    4*n ≤ T ∧ (T = 4*n → ∀ i, i ≤ T → p i = tent20 n i) := by sorry

theorem first_walk_attained (n : Nat) :
    steps20 (4*n) (tent20 n) ∧ tent20 n 0 = 0 ∧ tent20 n (4*n) = 0 ∧
    ∃ j, j ≤ 4*n ∧ tent20 n j = 2*n := by sorry

def step20 (c : Int) (p q : List Int) : List Int :=
  List.zipWith (fun x y => 22*x - 22*c*y) (0 :: q) (p ++ [0,0])

def p2 := step20 36 [1] [0,22]
def p3 := step20 63 [0,22] p2
def p4 := step20 121 p2 p3
def p5 := step20 660 p3 p4

theorem parity2 :
    p4 = [9*22^4,0,-10*22^4,0,22^4] ∧
    p5 = [0,144*22^5,0,-40*22^5,0,22^5] ∧
    (11 : Nat) < 18 ∧ (18 : Nat) < 2*11 := by sorry

end BatchD
