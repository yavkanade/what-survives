import Std

namespace BatchB

def mismatches {I X : Type} [DecidableEq X] (f g : I → X) : List I → Nat
  | [] => 0
  | i :: xs => (if f i = g i then 0 else 1) + mismatches f g xs

theorem agreement {I X : Type} [DecidableEq X] (f y g : I → X)
    (xs : List I) (n m e s : Nat) (hlen : n ≤ xs.length + e)
    (budget : m + e + 2*s ≤ n)
    (hf : mismatches f y xs ≤ s) (hg : mismatches y g xs ≤ s) :
    m ≤ xs.length - mismatches f g xs := by sorry

def compatible {I X : Type} (f g : I → X) : List I → Nat → Nat → Nat → Prop
  | [], _, _, _ => True
  | i :: xs, e, s, t =>
      (f i = g i ∧ compatible f g xs e s t) ∨
      (0 < e ∧ compatible f g xs (e-1) s t) ∨
      (0 < s ∧ compatible f g xs e (s-1) t) ∨
      (0 < t ∧ compatible f g xs e s (t-1))

theorem errorCriterion {I X : Type} [DecidableEq X] (f g : I → X)
    (xs : List I) (e s t : Nat) :
    compatible f g xs e s t ↔ mismatches f g xs ≤ e + s + t := by sorry

def received {I X : Type} [DecidableEq X] (f g : I → X) :
    List I → List (Option X) → Nat → Nat → Nat → Prop
  | [], [], _, _, _ => True
  | _::xs, none::ys, e, s, t =>
      0 < e ∧ received f g xs ys (e-1) s t
  | i::xs, (some z)::ys, e, s, t =>
      let a := if f i = z then 0 else 1
      let b := if g i = z then 0 else 1
      a ≤ s ∧ b ≤ t ∧ received f g xs ys e (s-a) (t-b)
  | _, _, _, _, _ => False

theorem wordCriterion {I X : Type} [DecidableEq X] (f g : I → X)
    (xs : List I) (e s t : Nat) :
    (∃ ys, received f g xs ys e s t) ↔ mismatches f g xs ≤ e+s+t := by sorry

def rayPow : Nat → Int × Int
  | 0 => (1,0)
  | n+1 => let p := rayPow n
           (-3*p.1 - 4*p.2, 4*p.1 - 3*p.2)

theorem modFive (n : Nat) (k : Int) :
    (rayPow n).1 + 3 * (rayPow n).2 ≠ 5 * k := by sorry

theorem infiniteOrder (n : Nat) : rayPow (n+1) ≠ ((5 : Int)^(n+1),0) := by sorry

def gmul (p q : Int × Int) : Int × Int :=
  (p.1*q.1 - p.2*q.2, p.1*q.2 + p.2*q.1)
def gpow (p : Int × Int) : Nat → Int × Int
  | 0 => (1, 0)
  | n+1 => gmul p (gpow p n)

theorem rotationOrder :
    gmul (-3,4) (1,-2) = gmul (5,0) (1,2) ∧
    ∀ n : Nat, gpow (-3,4) (n+1) ≠ gpow (5,0) (n+1) := by sorry

inductive SignTree where
  | tip (guess : Nat)
  | ask (neg tie pos : SignTree)

def guesses : SignTree → List Nat
  | .tip i => [i]
  | .ask a b c => guesses a ++ guesses b ++ guesses c

def within : SignTree → Nat → Prop
  | .tip _, _ => True
  | .ask _ _ _, 0 => False
  | .ask a b c, n+1 => within a n ∧ within b n ∧ within c n

theorem signCapacity (n : Nat) (t : SignTree) (h : within t n) :
    (guesses t).length ≤ 3^n := by sorry

theorem decodedBound (n : Nat) (t : SignTree) (h : within t n)
    (correct : List Nat) (hu : correct.Nodup)
    (cover : ∀ i ∈ correct, i ∈ guesses t) : correct.length ≤ 3^n := by sorry

theorem fourCallTail :
    let u := 9801^14 * (10000 + 14*199)
    let v := 10000^15
    964*v < 1000*u ∧ 1000*u < 966*v := by sorry

def mag (x : Int) := if x < 0 then -x else x

theorem magCases (x : Int) : (mag x = x ∧ 0 ≤ x) ∨ (mag x = -x ∧ x < 0) := by sorry

theorem amplitude (x y : Int) :
    (mag (mag x - mag y) = mag (x-y) ∧ mag (x-y) ≤ mag (x+y)) ∨
    (mag (mag x - mag y) = mag (x+y) ∧ mag (x+y) ≤ mag (x-y)) := by sorry

def sq (x : Int) := x*x
def amp (x y : Int) := sq (mag x - mag y)
def signedCost (x y : Int) (takeDiff : Bool) := if takeDiff then sq (x-y) else sq (x+y)
def optSign (x y : Int) : Bool := decide (mag (x-y) ≤ mag (x+y))

theorem sqMag (x : Int) : sq (mag x) = sq x := by sorry

theorem sqMono {x y : Int} (h : mag x ≤ mag y) : sq x ≤ sq y := by sorry

theorem bestSign (x y : Int) :
    amp x y = signedCost x y (optSign x y) ∧
    ∀ b, amp x y ≤ signedCost x y b := by sorry

def totalCost {I : Type} (f : I → Int) : List I → Int
  | [] => 0
  | i::xs => f i + totalCost f xs

theorem partition {I : Type} (x y : I → Int) (rows : List I) :
    let A := totalCost (fun i => amp (x i) (y i)) rows
    let D := fun (b : I → Bool) =>
      totalCost (fun i => signedCost (x i) (y i) (b i)) rows
    (∃ b, A = D b) ∧ ∀ b, A ≤ D b := by sorry

def mon (a d : Int) (i : Nat) : Int := a^i * d^(14-i)
def rootFactor (p : Nat → Int) : Int :=
  p 0 + 6*p 2 + 17*p 4 - 3*p 5 + 30*p 6 - 8*p 7 + 32*p 8 -
  7*p 9 + 20*p 10 - 2*p 11 + 7*p 12 + p 14
def fScaled (a d : Int) := a * rootFactor (mon a d)

theorem sqNonneg (x : Int) : 0 ≤ x*x := by sorry

theorem powAdd (a : Int) (i j : Nat) : a^(i+j) = a^i * a^j := by sorry

def halfMon (a d : Int) (i : Nat) := a^i * d^(7-i)

theorem prodMon (a d : Int) (i j : Nat) (hi : i ≤ 7) (hj : j ≤ 7) :
    halfMon a d i * halfMon a d j = mon a d (i+j) := by sorry

theorem evenPos (a d : Int) (i : Nat) (hi : i ≤ 7) :
    0 ≤ mon a d (i+i) := by sorry

theorem oddBound (a d : Int) (i : Nat) (hi : i < 7) :
    2*mon a d (i+i+1) ≤ mon a d (i+i) + mon a d (i+i+2) := by sorry

theorem polyBound (a d : Int) (hd : 0 < d) :
    let p := mon a d
    let lo := 2*p 0 + 12*p 2 + 31*p 4 + 49*p 6 + 49*p 8 +
      31*p 10 + 12*p 12 + 2*p 14
    0 < lo ∧ lo ≤ 2 * rootFactor p := by sorry

theorem rationalRoot (a d : Int) (hd : 0 < d) : fScaled a d = 0 ↔ a = 0 := by sorry

end BatchB
