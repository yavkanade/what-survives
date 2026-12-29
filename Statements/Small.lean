import Std

namespace BatchC.Small

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1000

def scale : Nat := 100000000

def steps (a : Nat) : Nat → Nat
  | 0 => scale
  | k+1 => let x := steps a k; (x+a/x)/2

def root (n i : Nat) : Nat :=
  let a := scale^2*(n+1)/(n+1-i)
  min (steps a 6) (steps a 7)

def rootOK (n i : Nat) : Bool :=
  let y := root n i
  decide (y*y*(n+1-i) ≤ scale^2*(n+1)) &&
  decide (scale^2*(n+1) < (y+1)*(y+1)*(n+1-i))

def allRoots (n : Nat) : Nat → Bool
  | 0 => true
  | k+1 => rootOK n k && allRoots n k

def choose (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => choose n k * (n-k) / (k+1)

def factorial : Nat → Nat
  | 0 => 1
  | k+1 => (k+1) * factorial k

def allChoose (n : Nat) : Nat → Bool
  | 0 => true
  | k+1 => (choose n k * factorial k * factorial (n-k) == factorial n) && allChoose n k

theorem chooseBounds (n k : Nat) (h : allChoose n k = true) :
    ∀ i : Nat, i < k → choose n i * factorial i * factorial (n-i) = factorial n := by sorry

def weighted (n q : Nat) : Nat → Nat
  | 0 => 0
  | i+1 =>
    choose n i * root n i * (q-i) + weighted n q i

def homog (u n : Nat) : Nat → Nat
  | 0 => 0
  | t+1 =>
    let k := min (t+1) (n-t)
    let e := weighted n (n-t) k
    let o := weighted n (t+1) k
    ((u+1)*e + u*o) * (u+1)^(2*(n-t-1)) * u^(2*t) + homog u n t

def left (u n : Nat) := (homog u n n)^2
def right (u n : Nat) := scale^2*n^2*((u+1)^2 + u^2)^(2*n-1)
def base : Nat := 2^768

def higher : Nat → Nat → Nat → Bool
  | 0, a,b => a == 0 && b == 0
  | d+1,a,b => decide (b%base < a%base) && higher d (a/base) (b/base)

def check (n : Nat) : Bool :=
  let a := left base n
  let b := right base n
  allRoots n (n/2+1) && allChoose n (n/2+1) && decide (left 1 n < base) && decide (right 1 n < base) &&
    (a%base == b%base) && higher (4*n-2) (a/base) (b/base)
def eval : List Nat → Nat → Nat
  | [], _ => 0
  | a::as', x => a + x * eval as' x

def coeff : List Nat → Nat → Nat
  | [], _ => 0
  | a::_, 0 => a
  | _::as', k+1 => coeff as' k

def digit (v k : Nat) := (v / base^k)%base

theorem digitCoeff (as' : List Nat) (h : eval as' 1 < base) (k : Nat) :
    digit (eval as' base) k = coeff as' k := by sorry

def poly (p : Nat → Nat) : Prop := ∃ cs, ∀ x, eval cs x = p x

theorem constP (a : Nat) : poly (fun _ => a) := by sorry

theorem varP : poly (fun x => x) := by sorry

def add : List Nat → List Nat → List Nat
  | [], b => b
  | a::as', [] => a::as'
  | a::as', b::bs => (a+b)::add as' bs

theorem evalAdd (a b : List Nat) (x : Nat) : eval (add a b) x = eval a x + eval b x := by sorry

theorem addP {p q : Nat → Nat} (hp : poly p) (hq : poly q) :
    poly (fun x => p x + q x) := by sorry

theorem evalScale (a : Nat) (b : List Nat) (x : Nat) :
    eval (b.map (a * ·)) x = a * eval b x := by sorry

theorem mulP {p q : Nat → Nat} (hp : poly p) (hq : poly q) :
    poly (fun x => p x * q x) := by sorry

theorem powP {p : Nat → Nat} (hp : poly p) (k : Nat) : poly (fun x => p x ^ k) := by sorry

theorem homogP (n t : Nat) : poly (fun u => homog u n t) := by sorry

theorem leftP (n : Nat) : poly (fun u => left u n) := by sorry

theorem rightP (n : Nat) : poly (fun u => right u n) := by sorry

theorem allRootBounds (n k : Nat) (h : allRoots n k = true) :
    ∀ i : Nat, i < k →
    root n i * root n i * (n+1-i) ≤ scale^2*(n+1) ∧
    scale^2*(n+1) < (root n i+1)*(root n i+1)*(n+1-i) := by sorry

theorem highDigits (d a b : Nat) (h : higher d a b = true) :
    ∀ i : Nat, i < d → digit b i < digit a i := by sorry

theorem highZero (d a b : Nat) (h : higher d a b = true) :
    ∀ i : Nat, d ≤ i → digit a i = 0 ∧ digit b i = 0 := by sorry

theorem certificate (n : Nat) (h : check n = true) :
    (∀ i : Nat, i ≤ n/2 →
       root n i * root n i * (n+1-i) ≤ scale^2*(n+1) ∧
       scale^2*(n+1) < (root n i+1)*(root n i+1)*(n+1-i)) ∧
    (∀ i : Nat, i ≤ n/2 → choose n i * factorial i * factorial (n-i) = factorial n) ∧
    ∃ a b : List Nat,
      (∀ x, eval a x = left x n) ∧ (∀ x, eval b x = right x n) ∧
      coeff a 0 = coeff b 0 ∧
      (∀ j : Nat, 1 ≤ j → j ≤ 4*n-2 → coeff b j < coeff a j) ∧
      ∀ j : Nat, 4*n-2 < j → coeff a j = 0 ∧ coeff b j = 0 := by sorry

theorem n02 : check 2 = true := by sorry

theorem n03 : check 3 = true := by sorry

theorem n04 : check 4 = true := by sorry

theorem n05 : check 5 = true := by sorry

theorem n06 : check 6 = true := by sorry

theorem n07 : check 7 = true := by sorry

theorem n08 : check 8 = true := by sorry

theorem n09 : check 9 = true := by sorry

theorem n10 : check 10 = true := by sorry

theorem n11 : check 11 = true := by sorry

theorem n12 : check 12 = true := by sorry

theorem n13 : check 13 = true := by sorry

theorem n14 : check 14 = true := by sorry

theorem n15 : check 15 = true := by sorry

theorem n16 : check 16 = true := by sorry

theorem n17 : check 17 = true := by sorry

theorem n18 : check 18 = true := by sorry

theorem n19 : check 19 = true := by sorry

theorem n20 : check 20 = true := by sorry

theorem n21 : check 21 = true := by sorry

theorem n22 : check 22 = true := by sorry

theorem n23 : check 23 = true := by sorry

theorem n24 : check 24 = true := by sorry

theorem n25 : check 25 = true := by sorry

theorem n26 : check 26 = true := by sorry

theorem n27 : check 27 = true := by sorry

theorem n28 : check 28 = true := by sorry

theorem n29 : check 29 = true := by sorry

theorem n30 : check 30 = true := by sorry

theorem n31 : check 31 = true := by sorry

theorem n32 : check 32 = true := by sorry

theorem n33 : check 33 = true := by sorry

theorem n34 : check 34 = true := by sorry

theorem n35 : check 35 = true := by sorry

theorem n36 : check 36 = true := by sorry

theorem n37 : check 37 = true := by sorry

theorem n38 : check 38 = true := by sorry

theorem n39 : check 39 = true := by sorry

theorem n40 : check 40 = true := by sorry

theorem n41 : check 41 = true := by sorry

theorem n42 : check 42 = true := by sorry

theorem n43 : check 43 = true := by sorry

theorem n44 : check 44 = true := by sorry

theorem n45 : check 45 = true := by sorry

theorem n46 : check 46 = true := by sorry

theorem n47 : check 47 = true := by sorry

theorem n48 : check 48 = true := by sorry

theorem n49 : check 49 = true := by sorry

theorem n50 : check 50 = true := by sorry

theorem n51 : check 51 = true := by sorry

theorem n52 : check 52 = true := by sorry

theorem n53 : check 53 = true := by sorry

theorem n54 : check 54 = true := by sorry

theorem n55 : check 55 = true := by sorry

theorem n56 : check 56 = true := by sorry

theorem n57 : check 57 = true := by sorry

theorem n58 : check 58 = true := by sorry

theorem n59 : check 59 = true := by sorry

theorem n60 : check 60 = true := by sorry

theorem n61 : check 61 = true := by sorry

theorem n62 : check 62 = true := by sorry

theorem n63 : check 63 = true := by sorry

theorem n64 : check 64 = true := by sorry

theorem n65 : check 65 = true := by sorry

theorem n66 : check 66 = true := by sorry

theorem n67 : check 67 = true := by sorry

theorem n68 : check 68 = true := by sorry

theorem n69 : check 69 = true := by sorry

theorem n70 : check 70 = true := by sorry

theorem n71 : check 71 = true := by sorry

theorem n72 : check 72 = true := by sorry

theorem n73 : check 73 = true := by sorry

theorem n74 : check 74 = true := by sorry

theorem n75 : check 75 = true := by sorry

theorem n76 : check 76 = true := by sorry

theorem n77 : check 77 = true := by sorry

theorem n78 : check 78 = true := by sorry

theorem n79 : check 79 = true := by sorry

theorem n80 : check 80 = true := by sorry

theorem n81 : check 81 = true := by sorry

theorem n82 : check 82 = true := by sorry

theorem n83 : check 83 = true := by sorry

theorem n84 : check 84 = true := by sorry

theorem n85 : check 85 = true := by sorry

theorem n86 : check 86 = true := by sorry

theorem n87 : check 87 = true := by sorry

theorem n88 : check 88 = true := by sorry

theorem n89 : check 89 = true := by sorry

theorem n90 : check 90 = true := by sorry

theorem n91 : check 91 = true := by sorry

theorem n92 : check 92 = true := by sorry

theorem n93 : check 93 = true := by sorry

theorem n94 : check 94 = true := by sorry

theorem n95 : check 95 = true := by sorry

theorem n96 : check 96 = true := by sorry

theorem n97 : check 97 = true := by sorry

theorem n98 : check 98 = true := by sorry

theorem n99 : check 99 = true := by sorry

theorem smallSizes (n : Nat) (lo : 2 ≤ n) (hi : n < 100) :
    (∀ i : Nat, i ≤ n/2 →
       root n i * root n i * (n+1-i) ≤ scale^2*(n+1) ∧
       scale^2*(n+1) < (root n i+1)*(root n i+1)*(n+1-i)) ∧
    (∀ i : Nat, i ≤ n/2 → choose n i * factorial i * factorial (n-i) = factorial n) ∧
    ∃ a b : List Nat,
      (∀ x, eval a x = left x n) ∧ (∀ x, eval b x = right x n) ∧
      coeff a 0 = coeff b 0 ∧
      (∀ j : Nat, 1 ≤ j → j ≤ 4*n-2 → coeff b j < coeff a j) ∧
      ∀ j : Nat, 4*n-2 < j → coeff a j = 0 ∧ coeff b j = 0 := by sorry

end BatchC.Small
