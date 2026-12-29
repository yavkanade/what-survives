import Std

namespace BatchE

def strip (x _y : Fin 3) : Bool := x == 0
def corner (x y : Fin 3) : Bool :=
  (x == 0 && y != 2) || (x == 1 && y == 0)

set_option maxRecDepth 4000 in
theorem qutritPeriods : ∀ a b : Fin 3,
    ((∀ x y : Fin 3, strip (x+a) (y+b) = strip x y) ↔ a = 0) ∧
    ((∀ x y : Fin 3, corner (x+a) (y+b) = corner x y) ↔ a = 0 ∧ b = 0) := by sorry

abbrev Label := Fin 3 × Fin 3

def move (x t : Label) : Label := (x.1 + t.1, x.2 + t.2)
def mark (x : Label) : Nat := if corner x.1 x.2 then 1 else 0

def shift : List Label → List Label → List Label
  | x::w, t::ts => move x t :: shift w ts
  | _, _ => []

def hits : List Label → Nat
  | [] => 0
  | x::w => mark x + hits w

set_option maxRecDepth 4000 in
theorem localMoves : ∀ t : Label,
    (∃ z : Label, mark z = 0 ∧ mark (move z t) = 0) ∧
    (t ≠ (0, 0) → ∃ y : Label, mark y = 1 ∧ mark (move y t) = 0) := by sorry

theorem fill (ts : List Label) (k : Nat) (hk : k ≤ ts.length) :
    ∃ w : List Label, w.length = ts.length ∧ hits w = k ∧ hits (shift w ts) ≤ k := by sorry

theorem noBlockPeriod (ts : List Label) (k : Nat) (pos : 0 < k) (cap : k ≤ ts.length)
    (nz : ∃ t ∈ ts, t ≠ (0,0)) :
    ∃ w : List Label, w.length = ts.length ∧ k ≤ hits w ∧ hits (shift w ts) < k := by sorry

def positiveSum : Nat → Nat
  | 0 => 0
  | 1 => 1
  | k+2 => positiveSum k + (k+2)

theorem segmentSum (b : Nat) :
    positiveSum b = (b+1)*(b+1)/4 := by sorry

theorem cycleLeaf (n : Nat) (takeEdge : Nat → Bool)
    (i j : Nat) (hi : i ≤ n) (hj : j ≤ n) (mixed : takeEdge i ≠ takeEdge j) :
    ∃ k, k < n ∧ takeEdge k ≠ takeEdge (k+1) := by sorry

def paths (a b : Int) : Nat → Int × Int
  | 0 => (1,0)
  | m+1 =>
    let p := paths a b m
    (p.1*a + p.2*b, p.1*b + p.2*a)

theorem signCycle (D h : Int) (n : Nat) :
    2 * (paths (D+h) (D-h) n).1 = (2*D)^n + (2*h)^n := by sorry

theorem pairedExpansion (x y u v D : Int) :
    (D+x*u)*(D+y*v) + (D+x*v)*(D+y*u) =
    2*(D*D) + D*((x+y)*(u+v)) + 2*((x*y)*(u*v)) := by sorry

def pascal : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | n+1, 0 => pascal n 0
  | n+1, k+1 => pascal n (k+1) + pascal n k

abbrev Values := List (Int × Int)
def total (law : Values) (f : Int × Int → Int) := (law.map f).sum

theorem oneStep (law : Values) (a b c d : Int) :
    total law (fun z => (a+z.1*b)*(c+z.2*d)) =
      (law.length:Int)*(a*c) + total law Prod.fst * (b*c) +
      total law Prod.snd * (a*d) + total law (fun z => z.1*z.2) * (b*d) := by sorry

def wordsSum (law : Values) : Nat → (Values → Int) → Int
  | 0, g => g []
  | n+1, g => wordsSum law n (fun rest => total law (fun z => g (z::rest)))

theorem totalsLinear (law : Values) (a b : Int) (f g : Int × Int → Int) :
    total law (fun z => a*f z + b*g z) = a*total law f + b*total law g := by sorry

theorem wordsLinear (law : Values) (a b : Int) (n : Nat) (f g : Values → Int) :
    wordsSum law n (fun w => a*f w+b*g w) =
      a * wordsSum law n f + b * wordsSum law n g := by sorry

def elemSym (x : Int × Int → Int) : Values → Nat → Int
  | _, 0 => 1
  | [], _+1 => 0
  | z::zs, k+1 => elemSym x zs (k+1) + x z * elemSym x zs k

def moment (law : Values) (n k l : Nat) : Int :=
  wordsSum law n (fun w => elemSym Prod.fst w k * elemSym Prod.snd w l)

def prevSym (x : Int × Int → Int) (w : Values) : Nat → Int
  | 0 => 0
  | k+1 => elemSym x w k

theorem prepend (x : Int × Int → Int) (z : Int × Int) (w : Values) (k : Nat) :
    elemSym x (z::w) k = elemSym x w k + x z * prevSym x w k := by sorry

theorem sumZero (law : Values) (n : Nat) : wordsSum law n (fun _ => 0) = 0 := by sorry

theorem centeredStep (law : Values) (hX : total law Prod.fst = 0)
    (hY : total law Prod.snd = 0) (n k l : Nat) :
    moment law (n+1) k l = (law.length : Int) * moment law n k l +
      total law (fun z => z.1*z.2) *
        (match k,l with
        | i+1,j+1 => moment law n i j
        | _,_ => 0) := by sorry

theorem offDiagonal (law : Values) (hX : total law Prod.fst = 0)
    (hY : total law Prod.snd = 0) (n k l : Nat) (ne : k ≠ l) :
    moment law n k l = 0 := by sorry

theorem diagonal (law : Values) (hX : total law Prod.fst = 0)
    (hY : total law Prod.snd = 0) (n k : Nat) :
    (law.length : Int)^k * moment law n k k =
      (pascal n k : Int) * total law (fun z => z.1*z.2)^k * (law.length : Int)^n := by sorry

theorem uniformSix (r a : Nat) :
    (∃ b c d e f g : Nat,
      6*a + b = 420*r ∧
      5*b + 2*c = 420*r ∧
      4*c + 3*d = 420*r ∧
      3*d + 4*e = 420*r ∧
      2*e + 5*f = 420*r ∧
      f + 6*g = 420*r ∧
      a+b+c+d+e+f+g = 420*r) ↔
    56*r ≤ a ∧ a ≤ 63*r := by sorry

def countMass : Nat → (Nat → Nat) → Nat → Nat
  | 0, p, 0 => p 0
  | 0, _, _+1 => 0
  | n+1, p, 0 => countMass n p 0
  | n+1, p, k+1 =>
      countMass n p (k+1) + countMass n (fun i => p (i+1)) k

theorem countMassFormula (n : Nat) (p : Nat → Nat) (k : Nat) :
    countMass n p k = pascal n k * p k := by sorry

def prefixes (p : Nat → Nat) (k : Nat) : Nat := p k + p (k+1)
def observed (p : Nat → Nat) (r : Nat) : Prop :=
  ∀ k, k < 6 → countMass 5 (prefixes p) k = 70*r

theorem observedIff (p : Nat → Nat) (r : Nat) : observed p r ↔
    p 0+p 1 = 70*r ∧ p 1+p 2 = 14*r ∧ p 2+p 3 = 7*r ∧
    p 3+p 4 = 7*r ∧ p 4+p 5 = 14*r ∧ p 5+p 6 = 70*r := by sorry

theorem forecastSix (r u : Nat) :
    (∃ p : Nat → Nat, observed p r ∧ p 1 = u) ↔ 7*r ≤ u ∧ u ≤ 14*r := by sorry

end BatchE
