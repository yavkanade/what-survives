import Std

namespace BatchC

def coeffAdd : List Int → List Int → List Int
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x+y) :: coeffAdd xs ys

def conv : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, ys => coeffAdd (ys.map (fun y => x*y)) (0 :: conv xs ys)

def lin : List Int := [1,1]
def mon : List Int := [0,1]

def homH : List Int :=
  coeffAdd
    (conv [2] (conv lin (conv lin lin)))
    (coeffAdd (conv mon (conv lin lin))
      (coeffAdd (conv (conv mon mon) lin)
                (conv [2] (conv mon (conv mon mon)))))

def homQ : List Int := coeffAdd (conv lin lin) (conv mon mon)

theorem p11small :
    coeffAdd (conv homH homH)
      (conv [-4] (conv homQ (conv homQ homQ))) = [0,4,13,22,21,12,4] := by sorry

def timesCoeff (a : Int) (p : List Int) := p.map (fun x => a*x)

def onePlusPow : Nat → List Int
  | 0 => [1]
  | n+1 => conv lin (onePlusPow n)

def homogenize : List Int → List Int
  | [] => []
  | a :: tail =>
    coeffAdd (timesCoeff a (onePlusPow tail.length)) (0 :: homogenize tail)

def certRows (a b c d : List Int) : List (List Int) :=
  [homogenize (coeffAdd a (coeffAdd (timesCoeff 100 b)
    (coeffAdd (timesCoeff 10000 c) (timesCoeff 1000000 d)))),
   homogenize (coeffAdd b (coeffAdd (timesCoeff 200 c) (timesCoeff 30000 d))),
   homogenize (coeffAdd c (timesCoeff 300 d)), homogenize d]

def inspectRow (m : Int) (r : List Int) : Bool :=
  r.contains m && r.all (fun i => i == 0 || decide (m ≤ i))

def inspect (m0 m1 m2 m3 : Int) (zeros : Nat) : List (List Int) → Bool
  | [a,b,c,d] =>
    inspectRow m0 a && inspectRow m1 b && inspectRow m2 c && inspectRow m3 d &&
    (a.count 0 + b.count 0 + c.count 0 + d.count 0 == zeros) &&
    decide (0 < a.headD 0) && (a.getLast? == some m0)
  | _ => false

def firstRows := certRows
  [64,0,-32,0,0,0] [200,-24,-64,32,-52,-52]
  [184,-72,-56,40,-44,-44] [33,-63,6,38,-7,-7]

def secondRows := certRows
  [400,0,200,0,-200,0,0,0,0] [1200,-1022,-422,578,378,125,125,-125,-125]
  [1200,-1844,-1244,-1169,-969,-1275,-1275,0,0]
  [400,-572,-372,503,703,-275,-275,0,0]

def thirdRows := certRows
  [16,0,8,0,-8,0,0,0,0] [48,-36,-4,80,64,-71,-71,5,5]
  [48,-64,-24,27,19,-1,-1,0,0] [16,-18,-2,2,2,0,0,0,0]

theorem p11first : inspect 84032 1640 8 8 2 firstRows = true := by sorry

theorem p11second : inspect 46311600 2045512 27024 112 0 secondRows = true := by sorry

theorem p11third : inspect 42016 820 4 8 1 thirdRows = true := by sorry

theorem p12middle :
    coeffAdd (conv [-5,1] [-3,1]) [-6] =
      coeffAdd (conv [-4,1] [-4,1]) [-7] := by sorry

def fullDet : List Int :=
  coeffAdd (conv [-10,1] (coeffAdd (conv [-6,1] [-6,1]) [-18]))
    (coeffAdd (conv [4] (coeffAdd (conv [-6] [-6,1]) [-9]))
              (conv [-1] (coeffAdd [36] (conv [3] [-6,1]))))

theorem p12full :
    fullDet = conv [-15,1] (conv [-6,1] [-1,1]) := by sorry

def pascal : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => pascal n k + pascal n (k+1)

def mass (e : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => mass e n + pascal (e+n+1) (n+1)

theorem p12hockey (e l : Nat) : mass e l = pascal (e+l+1) l := by sorry

theorem p13shift (a b s t : Nat) (h : a+b = s+t)
    (ha : a ≤ s) (hs : s ≤ t) : a*b ≤ s*t := by sorry

theorem p13max (d r : Nat) :
    let s := min r (d/2)
    s ≤ r ∧ s+(d-s) = d ∧
      ∀ a b : Nat, a+b = d → a ≤ r → a*b ≤ s*(d-s) := by sorry

def pairs : List Nat → Nat
  | [] => 0
  | x :: xs => x*xs.sum + pairs xs

theorem p13count (xs : List Nat) :
    2*pairs xs + (xs.map (fun x => x*x)).sum = xs.sum*xs.sum := by sorry

theorem p13improve (a b : Nat) (h : b < a) : (a+1)*b < a*(b+1) := by sorry

def sqsum (xs : List Nat) := (xs.map (fun x => x*x)).sum
def slope (q : Nat) := 2*q+1

theorem tangent (x q : Nat) : slope q*x ≤ x*x + q*(q+1) := by sorry

theorem tangentEq (q x : Nat) (hx : x=q ∨ x=q+1) : slope q*x = x*x + q*(q+1) := by sorry

theorem tangentSum (xs : List Nat) (q : Nat) :
    slope q * xs.sum ≤ sqsum xs + xs.length * (q*(q+1)) := by sorry

theorem balancedSum (xs : List Nat) (q : Nat) (h : ∀ x ∈ xs, x=q ∨ x=q+1) :
    slope q * xs.sum = sqsum xs + xs.length * (q*(q+1)) := by sorry

theorem terminal (t u q : Nat) (h : t=q ∨ t=q+1 ∨ (q<t ∧ t ≤ u)) :
    t*t + slope q*u ≤ u*u + slope q*t := by sorry

theorem p13balanced (xs ys : List Nat) (q t u floor : Nat)
    (balanced : ∀ x ∈ xs, x=q ∨ x=q+1)
    (last : t=q ∨ t=q+1 ∨ (q<t ∧ t=floor))
    (admissible : floor ≤ t) (rival : floor ≤ u)
    (size : xs.length = ys.length)
    (total : t+xs.sum = u+ys.sum) :
    floor ≤ t ∧ pairs (u::ys) ≤ pairs (t::xs) := by sorry

theorem distribute (q n r : Nat) (hr : r ≤ n) :
    ∃ xs : List Nat, xs.length = n ∧ xs.sum = n*q+r ∧
      ∀ x ∈ xs, x=q ∨ x=q+1 := by sorry

theorem p13exist (d n floor : Nat) (hn : 0 < n) (hf : floor ≤ d) :
    ∃ (q t : Nat) (xs : List Nat),
      xs.length = n ∧ t + xs.sum = d ∧ floor ≤ t ∧
      (∀ x ∈ xs, x=q ∨ x=q+1) ∧ (t=q ∨ t=q+1 ∨ (q<t ∧ t=floor)) ∧
      ∀ (u : Nat) (ys : List Nat), floor ≤ u → ys.length = n →
        u + ys.sum = d → pairs (u::ys) ≤ pairs (t::xs) := by sorry

theorem p14twoMeans (n d : Nat) (hd : 0 < d)
    (h : 4*n ≤ d ∨ 49*n ≤ 15*(4*d-n)) :
    0 < 16*d ∧ 16*n ≤ 15*d ∧ 9*(15*15) < 8*(16*16) := by sorry

def falling (l : Nat) : Nat → Nat
  | 0 => 1
  | s+1 => falling l s * (l-s)

def rising (m : Nat) : Nat → Nat
  | 0 => 1
  | s+1 => rising m s * (m+s)

theorem p14branch (l m s : Nat) (h : l ≤ m) :
    falling l (s+1) * (m+2) ≤ rising (m+2) (s+1) * l := by sorry

def ratioTriple (a b c : Nat) : Prop :=
  (a = 2*b ∧ b = 3*c ∧ a = 6*c) ∨ (a = 3*b ∧ b = 2*c ∧ a = 6*c)

def squares (a b c : Nat) := a*a + b*b + c*c

theorem p15reflection :
    ratioTriple 6 3 1 ∧ ratioTriple 6 2 1 ∧
    squares 6 3 1 * 50 = 23 * (10*10) ∧
    squares 6 2 1 = 41 ∧
    (81 + squares 6 2 1)*100 = (100 + squares 6 3 1)*81 + 2*187 := by sorry

def leftSum (xs : List (Nat × Nat)) := (xs.map Prod.fst).sum
def rightSum (xs : List (Nat × Nat)) := (xs.map Prod.snd).sum

def cross : List (Nat × Nat) → Nat
  | [] => 0
  | (a,b) :: xs => a*rightSum xs + leftSum xs*b + cross xs

theorem p15powers (w : Nat) (xs : List (Nat × Nat))
    (h : ∀ p ∈ xs, p.1*p.2 = w) :
    leftSum xs * rightSum xs = xs.length*w + cross xs := by sorry

theorem p15overlap {K : Type} (mul : K → K → K) (d m : Nat)
    (cover : d ≤ 2*m) (a b ar br : Nat → K)
    (front : ∀ i, i ≤ m → a i = b i)
    (back : ∀ i, i ≤ m → ar i = br i)
    (xa : ∀ i, i ≤ m → a (d-i) = mul (a d) (ar i))
    (xb : ∀ i, i ≤ m → b (d-i) = mul (b d) (br i))
    (cancel : ∀ x y, mul x (ar m) = mul y (ar m) → x = y) :
    ∀ j, j ≤ d → a j = b j := by sorry

end BatchC
