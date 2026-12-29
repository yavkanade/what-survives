import Std

namespace NewE

def walk {X : Type} (adj : X → X → Prop) (p : Nat → X) (n : Nat) :=
  ∀ i, i < n → adj (p i) (p (i+1))

def noOddCycle {X : Type} (adj : X → X → Prop) (g : Nat) :=
  ∀ p n, n < g → n%2 = 1 → walk adj p n → p 0 = p n →
    ∃ i j, i < j ∧ j < n ∧ p i = p j

theorem noOddWalk {X : Type} {adj : X → X → Prop} {g : Nat}
    (h : noOddCycle adj g) (p : Nat → X) (n : Nat)
    (small : n < g) (odd : n%2 = 1) (steps : walk adj p n)
    (closed : p 0 = p n) : False := by sorry

def prodWalk {X : Type} (w : X → X → Int) (p : Nat → X) : Nat → Int
  | 0 => 1
  | n+1 => prodWalk w p n * w (p n) (p (n+1))

theorem nonzeroWalk {X : Type} {adj : X → X → Prop} {w : X → X → Int}
    (supp : ∀ i j, w i j ≠ 0 → adj i j) (p : Nat → X) (n : Nat)
    (nz : prodWalk w p n ≠ 0) : walk adj p n := by sorry

theorem traceCancellation {X : Type} {adj : X → X → Prop} {g n : Nat}
    (h : noOddCycle adj g) (w : X → X → Int)
    (supp : ∀ i j, w i j ≠ 0 → adj i j)
    (small : n < g) (odd : n%2 = 1) (paths : List (Nat → X))
    (closed : ∀ p ∈ paths, p 0 = p n) :
    (paths.map fun p => prodWalk w p n).sum = 0 := by sorry

def isum (xs : List Int) (f : Int → Int) : Int := (xs.map f).sum

theorem isumAdd (xs : List Int) (f g : Int → Int) :
    isum xs (fun x => f x + g x) = isum xs f + isum xs g := by sorry

theorem isumMul (xs : List Int) (f : Int → Int) (c : Int) :
    isum xs (fun x => f x * c) = isum xs f * c := by sorry

def off (weights : List Int) (z : Int) :=
  isum weights (fun x => x * (weights.sum - x) * z)

theorem offFormula (weights : List Int) (z : Int) :
    off weights z = (weights.sum * weights.sum - isum weights (fun x => x*x))*z := by sorry

theorem pairings (w : List Int) (c v g : Int) :
    let k := isum w (fun x => x*x)
    isum w (fun x => x*x*c) + off w v + off w g + off w g =
      k*c + (w.sum*w.sum-k)*(v+2*g) := by sorry

theorem varianceBound (n k p x y z b c g : Int)
    (hk : 0 ≤ k) (hn : k ≤ n) (hp : 0 ≤ p)
    (hx : x ≤ p) (hy : y ≤ 2*p) (hz : z ≤ y) (hb : b ≤ y)
    (hc : c ≤ 6*(x+y)+z) (hg : g ≤ b) :
    k*c + (n-k)*(b+2*g) ≤ n*(20*p) := by sorry

def tot {X : Type} (xs : List X) (f : X → Int) := (xs.map f).sum

theorem totAdd {X : Type} (xs : List X) (f g : X → Int) :
    tot xs (fun x => f x + g x) = tot xs f + tot xs g := by sorry

theorem totScale {X : Type} (xs : List X) (k : Int) (f : X → Int) :
    tot xs (fun x => k * f x) = k * tot xs f := by sorry

theorem totNat {X : Type} (xs : List X) (f : X → Int) (hf : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ tot xs f ∧ (tot xs f = 0 ↔ ∀ x ∈ xs, f x = 0) := by sorry

theorem square (u : Int) : 0 ≤ u*u ∧ (u*u=0 ↔ u=0) := by sorry

structure Kraus where
  a : Int
  b : Int
  c : Int
  d : Int

def site (k : Kraus) (s : Int) :=
  let a := k.a
  let b := k.b
  let c := k.c
  let d := k.d
  3*(3*a*a+2*s*(a*b)+b*b) + 4*s*(3*a*c+s*(a*d)+s*(b*c)+b*d) +
    2*(3*c*c+2*s*(c*d)+d*d)

def loss (k : Kraus) :=
  (k.b-2*k.c)*(k.b-2*k.c) + k.c*k.c + 2*((k.a-k.d)*(k.a-k.d))

def firstCol (k : Kraus) := k.a*k.a+k.c*k.c
def lastCol (k : Kraus) := k.b*k.b+k.d*k.d

theorem scoreExpansion (k : Kraus) :
    (site k 1 + site k (-1)) + 2 * loss k = 22*firstCol k + 8*lastCol k := by sorry

theorem zeroLoss (k : Kraus) :
    0 ≤ loss k ∧ (loss k = 0 ↔ k.b=0 ∧ k.c=0 ∧ k.a=k.d) := by sorry

theorem siteRigidity (ks : List Kraus) (n : Int)
    (h : tot ks firstCol = n) (h' : tot ks lastCol = n) :
    let score := tot ks (fun k => site k 1 + site k (-1))
    score + 2 * tot ks loss = 30*n ∧
    score ≤ 30*n ∧ (score = 30*n ↔ ∀ k ∈ ks, k.b=0 ∧ k.c=0 ∧ k.a=k.d) := by sorry

abbrev Moment := Nat → Int

theorem totSub {X : Type} (xs : List X) (f g : X → Int) :
    tot xs (fun x => f x - g x) = tot xs f - tot xs g := by sorry

theorem totConst {X : Type} (xs : List X) (n : Int) :
    tot xs (fun _ => n) = (xs.length:Int)*n := by sorry

theorem shortForced {X : Type} (xs : List X) (f : X → Int) (d r : Int)
    (mean : tot xs f = tot xs (fun _ => r))
    (pair : tot xs (fun x => (d-f x)*(d-f x)) = tot xs (fun _ => (d-r)*(d-r))) :
    ∀ x ∈ xs, f x = r := by sorry

def word (f : Moment) (i : Nat) : Nat → Int
  | 0 => f i
  | j+1 => word f i j - word f (i+1) j

theorem wordPoint (f r : Moment) (i j : Nat)
    (h : ∀ a, a ≤ i+j → f a = r a) : word f i j = word r i j := by sorry

theorem wordMean (xs : List Moment) (r : Moment) (i j : Nat)
    (h : ∀ a, a ≤ i+j → tot xs (fun f => f a) = tot xs (fun _ => r a)) :
    tot xs (fun f => word f i j) = tot xs (fun _ => word r i j) := by sorry

abbrev Blocks := List (Nat × Nat)
def calls : Blocks → Nat
  | [] => 0
  | a::l => a.1 + a.2 + calls l
def pathMass (f : Moment) : Blocks → Int
  | [] => 1
  | a::l => word f a.1 a.2 * pathMass f l

theorem pathPoint (f r : Moment) (l : Blocks)
    (h : ∀ a, a ≤ calls l → f a = r a) : pathMass f l = pathMass r l := by sorry

theorem totEq {X : Type} (xs : List X) {f g : X → Int}
    (eq : ∀ x ∈ xs, f x = g x) : tot xs f = tot xs g := by sorry

theorem matchingPath (xs : List Moment) (r : Moment) (T : Nat)
    (mean : ∀ i, i ≤ T → tot xs (fun f => f i) = tot xs (fun _ => r i))
    (fixed : ∀ i, i ≤ T/2 → ∀ f ∈ xs, f i = r i)
    (l : Blocks) (limit : calls l ≤ T) :
    tot xs (fun f => pathMass f l) = tot xs (fun _ => pathMass r l) := by sorry

theorem oneSwitch (xs : List Moment) (r : Moment) (T : Nat)
    (mean : ∀ i, i ≤ T → tot xs (fun f => f i) = tot xs (fun _ => r i))
    (pair : ∀ i, i ≤ T/2 →
      tot xs (fun f => (r 0 - f i)*(r 0 - f i)) =
      tot xs (fun _ => (r 0 - r i)*(r 0 - r i)))
    (l : Blocks) (limit : calls l ≤ T) :
    tot xs (fun f => pathMass f l) = tot xs (fun _ => pathMass r l) := by sorry

def repeatYes (a b n : Int) := a*a + (n-a)*b + b*b + (n-b)*a
def switchYes (a b n : Int) := a*b + (n-a)*a + b*a + (n-b)*b
def second (a b n d k : Int) := (d-k)*repeatYes a b n + k*switchYes a b n

theorem repeatId (a b n : Int) :
    repeatYes a b n = n*(a+b) + (a-b)*(a-b) ∧
    switchYes a b n = n*(a+b) - (a-b)*(a-b) := by sorry

theorem noiseId (a b n d k : Int) :
    second a b n d k = (d*n)*(a+b) + (d-2*k)*((a-b)*(a-b)) := by sorry

theorem feedback {X : Type} (xs : List X) (a b : X → Int) (n d k p : Int)
    (ha : tot xs a = p) (hb : tot xs b = p) (hk : 2*k < d) :
    let y := tot xs (fun x => second (a x) (b x) n d k)
    let δ := tot xs (fun x => (a x-b x)*(a x-b x))
    y = d*n*(p+p) + (d-2*k)*δ ∧
    d*n*(p+p) ≤ y ∧
    (y = d*n*(p+p) ↔ ∀ x ∈ xs, a x = b x) := by sorry

theorem debias {X : Type} (xs : List X) (raw good flag : X → Int)
    (g : Int) (freq : tot xs flag = g) :
    let n := (xs.length:Int)
    tot xs (fun i => tot xs (fun j =>
      g * good i - (n * flag i) * (good j - raw j))) =
      n * g * tot xs raw := by sorry

theorem safeCorrection (n g y v u : Int) (hu : 0 ≤ u) (hn : 0 ≤ n)
    (freq : n ≤ 4*g) (hy : 8*u ≤ y) (hv : v ≤ 2*u) :
    0 ≤ g*y - n*v := by sorry

def gaps (x : Nat) : List Nat → Nat
  | [] => 1
  | y::ys => (x-y) * gaps x ys

def vand : List Nat → Nat
  | [] => 1
  | x::xs => gaps x xs * vand xs

def shift (a : Nat) (xs : List Nat) :=
  (xs.map fun x => x+a+1) ++ [a-1]

def factors (f : Nat → Nat) : List Nat → Nat
  | [] => 1
  | x::xs => f x * factors f xs

theorem shiftGaps (a x : Nat) (ha : 0 < a) (xs : List Nat) :
    gaps (x+a+1) (shift a xs) = gaps x xs * (x+2) := by sorry

theorem shiftVand (a : Nat) (ha : 0 < a) (xs : List Nat) :
    vand (shift a xs) = vand xs * factors (fun x => x+2) xs := by sorry

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

theorem factorialProduct (xs : List Nat) :
    factors (fun x => fact (x+2)) xs =
    factors fact xs * factors (fun x => x+1) xs * factors (fun x => x+2) xs := by sorry

theorem shiftFactorial (xs : List Nat) (a : Nat) :
    factors fact (shift a xs) = fact (a-1) * factors (fun x => fact (x+a+1)) xs := by sorry

theorem hookRatio (xs : List Nat) (a : Nat) (ha : 0 < a) :
    vand (shift a xs) * factors fact xs * factors (fun x => x+1) xs *
        factors (fun x => fact (x+a+1)) xs * fact (a-1) =
    vand xs * factors (fun x => fact (x+2)) xs * factors fact (shift a xs) := by sorry

theorem binomUpper (x n : Nat) (hx : 0 < x) :
    (x+1)^n ≤ 2^n*x^n := by sorry

theorem lowExclude (A B k j : Nat)
    (small : j < k) (ineq : ∀ x : Nat, 0 < x → A*x^k ≤ B*(x+1)^j) :
    A = 0 := by sorry

theorem improvedUpper (x n : Nat) (hx : 0 < x) :
    x*(x+1)^n ≤ (x+3^n)*x^n := by sorry

theorem edgeMass (A B j : Nat)
    (ineq : ∀ x : Nat, 0 < x → A*x^j ≤ B*(x+1)^j) :
    A ≤ B := by sorry

def low (u k : Nat) := 2^k ∣ u ∧ ¬ 2^(k+1) ∣ u

theorem bitExists (u : Nat) (hu : 0 < u) : ∃ k, low u k := by sorry

theorem bitUnique (u k l : Nat) (hk : low u k) (hl : low u l) : k = l := by sorry

theorem symmetricBits (B k v : Nat) (hb : low B k) (hv : v < 2^k) :
    ∃ h, low (B+v) h ∧ low (B-v) h := by sorry

def inChain (a r : Nat) := a ≤ r ∧ ∃ k, low a k ∧ r-a < 2^k

theorem cancelTerms (B b r s v : Nat) (hB : inChain B b)
    (hr : r ≤ b) (hs : s+2*v = r) (sum : 2*B ≤ r+s) :
    (inChain (B+v) r ↔ inChain (B-v) s) ∧
    ∃ k, low (B+v) k ∧ low (B-v) k := by sorry

theorem thirdConstraint (y w z v A B : Int)
    (x : B*v = 2*(A*w+B*v)) (q : B*z = 2*(A*y+B*z))
    (nonzero : A*w+B*v ≠ 0 ∨ A*y+B*z ≠ 0) :
    z*w = v*y := by sorry

theorem noTransversal (y w z v A B C D t u : Int)
    (x : B*v = 2*(A*w+B*v)) (q : B*z = 2*(A*y+B*z))
    (nonzero : A*w+B*v ≠ 0 ∨ A*y+B*z ≠ 0)
    (xt : D*v = t) (yt : C*y+D*z = -t) (zt : D*z = u) (wt : C*w+D*v = u) :
    t=0 ∧ u=0 := by sorry

abbrev balanced (xs : List Moment) (r : Moment) (F : Moment → Int) :=
  tot xs F = tot xs (fun _ => F r)

theorem balancePlus {xs : List Moment} {r : Moment} {f g : Moment → Int}
    (a : balanced xs r f) (b : balanced xs r g) :
    balanced xs r (fun x => f x + g x) := by sorry

theorem balanceMinus {xs : List Moment} {r : Moment} {f g : Moment → Int}
    (a : balanced xs r f) (b : balanced xs r g) :
    balanced xs r (fun x => f x - g x) := by sorry

theorem balanceScale {xs : List Moment} {r : Moment} {f : Moment → Int}
    (d : Int) (a : balanced xs r f) :
    balanced xs r (fun x => d*f x) := by sorry

def switchLeaves (xs : List Moment) (r : Moment) (T : Nat) :=
  let k := T/2
  (∀ i j, k ≤ i → i+j=T → balanced xs r (fun f => word f i j)) ∧
  (∀ i j a b, 0 < j → i+j=k → a+b=k →
    balanced xs r (fun f => word f i j * word f a b))

theorem prefixClosed (xs : List Moment) (r : Moment) (F : Moment → Int) (n i j : Nat)
    (limit : i+j ≤ n)
    (last : ∀ u v, i ≤ u → j ≤ v → u+v=n →
      balanced xs r (fun f => word f u v * F f)) :
    balanced xs r (fun f => word f i j * F f) := by sorry

theorem oneClosed (xs : List Moment) (r : Moment) (n i j : Nat)
    (limit : i+j ≤ n)
    (last : ∀ u v, i ≤ u → j ≤ v → u+v=n →
      balanced xs r (fun f => word f u v)) :
    balanced xs r (fun f => word f i j) := by sorry

theorem secondBlock {xs : List Moment} {r : Moment} {T : Nat}
    (h : switchLeaves xs r T) (i j a b : Nat)
    (tail : 0 < j) (p : i+j ≤ T/2) (q : a+b ≤ T/2) :
    balanced xs r (fun f => word f i j * word f a b) := by sorry

theorem recoverMeans {xs : List Moment} {r : Moment} {T : Nat}
    (h : switchLeaves xs r T) (base : ∀ f ∈ xs, f 0 = r 0) (pos : 0 < r 0)
    (i : Nat) (lt : i ≤ T) : balanced xs r (fun f => f i) := by sorry

theorem recoverPair {xs : List Moment} {r : Moment} {T : Nat}
    (h : switchLeaves xs r T) (base : ∀ f ∈ xs, f 0 = r 0) (pos : 0 < r 0)
    (j : Nat) (le : j ≤ T/2) :
    balanced xs r (fun f => (r 0 - f j)*(r 0 - f j)) := by sorry

theorem allPathsIff (xs : List Moment) (r : Moment) (T : Nat)
    (base : ∀ f ∈ xs, f 0 = r 0) (pos : 0 < r 0) :
    switchLeaves xs r T ↔
      ∀ l : Blocks, calls l ≤ T → balanced xs r (fun f => pathMass f l) := by sorry

def matchesMoments (xs : List Moment) (r : Moment) (a b : Nat) :=
   (∀ i, i ≤ a → balanced xs r (fun f => f i)) ∧
   (∀ i, i ≤ b → ∀ f ∈ xs, f i = r i)

theorem matchingIff (xs : List Moment) (r : Moment) (T : Nat)
    (base : ∀ f ∈ xs, f 0 = r 0) (pos : 0 < r 0) :
    switchLeaves xs r T ↔ matchesMoments xs r T (T/2) := by sorry

def lottery (xs : List Moment) (r : Moment) (T : Nat) :=
  let k := T/2
  (∀ i j, i+j=T → balanced xs r (fun f => word f i j)) ∧
  (∀ i j a b, i+j=k → a+b=k →
    balanced xs r (fun f => word f i j * word f a b))

theorem lotteryIff (xs : List Moment) (r : Moment) (T : Nat)
    (base : ∀ f ∈ xs, f 0 = r 0) (pos : 0 < r 0) :
    lottery xs r T ↔ switchLeaves xs r T := by sorry

end NewE
