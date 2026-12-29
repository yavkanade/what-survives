import Std

namespace NewB

theorem coverSubset {X : Type} [DecidableEq X] (xs ys : List X)
    (nd : xs.Nodup) (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by sorry

theorem packingBound {X Y : Type} [DecidableEq X] (fine : List X)
    (coarse : List Y) (ball : Y → List X) (k : Nat)
    (nd : fine.Nodup) (cover : ∀ x ∈ fine, ∃ y ∈ coarse, x ∈ ball y)
    (cap : ∀ y ∈ coarse, (ball y).length ≤ k) :
    fine.length ≤ coarse.length * k := by sorry

theorem powerDifference (a k : Nat) (ha : 0 < a) :
    a^(k+1) ≤ (a-1)^(k+1) + (k+1)*a^k := by sorry

theorem listFidelity (m : Nat) (hm : 0 < m) :
    (2*m)^m ≤ 2*((2*m-1)^m) := by sorry

inductive SortPlan (X : Type) where
  | stop
  | ask (i j : X) (next : Bool → SortPlan X)

def exchange {X Y : Type} [DecidableEq X] (a : X → Y) (i j k : X) :=
  if k = i then a j else if k = j then a i else a k

def run {X Y : Type} [DecidableEq X] (key : Y → Nat) :
    SortPlan X → (X → Y) → List (X × X × Bool)
  | .stop, _ => []
  | .ask i j next, a =>
    let b := decide (key (a i) > key (a j))
    (i,j,b) :: run key (next b) (if b then exchange a i j else a)

theorem effectiveBoard {X Y : Type} [DecidableEq X] (key : Y → Nat)
    (plan : SortPlan X) (a : X → Y) :
    run key plan a = run id plan (key ∘ a) := by sorry

theorem replayIdentity (I J : Nat → Nat) (inv : ∀ x, J (I x) = x)
    (rev : ∀ x, I (J x) = x) (plan : SortPlan Nat) :
    run J plan I = run id plan id ∧ run J plan id = run id plan J ∧
    (J = I ↔ ∀ x, I (I x) = x) := by sorry

def queries {X : Type} (l : List (X × X × Bool)) := l.map (fun p => (p.1,p.2.1))
def answers {X : Type} (l : List (X × X × Bool)) := l.map (fun p => p.2.2)

theorem firstDifference {X Y : Type} [DecidableEq X] (key : Y → Nat)
    (plan : SortPlan X) (a b : X → Y) (k : Nat)
    (h : (answers (run key plan a)).take k = (answers (run key plan b)).take k) :
    (queries (run key plan a)).take (k+1) = (queries (run key plan b)).take (k+1) := by sorry

def predetermined {X : Type} : List (X × X) → SortPlan X
  | [] => .stop
  | (i,j)::xs => .ask i j (fun _ => predetermined xs)

theorem oblivious {X Y : Type} [DecidableEq X] (key : Y → Nat)
    (a : X → Y) (xs : List (X × X)) :
    queries (run key (predetermined xs) a) = xs := by sorry

def admissible (x y z w B C R a b c d : Int) :=
  0 ≤ a ∧ a ≤ x ∧ 0 ≤ b ∧ b ≤ y ∧ 0 ≤ c ∧ c ≤ z ∧ 0 ≤ d ∧ d ≤ w ∧
  B = a+b+c+d ∧ C = a+(y-b)+c+(w-d) ∧ R = a+b+(z-c)+(w-d)
def lower (y z w B C R : Int) :=
  max (max (-w) (B-C-y)) (max (B-R-z) (y+z+w-C-R))
def upper (x y z w B C R : Int) :=
  min (min w (B-C+y)) (min (B-R+z) (2*x+y+z+w-C-R))

theorem binaryRange (x y z w B C R g : Int)
    (consistent : ∃ a b c d, admissible x y z w B C R a b c d) :
    (∃ a b c d, admissible x y z w B C R a b c d ∧ 2*d-w = g) ↔
      lower y z w B C R ≤ g ∧ g ≤ upper x y z w B C R ∧ ∃ t : Int, g = 2*t-w := by sorry

theorem binaryEndpoints (x y z w B C R : Int)
    (consistent : ∃ a b c d, admissible x y z w B C R a b c d) :
    ∀ g, g = lower y z w B C R ∨ g = upper x y z w B C R →
      ∃ a b c d, admissible x y z w B C R a b c d ∧ 2*d-w = g := by sorry

def fits (u v x : Int) : Prop := u ≤ x ∧ x ≤ v

theorem splitIntervals (a b c d K : Int) (ab : a ≤ b) (cd : c ≤ d) :
    fits (a+c) (b+d) K ↔ ∃ x y : Int, fits a b x ∧ fits c d y ∧ x+y = K := by sorry

structure Cell where
  zero : Int
  one : Int
  base : Int
  sign : Int
def errors (c : Cell) (t : Int) := c.base + c.sign*t
def valid (c : Cell) (t : Int) := 0 ≤ c.zero ∧ 0 ≤ c.one ∧ 0 ≤ errors c t ∧ errors c t ≤ c.zero+c.one
def left (c : Cell) (t : Int) := max 0 (errors c t - c.one)
def right (c : Cell) (t : Int) := min (errors c t) c.zero
def minimum (cs : List Cell) (t : Int) := (cs.map (fun c => left c t)).sum
def maximum (cs : List Cell) (t : Int) := (cs.map (fun c => right c t)).sum

def allocation (t : Int) : List Cell → Int → Prop
  | [],K => K = 0
  | c::cs,K => ∃ x y : Int, 0 ≤ x ∧ x ≤ c.zero ∧ 0 ≤ y ∧ y ≤ c.one ∧
           x+y = errors c t ∧ allocation t cs (K-x)

theorem nonemptyRanges (cs : List Cell) (t : Int) (h : ∀ c ∈ cs, valid c t) :
    minimum cs t ≤ maximum cs t := by sorry

theorem priorRange (cs : List Cell) (t K : Int) (h : ∀ c ∈ cs, valid c t) :
    allocation t cs K ↔ fits (minimum cs t) (maximum cs t) K := by sorry

theorem goldTotal (cs : List Cell) (t P N E : Int) (h : ∀ c ∈ cs, valid c t) :
    (∃ K, allocation t cs K ∧ P=N-(E-K)+K) ↔
    ∃ K, 2*K=P-N+E ∧ fits (minimum cs t) (maximum cs t) K := by sorry

def support (f : Int → Int) : Prop :=
  ∀ t, ∃ s : Int, ∀ u, f t + s*(u-t) ≤ f u

theorem lowerSupport (c : Cell) : support (left c) := by sorry

theorem upperSupport (c : Cell) : support (fun t => -right c t) := by sorry

theorem sumSupport (f g : Int → Int) (hf : support f) (hg : support g) :
    support (fun t => f t + g t) := by sorry

theorem globalSupport (cs : List Cell) :
    support (minimum cs) ∧ support (fun t => -maximum cs t) := by sorry

theorem interval (f : Int → Int) (h : support f) (a b t k : Int)
    (lo : a ≤ t) (hi : t ≤ b) (fa : f a ≤ k) (fb : f b ≤ k) : f t ≤ k := by sorry

theorem validBetween (c : Cell) (a b t : Int)
    (lo : a ≤ t) (hi : t ≤ b) (ha : valid c a) (hb : valid c b) :
    valid c t := by sorry

theorem priorInterval (cs : List Cell) (a b t K : Int)
    (lo : a ≤ t) (hi : t ≤ b) (ha : ∀ c ∈ cs, valid c a) (hb : ∀ c ∈ cs, valid c b)
    (wa : allocation a cs K) (wb : allocation b cs K) :
    allocation t cs K := by sorry

theorem thermalFactor (d q g x y : Int) (qd : q < d) (dq : 0 ≤ q) (dg : d < g)
    (xx : x*x = g*d) (yy : y*y = q*(g-d+q)) (xp : 0 < x) (_yp : 0 ≤ y) :
    y < x ∧ (x-y)*(x+y) = (d-q)*(g+q) := by sorry

def geom (x y : Int) : Nat → Int
  | 0 => 0
  | n+1 => x^n + y*geom x y n

theorem thermalSum (x y : Int) (n : Nat) :
    (x-y) * geom x y n = x^n - y^n := by sorry

abbrev Atoms := List (Int × Int)
def moment (xs : Atoms) : Nat → Int := fun k => (xs.map (fun p => p.1*p.2^k)).sum
def tilt (xs : Atoms) (a b : Int) : Atoms :=
  xs.map (fun p => (p.1*(a + b*p.2),p.2))

theorem tilted (xs : Atoms) (a b : Int) (k : Nat) :
    moment (tilt xs a b) k = a*moment xs k + b*moment xs (k+1) := by sorry

def repair (xs : Atoms) (d : Int) : Atoms :=
  tilt xs (moment xs 2 - d * moment xs 1) (moment xs 0*d-moment xs 1)

def varianceNum (xs : Atoms) := moment xs 0 * moment xs 2 - moment xs 1 * moment xs 1

theorem repairFormula (A B C d X : Int) :
    A*(C-d*B+(A*d-B)*X) = (A*C-B*B)+(A*d-B)*(A*X-B) := by sorry

theorem exactPower (xs : Atoms) (d : Int) :
    moment (repair xs d) 0 = varianceNum xs ∧
    moment (repair xs d) 1 = d * varianceNum xs := by sorry

theorem repairPositive (xs : Atoms) (d : Int)
    (pos : ∀ p ∈ xs, 0 < p.1)
    (margin : ∀ p ∈ xs, 0 < moment xs 2-d*moment xs 1+(moment xs 0*d-moment xs 1)*p.2) :
    ∀ p ∈ repair xs d, 0 < p.1 := by sorry

abbrev VectorI := Nat → Int
def dot : Nat → VectorI → VectorI → Int
  | 0,_,_ => 0
  | n+1,r,v => dot n r v + r n * v n

theorem dotCongr (n : Nat) (r v w : VectorI) (h : ∀ i, i < n → v i = w i) :
    dot n r v = dot n r w := by sorry

theorem dotZero (n : Nat) (r v : VectorI) (h : ∀ i, i < n → v i = 0) :
    dot n r v = 0 := by sorry

theorem crossDot (a b : Int) (n : Nat) (r s v : VectorI) :
    dot n (fun i => a*r i - b*s i) v = dot n r (fun i => a*v i) - b*dot n s v := by sorry

theorem missingDirection (n : Nat) (rows : List VectorI) (fewer : rows.length < n) :
    ∃ v : VectorI, (∃ i, i < n ∧ v i ≠ 0) ∧ ∀ r ∈ rows, dot n r v = 0 := by sorry

theorem sqPositive (a : Int) : 0 ≤ a*a ∧ (a*a = 0 → a = 0) := by sorry

theorem normPositive (v : VectorI) (n i : Nat) (lt : i < n) (ne : v i ≠ 0) :
    0 < dot n v v := by sorry

def gramQuadratic (n : Nat) (rows : List VectorI) (w : VectorI → Int) (v : VectorI) : Int :=
  (rows.map (fun r => w r * dot n r v * dot n r v)).sum

theorem gramObstruction (n : Nat) (rows : List VectorI) (h : rows.length ≤ n) :
    ∃ v : VectorI, 0 < dot (n+1) v v ∧
      ∀ w : VectorI → Int, gramQuadratic (n+1) rows w v = 0 := by sorry

inductive Rule where
  | done (guess : Int)
  | query (r : VectorI) (next : Int → Rule)

def zeroPath : Rule → List VectorI
  | .done _ => []
  | .query r next => r :: zeroPath (next 0)

def decision (f : VectorI → Int) : Rule → Int
  | .done a => a
  | .query r next => decision f (next (f r))

theorem zeroBranch (R : Rule) (f : VectorI → Int)
    (h : ∀ r ∈ zeroPath R, f r = 0) :
    decision f R = decision (fun _ => 0) R := by sorry

def testSquare (n : Nat) (v r : VectorI) := dot (n+1) r v * dot (n+1) r v

theorem adaptiveError (R : Rule) (n : Nat) (h : (zeroPath R).length ≤ n) :
    ∃ v : VectorI,
      let target := dot (n+1) v v
      let pos := decision (testSquare n v) R
      let neg := decision (fun r => -testSquare n v r) R
      0 < target ∧ pos = neg ∧ (target ≤ target-pos ∨ target ≤ neg-(-target)) := by sorry

theorem hermiteStep (k d z a b : Int) :
    ((z*a-b)*(z*a-b) + (k+1)*d*d*a*a - z*a*(z*a-b)) =
    (k*d*d*a*a + b*b - z*a*b) + d*d*a*a := by sorry

theorem hermiteSquare (k d z a b : Int) :
    4*(k*d*d*a*a+b*b-z*a*b) - (4*k*d*d-z*z)*(a*a) =
      (2*b-z*a)*(2*b-z*a) := by sorry

theorem propagatedBound (X E G : Nat → Nat) (n k c : Nat)
    (positive : ∀ i, n ≤ i → 0 < G i)
    (step : ∀ i, n ≤ i → E (i+1) = E i + c*X i)
    (shift : ∀ i, n ≤ i → G (i+1) = G i + c)
    (sq : ∀ i, n ≤ i → G i * X i ≤ E i)
    (le : n ≤ k) :
    G n * E k ≤ G k * E n ∧ G n * X k ≤ E n := by sorry

def hermiteEdge (n : Nat) : Nat → Int
  | 0 => 1
  | 1 => 2*n
  | j+2 => 2*(n:Int)*hermiteEdge n (j+1) - (n:Int)*((j:Int)+1)*hermiteEdge n j

theorem hermiteRatio (n j : Nat) (hn : 0 < n) (h : j < n) :
    0 < hermiteEdge n j ∧
    (n:Int) * hermiteEdge n j ≤ hermiteEdge n (j+1) := by sorry

def tm : Nat → List Bool
  | 0 => [true]
  | q+1 => tm q ++ (tm q).map (!·)

theorem tmLength (q : Nat) : (tm q).length = 2^q := by sorry

def signedEval : List Bool → (Nat → Int) → Nat → Int
  | [],_,_ => 0
  | b::bs,f,j => (if b then f j else -f j) + signedEval bs f (j+1)

theorem tmAppend (u v : List Bool) (f : Nat → Int) (j : Nat) :
    signedEval (u++v) f j = signedEval u f j + signedEval v f (j+u.length) := by sorry

theorem tmFlip (u : List Bool) (f : Nat → Int) (j : Nat) :
    signedEval (u.map (!·)) f j = -signedEval u f j := by sorry

def mixedDiff : Nat → (Nat → Int) → Nat → Int
  | 0,f,j => f j
  | q+1,f,j => mixedDiff q f j - mixedDiff q f (j+2^q)

theorem tmDifference (q : Nat) (f : Nat → Int) (j : Nat) :
    signedEval (tm q) f j = mixedDiff q f j := by sorry

theorem tmMoments (q j : Nat) :
    signedEval (tm (q+2)) (fun _ => 1) j = 0 ∧
    signedEval (tm (q+2)) (fun k => k) j = 0 := by sorry

def pairDiff (a b : Bool) : Int :=
  if a && b then 1 else if !a && !b then -1 else 0

def lag : List Bool → Int
  | [] => 0
  | [_] => 0
  | a::b::bs => pairDiff a b + lag (b::bs)

theorem lagJoin (u v : List Bool) (b : Bool) :
    lag (u ++ b :: v) = lag u + lag (b::v) +
       pairDiff (u.getLastD (!b)) b := by sorry

theorem lagFlip (u : List Bool) : lag (u.map (!·)) = -lag u := by sorry

theorem tmEnds (q : Nat) : ∃ bs, tm q = true::bs ∧
    (tm q).getLastD false = decide (q%2 = 0) := by sorry

theorem tmLag (q : Nat) (h : q%2 = 1) : lag (tm q) = 0 := by sorry

inductive PartialTree where
  | leaf (extra : Nat)
  | split (l r : PartialTree)
def population : PartialTree → Nat
  | .leaf k => k+1
  | .split l r => population l + population r
def leaves : PartialTree → Nat
  | .leaf _ => 1
  | .split l r => leaves l + leaves r
def charged : PartialTree → Nat
  | .leaf _ => 0
  | .split l r => population l + population r + charged l + charged r
def totals : Nat → PartialTree → Nat × Nat
  | d,.leaf k => (1, (k+1)*d)
  | d,.split l r =>
    let a := totals (d+1) l
    let b := totals (d+1) r
    (a.1 + b.1, a.2 + b.2)
theorem leafLaw (T : PartialTree) (d : Nat) :
    totals d T = (leaves T, (population T)*d + charged T) ∧ leaves T ≤ population T := by sorry

def win (N S d p : Int) := max 0 (d*N-p*S)

theorem chordIdentity (N S k C d p : Int) :
    N*(d*k-p*C) + p*(N*C-k*S) = k*(d*N-p*S) := by sorry

theorem extreme (N k e : Int) (hk : 0 ≤ k) (hN : k ≤ N) :
    k*e ≤ N*max 0 e := by sorry

theorem chord (N S k C : Int) (hn : 0 < N) (hs : 0 < S) (hk : 0 ≤ k) (hnk : k ≤ N) :
    k*S ≤ N*C ↔ ∀ d p : Int, 0 < d → 0 < p → d*k-p*C ≤ win N S d p := by sorry

theorem strictChord (N S k C : Int) (hn : 0 < N) (hs : 0 < S) (hk : 0 ≤ k) (hnk : k ≤ N) :
    k*S < N*C ↔ ∀ d p : Int, 0 < d → 0 < p → d*k-p*C < win N S d p := by sorry

def fall (a : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => (a-j) * fall a j

def rise : Nat → Nat → Nat
  | _,0 => 1
  | a,j+1 => a*rise (a+1) j

def fac : Nat → Nat
  | 0 => 1
  | i+1 => (i+1)*fac i

theorem fallingFac (a j : Nat) (h : j ≤ a) :
    fall a j * fac (a-j) = fac a := by sorry

theorem risingFac (a j : Nat) : rise (a+1) j * fac a = fac (a+j) := by sorry

def eigen (n j : Nat) := fall n j * rise (n+j+2) (n-j)

theorem eigenFac (n j : Nat) (hj : j ≤ n) :
    eigen n j * (fac (n-j)*fac (n+j+1)) = fac n * fac (2*n+1) := by sorry

theorem eigenPositive (n j : Nat) (hj : j ≤ n) : 0 < eigen n j := by sorry

theorem eigenRatio (n j : Nat) (hj : j < n) :
    (n+j+2)*eigen n (j+1) = (n-j)*eigen n j := by sorry

theorem eigenDecreases (n j : Nat) (hj : j < n) :
    eigen n (j+1) < eigen n j := by sorry

def spectralTail (n : Nat) : Nat → Nat → Nat
  | j,0 => (2*j+1)*eigen n j
  | j,k+1 => (2*j+1)*eigen n j + spectralTail n (j+1) k

theorem eigenTail (n j k : Nat) (h : j+k=n) :
    spectralTail n j k = (n+j+1)*eigen n j := by sorry

def walk (x p : Int) : Nat → (Int → Int) → Int → Int
  | 0,g,u => g u
  | n+1,g,u => x*walk x p n g (u+1) + p*walk x p n g (u-1)

def delta (g : Int → Int) (u : Int) := g (u+1) - g (u-1)

theorem walkDelta (x p : Int) (n : Nat) (g : Int → Int) (u : Int) :
    walk x p n (delta g) u = walk x p n g (u+1) - walk x p n g (u-1) := by sorry

theorem steinStep (x p u v a b : Int) :
    x*(((x+p)*(u+1)+v)*a) + p*(((x+p)*(u-1)+v)*b) =
    ((x+p)*u+(v+(x-p)))*(x*a+p*b)+2*x*p*(a-b) := by sorry

theorem stein (x p : Int) (n : Nat) (g : Int → Int) (u : Int) :
    (x+p) * walk x p (n+1) (fun y => y*g y) u =
      ((x+p)*u + ((n:Int)+1)*(x-p))*walk x p (n+1) g u +
      2*x*p*((n:Int)+1)*walk x p n (delta g) u := by sorry

end NewB
