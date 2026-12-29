import Std

namespace NewA

theorem curtailed (k y n r : Nat) (h : y+n+r = 2*k+1) :
    (∀ a, a ≤ r → (k < y+a ↔ k < y)) ↔ k < y ∨ k < n := by sorry

theorem outgoing (k n : Nat) (old : Bool) :
    (∃ new : Bool, decide (k < n + old.toNat) ≠ decide (k < n + new.toNat)) ↔
    n = k := by sorry

def replacement {I : Type} (k : Nat) (D : I → Prop)
    (seen add : I → Nat) (out inc : I → Bool) : Prop :=
  ∀ i, D i ↔ seen i + add i + (inc i).toNat ≤ k + (out i).toNat

theorem prefixCriterion {I R : Type} (k r : Nat) (hr : 0 < r)
    (D : I → Prop) (seen : I → Nat) (resolved : ∀ i, k < seen i)
    (votes : R → I → Bool) (inc : I → Bool) :
    (∃ a : R, ∃ extra : I → Nat, (∀ i, extra i ≤ r) ∧
       replacement k D seen extra (votes a) inc) ↔
    (∃ a : R, ∀ i, D i → seen i=k+1 ∧ votes a i = true ∧ inc i = false) := by sorry

def charge {I : Type} (w y : I → Int) (L : List I) :=
  (L.map fun i => w i * y i).sum
def up {I : Type} (w : I → Int) (L : List I) :=
  (L.map fun i => max 0 (w i)).sum
def down {I : Type} (w : I → Int) (L : List I) :=
  (L.map fun i => min 0 (w i)).sum
def posGrade {I : Type} (w : I → Int) (i : I) : Int := if 0 < w i then 1 else 0
def negGrade {I : Type} (w : I → Int) (i : I) : Int := if w i < 0 then 1 else 0

theorem interval {I : Type} (w y : I → Int) (L : List I) (q : Int)
    (bounds : ∀ i, 0 ≤ y i ∧ y i ≤ q) :
    down w L * q ≤ charge w y L ∧ charge w y L ≤ up w L * q := by sorry

theorem binaryEnds {I : Type} (w : I → Int) (L : List I) :
    charge w (posGrade w) L = up w L ∧ charge w (negGrade w) L = down w L := by sorry

def leads (d margin : Int) (first : Bool) := margin < d ∨ (first = true ∧ margin = d)
theorem winner {I : Type} (w : I → Int) (L : List I) (margin : Int)
    (first : Bool) (initial : ¬ leads 0 margin first) :
    (∃ B : I → Bool, (∃ i ∈ L, B i = true) ∧
      leads (charge w (fun i => (B i).toNat) L) margin first) ↔
    leads (up w L) margin first := by sorry

def grade {I : Type} (w : I → Int) (q t : Int) (i : I) :=
  posGrade w i * t + negGrade w i * (q-t)

theorem gradeSharp {I : Type} (w : I → Int) (L : List I) (q t : Int)
    (ht : 0 ≤ t) (hq : t ≤ q) :
    (∀ i, 0 ≤ grade w q t i ∧ grade w q t i ≤ q) ∧
    charge w (grade w q t) L = up w L * t + down w L * (q-t) := by sorry

theorem auditWidth {I : Type} (w : I → Int) (i : I) (L : List I) :
    (up w (i::L) - down w (i::L)) - (up w L - down w L) =
      if 0 < w i then w i else -(w i) := by sorry

theorem protectedFallback {I : Type} (valid : I → Prop) (key old new : I)
    (good : valid key) (keep : valid old → new = old) (correct : old=key) :
    new=key := by sorry

def atom (n m i : Nat) := (i^m - (i-1)^m)*n^(n-m)
def cluster (n m : Nat) (L : List Nat) := (L.map (atom n m)).sum
def shift (F : Nat → List Nat) (a b : Nat) :=
  (List.zipWith (fun i j => (i-j)+(j-i)) (F a) (F b)).sum
def gridEdges : List Nat → List (Nat × Nat)
  | [] => []
  | [_] => []
  | i::j::L => (i,j)::gridEdges (j::L)
def uniqueShift (F : Nat → List Nat) (G : List Nat) (a b : Nat) :=
  (gridEdges G).contains (a,b) &&
  (gridEdges G).all (fun ij => ij == (a,b) || decide (shift F a b < shift F ij.1 ij.2))
def strictWinner (L : List Nat) (i : Nat) :=
  let w := L[i]?.getD 0
  (L.eraseIdx i).all (fun h => decide (h < w))
def grid8 := [1,2,3,4,6,8]
def before8 (m : Nat) :=
  [cluster 8 m [1,5,8],cluster 8 m [2,3,4,7],atom 8 m 6]
def after8 (m : Nat) :=
  [cluster 8 m [1,6,8],cluster 8 m [2,3,4,7],atom 8 m 5]

theorem reversal :
    uniqueShift before8 grid8 3 4 = true ∧ uniqueShift after8 grid8 1 2 = true ∧
    strictWinner (before8 3) 0 = true ∧ strictWinner (before8 4) 0 = true ∧
    strictWinner (after8 1) 1 = true ∧ strictWinner (after8 2) 1 = true ∧
    strictWinner (after8 4) 0 = true := by sorry

def grid128 := [1,2,3,4,5,7,9,12,17,22,30,40,54,72,96,128]
def five (m : Nat) := [atom 128 m 128,cluster 128 m [125,126],
  cluster 128 m [117,120,122,127],
  cluster 128 m [111,112,113,114,115,116,118,119,121,123,124],
  110^m * 128^(128-m)]

theorem sumTail (L : List Nat) (x : Nat) : (L ++ [x]).sum = L.sum + x := by sorry

theorem initialBlock (n m r : Nat) (hm : 0 < m) :
    cluster n m ((List.range r).map Nat.succ) = r^m * n^(n-m) := by sorry

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem fiveWitness :
    uniqueShift five grid128 40 54 = true ∧
    strictWinner (five 40) 0 = true ∧ strictWinner (five 54) 0 = true := by sorry

def floorRow (a : Int × Int × Int) := min a.1 (min a.2.1 a.2.2)
def rowDot (a z : Int × Int × Int) := a.1*z.1+a.2.1*z.2.1+a.2.2*z.2.2

theorem farkasRows {I : Type} (a z : I → Int × Int × Int) (q : Int)
    (mass : ∀ i, (z i).1+(z i).2.1+(z i).2.2=q)
    (nonneg : ∀ i, 0 ≤ (z i).1 ∧ 0 ≤ (z i).2.1 ∧ 0 ≤ (z i).2.2)
    (L : List I) :
    (L.map (fun i => floorRow (a i))).sum*q ≤
    (L.map (fun i => rowDot (a i) (z i))).sum := by sorry

def inLens (a b n x v : Int) :=
  0 ≤ x ∧ x ≤ n ∧ -(a*(x*(n-x))) ≤ v ∧ v ≤ b*(x*(n-x))

theorem lensIncreasing (a b n x s v : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (sa : a ≤ s) (sb : b ≤ s) (h : inLens a b n x v) :
    0 ≤ s*(n*x)+v ∧ s*(n*x)+v ≤ s*(n*n) := by sorry

theorem lensDecreasing (a b n x s v : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (sa : a ≤ -s) (sb : b ≤ -s) (h : inLens a b n x v) :
    s*(n*n) ≤ s*(n*x)+v ∧ s*(n*x)+v ≤ 0 := by sorry

theorem lensCorners (a b n : Int) (hn : 0 ≤ n) :
    inLens a b n 0 0 ∧ inLens a b n n 0 := by sorry

theorem lensFlat (a b n x v : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : inLens a b n x v) :
    -(a*(n*n)) ≤ 4*v ∧ 4*v ≤ b*(n*n) := by sorry

theorem lensMidpoint (a b m : Int) (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    inLens a b (m+m) m (-(a*(m*m))) ∧ inLens a b (m+m) m (b*(m*m)) ∧
    4*(b*(m*m) - (-(a*(m*m)))) = (a+b)*((m+m)*(m+m)) := by sorry

structure SectorLaw (m D x y : Nat) (p d : Nat → Nat) : Prop where
  dim : 0 < D
  outside : 0 < y
  pascal : ∀ i, i < m → p (i+1)*((i+1)*y) = p i*((m-i)*x)
  ratio : ∀ i, i < m → d (i+1)*(i+1) = d i*(D+i)
  dpos : ∀ i, i ≤ m → 0 < d i

theorem sectorLower {m D x y : Nat} {p d : Nat → Nat} (w : SectorLaw m D x y p d)
    (a b : Nat) (ha : a ≤ m) (h : b ≤ a) (threshold : a*(x+y) ≤ (m+1)*x) :
    p b ≤ p a := by sorry

theorem sectorUpper {m D x y : Nat} {p d : Nat → Nat} (w : SectorLaw m D x y p d)
    (a b : Nat) (hb : b ≤ m) (h : a ≤ b) (threshold : m*x ≤ D*y) :
    p b * d a ≤ p a * d b := by sorry

theorem sectorCap {m D x y : Nat} {p d : Nat → Nat} (w : SectorLaw m D x y p d)
    (a b : Nat) (ha : a ≤ m) (hb : b ≤ m) (lo : a*(x+y) ≤ (m+1)*x) (hi : m*x ≤ D*y) :
    p b * min (d b) (d a) ≤ p a * d b := by sorry

def enlarge {I : Type} [DecidableEq I] (S E : List I) :=
  S ++ E.filter (fun i => decide (i ∉ S))

theorem enlarged {I : Type} [DecidableEq I] (S E : List I) (i : I) :
    i ∈ enlarge S E ↔ i ∈ S ∨ i ∈ E := by sorry

theorem enlargeSize {I : Type} [DecidableEq I] (S E : List I)
    (meet : ∃ i ∈ E, i ∈ S) : (enlarge S E).length + 1 ≤ S.length + E.length := by sorry

def visits {I : Type} [DecidableEq I] (S : List I) : List (List I) → List I
  | [] => S
  | E::L => visits (enlarge S E) L

def valid {I : Type} [DecidableEq I] (k : Nat) (S : List I) : List (List I) → Prop
  | [] => True
  | E::L => E.length ≤ k ∧ (∃ i ∈ E, i ∈ S) ∧ valid k (enlarge S E) L

theorem supportGrowth {I : Type} [DecidableEq I] (k : Nat) (S : List I)
    (L : List (List I)) (h : valid k S L) :
    (visits S L).length ≤ S.length + L.length*(k-1) := by sorry

theorem locality {I : Type} [DecidableEq I] (k m : Nat) (S : List I)
    (L : List (List I)) (h : valid k S L) (hk : 2 ≤ k)
    (initial : S.length ≤ m) (seen : m < (visits S L).length) :
    (m-S.length)/(k-1)+1 ≤ L.length := by sorry

theorem deviation (d a b : Int) (ha : 0 < a) (hb : 0 ≤ b)
    (h : 0 ≤ d*(a-b*d)) : 0 ≤ d := by sorry

theorem certificate (d : List Int) (a c : Int) (ha : 0 < a) (hc : 0 < c)
    (positive : ∀ x ∈ d, 0 ≤ x)
    (e : (c+d.sum)*(c+d.sum)*a ≤ c*c*a) : ∀ x ∈ d, x = 0 := by sorry

def scan (r s : Nat) : List Bool → Nat × Nat
  | [] => (s,0)
  | b::L =>
    if s = r then (s,(L.length+1)*(2*r))
    else
      let next := scan r (s+b.toNat) L
      (next.1, 2*s+1+next.2)

def unitCost (r t : Nat) := if t = r then 2*r else 2*t+1

theorem scanBudget (r s : Nat) (h : s ≤ r) (L : List Bool) :
    let t := (scan r s L).1
    s ≤ t ∧ t ≤ r ∧ t ≤ s+L.length ∧
      (scan r s L).2 + s*s ≤ t*t + (s+L.length-t)*unitCost r t := by sorry

theorem scanCap (d r t : Nat) (ht : t ≤ r) (hr : r ≤ d) :
    t*t + (d-t)*unitCost r t + r*r ≤ 2*(d*r) := by sorry

theorem adaptiveCount (r : Nat) (L : List Bool) (hr : r ≤ L.length) :
    (scan r 0 L).2 ≤ 2*(L.length*r)-r*r := by sorry

theorem extraProbe :
  (scan 3 0 [true,true,true,false,false,false,false,false]).2 = 39 ∧
  4096/8 - 3 = (509:Nat) ∧
  (8+1)^2 * 3 + 509 = (47:Nat)*16 ∧ 47 > (3:Nat)*4 := by sorry

def cost (X Y : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => cost X Y n + (X n-Y n)*(X n-Y n)

def bump (X : Nat → Int) (i : Nat) (a : Int) (j : Nat) :=
  X j + (if i = j then a else 0)

def cross (X Y : Nat → Int) (a b : Int) (n i j : Nat) :=
  cost (bump X i a) (bump Y j b) n - cost (bump X i a) Y n -
    cost X (bump Y j b) n + cost X Y n

theorem localCross (x y a b : Int) :
    (x+a-(y+b))*(x+a-(y+b)) - (x+a-y)*(x+a-y) -
      (x-(y+b))*(x-(y+b)) + (x-y)*(x-y) = -2*(a*b) := by sorry

theorem rankCross (X Y : Nat → Int) (a b : Int) (n i j : Nat) :
    cross X Y a b n i j = if i = j ∧ i < n then -2*(a*b) else 0 := by sorry

def matched : List (Nat × Nat) → Int
  | [] => 0
  | ij::L => (if ij.1 = ij.2 then 1 else 0) + matched L

theorem rankMatches (X Y : Nat → Int) (a b : Int) (n : Nat)
    (pairs : List (Nat × Nat)) (inside : ∀ ij ∈ pairs, ij.1 < n ∧ ij.2 < n) :
    (pairs.map (fun ij => cross X Y a b n ij.1 ij.2)).sum =
      -2*(a*b)*matched pairs := by sorry

def lost (p stride L : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => lost p stride L n + (if L ≤ p+n*stride then 1 else 0)

theorem lostFormula (p stride n : Nat) (hs : 0 < stride) (m : Nat)
    (hm : m ≤ n) :
    lost p stride (n*stride) m = (m+p/stride)-n - (p/stride-n) := by sorry

def pop : Nat → Nat → Nat
  | 0, _ => 0
  | d+1, p => p%2 + pop d (p/2)

def sumLoss (L p : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => sumLoss L p j + lost p (2^(j+1)) L (L / (2^(j+1)))

def floorTotal (p : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => floorTotal p j + p / 2^(j+1)

theorem dyadicFloorSum (L p d : Nat) (hp : p < L) (hm : ∃ u, L = u*2^d) :
    sumLoss L p d = floorTotal p d := by sorry

theorem shiftFloor (p d : Nat) :
    floorTotal p (d+1) = p/2 + floorTotal (p/2) d := by sorry

theorem binarySum (d p : Nat) (hp : p < 2^d) :
    floorTotal p d + pop d p = p := by sorry

theorem lostColumns (d p : Nat) (hp : p < 2^d) :
    2^d - sumLoss (2^d) p d = 2^d - p + pop d p := by sorry

def P (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => P f n + f n

def dot (w f : Nat → Int) (n : Nat) := P (fun i => w i * f i) n
def abel (w f : Nat → Int) (n : Nat) :=
  P (fun i => (w i - w (i+1)) * P f (i+1)) n

theorem summationByParts (w f : Nat → Int) (n : Nat) :
    dot w f n = abel w f n + w n * P f n := by sorry

theorem positiveTotal (f : Nat → Int) (n : Nat) (hf : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ P f n ∧ (P f n = 0 → ∀ i, i < n → f i = 0) := by sorry

theorem strictPrefix (w f : Nat → Int) (n : Nat)
    (hw : ∀ i, i < n → w (i+1) < w i)
    (endWeight : w n = 0) (hp : ∀ i, i < n → 0 ≤ P f (i+1)) :
    0 ≤ dot w f n ∧ (dot w f n = 0 → ∀ i, i < n → f i = 0) := by sorry

theorem spectralComparison (w f : Nat → Int) (n : Nat) (lam other mass : Int)
    (hw : ∀ i, i < n → w (i+1) < w i)
    (endWeight : w n = 0) (hp : ∀ i, i < n → 0 ≤ P f (i+1))
    (leftEigen : dot w f n = (lam-other)*mass) (hm : 0 < mass) :
    other ≤ lam ∧ (lam = other → ∀ i, i < n → f i = 0) := by sorry

theorem recoverRectangle (n : Nat) (loss : Nat → Nat → Int) (w : Nat → Int)
    (nonnegative : ∀ i j, i < n → j < n → 0 ≤ loss i j)
    (strict : ∀ j, j < n → w (j+1) < w j)
    (equality : ∀ i, i < n →
      P (fun j => (w j-w (j+1))*loss i j) n = 0) :
    ∀ i j, i < n → j < n → loss i j = 0 := by sorry

def mann (s p : Int) := s - p*(p+1)

theorem flipRank (s r p q : Int) :
    mann (s+r) (p+1) - mann s p = r - 2*(p+1) ∧
    (p+1)*(q-1) - p*q = q-p-1 ∧
    mann (s-r) (p-1) - mann s p = 2*p-r ∧
    (p-1)*(q+1) - p*q = p-q-1 := by sorry

def aucChange (p q a v w : Int) := q*(v-a)+p*(a-w)

theorem aucUpper (p q d a v w : Int)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a) (had : a ≤ d)
    (hv : v ≤ d) (hw : 0 ≤ w) : aucChange p q a v w ≤ max p q * d := by sorry

theorem aucBounds (p q d a v w : Int)
    (hp : 0 < p) (hq : 0 < q) (ha : 0 ≤ a) (had : a ≤ d)
    (hv : 0 ≤ v) (hvd : v ≤ d) (hw : 0 ≤ w) (hwd : w ≤ d) :
    -(max p q * d) ≤ aucChange p q a v w ∧
     aucChange p q a v w ≤ max p q * d := by sorry

theorem aucTight (p q d : Int) (hd : 0 ≤ d) :
    ∃ a : Int, 0 ≤ a ∧ a ≤ d ∧ aucChange p q a d 0 = max p q * d ∧
      aucChange p q (d-a) 0 d = -(max p q * d) := by sorry

abbrev CutRow := Nat × Nat × Nat × Nat × Nat
abbrev DualLeaf := (Nat × Nat × Nat) × List CutRow
def ranks := (List.range 127).map Nat.succ
def wcut (a b rank j : Nat) (cut : CutRow) : Nat :=
  let (mu,S,m,n,T) := cut
  mu * (atom 128 (if (S / 2^j)%2 = 1 then a else b) rank +
    atom 128 (if (T / 2^j)%2 = 1 then n else m) rank)

def offset (b : Nat) (cut : CutRow) : Nat :=
  let (mu,_,m,_,_) := cut
  mu * (127^b*128^(128-b)+127^m*128^(128-m))

def fastMin (a b e : Nat) (leaf : DualLeaf) (r : Nat) : Nat :=
  let z := atom 128 e r
  let add (j mu : Nat) := mu*z + (leaf.2.map (wcut a b r j)).sum
  min (add 0 leaf.1.1) (min (add 1 leaf.1.2.1) (add 2 leaf.1.2.2))

def test (a b e : Nat) (leaf : DualLeaf) : Bool :=
  decide ((leaf.1.1+leaf.1.2.1+leaf.1.2.2)*atom 128 e 128 + (leaf.2.map (offset b)).sum <
    (ranks.map (fastMin a b e leaf)).sum)
def dual30_40 : List DualLeaf := [
  ((0, 55664931773, 55664931773), [(274585667078, 7, 17, 22, 1), (614084469376, 7, 4, 5, 1)]),
  ((0, 0, 32834933473), [(42561896337, 5, 7, 9, 1), (344165277037, 7, 7, 9, 1), (60238643315, 5, 17, 22, 1), (520199249838, 7, 4, 5, 2)]),
  ((0, 18717882213, 63484734487), [(140157328960, 5, 17, 22, 1), (68405086981, 7, 17, 22, 1), (79307193332, 6, 4, 5, 3), (629927774027, 7, 4, 5, 3)]),
  ((0, 0, 0), [(42110656154, 3, 7, 9, 1), (42110656154, 5, 7, 9, 1), (333661881352, 7, 7, 9, 1), (582116806340, 7, 4, 5, 6)]),
  ((0, 0, 0), [(1000000000000, 7, 4, 5, 7)]),
  ((0, 7130816064, 44232080312), [(455171506053, 7, 7, 9, 1), (148325082445, 2, 17, 22, 2), (94430888274, 6, 17, 22, 2), (250709626851, 7, 17, 22, 2)]),
  ((0, 0, 83330774716), [(255386851668, 3, 17, 22, 3), (661282373616, 7, 17, 22, 3)]),
  ((13014442466, 0, 0), [(406874037268, 7, 7, 9, 1), (248103863208, 6, 17, 22, 6), (332007657059, 7, 17, 22, 6)]),
  ((0, 0, 0), [(1000000000000, 7, 17, 22, 7)]),
  ((0, 0, 88074512581), [(177991135588, 5, 7, 9, 3), (177991135588, 6, 7, 9, 3), (555943216243, 7, 7, 9, 3)]),
  ((0, 0, 0), [(1000000000000, 7, 7, 9, 7)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem leaves30_40 : dual30_40.length = 11 ∧
    dual30_40.all (fun u => test 30 40 40 u) = true := by sorry

def dual40_40 : List DualLeaf := [
  ((0, 71935774550, 71935774550), [(581410921043, 7, 7, 9, 1), (274717529857, 7, 17, 22, 1)]),
  ((0, 0, 42408421819), [(82074390762, 3, 7, 9, 1), (430134297524, 7, 7, 9, 1), (154051046691, 6, 17, 22, 2), (291331843204, 7, 17, 22, 2)]),
  ((0, 0, 98454675804), [(81160967581, 3, 17, 22, 3), (820384356615, 7, 17, 22, 3)]),
  ((15301543553, 0, 0), [(454465774650, 7, 7, 9, 1), (133262034899, 6, 17, 22, 6), (396970646898, 7, 17, 22, 6)]),
  ((0, 0, 0), [(1000000000000, 7, 17, 22, 7)]),
  ((0, 0, 79759963417), [(129342357504, 5, 7, 9, 3), (129342357504, 6, 7, 9, 3), (661555321574, 7, 7, 9, 3)]),
  ((0, 0, 0), [(1000000000000, 7, 7, 9, 7)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem leaves40_40 : dual40_40.length = 7 ∧
    dual40_40.all (fun u => test 40 54 40 u) = true := by sorry

def dual40_54 : List DualLeaf := [
  ((0, 0, 0), [(685852122503, 7, 4, 5, 1), (314147877497, 7, 17, 22, 1)]),
  ((0, 0, 48505809785), [(442075145309, 7, 9, 12, 1), (45369053174, 2, 17, 22, 2), (105723908465, 6, 17, 22, 2), (358326083266, 7, 17, 22, 2)]),
  ((0, 0, 93501792060), [(25121413626, 3, 17, 22, 3), (881376794314, 7, 17, 22, 3)]),
  ((0, 0, 0), [(480215331454, 7, 9, 12, 1), (129070711916, 6, 17, 22, 6), (390713956629, 7, 17, 22, 6)]),
  ((0, 0, 0), [(1000000000000, 7, 17, 22, 7)]),
  ((0, 0, 29569695961), [(99618437319, 5, 9, 12, 1), (266403756276, 7, 9, 12, 1), (604408110443, 7, 4, 5, 2)]),
  ((0, 0, 50536355345), [(1824306016, 5, 9, 12, 1), (160369631705, 5, 4, 5, 3), (161053533046, 6, 4, 5, 3), (626216173888, 7, 4, 5, 3)]),
  ((0, 0, 0), [(50003670826, 3, 9, 12, 1), (50003670826, 5, 9, 12, 1), (236358530135, 7, 9, 12, 1), (663634128212, 7, 4, 5, 6)]),
  ((0, 0, 0), [(1000000000000, 7, 4, 5, 7)]),
  ((0, 0, 83494588380), [(16192221059, 5, 9, 12, 3), (748384220844, 7, 9, 12, 3), (151928969716, 5, 22, 30, 1)]),
  ((0, 0, 99031557577), [(639853197604, 7, 9, 12, 3), (261115244819, 7, 22, 30, 3)]),
  ((0, 0, 4043037507), [(520898517665, 7, 9, 12, 3), (231351040497, 5, 22, 30, 4), (231351040497, 6, 22, 30, 4), (12356363833, 7, 22, 30, 4)]),
  ((0, 0, 60078082026), [(217174873041, 5, 9, 12, 3), (526488889986, 7, 9, 12, 3), (196258154948, 7, 22, 30, 5)]),
  ((0, 0, 0), [(1000000000000, 7, 22, 30, 7)]),
  ((0, 0, 0), [(1000000000000, 7, 9, 12, 7)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem leaves40_54 : dual40_54.length = 15 ∧
    dual40_54.all (fun u => test 40 54 54 u) = true := by sorry

def rivLoss (a b mask rank j : Nat) : Int :=
  if (mask / 2^j)%2 = 1 then
    (atom 128 a rank : Int) - (atom 128 b rank : Int)
  else 0

theorem cutTranslation (a b r j mu S m n T : Nat) :
    (wcut a b r j (mu,S,m,n,T) : Int) =
      mu*(rivLoss a b S r j - rivLoss m n T r j + atom 128 b r + atom 128 m r) := by sorry

theorem offsetTotal (b mu S m n T : Nat) (hb : 0 < b) (hm : 0 < m) :
    offset b (mu,S,m,n,T) =
    mu*(cluster 128 b ranks + cluster 128 m ranks) := by sorry

def dualCost (e b : Nat) (leaf : DualLeaf) :=
  (leaf.1.1+leaf.1.2.1+leaf.1.2.2)*atom 128 e 128 + (leaf.2.map (offset b)).sum

def rowCosts (a b e : Nat) (leaf : DualLeaf) (r : Nat) : Nat × Nat × Nat :=
  let z := atom 128 e r
  let add (j mu : Nat) := mu*z + (leaf.2.map (wcut a b r j)).sum
  (add 0 leaf.1.1, add 1 leaf.1.2.1, add 2 leaf.1.2.2)

def pay (c z : Nat × Nat × Nat) :=
  c.1*z.1 + c.2.1*z.2.1 + c.2.2*z.2.2

theorem strictCost (a b e : Nat) (leaf : DualLeaf) (h : test a b e leaf = true)
    (z : Nat → Nat × Nat × Nat) (q : Nat) (hq : 0 < q)
    (fill : ∀ i, (z i).1 + (z i).2.1 + (z i).2.2 = q) :
    dualCost e b leaf*q < (ranks.map (fun i => pay (rowCosts a b e leaf i) (z i))).sum := by sorry

end NewA
