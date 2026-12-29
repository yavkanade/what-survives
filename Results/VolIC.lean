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
    (k+1) * choose (s+1) (k+1) = (s+1) * choose s k := by
  induction s generalizing k with
  | zero => cases k <;> simp [choose]
  | succ s ih =>
    have a : k * choose (s+1) k = (s+1) * choose s (k-1) ∨ k=0 := by
      cases k with
      | zero => exact Or.inr rfl
      | succ k => exact Or.inl (ih k)
    have b := ih k
    rw [choose, Nat.mul_add, Nat.add_mul k 1, Nat.one_mul,b]
    cases k with
    | zero => simp [choose]; omega
    | succ k =>
      rcases a with a|a
      · rw [Nat.succ_sub_one] at a
        rw [a, Nat.add_right_comm, ← Nat.mul_add, ← show choose (s+1) (k+1) = choose s k + choose s (k+1) from rfl]
        rw [Nat.add_mul (s+1) 1,Nat.one_mul]
      · omega

theorem memoryTail (s l k : Nat) (hl : k ≤ l) (hs : l ≤ s) :
    fall s k * choose (s-k) (l-k) = choose s l * fall l k := by
  induction k with
  | zero => simp [fall]
  | succ k ih =>
    have z := adjacent (s-(k+1)) (l-(k+1))
    rw [show s-(k+1)+1=s-k by omega,show l-(k+1)+1=l-k by omega] at z
    rw [fall,fall,Nat.mul_assoc,← z,Nat.mul_left_comm (fall s k),
      ih (by omega),Nat.mul_comm (l-k), Nat.mul_assoc]

abbrev Pair := Int × Int
def total (s : List Pair) (f : Pair → Int) := (s.map f).sum
def xx (a : Pair) := a.1*a.1
def yy (a : Pair) := a.2*a.2
def xy (a : Pair) := a.1*a.2
def cross (a b : Pair) := a.1*b.2+a.2*b.1

theorem intensityRow (a : Pair) (s : List Pair) :
    total s (fun b => cross a b * cross a b) =
    xx a * total s yy + yy a * total s xx +
    xy a * total s xy + xy a * total s xy := by
  induction s with
  | nil => simp [total]
  | cons b s ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    rw [ih]
    simp only [cross,xx,yy,xy,Int.mul_add,Int.add_mul]
    ac_rfl

theorem intensityFrob (s t : List Pair) :
    total s (fun a => total t (fun b => cross a b * cross a b)) =
    total s xx * total t yy + total s yy * total t xx +
    total s xy * total t xy + total s xy * total t xy := by
  induction s with
  | nil => simp [total]
  | cons a s ih =>
    have h := intensityRow a t
    simp only [total,List.map_cons,List.sum_cons] at *
    rw [h,ih]
    simp only [Int.add_mul]
    ac_rfl

theorem intensityEqualNorm (s : List Pair) (n : Int)
    (hx : total s xx = n) (hy : total s yy = n) :
    total s (fun a => total s (fun b => cross a b * cross a b)) =
    2*(n*n + total s xy*total s xy) := by
  rw [intensityFrob,hx,hy]
  omega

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

theorem valuePlus (k : Nat) (p q : Poly) : val k (plus p q) = val k p + val k q := by
  induction p generalizing q with
  | nil => simp [plus,val]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,val]
    | cons b q => rw [plus,val,ih,val,val,Nat.mul_add]; omega

theorem valueScale (k a : Nat) (q : Poly) :
    val k (q.map fun b => a*b) = a * val k q := by
  induction q with
  | nil => simp [val]
  | cons b q ih =>
    rw [List.map_cons,val,ih,val,Nat.mul_add,Nat.mul_left_comm k]

theorem valueTimes (k : Nat) (p q : Poly) : val k (times p q) = val k p * val k q := by
  induction p with
  | nil => simp [times,val]
  | cons a p ih =>
    rw [times,valuePlus,valueScale,val,ih,val,Nat.add_mul,Nat.mul_assoc,Nat.zero_add]

def rising (a : Nat) : Nat → Poly
  | 0 => [1]
  | i+1 => times [i+1,a] (rising a i)

def product (a : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => (a+(i+1)) * product a i

theorem valueRising (k a i : Nat) : val k (rising a i) = product (k*a) i := by
  induction i with
  | zero => simp [rising,product,val]
  | succ i ih => rw [rising,valueTimes,ih,product]; simp [val, Nat.add_comm]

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
    blockOK 2 1 2 = true ∧ blockOK 3 2 2 = true ∧ blockOK 4 3 3 = true := by decide

theorem blockRatio (l i j k : Nat) (h : blockOK l i j = true) :
    (2^(l+i+j) * (product (k*3) i * product (k*3) j)) * val k (divisor l) =
    (3^(i+j) * (product (k*2) (l/2) * product (k*4) l)) *
      (val k (divisor l) + val k (excess l)) := by
  unfold blockOK at h
  have h' := congrArg (val k) (eq_of_beq h)
  simpa only [num,den,valueTimes,valuePlus,valueRising,val,Nat.mul_zero,Nat.add_zero] using h'

theorem monotoneBlock (k : Nat) :
    3^6 * (product (k*2) 2 * product (k*4) 4) <
    2^10 * (product (k*3) 3 * product (k*3) 3) := by
  have e := blockRatio 4 3 3 k blockChecks.2.2.2.2
  have pos (a n : Nat) : 0 < product a n := by
    induction n with
    | zero => exact Nat.zero_lt_one
    | succ n ih => rw [product]; exact Nat.mul_pos (by omega) ih
  have A := Nat.mul_pos (show 0 < 3^(3+3) by decide)
    (Nat.mul_pos (pos (k*2) (4/2)) (pos (k*4) 4))
  have B : 0 < val k (excess 4) := by simp [excess,val]; omega
  have h := Nat.mul_pos A B
  rw [Nat.mul_add] at e
  apply Nat.lt_of_mul_lt_mul_right (a:=val k (divisor 4))
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h) (Nat.le_of_eq e.symm)

theorem doublingEndpoints :
    2*6803477^2 < (962157*10)^2 ∧ (962164*10)^2 < 2*6803527^2 := by decide

def chordExcess (s t d x : Int) :=
  22 * (t*d + 2*(s-t)*x) * (d*d-x*d-x*x) +
  11 * s * (x*d*d+x*x*d) + (8*t-5*s)*(3*x*d*d+5*x*x*d) - 22*t*d*d*d

theorem chordFactor (s t d x : Int) :
    chordExcess s t d x =
    2*x*(d-2*x)*(11*(s-t)*x + (20*s-21*t)*d) := by
  simp only [chordExcess,Int.mul_sub,Int.mul_add,Int.sub_mul,Int.add_mul,Int.mul_assoc,
    Int.mul_left_comm x d, Int.mul_left_comm d s, Int.mul_left_comm d t,
    Int.mul_left_comm x s, Int.mul_left_comm x t,
    Int.mul_left_comm d 2,Int.mul_left_comm d 11,Int.mul_left_comm d 20,Int.mul_left_comm d 21,
    Int.mul_left_comm x 2,Int.mul_left_comm x 11,Int.mul_left_comm x 20,Int.mul_left_comm x 21,
    Int.mul_left_comm s 3,Int.mul_left_comm t 3,Int.mul_left_comm s 5,Int.mul_left_comm t 5,
    Int.mul_comm x d]
  omega

theorem chordBound (s t d x : Int) (ht : 0 < t) (hr : 21*t ≤ 20*s)
    (hx : 0 ≤ x) (hd : 2*x ≤ d) : 0 ≤ chordExcess s t d x := by
  rw [chordFactor]
  have h := Int.mul_nonneg (show 0 ≤ s-t by omega) hx
  have j := Int.mul_nonneg (show 0 ≤ 20*s-21*t by omega) (show 0 ≤ d by omega)
  apply Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega))
  rw [Int.mul_assoc]
  omega

theorem thresholdRound :
    4020732004397^3 * 12403444557582^2 < 10^64 ∧
    10^64 < 4020732004411^3 * 12403444557524^2 ∧
    21^2 < 2*20^2 := by decide

theorem nonnegativeSquare (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using this

theorem oneTriangle (a b c : Int) :
    2*((a+b+c)*(a+b+c)) ≤ 5*(a*a+b*b+2*(c*c)) := by
  have e := nonnegativeSquare (a-b)
  have g := nonnegativeSquare (a-(c+c))
  have h := nonnegativeSquare (b-(c+c))
  simp only [Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add,Int.mul_comm b a,
    Int.mul_comm c a,Int.mul_comm c b] at *
  omega

theorem allTriangles (a b c x y z : Int) :
    (a+b+x)*(a+b+x) + (a+c+y)*(a+c+y) + (b+c+z)*(b+c+z) ≤
    5*(a*a+b*b+c*c+x*x+y*y+z*z) := by
  have h := oneTriangle a b x
  have g := oneTriangle a c y
  have f := oneTriangle b c z
  omega

theorem trianglesTight :
    (2+2+1)^2 + (2+2+1)^2 + (2+2+1)^2 = 5*(2^2+2^2+2^2+1+1+1) := by decide

theorem scoreConstant (δsq J Q H E p : Int)
    (a : δsq ≤ 8*J) (b : Q ≤ 738*δsq - 2*H)
    (c : E ≤ 3*(δsq+22*Q)) (d : 4*1700000*p = 389688*J - 132*H) :
    E ≤ 6800000*p := by omega

theorem effectBounds :
    429*389688 + 100*132*21 < 100*1700000 ∧ 26*389688 < 10*1700000 := by decide

def D : Nat := 10^13
def lhs (C z : Nat) := C^2*z^3
def rhs (q z : Nat) := 4*q^2*10^14*D^2*(2*D-z)
def bracket (C q z : Nat) : Prop :=
    z+1 ≤ D ∧ lhs C z < rhs q z ∧ rhs q (z+1) < lhs C (z+1)

instance (C q z : Nat) : Decidable (bracket C q z) := by unfold bracket; infer_instance

theorem switchRoots :
    bracket 151573935 2 4737002246479 ∧ bracket 151573935 3 6027159895198 ∧
    bracket 151573936 2 4737002227597 ∧ bracket 151573936 3 6027159872021 := by decide

def top (z : Nat) := 2*(D-z)^2
def bot (z : Nat) := D*(2*D-z)
def negativeBox (x y : Nat) : Prop :=
    4*top x * bot y < (bot y + 2*top (y+1)) * bot (x+1)
def positiveBox (x y : Nat) : Prop :=
    (bot (y+1) + 2*top y) * bot x < 4*top (x+1) * bot (y+1)

theorem switchSigns :
    negativeBox 4737002246479 6027159895198 ∧
    positiveBox 4737002227597 6027159872021 := by
  unfold negativeBox positiveBox
  decide

theorem cubicStrict (C q a b : Nat) (ha : lhs C a < rhs q a)
    (hb : rhs q b < lhs C b) : a < b := by
  by_cases cmp : b ≤ a
  · have p : lhs C b ≤ lhs C a :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cmp 3)
    have r : rhs q a ≤ rhs q b := Nat.mul_le_mul_left _ (Nat.sub_le_sub_left cmp _)
    omega
  · omega

theorem qOneEliminated (a b n : Nat) (h : 4*a < 4*b+n) (ha : a ≤ n) :
    5*n+6*a < 8*n+4*b := by omega

theorem sixWitness :
    lhs 200000000 (2*D/5) = rhs 2 (2*D/5) ∧
    20*top (2*D/5) = 9*bot (2*D/5) ∧
    5*(8*20+4*9) = 49*20 ∧
    15*2^2 = 4*5*(5-2) ∧
    400*3 = 40*30 ∧ 4*5+12+17 = 49 ∧ 49-8*5 = 9 := by decide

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
    Alloc cap b ws (greedy cap b ws) := by
  induction ws generalizing b with
  | nil => exact .nil b
  | cons w ws ih =>
    rw [greedy]
    apply Alloc.take (Nat.min_le_left _ _) (Nat.min_le_right _ _)
    rw [show b-min cap b=b-cap by omega]
    exact ih _

theorem greedyComparison {cap t s : Nat} {ws : List Nat} (A : Alloc cap t ws s)
    (m b : Nat) (h : desc m ws) (hb : b ≤ t) : s ≤ greedy cap b ws + m*(t-b) := by
  induction A generalizing m b with
  | nil => exact Nat.zero_le _
  | @take t w ws x y hx ht _ ih =>
    rw [desc] at h
    have r := ih w (b-cap) h.2 (by omega)
    have a := Nat.mul_le_mul_right (t-b) h.1
    have e := congrArg (fun z => w*z)
      (show x + ((t-x)-(b-cap)) = min cap b + (t-b) by omega)
    simp only [Nat.mul_add] at e
    rw [greedy]
    omega

theorem greedyMaximum {cap b s : Nat} {ws : List Nat}
    (m : Nat) (h : desc m ws) (A : Alloc cap b ws s) :
    s ≤ greedy cap b ws := by
  simpa using greedyComparison A m b h (Nat.le_refl _)

theorem firstSwitch (d t : Nat) :
    (9*d+2*t ≤ 8*d+4*t ↔ d ≤ 2*t) ∧
    (9*d+2*t = 8*d+4*t ↔ d = 2*t) := by omega

def clipped (z : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => min z x + clipped z xs

def level (k : Nat) (caps : List Nat) (z : Nat) := k*z + clipped z caps

theorem clippedMonotone (caps : List Nat) (x y : Nat) (h : x ≤ y) :
    clipped x caps ≤ clipped y caps := by
  induction caps with
  | nil => exact Nat.le_refl _
  | cons c cs ih => rw [clipped,clipped]; omega

theorem levelStrict (k : Nat) (caps : List Nat) (hk : 0 < k)
    (x y : Nat) (h : x < y) : level k caps x < level k caps y := by
  exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h hk)
    (clippedMonotone caps x y (by omega))

theorem levelBracket (k : Nat) (caps : List Nat) (hk : 0 < k) (T : Nat) :
    ∃ x, level k caps x ≤ T ∧ T < level k caps (x+1) := by
  induction T with
  | zero =>
    have zero : clipped 0 caps = 0 := by
      induction caps with
      | nil => rfl
      | cons c cs ih => rw [clipped,ih]; omega
    exact ⟨0,by simp [level,zero], by unfold level; simp; omega⟩
  | succ T ih =>
    obtain ⟨x,hx,hy⟩ := ih
    by_cases h : T+1 < level k caps (x+1)
    · exact ⟨x,by omega,h⟩
    · have r := levelStrict k caps hk (x+1) (x+1+1) (by omega)
      exact ⟨x+1,by omega,by omega⟩

theorem interpolateMin (x d t c : Nat) (ht : t ≤ d) :
    min (d*x+t) (d*c) = (d-t)*min x c + t*min (x+1) c := by
  have plus : d-t+t=d := by omega
  by_cases h : c ≤ x
  · rw [Nat.min_eq_right (by have := Nat.mul_le_mul_left d h; omega),Nat.min_eq_right h,
      Nat.min_eq_right (by omega),← Nat.add_mul,plus]
  · have w := Nat.mul_le_mul_left d (show x+1 ≤ c by omega)
    rw [Nat.mul_add,Nat.mul_one] at w
    rw [Nat.min_eq_left (by omega),Nat.min_eq_left (by omega),
      Nat.min_eq_left (by omega), Nat.mul_add t, Nat.mul_one, ← Nat.add_assoc,
      ← Nat.add_mul,plus]

theorem interpolateClipped (x d t : Nat) (caps : List Nat) (ht : t ≤ d) :
    clipped (d*x+t) (caps.map fun c => d*c) =
      (d-t)*clipped x caps + t*clipped (x+1) caps := by
  induction caps with
  | nil => simp [clipped]
  | cons c cs ih =>
    simp only [List.map_cons,clipped,interpolateMin x d t c ht,ih,Nat.mul_add]
    omega

theorem interpolateLevel (x d t k : Nat) (caps : List Nat) (ht : t ≤ d) :
    level k (caps.map fun c => d*c) (d*x+t) =
      (d-t)*level k caps x + t*level k caps (x+1) := by
  unfold level
  have h : (d-t)*x+t*(x+1)=d*x+t := by
    rw [Nat.mul_add t,Nat.mul_one,← Nat.add_assoc,← Nat.add_mul,show d-t+t=d by omega]
  rw [interpolateClipped _ _ _ _ ht,← h,Nat.mul_add k,Nat.mul_add (d-t),Nat.mul_add t (k*(x+1)),
    Nat.mul_left_comm k (d-t),Nat.mul_left_comm k t]
  omega

theorem waterLevel (k T : Nat) (caps : List Nat) (hk : 0 < k) :
    ∃ d z : Nat, 0 < d ∧ ∀ y, level k (caps.map fun c => d*c) y = d*T ↔ y=z := by
  obtain ⟨x,l,u⟩ := levelBracket k caps hk T
  let a := level k caps x
  let b := level k caps (x+1)
  let d := b-a
  let t := T-a
  have ha : a ≤ T := l
  have hb : T < b := u
  have slope : a+d=b := by unfold d; omega
  have tr : a+t=T := by unfold t; omega
  have ht : t ≤ d := by omega
  have eq : level k (caps.map fun c => d*c) (d*x+t) = d*T := by
    rw [interpolateLevel _ _ _ _ _ ht]
    change (d-t)*a + t*b = d*T
    rw [← slope, ← tr,Nat.mul_add t, ← Nat.add_assoc,← Nat.add_mul,show d-t+t=d by omega,
      Nat.mul_add d,Nat.mul_comm t d]
  refine ⟨d,d*x+t,by omega,?_⟩
  intro y
  constructor
  · intro e
    have h := levelStrict k (caps.map fun c => d*c) hk
    by_cases hy : y < d*x+t
    · have := h y _ hy
      omega
    by_cases hx : d*x+t < y
    · have := h _ y hx
      omega
    omega
  · rintro rfl
    exact eq

def six {R : Type} [Mul R] (f : Nat → Nat → R) (w x y z : Nat) :=
  f x w * f y w * f z w * f y x * f z x * f z y

theorem sameCurve {R : Type} [Mul R]
    [Std.Associative (α:=R) (· * ·)] [Std.Commutative (α:=R) (· * ·)]
    (f : Nat → Nat → R)
    (ratio : ∀ w x y z, 0 < x → 0 < z → w*z=x*y → f w x = f y z)
    (d a e z : Nat) (hd : 0 < d) (ha : 0 < a) (he : 0 < e) (hz : 0 < z) :
    six f (d*d*d) (a*d*d) (a*e*d) (a*e*z) =
    six f (d*d*d) (z*d*d) (z*e*d) (z*e*a) := by
  have pa := Nat.mul_pos (Nat.mul_pos ha hd) hd
  have pd := Nat.mul_pos (Nat.mul_pos hd hd) hd
  have pz := Nat.mul_pos (Nat.mul_pos hz hd) hd
  have pe := Nat.mul_pos (Nat.mul_pos ha he) hd
  have pq := Nat.mul_pos (Nat.mul_pos hz he) hd
  unfold six
  rw [ratio (a*d*d) (d*d*d) (z*e*a) (z*e*d) pd pq (by ac_rfl),
      ratio (a*e*d) (d*d*d) (z*e*a) (z*d*d) pd pz (by ac_rfl),
      ratio (a*e*z) (d*d*d) (z*e*a) (d*d*d) pd pd (by ac_rfl),
      ratio (a*e*d) (a*d*d) (z*e*d) (z*d*d) pa pz (by ac_rfl),
      ratio (a*e*z) (a*d*d) (z*e*d) (d*d*d) pa pd (by ac_rfl),
      ratio (a*e*z) (a*e*d) (z*d*d) (d*d*d) pe pd (by ac_rfl)]
  ac_rfl

theorem sharedPrediction (a b l u z : Nat) (hz : 0 < z)
    (hi : b*u ≤ a*z) (lo : b*z ≤ a*l) : b*b*u ≤ a*a*l := by
  apply Nat.le_of_mul_le_mul_right _ hz
  calc
    _ = b*u*(b*z) := by ac_rfl
    _ ≤ a*z*(a*l) := Nat.mul_le_mul hi lo
    _ = _ := by ac_rfl

theorem balancedPrediction (l u z : Nat) (eq : z*z = l*u)
    (a b p : Nat) (hp : 0 < p) (hi : b*u ≤ a*p) (lo : b*p ≤ a*l) :
    l*u = z*z ∧ l*z = z*l ∧ b*z ≤ a*l := by
  have r := Nat.mul_le_mul_right l (sharedPrediction a b l u p hp hi lo)
  have s : (b*z)*(b*z) ≤ (a*l)*(a*l) := by
    calc
      _ = b*b*(z*z) := by ac_rfl
      _ = b*b*u*l := by rw [eq]; ac_rfl
      _ ≤ a*a*l*l := r
      _ = _ := by ac_rfl
  refine ⟨eq.symm,Nat.mul_comm _ _,?_⟩
  by_cases cmp : a*l < b*z
  · have := Nat.pow_lt_pow_left cmp (show 2 ≠ 0 by decide)
    simp only [Nat.pow_two] at this
    omega
  · omega

def h : Nat → Nat
  | 0 => 0
  | n+1 => h n + n

theorem hMonotone {a b : Nat} (cmp : a ≤ b) : h a ≤ h b := by
  induction cmp with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [h]; omega

def term (d g c D : Nat) (P : Nat → Nat) (r : Nat) :=
  g^(h d - h (d-r)) * c^(r-1) * D^(h (d-r)+(d-r)) * P (d-r)

theorem rankStep (d g c U : Nat) (P : Nat → Nat)
    (recurrence : ∀ s, U^(s+1) * P (s+1) ≤ c * g^s * P s)
    (r : Nat) (hr : 1 ≤ r) (lt : r < d) :
    term d g c U P r ≤ term d g c U P (r+1) := by
  let s := d-(r+1)
  have eq : d-r = s+1 := by unfold s; omega
  have hs := hMonotone (show s+1 ≤ d by omega)
  rw [h] at hs
  have shift : h d - h s = (h d - h (s+1)) + s := by rw [h]; omega
  have shift' : h (s+1)+(s+1) = h s+s+(s+1) := rfl
  unfold term
  rw [eq,shift',Nat.pow_add U (h s+s)]
  change _ ≤ g^(h d - h s) * c^(r+1-1) * U^(h s+s) * P s
  rw [shift,Nat.pow_add g, show r+1-1 = (r-1)+1 by omega,Nat.pow_succ c]
  calc
    _ = (g^(h d - h (s+1)) * c^(r-1) * U^(h s+s)) * (U^(s+1)*P (s+1)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (recurrence s)
    _ = _ := by ac_rfl

theorem rankOne (d g c U : Nat) (P : Nat → Nat)
    (recurrence : ∀ s, U^(s+1) * P (s+1) ≤ c * g^s * P s)
    (r : Nat) (hr : 1 ≤ r) (le : r ≤ d) :
    term d g c U P 1 ≤ term d g c U P r := by
  induction hr with
  | refl => exact Nat.le_refl _
  | step hk ih => exact Nat.le_trans (ih (by omega)) (rankStep d g c U P recurrence _ hk le)

theorem separatedSquare (d c j : Nat) (hd : 0 < d) (hj : j ≠ c) :
    2*d*c*j < d*(c*c) + d*(j*j) := by
  have a : 2*c*j < c*c+j*j := by
    by_cases cmp : c < j
    · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show c ≤ j by omega)
      have hs : 0 < u*u := Nat.mul_pos (by omega) (by omega)
      rw [hu]
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm u c,Nat.mul_assoc]
      omega
    · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show j ≤ c by omega)
      have hs : 0 < u*u := Nat.mul_pos (by omega) (by omega)
      rw [hu]
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm u j,Nat.mul_assoc]
      omega
  have := Nat.mul_lt_mul_of_pos_left a hd
  rw [Nat.mul_add] at this
  rw [show 2*d*c*j=d*(2*c*j) by ac_rfl]
  exact this

def winnerLine (d c j : Nat) :=
  c*j*(d-j) + (4*c-2*d)*(j*j/4)

theorem strictWinner (d c j : Nat) (lo : d < 2*c) (high : 3*c < 2*d)
    (even : ∃ a, c=2*a) (hj : j ≤ d) (ne : j ≠ c) :
    winnerLine d c j < winnerLine d c c := by
  have hd : 0 < d := by omega
  have q := separatedSquare d c j hd ne
  have R : c*c/4*4=c*c := by
    obtain ⟨a,rfl⟩ := even
    rw [show 2*a*(2*a)=a*a*4 by
      rw [show 4=2*2 by decide]; ac_rfl, Nat.mul_div_cancel _ (by decide : 0 < 4)]
  have floor := Nat.div_mul_le_self (j*j) 4
  have H := Nat.mul_le_mul_left (4*c-2*d) floor
  have aux (i : Nat) (hi : i ≤ d) :
      4 * winnerLine d c i + 4*c*(i*i) =
      4*c*d*i + (4*c-2*d)*(i*i/4*4) := by
    unfold winnerLine
    rw [Nat.mul_add, Nat.mul_left_comm 4 (4*c-2*d), Nat.mul_comm 4 (i*i/4),
      Nat.add_right_comm]
    have e : 4*(c*i*(d-i)) + 4*c*(i*i) = 4*c*d*i := by
      rw [show 4*(c*i*(d-i))=4*c*i*(d-i) by ac_rfl,
          show 4*c*(i*i)=4*c*i*i by ac_rfl,← Nat.mul_add,
          Nat.sub_add_cancel hi]; ac_rfl
    rw [e]
  have left := aux j hj
  have right := aux c (by omega)
  rw [R] at right
  have clear (v : Nat) : (4*c-2*d)*v + 2*d*v = 4*c*v := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  have x := clear (c*c)
  have y := clear (j*j)
  rw [show 4*c*d*j = 2*(2*d*c*j) by
    rw [show 4=2*2 by decide]; ac_rfl] at left
  rw [show 4*c*d*c = 4*(d*(c*c)) by ac_rfl] at right
  rw [Nat.mul_assoc 2 d] at x y
  omega

theorem totalWeighted (s : List Pair) (a : Int) (f : Pair → Int) :
    total s (fun p => a*f p) = a*total s f := by
  induction s with
  | nil => simp [total]
  | cons p s ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    rw [ih,Int.mul_add]

theorem totalMonotone (s : List Pair) (f g : Pair → Int) (h : ∀ p, f p ≤ g p) :
    total s f ≤ total s g := by
  induction s with
  | nil => exact Int.le_refl _
  | cons p s ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    exact Int.add_le_add (h p) ih

theorem pairCS (p q : Pair) : (4*xy p)*xy q ≤ cross p q * cross p q := by
  have h := nonnegativeSquare (p.1*q.2 - p.2*q.1)
  have r : xy p * xy q = (p.1*q.2)*(p.2*q.1) := by unfold xy; ac_rfl
  rw [Int.mul_assoc,r]
  unfold cross
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul, Int.mul_comm (p.2*q.1) (p.1*q.2)] at *
  omega

theorem finiteCS (s : List Pair) : total s xy * total s xy ≤ total s xx * total s yy := by
  have row (p : Pair) : (4*total s xy)*xy p ≤
      total s (fun q => cross p q * cross p q) := by
    rw [show (4*total s xy)*xy p = (4*xy p)*total s xy by ac_rfl, ← totalWeighted]
    exact totalMonotone _ _ _ (pairCS p)
  have inc := totalMonotone s _ _ row
  rw [totalWeighted,intensityFrob, Int.mul_comm (total s yy) (total s xx),Int.mul_assoc 4] at inc
  omega

def extrema (p : Pair) : Pair := (min p.1 p.2, max p.1 p.2)

theorem extremaPower (s : List Pair) :
    total (s.map extrema) xy = total s xy ∧
    total (s.map extrema) xx + total (s.map extrema) yy = total s xx + total s yy := by
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | cons p s ih =>
    simp only [total,List.map_cons,List.sum_cons,xx,yy,xy] at *
    by_cases h : p.1 ≤ p.2
    · rw [show extrema p = p by unfold extrema; apply Prod.ext <;> dsimp <;> omega]
      omega
    · rw [show extrema p = (p.2,p.1) by unfold extrema; apply Prod.ext <;> dsimp <;> omega]
      simp only [Int.mul_comm p.2 p.1]
      omega

theorem amplitudeIntensity (s : List Pair) :
    total s xy * total s xy ≤ total (s.map extrema) xx * (total s xx+total s yy) := by
  have h := finiteCS (s.map extrema)
  obtain ⟨same,loss⟩ := extremaPower s
  rw [same] at h
  rw [← loss, Int.mul_add]
  have := nonnegativeSquare (total (s.map extrema) xx)
  omega

theorem tailEnergy (s : List Pair) (M T u g E : Int)
    (mass : total s xx + T = M) (hg : 0 ≤ g)
    (poincare : g * (M * total s yy - total s xy * total s xy) ≤ u * E) :
    g * (T * total s yy) ≤ u * E := by
  apply Int.le_trans _ poincare
  apply Int.mul_le_mul_of_nonneg_left _ hg
  rw [← mass, Int.add_mul]
  have := finiteCS s
  omega

theorem clippedBounds (z : Nat) (caps : List Nat) :
    clipped z caps ≤ caps.length*z := by
  induction caps with
  | nil => simp [clipped]
  | cons a caps ih =>
    rw [clipped,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem levelBounds (z k T : Nat) (caps : List Nat) (h : level k caps z = T) :
    k*z ≤ T ∧ T ≤ (k+caps.length)*z := by
  have := clippedBounds z caps
  unfold level at h
  rw [Nat.add_mul]
  omega

theorem rankOneFormula (d g c U : Nat) (P : Nat → Nat) :
    term (d+1) g c U P 1 = g^d * U^(h d+d) * P d := by
  simp [term,h,show h d+d-h d=d by omega]

end NewC
