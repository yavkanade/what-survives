import Std

namespace NewF

def tot (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => tot f n + f n

theorem abel (f d : Nat → Int) (n : Nat) :
    tot (fun i => f i * d i) n - f n * tot d n =
    tot (fun i => (f i - f (i+1)) * tot d (i+1)) n := by sorry

theorem massLower (f : Nat → Int) (n : Nat)
    (pos : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ tot f n ∧ ∀ i, i < n → f i ≤ tot f n := by sorry

theorem sectorOrder (f d : Nat → Int) (n : Nat)
    (same : tot d n = 0)
    (passive : ∀ i, i < n → f (i+1) ≤ f i)
    (rectangle : ∀ i, i < n → 0 ≤ tot d (i+1)) :
    0 ≤ tot (fun i => f i * d i) n ∧
    (0 < tot (fun i => f i * d i) n ↔
      ∃ i, i < n ∧ f (i+1) < f i ∧ 0 < tot d (i+1)) := by sorry

theorem sectorCut (L M b : Int) (hL : 0 < L) (hb : 0 ≤ b) (hb' : b < M) :
    ∃ a : Int, 0 ≤ a ∧ a < L ∧
      -((M-L).natAbs : Int) ≤ 2*(b-a)-(M-L) ∧
       2*(b-a)-(M-L) ≤ ((M-L).natAbs : Int) := by sorry

theorem tangent21 (x y : Int) :
    2*y*(x-y) ≤ x*x-y*y := by sorry

def ratio22 (P Q e : Nat) (W : Nat → Nat) (N : Nat) : Prop :=
  ∀ i, i < N →
    W (i+1)*((P+Q)*(i+1)) = W i * ((2*Q)*(i+1)+e)

theorem adj22 {P Q e N : Nat} {W : Nat → Nat} (g : Q < P)
    (r : ratio22 P Q e W N) (pos : ∀ i, i < N → 0 < W i)
    (i : Nat) (hi : i < N) :
    (W i ≤ W (i+1) ↔ (P-Q)*(i+1) ≤ e) ∧
    (W (i+1) ≤ W i ↔ e ≤ (P-Q)*(i+1)) := by sorry

theorem peak22 {P Q e N : Nat} {W : Nat → Nat} (g : Q < P)
    (r : ratio22 P Q e W N) (pos : ∀ i, i < N → 0 < W i)
    (k : Nat) (hk : k ≤ N) (lo : (P-Q)*k ≤ e) (hi : e ≤ (P-Q)*(k+1)) :
    ∀ i, i ≤ N → W i ≤ W k := by sorry

theorem split22 {P Q j i s N : Nat} {W : Nat → Nat} (g : Q < P)
    (split : P*(i+1)+s = Q*(j+1))
    (r : ratio22 P Q (j*Q-(Q*i+s)) W N)
    (pos : ∀ t, t < N → 0 < W t) (hi : i < N) :
    W i = W (i+1) ∧ ∀ k, k ≤ N → W k ≤ W i := by sorry

def cost23 (A B H v : Int) := A*(v*v) + B*((v+H)*(v+H))

theorem sqNonneg (x : Int) : 0 ≤ x*x := by sorry

theorem square23 (A B H v : Int) :
    (A+B)*cost23 A B H v = A*B*(H*H) +
    ((A+B)*v+B*H)*((A+B)*v+B*H) := by sorry

theorem optimum23 (A B H v : Int) :
    A*B*(H*H) ≤ (A+B)*cost23 A B H v ∧
    ((A+B)*cost23 A B H v = A*B*(H*H) ↔ (A+B)*v = -(B*H)) := by sorry

theorem attain23 (A B h : Int) :
    let H := (A+B)*h
    let v := -(B*h)
    (A+B)*cost23 A B H v = A*B*(H*H) ∧
    (A+B)*(cost23 A B H (-H) - cost23 A B H v) = A*A*(H*H) := by sorry

structure SumRule (ι : Type) where
  S : (ι → Int) → Int
  add : ∀ f g, S (fun i => f i + g i) = S f + S g
  sub : ∀ f g, S (fun i => f i - g i) = S f - S g
  scale : ∀ a f, S (fun i => a * f i) = a * S f
  pos : ∀ f, (∀ i, 0 ≤ f i) → 0 ≤ S f

def count (n : Nat) : SumRule Nat where
  S f := tot f n
  add f g := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [tot,ih]; omega
  sub f g := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [tot,ih]; omega
  scale a f := by
    induction n with
    | zero => simp [tot]
    | succ n ih => simp only [tot,ih,Int.mul_add]
  pos f h := (massLower f n (fun i _ => h i)).1

variable {ι κ : Type}

def tensor (P : SumRule ι) (Q : SumRule κ) : SumRule (ι × κ) where
  S f := P.S (fun i => Q.S (fun j => f (i,j)))
  add f g := by simp only [P.add,Q.add]
  sub f g := by simp only [P.sub,Q.sub]
  scale a f := by simp only [P.scale,Q.scale]
  pos f h := P.pos _ (fun i => Q.pos _ (fun j => h (i,j)))

def norm2 (P : SumRule ι) (x : ι → Int) := P.S (fun i => x i * x i)
def dot (P : SumRule ι) (x y : ι → Int) := P.S (fun i => x i * y i)

theorem lagrange (a b c d : Int) :
    (a*d-b*c)*(a*d-b*c) = (a*a)*(d*d)+(b*b)*(c*c)-((a*b)*(c*d)+(a*b)*(c*d)) := by sorry

theorem cs (P : SumRule ι) (x y : ι → Int) :
    dot P x y * dot P x y ≤ norm2 P x * norm2 P y := by sorry

theorem monotone (P : SumRule ι) (f g : ι → Int) (h : ∀ i, f i ≤ g i) :
    P.S f ≤ P.S g := by sorry

theorem exchange (m n : Nat) (A : Nat × Nat → Int) :
    (count m).S (fun i => (count n).S (fun j => A (i,j))) =
    (count n).S (fun j => (count m).S (fun i => A (i,j))) := by sorry

abbrev Mat := Nat × Nat → Int
def frob (n : Nat) (A : Mat) := norm2 (tensor (count n) (count n)) A
def mulM (n : Nat) (A B : Mat) (p : Nat × Nat) :=
  dot (count n) (fun i => A (p.1,i)) (fun i => B (i,p.2))

theorem contraction (n : Nat) (A B : Mat) :
    frob n (mulM n A B) ≤ frob n A * frob n B := by sorry

def chain (n : Nat) (A : Mat) : List Mat → Mat
  | [] => A
  | B::bs => mulM n A (chain n B bs)
def product2 (n : Nat) : List Mat → Int
  | [] => 1
  | A::bs => frob n A * product2 n bs

theorem path24 (n : Nat) (A : Mat) (bs : List Mat) :
    frob n (chain n A bs) ≤ product2 n (A::bs) := by sorry

def cycle (n : Nat) (A : Mat) (bs : List Mat) (Z : Mat) : Int :=
  dot (tensor (count n) (count n)) (chain n A bs) (fun p => Z (p.2,p.1))

theorem cycle24 (n : Nat) (A : Mat) (bs : List Mat) (Z : Mat) :
    cycle n A bs Z * cycle n A bs Z ≤ product2 n (A::bs) * frob n Z := by sorry

theorem grouped25 (P : SumRule ι) (x y : ι → Int) (d : Int)
    (hd : 0 < d) (cap : norm2 P y ≤ d) :
    d - norm2 P x ≤ 2*(d-dot P x y) := by sorry

theorem minority25 (n : Nat) (a b : Nat → Int)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    let r := fun i => min (a i) (b i)
    tot r n * tot r n ≤ (n:Int)*tot (fun i => a i * b i) n := by sorry

def choose : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => choose n k + choose n (k+1)

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

theorem factPos (n : Nat) : 0 < fact n := by sorry

theorem above (n k : Nat) (h : n < k) : choose n k = 0 := by sorry

theorem diag (n : Nat) : choose n n = 1 := by sorry

theorem factChoose (n k : Nat) (h : k ≤ n) :
    choose n k * (fact k * fact (n-k)) = fact n := by sorry

theorem nested (d t i : Nat) :
    choose (d+i) d * choose (d+t) (d+i) = choose (d+t) d * choose t i := by sorry

def alt (d t : Nat) : Nat → Int
  | 0 => choose (d+t+1) d
  | i+1 => alt d t i + (-1:Int)^(i+1) *
      ((choose (d+(i+1)) d : Int) * choose (d+t+1) (d+(i+1)))

theorem alternating (d t c : Nat) :
    alt d t c = (-1:Int)^c * (choose (d+t+1) d : Int) * choose t c := by sorry

theorem gapWeights (d t c : Nat) (even : c % 2 = 0) :
    alt d t c = (choose (d+t+1) d : Int) * choose t c ∧
    (t < c → alt d t c = 0) := by sorry

def sectors : Nat → Nat
  | 0 => 0
  | n+1 => sectors n + (2*n+1)

theorem fullRings (n : Nat) : sectors n = n*n := by sorry

theorem finalRing (n K : Nat) (lo : (n+1)*(n+1) ≤ K) (hi : K < (n+2)*(n+2)) :
    let last := K - n*n
    sectors n + last = K ∧ 2*n+1 ≤ last ∧ last < 4*(n+1) := by sorry

def kept (d : Int) (x : Int) : Int := if d ≤ 2*x then 1 else 0

theorem cutoff (d x : Int) (h : 0 ≤ x) (l : x ≤ d) :
    (d*d)*kept d x ≤ d*x + 2*(x*(d-x)) := by sorry

theorem rank27 (P : SumRule ι) (x : ι → Int) (d : Int)
    (h : ∀ i, 0 ≤ x i) (u : ∀ i, x i ≤ d) :
    (d*d)*P.S (fun i => kept d (x i)) ≤
    d*P.S x + 2*P.S (fun i => x i * (d-x i)) := by sorry

theorem pearsonPoint (q g z d u : Int)
    (hq : g ≤ q) (hg : 0 ≤ g) (hd : 0 < d) (hhalf : 2*u ≤ d)
    (lo : -(u*g) ≤ d*z) (hi : d*z ≤ u*g) :
    g ≤ 2*(q-z) ∧
    d*d*((q+z-(q-z))*(q+z-(q-z))) ≤ 8*(u*u*g)*(q-z) := by sorry

theorem pearson28 (P : SumRule ι) (q g z r : ι → Int) (d u c : Int)
    (hq : ∀ i, g i ≤ q i) (hg : ∀ i, 0 ≤ g i)
    (hd : 0 < d) (hhalf : 2*u ≤ d) (hc : 0 ≤ c)
    (lo : ∀ i, -(u*g i) ≤ d*z i) (hi : ∀ i, d*z i ≤ u*g i)
    (den : ∀ i, 0 < q i-z i)
    (hr : ∀ i, r i*(q i-z i) =
      c*((q i+z i-(q i-z i))*(q i+z i-(q i-z i)))) :
    (d*d)*P.S r ≤ (c*(8*(u*u)))*P.S g := by sorry

inductive Dir where
  | i | j | k
abbrev Word := List (Dir × Bool)
structure Quaternion where
  a : Int
  b : Int
  c : Int
  d : Int

def step (u : Quaternion) (v : Dir × Bool) : Quaternion :=
  let e : Int := if v.2 then 2 else -2
  match v.1 with
  | .i => ⟨u.a-e*u.b,u.b+e*u.a,u.c+e*u.d,u.d-e*u.c⟩
  | .j => ⟨u.a-e*u.c,u.b-e*u.d,u.c+e*u.a,u.d+e*u.b⟩
  | .k => ⟨u.a-e*u.d,u.b+e*u.c,u.c-e*u.b,u.d+e*u.a⟩

def normQ (u : Quaternion) := u.a*u.a+u.b*u.b+u.c*u.c+u.d*u.d
def quat : Word → Quaternion
  | [] => ⟨1,0,0,0⟩
  | v::vs => step (quat vs) v

theorem pair29 (x y : Int) : (x-2*y)*(x-2*y)+(y+2*x)*(y+2*x) = 5*(x*x+y*y) := by sorry

theorem stepNorm (u : Quaternion) (v : Dir × Bool) : normQ (step u v) = 5*normQ u := by sorry

theorem wordNorm (w : Word) : normQ (quat w) = 5^w.length := by sorry

theorem oddNonsquare (x : Int) (n : Nat) (h : n % 2 = 1) : x*x ≠ 5^n := by sorry

theorem divSq (q x : Int) (div : q ∣ x) (hx : x ≠ 0) : q*q ≤ x*x := by sorry

def trivialWord (q : Int) (w : Word) :=
  q ∣ (quat w).b ∧ q ∣ (quat w).c ∧ q ∣ (quat w).d

theorem oddRelation (q : Int) (w : Word) (h : w.length % 2 = 1) (ret : trivialWord q w) :
    q*q ≤ (5:Int)^w.length := by sorry

theorem sameSign (q : Int) (w : Word) (short : (5:Int)^w.length < q*q)
    (ret : trivialWord q w) : (-1:Int)^w.length = 1 := by sorry

def stars (d k : Nat) := choose (d+k) d
def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m+1 => sumN f m + f m

theorem starZero (d : Nat) : stars d 0 = 1 := by sorry

theorem starLeft (k : Nat) : stars 0 k = 1 := by sorry

theorem pascal (d k : Nat) :
    stars (d+1) (k+1) = stars d (k+1) + stars (d+1) k := by sorry

theorem hockey (h m : Nat) : sumN (stars h) (m+1) = stars (h+1) m := by sorry

theorem sumShift (f : Nat → Nat) (k : Nat) : sumN f (k+1) =
    f 0 + sumN (fun j => f (j+1)) k := by sorry

theorem sumAdd (f g : Nat → Nat) (k : Nat) :
    sumN (fun j => f j + g j) k = sumN f k + sumN g k := by sorry

def convolution (a h m : Nat) :=
  sumN (fun j => stars h j * stars a (m-j)) (m+1)

theorem convZero (a m : Nat) : convolution a 0 m = stars (a+1) m := by sorry

theorem convStep (a h m : Nat) :
    convolution a (h+1) (m+1) = convolution a h (m+1) + convolution a (h+1) m := by sorry

theorem vandermonde (a h m : Nat) : convolution a h m = stars (h+1+a) m := by sorry

theorem totalMass30 (a h m : Nat) :
    stars (h+1) a * convolution a h m = stars (h+1) (a+m) * stars a m := by sorry

theorem ordered30 (a m j : Nat) (h : j < m) :
    stars a (m-(j+1)) ≤ stars a (m-j) := by sorry

def den26 (m p q : Int) := p*(4*m*q-p)
def num26 (m p q y d : Int) := den26 m p q * (y*y) + (2*q*d-p*y)*(2*q*d-p*y)
def core26 (m p q y d : Int) := p*y*(m*y-d)+q*d*d

theorem clear26 (m p q y d : Int) :
    num26 m p q y d = 4*q*core26 m p q y d := by sorry

theorem invariant26 (m p q y d z e : Int)
    (deriv : q*(d-e) = p*y) (recStep : m*(z-y) = e) :
    num26 m p q z e = num26 m p q y d := by sorry

theorem under26 {m p q M y d : Int}
    (hp : 0 < p) (hm : p < 4*m*q) (h : num26 m p q y d < den26 m p q*M) :
    y*y < M := by sorry

theorem next26 {m p q M y d : Int}
    (hp : 0 < p) (hq : 0 < q) (hm : p < 4*m*q)
    (h : num26 m p q y d < den26 m p q*M) :
    num26 (m+1) p q y d < den26 (m+1) p q*M := by sorry

theorem laguerreTail26 (p q M : Int) (y d : Nat → Int) (m n : Nat)
    (hp : 0 < p) (hq : 0 < q) (hm : p < 4*(m:Int)*q)
    (start : num26 m p q (y m) (d m) < den26 m p q*M)
    (deriv : ∀ i, m ≤ i → i < n → q*(d i-d (i+1)) = p*y i)
    (recur : ∀ i, m ≤ i → i < n → ((i:Int)+1)*(y (i+1)-y i) = d (i+1))
    (le : m ≤ n) : y n * y n < M := by sorry

end NewF
