import Std

namespace NewD

variable {I X V : Type}
def agree (f : I → X → V) (x : X) := ∀ i j : I, f i x = f j x
def shift (rule : (X → Prop) → X → V → V) (f : I → X → V) : I → X → V :=
  fun i x => rule (agree f) x (f i x)

theorem agreeShift (f : I → X → V) (rule back : (X → Prop) → X → V → V)
    (inv : ∀ A x t, back A x (rule A x t) = t) :
    agree (shift rule f) = agree f := by sorry

theorem commonConverter (f : I → X → V) (rule back : (X → Prop) → X → V → V)
    (inv : ∀ A x t, back A x (rule A x t) = t)
    (fix : ∀ (A : X → Prop) x, A x → ∀ t, rule A x t = t) :
    shift back (shift rule f) = f ∧
    (∀ x, agree f x → ∀ i, shift rule f i x = f i x) ∧
    ((∃ i j, f i ≠ f j) ↔ ∃ i j, shift rule f i ≠ shift rule f j) := by sorry

theorem repeatedMass (q l m : Nat) :
    (q^l)^(m+1) = q^l * q^(l*m) := by sorry

theorem repeatedRegret (k r q l m : Nat) (hk : k ≤ r) (hq : 0 < q) :
    r * ((q^l)^(m+1)) -
       (r * ((q^l)^(m+1) - q^l) + k * q^l) = (r-k)*q^l := by sorry

structure PairMass where
  base : Nat
  hi : Nat
  lo : Nat

def totalPair (g : PairMass → Nat) (xs : List PairMass) := (xs.map g).sum

theorem pairMonotone (xs : List PairMass) (f g : PairMass → Nat)
    (h : ∀ x, f x ≤ g x) : totalPair f xs ≤ totalPair g xs := by sorry

def force (r : PairMass → Bool) (x : PairMass) := if r x then x.hi else x.lo
def ternary (r : PairMass → Option Bool) (x : PairMass) :=
  match r x with
  | none => x.base
  | some true => x.hi
  | some false => x.lo

theorem reviewerOptima (xs : List PairMass) :
    let u := totalPair (fun x => max x.hi x.lo) xs
    let s := totalPair (fun x => max x.base (max x.hi x.lo)) xs
    let o := totalPair (fun x => x.hi+x.lo) xs
    (∃ r, totalPair (force r) xs = u) ∧
    (∀ r, totalPair (force r) xs ≤ u) ∧
    (∃ r, totalPair (ternary r) xs = s) ∧
    (∀ r, totalPair (ternary r) xs ≤ s) ∧
    o = u + totalPair (fun x => min x.hi x.lo) xs := by sorry

theorem strongReversal (s d : I → Int) (n p : Int) (hn : 0 < n)
    (hp : 0 ≤ p) (hle : p ≤ n) (hd : ∀ i, 0 < d i) :
    (∀ i, 0 < (n-p)*s i + p*d i) ↔
    (∀ i, s i ≤ 0 → n*(-s i) < p*(d i - s i)) := by sorry

def flip (a : Bool) (x : Int) := if a then x else -x
def mag (x : Int) := max x (-x)
def third (M R : Int) (a b c : Bool) :=
  flip b (flip a M + flip c M + flip a (flip c R))

def cont (M R : Int) (a : Bool) := max (mag M) (mag (M + flip a R))

theorem branch (M R : Int) (a b : Bool) :
    mag (third M R a b true) + mag (third M R a b false) = 2*cont M R a := by sorry

theorem sameTwo (M R : Int) (a c : Bool) :
    mag (third M R a true c) + mag (third M R a false c)
    = 2 * mag (third M R a true c) := by sorry

theorem rangeThree (M R : Int) (a : Bool) :
    cont M R a ≤ 3 * cont M R (!a) ∧ 0 ≤ cont M R a := by sorry

def four (u v x y : Int) := max u x + max u y + max v x + max v y

theorem fourBound (u v x y : Int)
    (hu : u ≤ 3*v) (hv : v ≤ 3*u) (hx : x ≤ 3*y) (hy : y ≤ 3*x) :
    2 * four u v x y ≤ 5 * max (u+v) (x+y) := by sorry

def optFixed (M R S : Int) :=
  4 * max (cont M R true + cont M R false) (cont M S true + cont M S false)
def optAdaptive (M R S : Int) :=
  2 * four (cont M R true) (cont M R false) (cont M S true) (cont M S false)

theorem fiveFourths (M R S : Int) :
    4 * optAdaptive M R S ≤ 5 * optFixed M R S := by sorry

def rowPay (M R _S : Int) (a b : Bool) :=
  mag (third M R a b true) + mag (third M R a b false)
def payoff (M R S : Int) (a : Bool) (other : Bool) (lastA : Bool → Bool) : Int :=
  if other then
    (if lastA true then rowPay M R S a true else rowPay M S R true a) +
    (if lastA false then rowPay M R S a false else rowPay M S R false a)
  else
    (if lastA true then 0 else 2 * mag (third M R a true true)) +
    (if lastA false then 0 else 2 * mag (third M R a true false))

def policy (M R S : Int) (second : Bool → Bool) (last : Bool → Bool → Bool) :=
  payoff M R S true (second true) (last true) + payoff M R S false (second false) (last false)

def best (M R S : Int) (a b : Bool) := decide (cont M S b ≤ cont M R a)
def bestRow (M R S : Int) (a : Bool) :=
  2 * (max (cont M R a) (cont M S true) + max (cont M R a) (cont M S false))

theorem optimalRow (M R S : Int) (a o : Bool) (k : Bool → Bool) :
    payoff M R S a o k ≤ bestRow M R S a ∧
    payoff M R S a true (best M R S a) = bestRow M R S a := by sorry

theorem optimalPolicy (M R S : Int) (j : Bool → Bool) (k : Bool → Bool → Bool) :
    policy M R S j k ≤ optAdaptive M R S ∧
    policy M R S (fun _ => true) (best M R S) = optAdaptive M R S := by sorry

theorem swapCoins (M R S : Int) :
    optAdaptive M R S = optAdaptive M S R ∧ optFixed M R S = optFixed M S R := by sorry

theorem fixedChoices (M R S : Int) :
    optFixed M R S = max (policy M R S (fun _ => true) (fun _ _ => true))
                    (policy M R S (fun _ => true) (fun _ _ => false)) ∧
    0 ≤ optFixed M R S := by sorry

def plusGrid : List (List Nat) := [[9,0,15],[0,64,0],[15,0,25]]
def minusGrid : List (List Nat) := [[0,24,0],[24,0,40],[0,40,0]]
def face (a : Bool) (i : Nat) := if a then i else 4-i
def prob3 (law : List (List Nat)) (a b c : Bool) :=
  ((List.range 3).map fun i =>
    ((List.range 3).map fun j =>
       (law[i]?.getD [])[j]?.getD 0 * face a (i+1) * face b (j+1) * face c (i+1)).sum).sum

set_option maxHeartbeats 800000 in
theorem gridWitness :
    plusGrid.map List.sum = [24,64,40] ∧ minusGrid.map List.sum = [24,64,40] ∧
    (∀ i j : Fin 3, (plusGrid[i.val]?.getD [])[j.val]? = (plusGrid[j.val]?.getD [])[i.val]? ∧
      (minusGrid[i.val]?.getD [])[j.val]? = (minusGrid[j.val]?.getD [])[i.val]?) ∧
    (∀ a b c : Bool, (prob3 plusGrid a b c : Int) - prob3 minusGrid a b c =
        8 * third 1 2 a b c) ∧
    optFixed 1 2 2 = 16 ∧ optAdaptive 1 2 2 = 20 ∧
    policy 1 2 2 (fun _ => true) (fun a b => a || !b) = 20 ∧
    8*16*128 = 2*128*4^3 ∧ 8*20*512 = 5*2*128*4^3 ∧
    (8*20-8*16)*1024 = 4*128*4^3 := by sorry

structure Atom where
  x : Int
  y : Int
  wt : Int

def integral (xs : List Atom) (f : Int → Int → Int) :=
  (xs.map fun z => z.wt * f z.x z.y).sum

def sameMargins (xs : List Atom) :=
  (∀ g : Int → Int, integral xs (fun x _ => g x) = 0) ∧
  (∀ g : Int → Int, integral xs (fun _ y => g y) = 0)

def leaf3 (d : Int) (a b c : Bool) (x y : Int) :=
  (d+flip a x)*(d+flip b y)*(d+flip c x)

theorem leafExpansion (d x y : Int) (a b c : Bool) :
    leaf3 d a b c x y =
      (d+flip a x)*d*(d+flip c x) + d*flip b y*d +
      third (d*x*y) (x*x*y) a b c := by sorry

theorem splitIntegral (xs : List Atom) (f g : Int → Int → Int) :
    integral xs (fun x y => f x y + g x y) = integral xs f + integral xs g := by sorry

theorem flipIntegral (xs : List Atom) (a : Bool) (f : Int → Int → Int) :
    integral xs (fun x y => flip a (f x y)) = flip a (integral xs f) := by sorry

theorem momentFormula (xs : List Atom) (m : sameMargins xs) (d : Int) (a b c : Bool) :
    integral xs (leaf3 d a b c) =
    third (integral xs (fun x y => d*x*y)) (integral xs (fun x y => x*x*y)) a b c := by sorry

theorem pureLeaf (xs : List Atom) (m : sameMargins xs) (d : Int) (a b c : Bool) :
    integral xs (fun x _ => (d+flip a x)*(d+flip b x)*(d+flip c x))=0 ∧
    integral xs (fun _ y => (d+flip a y)*(d+flip b y)*(d+flip c y))=0 := by sorry

def Qwengold : Nat := 1925541008579917514850904074016793846757435488338545923211009464482309376782127878056887035033157583496739275845944929304509784330829248616960910076509059678474365160035748426963114
def Qwenhandoff : Nat := 3554701497405218911638968066791350247813785411163035931920709870501669999534464268299832619148693076497126582572984354275607391769750602085487736951832944929167481668346566323953078
def Qwencached : Nat := 1998633159074654891270905399209104034379096544821672481932326254218514761496328709010509450047764535276380800718012249312958953999642393516052190205691258338299791760447165884226998
def Qwenfresh : Nat := 1933775151144569882843984111368487503907504122614989615680498013992095205438225067653713982967705048534874663922491148304316745245924848219457312418588168433229279960342168944205233
def Phigold : Nat := 1925541008579917514850904074016793846757435488338545923211009464482309376782127878056887035033157583496739275845944929304509784330829248616960910076509059678474365160035748426963114
def Phihandoff : Nat := 1933670345144583240307725179761752728726518749292561573992493624314115061164105703403981839798890731749720618453931674032152024333419915186328069214617055781665699708133701525919147
def Phicached : Nat := 1933281294422874403945393535600455939854333116632465940350708115184924482112955262780845436806100654613819766518894783551391523733068576493006397701292072386202489523536361317160107
def Phifresh : Nat := 1933265879007962450383201191888088436939750133945156438697956052129659631841509340727428357542445444859938470970777603407410022509946095528278341740156869806189105183316655750370962
def hit (g x : Nat) : Bool := if g%8 = 7 then (x%8 == 3 || x%8 == 4) else x%8 == g%8
def marked (g x : Nat) := if hit g x then 1 else if x%8 = 6 then 1000000 else 1000
def counts : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, g, x => marked g x + counts n (g/8) (x/8)

def cross : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | n+1, g, x, y =>
      (if hit g x then (if hit g y then 0 else 1000)
       else (if hit g y then 1 else 0)) + cross n (g/8) (x/8) (y/8)

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2400000 in
theorem chartReplay :
    counts 200 Qwengold Qwenhandoff = 187004009 ∧
    counts 200 Qwengold Qwencached = 148010042 ∧
    counts 200 Qwengold Qwenfresh = 114020066 ∧
    counts 200 Phigold Phihandoff = 92060048 ∧
    counts 200 Phigold Phicached = 40074086 ∧
    counts 200 Phigold Phifresh = 23076101 ∧
    cross 200 Qwengold Qwencached Qwenfresh = 19043 ∧
    cross 200 Phigold Phicached Phifresh = 22037 := by sorry

theorem penalty (p d : Nat) :
    (42*d + 20*p < 66*d + 10*p ↔ 5*p < 12*d) ∧
    (86*d + 76*p < 101*d + 74*p ↔ 2*p < 15*d) ∧
    (42*d + 20*p = 66*d + 10*p ↔ 5*p = 12*d) ∧
    (86*d + 76*p = 101*d + 74*p ↔ 2*p = 15*d) := by sorry

theorem repairing (p d : Nat) :
    (1759*(d-p) ≤ 19*87*p ↔ 1759*d ≤ 3412*p) := by sorry

theorem pairSlack (a b : Nat) (h : b ≤ a) :
    2*(a+b)+2*a = max (4*a) (3*(a+b)) + min (a-b) (2*b) ∧
    min (a-b) b ≤ min (a-b) (2*b) ∧
    (min (a-b) (2*b) = 0 ↔ a = b ∨ b = 0) := by sorry

theorem allFull {A : Type} (a b c x y z u v w : A)
    (ha : a ≠ x) (hb : b ≠ y) (_hc : c ≠ z)
    (first : (u=x ∧ v=b) ∨ (u=x ∧ w=c) ∨ (v=b ∧ w=c))
    (second : (u=a ∧ v=y) ∨ (u=a ∧ w=c) ∨ (v=y ∧ w=c))
    (thirdMatch : (u=a ∧ v=b) ∨ (u=a ∧ w=z) ∨ (v=b ∧ w=z)) :
    u=a ∧ v=b ∧ w=c := by sorry

theorem weights (n a b c ab ac bc t : Nat)
    (r1 : a+ab+ac+t=n) (r2 : b+ab+bc+t=n) (r3 : c+ac+bc+t=n)
    (h1 : 2*(ab+t)=n) (h2 : 2*(ac+t)=n) (h3 : 2*(bc+t)=n) :
    2*t ≤ n ∧ a=t ∧ b=t ∧ c=t ∧ ab=ac ∧ ac=bc := by sorry

theorem clipped (n t r q α L : Int) (ht : t ≤ r)
    (hr : mag (2*r-n) ≤ α+2*L) (hq : mag (t-3*(n-q)) ≤ L) (ha : 0 ≤ α) :
    mag (2*t-min n (6*(n-q))) ≤ α+2*L := by sorry

theorem stableRow (s x y t α B L : Int)
    (hs : mag s ≤ L) (hx : 2*mag x ≤ α+2*L)
    (hy : 2*mag y ≤ α+2*L) (ht : 2*mag t ≤ α+2*L) (hl : L ≤ 2*B) (hneg : -L ≤ t)
    (hclip : t ≤ L ∨ (t ≤ x ∧ t ≤ y)) :
    mag (s-x-y+t)+mag (x-t)+mag (y-t)+mag t ≤ 3*α+9*L ∧
    mag (s-x-y+t)+mag (x-t)+mag (y-t)+mag t + L ≤ 3*α+20*B := by sorry

theorem stableFromClipping (s x y t q m α B L : Int)
    (hs : mag (s-2*m) ≤ L) (hx : 2*mag (x-m) ≤ α+2*L)
    (hy : 2*mag (y-m) ≤ α+2*L) (hl : L ≤ 2*B)
    (htx : t ≤ x) (hty : t ≤ y)
    (hq : mag (t-3*(2*m-q)) ≤ L) (ha : 0 ≤ α) :
    let r := min m (3*(2*m-q))
    mag ((s-x-y+t)-r) + mag ((x-t)-(m-r)) + mag ((y-t)-(m-r)) + mag (t-r) + L
      ≤ 3*α+20*B := by sorry

theorem candidateOrder (a b n : Int) (ha : 0<a) (hb : 0<b)
    (hna : a<n) (hnb : b<n) :
    let hh := (n+a)*(n+b)
    let hl := (n+a)*(n-b)
    let lh := (n-a)*(n+b)
    let ll := (n-a)*(n-b)
    ll < hl ∧ ll < lh ∧ hl < hh ∧ lh < hh ∧ (hl = lh ↔ a = b) := by sorry

theorem rayEquation (a b t : Int) (hab : a ≠ b) :
    a*(t*t+b*b) = b*(t*t+a*a) ↔ t*t=a*b := by sorry

theorem uniqueRay (a b t u : Int) (hab : a ≠ b) (ht : 0<t) (hu : 0<u)
    (x : a*(t*t+b*b)=b*(t*t+a*a)) (y : a*(u*u+b*b)=b*(u*u+a*a)) : t=u := by sorry

def norm3 (x y z : Int) := x*x+y*y+z*z

theorem nonnegativeSquare (x : Int) : 0 ≤ x*x := by sorry

theorem diskGap (x y z : Int) :
    norm3 x y z * norm3 x y z =
    (2*x*y)*(2*x*y) + (2*x*z)*(2*x*z) + (x*x-y*y-z*z)*(x*x-y*y-z*z) := by sorry

theorem disk (x y z : Int) :
    (2*x*y)*(2*x*y) + (2*x*z)*(2*x*z) ≤ norm3 x y z * norm3 x y z ∧
    ((2*x*y)*(2*x*y) + (2*x*z)*(2*x*z) = norm3 x y z * norm3 x y z ↔
      x*x=y*y+z*z) := by sorry

theorem diskAttained (x w v : Int) (h : x*x=w*w+v*v) :
    x*(2*x*w) = w*norm3 x w v ∧ x*(2*x*v) = v*norm3 x w v ∧
    w*(2*x*w) + v*(2*x*v) = x*norm3 x w v := by sorry

theorem cauchy (w v a b : Int) :
    (w*a+v*b)*(w*a+v*b) ≤ (w*w+v*v)*(a*a+b*b) := by sorry

def comb : Nat → Nat → Nat
  | 0,_ => 1
  | _+1,0 => 1
  | d+1,j+1 => comb d (j+1)+comb (d+1) j

def factorial : Nat → Nat
  | 0 => 1
  | j+1 => (j+1)*factorial j

theorem factSucc (n : Nat) : factorial (n+1)=(n+1)*factorial n := by sorry

theorem factPos (n : Nat) : 0 < factorial n := by sorry

theorem combFact (d j : Nat) :
    comb d j * (factorial d * factorial j) = factorial (d+j) := by sorry

theorem stopRatio (d j : Nat) :
    (j+1)*comb d (j+1) = (j+d+1)*comb d j := by sorry

def series (d u v : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => v * series d u v k + comb d (k+1) * u^(k+1)

def attenuated (d u v : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => v * attenuated d u v k + comb d k * u^(k+1)

theorem seriesShift (d u v k : Nat) :
    attenuated d u v (k+1) = u * series d u v k := by sorry

def symm : List Nat → Nat → Nat
  | _, 0 => 1
  | [], _+1 => 0
  | x::xs, k+1 => symm xs (k+1)+x*symm xs k

theorem pairExpansion (a b k : Nat) (xs : List Nat) :
    symm (a::b::xs) (k+2) =
      symm xs (k+2) + (a+b)*symm xs (k+1) + a*b*symm xs k := by sorry

def sqMass (xs : List Nat) := (xs.map fun x => x*x).sum

theorem symmetricPerm {xs ys : List Nat} (h : xs.Perm ys) :
    xs.sum = ys.sum ∧ sqMass xs = sqMass ys ∧ ∀ k, symm xs k = symm ys k := by sorry

theorem oneSide (xs : List Nat) (u : Nat) :
    ((∀ i ∈ xs, i ≤ u) → xs.sum ≤ xs.length*u ∧
      (xs.sum = xs.length*u → ∀ i ∈ xs, i = u)) ∧
    ((∀ i ∈ xs, u ≤ i) → xs.length*u ≤ xs.sum ∧
      (xs.sum = xs.length*u → ∀ i ∈ xs, i = u)) := by sorry

theorem transfer (a b : Nat) (xs : List Nat) (h : a < b) (k : Nat) :
    sqMass ((a+1)::b::xs) < sqMass (a::(b+1)::xs) ∧
    symm (a::(b+1)::xs) k ≤ symm ((a+1)::b::xs) k := by sorry

theorem equalMassMaximum (u k : Nat) (xs : List Nat) (avg : xs.sum=xs.length*u) :
    symm xs k ≤ symm (List.replicate xs.length u) k := by sorry

def fall : Nat → Nat → Nat
  | _,0 => 1
  | 0,_+1 => 0
  | m+1,k+1 => (m+1)*fall m k

theorem fallStep (m k : Nat) : fall m (k+1)+k*fall m k = m * fall m k := by sorry

theorem collisionFormula (m u k : Nat) :
    factorial k * symm (List.replicate m u) k = fall m k * u^k := by sorry

theorem collisionMaximum (xs : List Nat) (u k : Nat) (avg : xs.sum = xs.length*u) :
    factorial k * symm xs k ≤ fall xs.length k * u^k := by sorry

theorem elevenExample : fall 11 3 * 121 = 90 * (11^3) ∧
    (2*11^3 - fall 11 3)*121 = 76*(2*11^3) := by sorry

def cellTotal (xs : List I) (f : I → Nat) := (xs.map f).sum

theorem availability (xs : List I) (F G : I → Nat) (a b n : Nat)
    (_ha : 0<a) (hb : a≤b) (hf : cellTotal xs F = n) (hg : cellTotal xs G = n) :
    (∃ T : I → Nat, cellTotal xs T = a*n ∧
      ∀ i, b*G i = (b-a)*F i + T i) ↔
    (∀ i, G i < F i → b*(F i - G i) ≤ a*F i) := by sorry

theorem uniqueRecovery (a b : Nat) (F G T U : I → Nat)
    (ht : ∀ i, b*G i = (b-a)*F i + T i)
    (hu : ∀ i, b*G i = (b-a)*F i + U i) : T=U := by sorry

def compatible (a n v x : Nat) := a*v ≤ x ∧ x ≤ a*n ∧ x ≤ n*v

theorem visibility (a n H L : Nat) (_ha : 0<a) (han : a ≤ n) (hle : H ≤ n)
    (h : L < H) (z : Int) :
    (∃ x y, compatible a n H x ∧ compatible a n L y ∧ z = (x:Int)-y) ↔
    ((a*H:Nat):Int) - min (a*n) (n*L) ≤ z ∧ z ≤
    ((min (a*n) (n*H):Nat):Int) - a*L := by sorry

theorem signFloor (a n H L : Nat) (_ha : 0<a) (_h : L < H) (hle : H ≤ n) :
    min (a*n) (n*L) < a*H ↔ n*L < a*H := by sorry

theorem twoAvailabilities :
    let F := [68,52,52,28]
    let G := [59,51,51,39]
    let T := [50,50,50,50]
    let U := [32,48,48,72]
    F.sum=200 ∧ G.sum=200 ∧ T.sum=200 ∧ U.sum=200 ∧
    (∀ i : Fin 4,
      2*(G[i.val]?.getD 0) = F[i.val]?.getD 0 + T[i.val]?.getD 0 ∧
      4*(G[i.val]?.getD 0) = 3*(F[i.val]?.getD 0) + U[i.val]?.getD 0) ∧
    50*50=50*50 ∧ 32*72=48*48 := by sorry

end NewD
