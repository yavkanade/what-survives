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
    (closed : p 0 = p n) : False := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    obtain ⟨i,j,lt,hi,eq⟩ := h p n small odd steps closed
    by_cases o : (j-i)%2 = 1
    · apply ih (j-i) (by omega) (fun k => p (i+k)) (by omega) o
      · intro k hk
        exact steps (i+k) (by omega)
      · simpa [show i+(j-i) = j by omega]
    · let q := fun k => if k < i then p k else p (k+(j-i))
      apply ih (n-(j-i)) (by omega) q (by omega) (by omega)
      · intro k hk
        dsimp [q]
        by_cases l : k < i
        · rw [if_pos l]
          by_cases m : k+1 < i
          · rw [if_pos m]
            exact steps k (by omega)
          · rw [if_neg m,show k+1+(j-i) = j by omega,← eq,show i=k+1 by omega]
            exact steps k (by omega)
        · rw [if_neg l,if_neg (by omega),show k+1+(j-i) = k+(j-i)+1 by omega]
          exact steps (k+(j-i)) (by omega)
      · dsimp [q]
        rw [if_neg (show ¬ n-(j-i) < i by omega),show n-(j-i)+(j-i)=n by omega]
        split
        · exact closed
        · rw [show 0+(j-i)=j by omega,←eq,show i=0 by omega]
          exact closed

def prodWalk {X : Type} (w : X → X → Int) (p : Nat → X) : Nat → Int
  | 0 => 1
  | n+1 => prodWalk w p n * w (p n) (p (n+1))

theorem nonzeroWalk {X : Type} {adj : X → X → Prop} {w : X → X → Int}
    (supp : ∀ i j, w i j ≠ 0 → adj i j) (p : Nat → X) (n : Nat)
    (nz : prodWalk w p n ≠ 0) : walk adj p n := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [prodWalk] at nz
    intro i hi
    by_cases h : i = n
    · subst i
      exact supp _ _ (fun e => nz (by rw [e,Int.mul_zero]))
    · exact ih (fun e => nz (by rw [e,Int.zero_mul])) _ (by omega)

theorem traceCancellation {X : Type} {adj : X → X → Prop} {g n : Nat}
    (h : noOddCycle adj g) (w : X → X → Int)
    (supp : ∀ i j, w i j ≠ 0 → adj i j)
    (small : n < g) (odd : n%2 = 1) (paths : List (Nat → X))
    (closed : ∀ p ∈ paths, p 0 = p n) :
    (paths.map fun p => prodWalk w p n).sum = 0 := by
  induction paths with
  | nil => rfl
  | cons p ps ih =>
    have z : prodWalk w p n = 0 := by
      by_cases e : prodWalk w p n = 0
      · exact e
      · exact (noOddWalk h p n small odd (nonzeroWalk supp p n e) (closed _ (.head _))).elim
    simp only [List.map_cons,List.sum_cons,z,Int.zero_add]
    exact ih (fun q hq => closed _ (.tail _ hq))

def isum (xs : List Int) (f : Int → Int) : Int := (xs.map f).sum

theorem isumAdd (xs : List Int) (f g : Int → Int) :
    isum xs (fun x => f x + g x) = isum xs f + isum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [isum,List.map_cons,List.sum_cons] at *
    omega

theorem isumMul (xs : List Int) (f : Int → Int) (c : Int) :
    isum xs (fun x => f x * c) = isum xs f * c := by
  induction xs with
  | nil => simp [isum]
  | cons x xs ih =>
    simp only [isum,List.map_cons,List.sum_cons,Int.add_mul] at *
    omega

def off (weights : List Int) (z : Int) :=
  isum weights (fun x => x * (weights.sum - x) * z)

theorem offFormula (weights : List Int) (z : Int) :
    off weights z = (weights.sum * weights.sum - isum weights (fun x => x*x))*z := by
  unfold off
  rw [isumMul weights (fun x => x * (weights.sum - x)) z]
  have h := isumAdd weights (fun x => x * (weights.sum - x)) (fun x => x*x)
  have s : isum weights (fun x => x) = weights.sum := by simp [isum]
  have iden : (fun x => x * (weights.sum - x) + x*x) = fun x => x * weights.sum := by
    funext x
    rw [Int.mul_sub,Int.sub_add_cancel]
  rw [iden,isumMul weights (fun x => x) weights.sum,s] at h
  have eq : isum weights (fun x => x * (weights.sum - x)) =
      weights.sum * weights.sum - isum weights (fun x => x*x) := by omega
  rw [eq]

theorem pairings (w : List Int) (c v g : Int) :
    let k := isum w (fun x => x*x)
    isum w (fun x => x*x*c) + off w v + off w g + off w g =
      k*c + (w.sum*w.sum-k)*(v+2*g) := by
  dsimp only
  rw [isumMul w (fun x => x*x) c,offFormula,offFormula,Int.mul_add,
    Int.mul_left_comm _ 2 g]
  omega

theorem varianceBound (n k p x y z b c g : Int)
    (hk : 0 ≤ k) (hn : k ≤ n) (hp : 0 ≤ p)
    (hx : x ≤ p) (hy : y ≤ 2*p) (hz : z ≤ y) (hb : b ≤ y)
    (hc : c ≤ 6*(x+y)+z) (hg : g ≤ b) :
    k*c + (n-k)*(b+2*g) ≤ n*(20*p) := by
  have hh := Int.mul_le_mul_of_nonneg_left (show c ≤ 20*p by omega) hk
  have hh' := Int.mul_le_mul_of_nonneg_left (show b+2*g ≤ 20*p by omega)
    (show 0 ≤ n-k by omega)
  rw [Int.sub_mul n k (20*p)] at hh'
  omega

def tot {X : Type} (xs : List X) (f : X → Int) := (xs.map f).sum

theorem totAdd {X : Type} (xs : List X) (f g : X → Int) :
    tot xs (fun x => f x + g x) = tot xs f + tot xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [tot,List.map_cons,List.sum_cons] at *
    omega

theorem totScale {X : Type} (xs : List X) (k : Int) (f : X → Int) :
    tot xs (fun x => k * f x) = k * tot xs f := by
  induction xs with
  | nil => simp [tot]
  | cons x xs ih =>
    simp only [tot,List.map_cons,List.sum_cons,Int.mul_add] at *
    omega

theorem totNat {X : Type} (xs : List X) (f : X → Int) (hf : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ tot xs f ∧ (tot xs f = 0 ↔ ∀ x ∈ xs, f x = 0) := by
  induction xs with
  | nil => simp [tot]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := ih (fun z hz => hf z (.tail _ hz))
    have hx := hf x (.head _)
    rw [show tot (x::xs) f = f x + tot xs f by simp [tot], List.forall_mem_cons]
    rw [← b]
    omega

theorem square (u : Int) : 0 ≤ u*u ∧ (u*u=0 ↔ u=0) := by
  constructor
  · by_cases hp : 0 ≤ u
    · exact Int.mul_nonneg hp hp
    · have := Int.mul_nonneg (show 0 ≤ -u by omega) (show 0 ≤ -u by omega)
      rwa [Int.neg_mul_neg] at this
  · simp only [Int.mul_eq_zero,or_self]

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
    (site k 1 + site k (-1)) + 2 * loss k = 22*firstCol k + 8*lastCol k := by
  simp only [site,loss,firstCol,lastCol,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_assoc,
    Int.mul_neg,Int.mul_one,Int.one_mul,Int.neg_mul,Int.mul_comm k.d k.a,
    Int.mul_comm k.c k.b,Int.mul_left_comm k.b 2,Int.mul_left_comm k.c 2]
  omega

theorem zeroLoss (k : Kraus) :
    0 ≤ loss k ∧ (loss k = 0 ↔ k.b=0 ∧ k.c=0 ∧ k.a=k.d) := by
  have := square (k.b-2*k.c)
  have := square k.c
  have := square (k.a-k.d)
  unfold loss
  omega

theorem siteRigidity (ks : List Kraus) (n : Int)
    (h : tot ks firstCol = n) (h' : tot ks lastCol = n) :
    let score := tot ks (fun k => site k 1 + site k (-1))
    score + 2 * tot ks loss = 30*n ∧
    score ≤ 30*n ∧ (score = 30*n ↔ ∀ k ∈ ks, k.b=0 ∧ k.c=0 ∧ k.a=k.d) := by
  have ht := congrArg (tot ks) (funext scoreExpansion)
  rw [totAdd,totAdd ks (fun x => 22*firstCol x) (fun x => 8*lastCol x),totScale,totScale,totScale,h,h'] at ht
  obtain ⟨lower,e⟩ := totNat ks loss (fun k _ => (zeroLoss k).1)
  simp only [(zeroLoss _).2] at e
  dsimp only
  rw [← e]
  omega

abbrev Moment := Nat → Int

theorem totSub {X : Type} (xs : List X) (f g : X → Int) :
    tot xs (fun x => f x - g x) = tot xs f - tot xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [tot,List.map_cons,List.sum_cons] at *
    omega

theorem totConst {X : Type} (xs : List X) (n : Int) :
    tot xs (fun _ => n) = (xs.length:Int)*n := by
  induction xs with
  | nil => simp [tot]
  | cons x xs ih =>
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,
      Int.natCast_one,Int.add_mul,Int.one_mul] at *
    omega

theorem shortForced {X : Type} (xs : List X) (f : X → Int) (d r : Int)
    (mean : tot xs f = tot xs (fun _ => r))
    (pair : tot xs (fun x => (d-f x)*(d-f x)) = tot xs (fun _ => (d-r)*(d-r))) :
    ∀ x ∈ xs, f x = r := by
  let z := fun x => (f x-r)*(f x-r)
  have iden : (fun x => (d-f x)*(d-f x)) =
      fun x => (d-r)*(d-r) + (2*r-2*d)*(f x-r) + z x := by
    funext x
    simp only [z,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm r d,
      Int.mul_comm (f x) r, Int.mul_comm (f x) d]
    omega
  rw [iden,totAdd,totAdd,totScale xs (2*r-2*d) (fun x => f x-r),totSub xs f (fun _ => r),mean,Int.sub_self,Int.mul_zero] at pair
  have zeros := (totNat xs z (fun x _ => (square (f x-r)).1)).2.mp (by omega)
  intro x hx
  exact Int.sub_eq_zero.mp ((square (f x-r)).2.mp (zeros x hx))

def word (f : Moment) (i : Nat) : Nat → Int
  | 0 => f i
  | j+1 => word f i j - word f (i+1) j

theorem wordPoint (f r : Moment) (i j : Nat)
    (h : ∀ a, a ≤ i+j → f a = r a) : word f i j = word r i j := by
  induction j generalizing i with
  | zero => exact h i (by omega)
  | succ j ih =>
    rw [word,word,ih i (by intros;apply h;omega),ih (i+1) (by intros;apply h;omega)]

theorem wordMean (xs : List Moment) (r : Moment) (i j : Nat)
    (h : ∀ a, a ≤ i+j → tot xs (fun f => f a) = tot xs (fun _ => r a)) :
    tot xs (fun f => word f i j) = tot xs (fun _ => word r i j) := by
  induction j generalizing i with
  | zero => exact h i (by omega)
  | succ j ih =>
    simp only [word]
    rw [totSub,totSub,ih i (by intros;apply h;omega),ih (i+1) (by intros;apply h;omega)]

abbrev Blocks := List (Nat × Nat)
def calls : Blocks → Nat
  | [] => 0
  | a::l => a.1 + a.2 + calls l
def pathMass (f : Moment) : Blocks → Int
  | [] => 1
  | a::l => word f a.1 a.2 * pathMass f l

theorem pathPoint (f r : Moment) (l : Blocks)
    (h : ∀ a, a ≤ calls l → f a = r a) : pathMass f l = pathMass r l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [pathMass,pathMass,wordPoint f r _ _ (by intros;apply h;rw [calls];omega),
      ih (by intros;apply h;rw [calls];omega)]

theorem totEq {X : Type} (xs : List X) {f g : X → Int}
    (eq : ∀ x ∈ xs, f x = g x) : tot xs f = tot xs g := by
  unfold tot
  rw [List.map_congr_left eq]

theorem matchingPath (xs : List Moment) (r : Moment) (T : Nat)
    (mean : ∀ i, i ≤ T → tot xs (fun f => f i) = tot xs (fun _ => r i))
    (fixed : ∀ i, i ≤ T/2 → ∀ f ∈ xs, f i = r i)
    (l : Blocks) (limit : calls l ≤ T) :
    tot xs (fun f => pathMass f l) = tot xs (fun _ => pathMass r l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [calls] at limit
    simp only [pathMass]
    by_cases small : a.1+a.2 ≤ T/2
    · calc
        _ = tot xs (fun f => word r a.1 a.2 * pathMass f l) := by
          apply totEq
          intro f hf
          rw [wordPoint f r _ _ (fun b hb => fixed b (by omega) f hf)]
        _ = _ := by rw [totScale,totScale,ih (by omega)]
    · calc
        _ = tot xs (fun f => pathMass r l * word f a.1 a.2) := by
          apply totEq
          intro f hf
          rw [pathPoint f r l (fun b hb => fixed b (by omega) f hf),Int.mul_comm]
        _ = _ := by
          rw [Int.mul_comm (word r a.1 a.2),totScale,totScale,
            wordMean xs r _ _ (fun b hb => mean b (by omega))]

theorem oneSwitch (xs : List Moment) (r : Moment) (T : Nat)
    (mean : ∀ i, i ≤ T → tot xs (fun f => f i) = tot xs (fun _ => r i))
    (pair : ∀ i, i ≤ T/2 →
      tot xs (fun f => (r 0 - f i)*(r 0 - f i)) =
      tot xs (fun _ => (r 0 - r i)*(r 0 - r i)))
    (l : Blocks) (limit : calls l ≤ T) :
    tot xs (fun f => pathMass f l) = tot xs (fun _ => pathMass r l) :=
  matchingPath xs r T mean
    (fun i hi => shortForced xs (fun f => f i) (r 0) (r i) (mean i (by omega)) (pair i hi))
    l limit

def repeatYes (a b n : Int) := a*a + (n-a)*b + b*b + (n-b)*a
def switchYes (a b n : Int) := a*b + (n-a)*a + b*a + (n-b)*b
def second (a b n d k : Int) := (d-k)*repeatYes a b n + k*switchYes a b n

theorem repeatId (a b n : Int) :
    repeatYes a b n = n*(a+b) + (a-b)*(a-b) ∧
    switchYes a b n = n*(a+b) - (a-b)*(a-b) := by
  simp only [repeatYes,switchYes,Int.sub_mul,Int.mul_sub,Int.mul_add,Int.mul_comm b a]
  omega

theorem noiseId (a b n d k : Int) :
    second a b n d k = (d*n)*(a+b) + (d-2*k)*((a-b)*(a-b)) := by
  unfold second
  rw [(repeatId a b n).1,(repeatId a b n).2]
  simp only [Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_assoc]
  omega

theorem feedback {X : Type} (xs : List X) (a b : X → Int) (n d k p : Int)
    (ha : tot xs a = p) (hb : tot xs b = p) (hk : 2*k < d) :
    let y := tot xs (fun x => second (a x) (b x) n d k)
    let δ := tot xs (fun x => (a x-b x)*(a x-b x))
    y = d*n*(p+p) + (d-2*k)*δ ∧
    d*n*(p+p) ≤ y ∧
    (y = d*n*(p+p) ↔ ∀ x ∈ xs, a x = b x) := by
  dsimp only
  have e : tot xs (fun x => second (a x) (b x) n d k) =
      tot xs (fun x => (d*n)*(a x + b x) + (d-2*k)*((a x-b x)*(a x-b x))) :=
    congrArg (tot xs) (funext fun x => noiseId (a x) (b x) n d k)
  rw [e,totAdd,totScale,totScale,totAdd,ha,hb]
  obtain ⟨h,eq⟩ := totNat xs (fun x => (a x-b x)*(a x-b x)) (fun x _ => (square _).1)
  simp only [(square _).2,Int.sub_eq_zero] at eq
  have hh := Int.mul_nonneg (show 0 ≤ d-2*k by omega) h
  rw [← eq]
  constructor
  · rfl
  refine ⟨by omega,?_⟩
  have hh' := @Int.mul_eq_zero (d-2*k) (tot xs (fun x => (a x-b x)*(a x-b x)))
  omega

theorem debias {X : Type} (xs : List X) (raw good flag : X → Int)
    (g : Int) (freq : tot xs flag = g) :
    let n := (xs.length:Int)
    tot xs (fun i => tot xs (fun j =>
      g * good i - (n * flag i) * (good j - raw j))) =
      n * g * tot xs raw := by
  dsimp only
  have inner (i : X) :
      tot xs (fun j => g * good i - ((xs.length:Int) * flag i) * (good j - raw j)) =
      ((xs.length:Int)*g)*good i -
      ((xs.length:Int)*(tot xs good - tot xs raw))*flag i := by
    rw [totSub,totConst,totScale,totSub]
    simp only [Int.mul_assoc, Int.mul_comm (flag i) (tot xs good - tot xs raw)]
  simp only [inner]
  rw [totSub,totScale,totScale,freq]
  rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (tot xs good - tot xs raw) g,Int.mul_sub,
    Int.mul_sub]
  simp only [Int.mul_assoc]
  omega

theorem safeCorrection (n g y v u : Int) (hu : 0 ≤ u) (hn : 0 ≤ n)
    (freq : n ≤ 4*g) (hy : 8*u ≤ y) (hv : v ≤ 2*u) :
    0 ≤ g*y - n*v := by
  have a := Int.mul_le_mul_of_nonneg_left hv hn
  have b := Int.mul_le_mul_of_nonneg_right freq hu
  have c := Int.mul_le_mul_of_nonneg_left hy (show 0 ≤ g by omega)
  rw [Int.mul_left_comm] at a
  rw [Int.mul_assoc] at b
  rw [Int.mul_left_comm] at c
  omega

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
    gaps (x+a+1) (shift a xs) = gaps x xs * (x+2) := by
  induction xs with
  | nil =>
    simp [shift,gaps]
    omega
  | cons y ys ih =>
    rw [show shift a (y::ys) = (y+a+1)::shift a ys by rfl,gaps,ih,
      show (x+a+1)-(y+a+1) = x-y by omega,gaps,Nat.mul_assoc]

theorem shiftVand (a : Nat) (ha : 0 < a) (xs : List Nat) :
    vand (shift a xs) = vand xs * factors (fun x => x+2) xs := by
  induction xs with
  | nil => simp [shift,vand,gaps,factors]
  | cons x xs ih =>
    rw [show shift a (x::xs) = (x+a+1)::shift a xs by rfl,vand,
      shiftGaps a x ha xs,ih,vand,factors]
    ac_rfl

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

theorem factorialProduct (xs : List Nat) :
    factors (fun x => fact (x+2)) xs =
    factors fact xs * factors (fun x => x+1) xs * factors (fun x => x+2) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [factors,ih,fact,fact,factors,factors,factors]
    ac_rfl

theorem shiftFactorial (xs : List Nat) (a : Nat) :
    factors fact (shift a xs) = fact (a-1) * factors (fun x => fact (x+a+1)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show shift a (x::xs) = (x+a+1)::shift a xs by rfl,factors,ih,factors]
    ac_rfl

theorem hookRatio (xs : List Nat) (a : Nat) (ha : 0 < a) :
    vand (shift a xs) * factors fact xs * factors (fun x => x+1) xs *
        factors (fun x => fact (x+a+1)) xs * fact (a-1) =
    vand xs * factors (fun x => fact (x+2)) xs * factors fact (shift a xs) := by
  rw [shiftVand a ha,shiftFactorial,factorialProduct]
  ac_rfl

theorem binomUpper (x n : Nat) (hx : 0 < x) :
    (x+1)^n ≤ 2^n*x^n := by
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by omega) n

theorem lowExclude (A B k j : Nat)
    (small : j < k) (ineq : ∀ x : Nat, 0 < x → A*x^k ≤ B*(x+1)^j) :
    A = 0 := by
  let x := B*2^j+1
  have hx : 0 < x := by unfold x;omega
  by_cases pos : 0 < A
  · have h : x*x^j ≤ (B*2^j)*x^j := calc
      _ = x^(j+1) := by rw [Nat.pow_succ,Nat.mul_comm]
      _ ≤ x^k := Nat.pow_le_pow_right hx small
      _ ≤ A*x^k := by simpa using Nat.mul_le_mul_right (x^k) (show 1 ≤ A from pos)
      _ ≤ B*(x+1)^j := ineq x hx
      _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left B (binomUpper x j hx)
    have := Nat.le_of_mul_le_mul_right h (Nat.pow_pos hx)
    unfold x at this
    omega
  · omega

theorem improvedUpper (x n : Nat) (hx : 0 < x) :
    x*(x+1)^n ≤ (x+3^n)*x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : x ≤ 3^n*x := by
      simpa using Nat.mul_le_mul_right x (show 1 ≤ 3^n from Nat.pow_pos (by decide))
    have h2 : 3^n ≤ 3^n*x := by
      simpa using Nat.mul_le_mul_left (3^n) (show 1 ≤ x from hx)
    have h : (x+3^n)*(x+1) ≤ (x+3^(n+1))*x := by
      rw [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.add_mul,Nat.pow_succ,
        Nat.mul_comm (3^n) 3,Nat.mul_assoc 3]
      omega
    rw [Nat.pow_succ,Nat.pow_succ x,← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right (x+1) ih)
    rw [Nat.mul_right_comm,← Nat.mul_assoc, Nat.mul_right_comm (x+3^(n+1))]
    exact Nat.mul_le_mul_right _ h

theorem edgeMass (A B j : Nat)
    (ineq : ∀ x : Nat, 0 < x → A*x^j ≤ B*(x+1)^j) :
    A ≤ B := by
  let x := B*3^j+1
  have hx : 0 < x := by unfold x;omega
  have h : A*x*x^j ≤ B*(x+3^j)*x^j := calc
    _ = x*(A*x^j) := by ac_rfl
    _ ≤ x*(B*(x+1)^j) := Nat.mul_le_mul_left x (ineq x hx)
    _ = B*(x*(x+1)^j) := by ac_rfl
    _ ≤ _ := by rw [Nat.mul_assoc B (x+3^j)];exact Nat.mul_le_mul_left B (improvedUpper x j hx)
  have hh := Nat.le_of_mul_le_mul_right h (Nat.pow_pos hx)
  rw [Nat.mul_add B x (3^j)] at hh
  by_cases z : A ≤ B
  · exact z
  · have h' := Nat.mul_le_mul_right x (show B+1 ≤ A by omega)
    rw [Nat.add_mul,Nat.one_mul] at h'
    unfold x at *
    omega

def low (u k : Nat) := 2^k ∣ u ∧ ¬ 2^(k+1) ∣ u

theorem bitExists (u : Nat) (hu : 0 < u) : ∃ k, low u k := by
  have aux (n : Nat) (h : ¬ 2^n ∣ u) : ∃ k, low u k := by
    induction n with
    | zero => simp at h
    | succ k ih =>
      by_cases e : 2^k ∣ u
      · exact ⟨k,e,h⟩
      · exact ih e
  exact aux u (fun e => Nat.not_le.mpr Nat.lt_two_pow_self (Nat.le_of_dvd hu e))

theorem bitUnique (u k l : Nat) (hk : low u k) (hl : low u l) : k = l := by
  by_cases lt : k < l
  · exact (hk.2 (Nat.dvd_trans (Nat.pow_dvd_pow 2 lt) hl.1)).elim
  by_cases gt : l < k
  · exact (hl.2 (Nat.dvd_trans (Nat.pow_dvd_pow 2 gt) hk.1)).elim
  omega

theorem symmetricBits (B k v : Nat) (hb : low B k) (hv : v < 2^k) :
    ∃ h, low (B+v) h ∧ low (B-v) h := by
  by_cases e : v=0
  · subst v;exact ⟨k,hb,hb⟩
  obtain ⟨h,hh⟩ := bitExists v (by omega)
  have hk : h < k := by
    by_cases a : h < k
    · exact a
    have le := Nat.le_of_dvd (show 0 < v by omega)
      (Nat.dvd_trans (Nat.pow_dvd_pow 2 (show k ≤ h by omega)) hh.1)
    omega
  have hi := Nat.dvd_trans (Nat.pow_dvd_pow 2 hk) hb.1
  have lo := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show h ≤ k by omega)) hb.1
  have pos : 0 < B := by
    by_cases hz : B=0
    · rw [hz] at hb;exact (hb.2 (Nat.dvd_zero _)).elim
    · omega
  have bound := Nat.le_of_dvd pos hb.1
  refine ⟨h,⟨Nat.dvd_add lo hh.1,fun h' => hh.2 ((Nat.dvd_add_iff_right hi).mpr h')⟩,
    Nat.dvd_sub lo hh.1,?_⟩
  intro h'
  have d := Nat.dvd_sub hi h'
  rw [show B - (B-v) = v by omega] at d
  exact hh.2 d

def inChain (a r : Nat) := a ≤ r ∧ ∃ k, low a k ∧ r-a < 2^k

theorem cancelTerms (B b r s v : Nat) (hB : inChain B b)
    (hr : r ≤ b) (hs : s+2*v = r) (sum : 2*B ≤ r+s) :
    (inChain (B+v) r ↔ inChain (B-v) s) ∧
    ∃ k, low (B+v) k ∧ low (B-v) k := by
  obtain ⟨_,K,hK,hb⟩ := hB
  obtain ⟨k,hp,hm⟩ := symmetricBits B K v hK (by omega)
  have pos : 0 < B := by
    by_cases hz : B=0
    · rw [hz] at hK;exact (hK.2 (Nat.dvd_zero _)).elim
    · omega
  have bound := Nat.le_of_dvd pos hK.1
  refine ⟨?_,k,hp,hm⟩
  constructor
  · rintro ⟨_,j,hj,le⟩
    rw [bitUnique _ _ _ hj hp] at le
    exact ⟨by omega,k,hm,by omega⟩
  · rintro ⟨_,j,hj,le⟩
    rw [bitUnique _ _ _ hj hm] at le
    exact ⟨by omega,k,hp,by omega⟩

theorem thirdConstraint (y w z v A B : Int)
    (x : B*v = 2*(A*w+B*v)) (q : B*z = 2*(A*y+B*z))
    (nonzero : A*w+B*v ≠ 0 ∨ A*y+B*z ≠ 0) :
    z*w = v*y := by
  have he : 2*A ≠ 0 := by
    intro h
    obtain h|h := Int.mul_eq_zero.mp h
    · omega
    · subst A
      simp only [Int.zero_mul,Int.zero_add] at *
      omega
  have h₁ := congrArg (fun t => t*z) x
  have h₂ := congrArg (fun t => t*v) q
  have e : 2*A*(z*w-v*y) = 0 := by
    simp only [Int.add_mul,Int.mul_add,Int.mul_sub,Int.mul_assoc,
      Int.mul_comm w z, Int.mul_comm y v, Int.mul_comm z v] at h₁ h₂ ⊢
    omega
  exact Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp e).resolve_left he)

theorem noTransversal (y w z v A B C D t u : Int)
    (x : B*v = 2*(A*w+B*v)) (q : B*z = 2*(A*y+B*z))
    (nonzero : A*w+B*v ≠ 0 ∨ A*y+B*z ≠ 0)
    (xt : D*v = t) (yt : C*y+D*z = -t) (zt : D*z = u) (wt : C*w+D*v = u) :
    t=0 ∧ u=0 := by
  have det := thirdConstraint y w z v A B x q nonzero
  have e : D*z*(C*w+D*v) = D*v*(C*y+D*z) := by
    rw [Int.mul_add,Int.mul_add]
    have d : D*z*(C*w) = D*v*(C*y) := calc
      _ = D*C*(z*w) := by ac_rfl
      _ = D*C*(v*y) := by rw [det]
      _ = _ := by ac_rfl
    rw [d,Int.mul_comm (D*z) (D*v)]
  rw [wt,yt,xt,zt,Int.mul_neg] at e
  have := square u
  have := square t
  omega

abbrev balanced (xs : List Moment) (r : Moment) (F : Moment → Int) :=
  tot xs F = tot xs (fun _ => F r)

theorem balancePlus {xs : List Moment} {r : Moment} {f g : Moment → Int}
    (a : balanced xs r f) (b : balanced xs r g) :
    balanced xs r (fun x => f x + g x) := by
  unfold balanced at *
  rw [totAdd,totAdd,a,b]

theorem balanceMinus {xs : List Moment} {r : Moment} {f g : Moment → Int}
    (a : balanced xs r f) (b : balanced xs r g) :
    balanced xs r (fun x => f x - g x) := by
  unfold balanced at *
  rw [totSub,totSub,a,b]

theorem balanceScale {xs : List Moment} {r : Moment} {f : Moment → Int}
    (d : Int) (a : balanced xs r f) :
    balanced xs r (fun x => d*f x) := by
  unfold balanced at *
  rw [totScale,totScale,a]

def switchLeaves (xs : List Moment) (r : Moment) (T : Nat) :=
  let k := T/2
  (∀ i j, k ≤ i → i+j=T → balanced xs r (fun f => word f i j)) ∧
  (∀ i j a b, 0 < j → i+j=k → a+b=k →
    balanced xs r (fun f => word f i j * word f a b))

theorem prefixClosed (xs : List Moment) (r : Moment) (F : Moment → Int) (n i j : Nat)
    (limit : i+j ≤ n)
    (last : ∀ u v, i ≤ u → j ≤ v → u+v=n →
      balanced xs r (fun f => word f u v * F f)) :
    balanced xs r (fun f => word f i j * F f) := by
  suffices aux : ∀ d : Nat, i+j+d=n →
      ∀ a b, i ≤ a → j ≤ b → a+b+d=n →
      balanced xs r (fun f => word f a b * F f) by
    exact aux (n-(i+j)) (by omega) i j (by omega) (by omega) (by omega)
  intro d
  clear limit
  suffices aux : ∀ a b, i ≤ a → j ≤ b → a+b+d=n →
      balanced xs r (fun f => word f a b * F f) from fun _ => aux
  induction d with
  | zero =>
    intro a b l h e
    exact last a b l h e
  | succ d ih =>
    intro a b l h e
    have hh := balancePlus (ih (a+1) b (by omega) h (by omega))
      (ih a (b+1) l (by omega) (by omega))
    have eq : (fun f => word f (a+1) b * F f + word f a (b+1) * F f) =
        (fun f => word f a b * F f) := by
      funext f
      rw [← Int.add_mul,word,Int.add_comm,Int.sub_add_cancel]
    rw [eq] at hh
    exact hh

theorem oneClosed (xs : List Moment) (r : Moment) (n i j : Nat)
    (limit : i+j ≤ n)
    (last : ∀ u v, i ≤ u → j ≤ v → u+v=n →
      balanced xs r (fun f => word f u v)) :
    balanced xs r (fun f => word f i j) := by
  simpa only [Int.mul_one] using
    prefixClosed xs r (fun _ => 1) n i j limit (by simpa only [Int.mul_one])

theorem secondBlock {xs : List Moment} {r : Moment} {T : Nat}
    (h : switchLeaves xs r T) (i j a b : Nat)
    (tail : 0 < j) (p : i+j ≤ T/2) (q : a+b ≤ T/2) :
    balanced xs r (fun f => word f i j * word f a b) := by
  refine prefixClosed xs r (fun f => word f a b) (T/2) i j p ?_
  intro u v _ hv eq
  have e : (fun f => word f u v * word f a b) =
           (fun f => word f a b * word f u v) := by funext f;rw [Int.mul_comm]
  rw [e]
  refine prefixClosed xs r (fun f => word f u v) (T/2) a b q ?_
  intro l t _ _ lt
  have e' : (fun f => word f l t * word f u v) =
            (fun f => word f u v * word f l t) := by funext f;rw [Int.mul_comm]
  rw [e']
  exact h.2 u v l t (by omega) eq lt

theorem recoverMeans {xs : List Moment} {r : Moment} {T : Nat}
    (h : switchLeaves xs r T) (base : ∀ f ∈ xs, f 0 = r 0) (pos : 0 < r 0)
    (i : Nat) (lt : i ≤ T) : balanced xs r (fun f => f i) := by
  have cont (a : Nat) (ha : T/2 ≤ a) (le : a ≤ T) :
      balanced xs r (fun f => word f a 0) := by
    refine oneClosed xs r T a 0 (by omega) ?_
    intro u v lu _ eq
    exact h.1 u v (by omega) eq
  by_cases hi : T/2 ≤ i
  · exact cont i hi lt
  change balanced xs r (fun f => word f i 0)
  refine oneClosed xs r (T/2) i 0 (by omega) ?_
  intro u v _ _ eq
  by_cases z : v = 0
  · subst v
    exact cont u (by omega) (by omega)
  have e := secondBlock h u v 0 0 (by omega) (by omega) (by omega)
  unfold balanced at *
  have s : tot xs (fun f => word f u v * word f 0 0) =
           tot xs (fun f => r 0 * word f u v) := by
    apply totEq
    intro f hf
    rw [word,base f hf,Int.mul_comm]
  change tot xs (fun f => word f u v * word f 0 0) = tot xs (fun _ => word r u v * r 0) at e
  rw [s,totScale,Int.mul_comm (word r u v),totScale] at e
  exact Int.eq_of_mul_eq_mul_left (by omega : r 0 ≠ 0) e

theorem recoverPair {xs : List Moment} {r : Moment} {T : Nat}
    (h : switchLeaves xs r T) (base : ∀ f ∈ xs, f 0 = r 0) (pos : 0 < r 0)
    (j : Nat) (le : j ≤ T/2) :
    balanced xs r (fun f => (r 0 - f j)*(r 0 - f j)) := by
  have aux (i : Nat) (hi : i ≤ j) :
      balanced xs r (fun f => (f 0 - f i)*f j) := by
    induction i with
    | zero => simp [balanced]
    | succ i ih =>
      have e := secondBlock h i 1 j 0 (by omega) (by omega) (by omega)
      have b := balancePlus (ih (by omega)) e
      have eq : (fun f : Moment => (f 0 - f i)*f j + word f i 1 * word f j 0) =
               (fun f => (f 0 - f (i+1))*f j) := by
        funext f
        simp only [word, Int.sub_mul]
        omega
      rw [eq] at b
      exact b
  have e := aux j (by omega)
  have l : balanced xs r (fun f => (r 0 - f j)*f j) := by
    unfold balanced at *
    rw [← e]
    apply totEq
    intro f hf
    rw [base f hf]
  have c : balanced xs r (fun _ => r 0) := rfl
  have a := balanceScale (r 0) (balanceMinus c (recoverMeans h base pos j (by omega)))
  have b := balanceMinus a l
  have eq : (fun f : Moment => r 0 * (r 0 - f j) - (r 0 - f j)*f j) =
            (fun f => (r 0-f j)*(r 0-f j)) := by
    funext f
    rw [Int.mul_comm (r 0) (r 0-f j),←Int.mul_sub]
  rw [eq] at b
  exact b

theorem allPathsIff (xs : List Moment) (r : Moment) (T : Nat)
    (base : ∀ f ∈ xs, f 0 = r 0) (pos : 0 < r 0) :
    switchLeaves xs r T ↔
      ∀ l : Blocks, calls l ≤ T → balanced xs r (fun f => pathMass f l) := by
  constructor
  · intro h
    exact oneSwitch xs r T (recoverMeans h base pos) (recoverPair h base pos)
  · intro all
    constructor
    · intro i j _ eq
      simpa only [pathMass,Int.mul_one] using all [(i,j)] (by simp [calls];omega)
    · intro i j a b _ e1 e2
      simpa only [pathMass,Int.mul_one] using all [(i,j),(a,b)] (by simp [calls];omega)

def matchesMoments (xs : List Moment) (r : Moment) (a b : Nat) :=
   (∀ i, i ≤ a → balanced xs r (fun f => f i)) ∧
   (∀ i, i ≤ b → ∀ f ∈ xs, f i = r i)

theorem matchingIff (xs : List Moment) (r : Moment) (T : Nat)
    (base : ∀ f ∈ xs, f 0 = r 0) (pos : 0 < r 0) :
    switchLeaves xs r T ↔ matchesMoments xs r T (T/2) := by
  constructor
  · intro h
    have mean := recoverMeans h base pos
    exact ⟨mean,fun i hi => shortForced xs (fun f => f i) (r 0) (r i)
      (mean i (by omega)) (recoverPair h base pos i hi)⟩
  · intro h
    apply (allPathsIff xs r T base pos).mpr
    exact matchingPath xs r T h.1 h.2

def lottery (xs : List Moment) (r : Moment) (T : Nat) :=
  let k := T/2
  (∀ i j, i+j=T → balanced xs r (fun f => word f i j)) ∧
  (∀ i j a b, i+j=k → a+b=k →
    balanced xs r (fun f => word f i j * word f a b))

theorem lotteryIff (xs : List Moment) (r : Moment) (T : Nat)
    (base : ∀ f ∈ xs, f 0 = r 0) (pos : 0 < r 0) :
    lottery xs r T ↔ switchLeaves xs r T := by
  constructor
  · intro h
    exact ⟨fun i j _ eq => h.1 i j eq, fun i j a b _ eq le => h.2 i j a b eq le⟩
  · intro h
    have all := (allPathsIff xs r T base pos).mp h
    constructor
    · intro i j eq
      simpa only [pathMass,Int.mul_one] using all [(i,j)] (by simp [calls];omega)
    · intro i j a b e1 e2
      simpa only [pathMass,Int.mul_one] using all [(i,j),(a,b)] (by simp [calls];omega)

end NewE
