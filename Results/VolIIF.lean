import Std

namespace NewF

def tot (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => tot f n + f n

theorem abel (f d : Nat → Int) (n : Nat) :
    tot (fun i => f i * d i) n - f n * tot d n =
    tot (fun i => (f i - f (i+1)) * tot d (i+1)) n := by
  induction n with
  | zero => simp [tot]
  | succ k ih =>
    simp only [tot,Int.sub_mul,Int.mul_add] at ih ⊢
    omega

theorem massLower (f : Nat → Int) (n : Nat)
    (pos : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ tot f n ∧ ∀ i, i < n → f i ≤ tot f n := by
  induction n with
  | zero => simp [tot]
  | succ k ih =>
    have ⟨a,b⟩ := ih (fun i hi => pos i (by omega))
    have c := pos k (by omega)
    rw [tot]
    refine ⟨by omega, ?_⟩
    intro i hi
    by_cases h : i = k
    · subst i; omega
    · have := b i (by omega); omega

theorem sectorOrder (f d : Nat → Int) (n : Nat)
    (same : tot d n = 0)
    (passive : ∀ i, i < n → f (i+1) ≤ f i)
    (rectangle : ∀ i, i < n → 0 ≤ tot d (i+1)) :
    0 ≤ tot (fun i => f i * d i) n ∧
    (0 < tot (fun i => f i * d i) n ↔
      ∃ i, i < n ∧ f (i+1) < f i ∧ 0 < tot d (i+1)) := by
  have h := abel f d n
  rw [same,Int.mul_zero,Int.sub_zero] at h
  rw [h]
  let term := fun i => (f i - f (i+1)) * tot d (i+1)
  have ⟨a,b⟩ := massLower term n (fun i hi =>
    Int.mul_nonneg (by have := passive i hi; omega) (rectangle i hi))
  refine ⟨a, ?_, ?_⟩
  · intro pos
    apply Classical.byContradiction
    intro fail
    have zero (i : Nat) (hi : i < n) : term i = 0 := by
      unfold term
      by_cases he : f i = f (i+1)
      · simp [he]
      have p := passive i hi
      have r := rectangle i hi
      have u : tot d (i+1) = 0 := by
        by_cases e : 0 < tot d (i+1)
        · exact False.elim (fail ⟨i,hi,by omega,e⟩)
        · omega
      rw [u,Int.mul_zero]
    have aux (k : Nat) (hk : k ≤ n) : tot term k = 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [tot,zero k hk,ih (by omega),Int.add_zero]
    exact (Int.ne_of_lt pos) (aux n (by omega)).symm
  · rintro ⟨i,hi,hf,hd⟩
    exact Int.lt_of_lt_of_le (Int.mul_pos (by omega) hd) (b i hi)

theorem sectorCut (L M b : Int) (hL : 0 < L) (hb : 0 ≤ b) (hb' : b < M) :
    ∃ a : Int, 0 ≤ a ∧ a < L ∧
      -((M-L).natAbs : Int) ≤ 2*(b-a)-(M-L) ∧
       2*(b-a)-(M-L) ≤ ((M-L).natAbs : Int) := by
  refine ⟨min b (L-1), ?_⟩
  have hp := Int.le_natAbs (a:=M-L)
  have hn := Int.le_natAbs (a:=-(M-L))
  rw [Int.natAbs_neg] at hn
  omega

theorem tangent21 (x y : Int) :
    2*y*(x-y) ≤ x*x-y*y := by
  have p : 0 ≤ (x-y)*(x-y) := by
    by_cases h : y ≤ x
    · exact Int.mul_nonneg (by omega) (by omega)
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm x y] at *
  omega

def ratio22 (P Q e : Nat) (W : Nat → Nat) (N : Nat) : Prop :=
  ∀ i, i < N →
    W (i+1)*((P+Q)*(i+1)) = W i * ((2*Q)*(i+1)+e)

theorem adj22 {P Q e N : Nat} {W : Nat → Nat} (g : Q < P)
    (r : ratio22 P Q e W N) (pos : ∀ i, i < N → 0 < W i)
    (i : Nat) (hi : i < N) :
    (W i ≤ W (i+1) ↔ (P-Q)*(i+1) ≤ e) ∧
    (W (i+1) ≤ W i ↔ e ≤ (P-Q)*(i+1)) := by
  have hp := pos i hi
  have hd : 0 < (P+Q)*(i+1) := Nat.mul_pos (by omega) (by omega)
  have aux : (P+Q)*(i+1) = (P-Q)*(i+1) + (2*Q)*(i+1) := by
    rw [← Nat.add_mul, show P-Q+2*Q = P+Q by omega]
  constructor
  · rw [← Nat.not_lt, ← Nat.mul_lt_mul_right hd,r i hi,Nat.mul_lt_mul_left hp,aux]
    omega
  · rw [← Nat.not_lt, ← Nat.mul_lt_mul_right hd,r i hi,Nat.mul_lt_mul_left hp,aux]
    omega

theorem peak22 {P Q e N : Nat} {W : Nat → Nat} (g : Q < P)
    (r : ratio22 P Q e W N) (pos : ∀ i, i < N → 0 < W i)
    (k : Nat) (hk : k ≤ N) (lo : (P-Q)*k ≤ e) (hi : e ≤ (P-Q)*(k+1)) :
    ∀ i, i ≤ N → W i ≤ W k := by
  have right (i : Nat) (a : k ≤ i) (b : i ≤ N) : W i ≤ W k := by
    induction i with
    | zero => rw [show k=0 by omega]; omega
    | succ i ih =>
      by_cases h : k = i+1
      · rw [h]; omega
      have step := (adj22 g r pos i b).2.mpr
        (Nat.le_trans hi (Nat.mul_le_mul_left _ (by omega)))
      exact Nat.le_trans step (ih (by omega) (by omega))
  have left (j : Nat) (a : j ≤ k) : W (k-j) ≤ W k := by
    induction j with
    | zero => simp
    | succ j ih =>
      have eq : k-(j+1)+1 = k-j := by omega
      have step := (adj22 g r pos (k-(j+1)) (by omega)).1.mpr
        (Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) lo)
      rw [eq] at step
      exact Nat.le_trans step (ih (by omega))
  intro i h
  by_cases a : k ≤ i
  · exact right i a h
  · have z := left (k-i) (by omega)
    rw [show k-(k-i)=i by omega] at z
    exact z

theorem split22 {P Q j i s N : Nat} {W : Nat → Nat} (g : Q < P)
    (split : P*(i+1)+s = Q*(j+1))
    (r : ratio22 P Q (j*Q-(Q*i+s)) W N)
    (pos : ∀ t, t < N → 0 < W t) (hi : i < N) :
    W i = W (i+1) ∧ ∀ k, k ≤ N → W k ≤ W i := by
  have h : j*Q-(Q*i+s) = (P-Q)*(i+1) := by
    rw [Nat.mul_comm j Q, Nat.sub_mul]
    rw [Nat.mul_add Q j 1,Nat.mul_one] at split
    rw [Nat.mul_add Q i 1,Nat.mul_one]; omega
  have step := adj22 g r pos i hi
  refine ⟨Nat.le_antisymm (step.1.mpr (by omega)) (step.2.mpr (by omega)), ?_⟩
  apply peak22 g r pos i (by omega) _ (by omega)
  rw [h]; exact Nat.mul_le_mul_left _ (by omega)

def cost23 (A B H v : Int) := A*(v*v) + B*((v+H)*(v+H))

theorem sqNonneg (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem square23 (A B H v : Int) :
    (A+B)*cost23 A B H v = A*B*(H*H) +
    ((A+B)*v+B*H)*((A+B)*v+B*H) := by
  simp only [cost23,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

theorem optimum23 (A B H v : Int) :
    A*B*(H*H) ≤ (A+B)*cost23 A B H v ∧
    ((A+B)*cost23 A B H v = A*B*(H*H) ↔ (A+B)*v = -(B*H)) := by
  rw [square23]
  have := sqNonneg ((A+B)*v+B*H)
  refine ⟨by omega,?_,?_⟩
  · intro e
    have z : ((A+B)*v+B*H)*((A+B)*v+B*H) = 0 := by omega
    rw [Int.mul_eq_zero] at z
    omega
  · intro e
    rw [e,show -(B*H)+B*H = 0 by omega,Int.zero_mul,Int.add_zero]

theorem attain23 (A B h : Int) :
    let H := (A+B)*h
    let v := -(B*h)
    (A+B)*cost23 A B H v = A*B*(H*H) ∧
    (A+B)*(cost23 A B H (-H) - cost23 A B H v) = A*A*(H*H) := by
  intro H v
  have eq : (A+B)*v = -(B*H) := by
    unfold v H; rw [Int.mul_neg, Int.mul_left_comm]
  have best := (optimum23 A B H v).2.mpr eq
  refine ⟨best, ?_⟩
  rw [Int.mul_sub,best]
  simp only [cost23,show -H+H = 0 by omega,Int.zero_mul,Int.mul_add,Int.mul_zero,Int.neg_mul,
    Int.mul_neg,Int.neg_neg,Int.add_zero,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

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
    (a*d-b*c)*(a*d-b*c) = (a*a)*(d*d)+(b*b)*(c*c)-((a*b)*(c*d)+(a*b)*(c*d)) := by
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

theorem cs (P : SumRule ι) (x y : ι → Int) :
    dot P x y * dot P x y ≤ norm2 P x * norm2 P y := by
  have nn := (tensor P P).pos
    (fun i => (x i.1 * y i.2 - y i.1 * x i.2)*(x i.1 * y i.2 - y i.1 * x i.2))
    (fun _ => sqNonneg _)
  have r (f : ι → Int) (b : Int) : P.S (fun i => f i*b) = b*P.S f := by
    simp only [Int.mul_comm _ b,P.scale]
  simp only [tensor,lagrange,P.sub,P.add,P.scale] at nn
  rw [r (fun i => x i * x i),r (fun i => y i * y i),r (fun i => x i * y i)] at nn
  unfold dot norm2
  rw [Int.mul_comm (P.S (fun i => y i * y i))] at nn
  omega

theorem monotone (P : SumRule ι) (f g : ι → Int) (h : ∀ i, f i ≤ g i) :
    P.S f ≤ P.S g := by
  have h' := P.pos (fun i => g i - f i) (by intro i; have := h i; omega)
  rw [P.sub] at h'; omega

theorem exchange (m n : Nat) (A : Nat × Nat → Int) :
    (count m).S (fun i => (count n).S (fun j => A (i,j))) =
    (count n).S (fun j => (count m).S (fun i => A (i,j))) := by
  change tot (fun i => tot (fun j => A (i,j)) n) m =
    tot (fun j => tot (fun i => A (i,j)) m) n
  induction m with
  | zero =>
    simp only [tot]
    induction n with
    | zero => rfl
    | succ n ih => rw [tot,← ih]; rfl
  | succ m ih =>
    rw [tot,ih]
    exact ((count n).add (fun j => tot (fun i => A (i,j)) m) (fun j => A (m,j))).symm

abbrev Mat := Nat × Nat → Int
def frob (n : Nat) (A : Mat) := norm2 (tensor (count n) (count n)) A
def mulM (n : Nat) (A B : Mat) (p : Nat × Nat) :=
  dot (count n) (fun i => A (p.1,i)) (fun i => B (i,p.2))

theorem contraction (n : Nat) (A B : Mat) :
    frob n (mulM n A B) ≤ frob n A * frob n B := by
  let S := count n
  let T := tensor S S
  let row := fun i => norm2 S (fun j => A (i,j))
  let col := fun j => norm2 S (fun i => B (i,j))
  have e := exchange n n (fun p => B p * B p)
  have ec : frob n B = S.S col := e
  rw [ec,show frob n A = S.S row from rfl]
  have bound := monotone T (fun p => mulM n A B p * mulM n A B p)
    (fun p => row p.1 * col p.2)
    (fun p => cs S (fun i => A (p.1,i)) (fun i => B (i,p.2)))
  apply Int.le_trans bound
  change S.S (fun i => S.S (fun j => row i * col j)) ≤ _
  simp only [S.scale,Int.mul_comm _ (S.S col)]
  omega

def chain (n : Nat) (A : Mat) : List Mat → Mat
  | [] => A
  | B::bs => mulM n A (chain n B bs)
def product2 (n : Nat) : List Mat → Int
  | [] => 1
  | A::bs => frob n A * product2 n bs

theorem path24 (n : Nat) (A : Mat) (bs : List Mat) :
    frob n (chain n A bs) ≤ product2 n (A::bs) := by
  induction bs generalizing A with
  | nil => simp [chain,product2]
  | cons B bs ih =>
    rw [chain,product2]
    exact Int.le_trans (contraction _ _ _)
      (Int.mul_le_mul_of_nonneg_left (ih B)
        ((tensor (count n) (count n)).pos (fun i => A i * A i) (fun i => sqNonneg _)))

def cycle (n : Nat) (A : Mat) (bs : List Mat) (Z : Mat) : Int :=
  dot (tensor (count n) (count n)) (chain n A bs) (fun p => Z (p.2,p.1))

theorem cycle24 (n : Nat) (A : Mat) (bs : List Mat) (Z : Mat) :
    cycle n A bs Z * cycle n A bs Z ≤ product2 n (A::bs) * frob n Z := by
  let T := tensor (count n) (count n)
  have e : norm2 T (fun p => Z (p.2,p.1)) = frob n Z :=
    (exchange n n (fun p => Z p * Z p)).symm
  apply Int.le_trans (cs T (chain n A bs) (fun p => Z (p.2,p.1)))
  rw [e]
  exact Int.mul_le_mul_of_nonneg_right (path24 n A bs)
    (T.pos (fun p => Z p * Z p) (fun _ => sqNonneg _))

theorem grouped25 (P : SumRule ι) (x y : ι → Int) (d : Int)
    (hd : 0 < d) (cap : norm2 P y ≤ d) :
    d - norm2 P x ≤ 2*(d-dot P x y) := by
  have u : 0 ≤ norm2 P x := P.pos _ (fun _ => sqNonneg _)
  have h := Int.le_trans (cs P x y) (Int.mul_le_mul_of_nonneg_left cap u)
  have z := sqNonneg (d-dot P x y)
  apply Int.le_of_mul_le_mul_right _ hd
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_comm d (dot P x y)] at *
  omega

theorem minority25 (n : Nat) (a b : Nat → Int)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    let r := fun i => min (a i) (b i)
    tot r n * tot r n ≤ (n:Int)*tot (fun i => a i * b i) n := by
  intro r
  have bound (i : Nat) : r i * r i ≤ a i * b i := by
    have hx := ha i
    have hy := hb i
    unfold r
    by_cases h : a i ≤ b i
    · rw [Int.min_eq_left h]; exact Int.mul_le_mul_of_nonneg_left h hx
    · rw [Int.min_eq_right (by omega)]; exact Int.mul_le_mul_of_nonneg_right (by omega) hy
  have t (k : Nat) : tot (fun _ => 1) k = (k:Int) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [tot,ih]; omega
  have e := cs (count n) (fun _ => 1) r
  have m := monotone (count n) (fun i => r i*r i) (fun i => a i*b i) bound
  simp only [norm2,dot,count,Int.one_mul,t] at e m
  exact Int.le_trans e (Int.mul_le_mul_of_nonneg_left m (by omega))

def choose : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => choose n k + choose n (k+1)

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

theorem factPos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n h => rw [fact]; exact Nat.mul_pos (by omega) h

theorem above (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [choose,ih k (by omega),ih (k+1) (by omega)]

theorem diag (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n h => rw [choose,h,above n (n+1) (by omega)]

theorem factChoose (n k : Nat) (h : k ≤ n) :
    choose n k * (fact k * fact (n-k)) = fact n := by
  induction n generalizing k with
  | zero => rw [show k=0 by omega]; rfl
  | succ n ih =>
    cases k with
    | zero => rw [choose,show fact 0 = 1 from rfl,Nat.one_mul,Nat.one_mul]; rfl
    | succ k =>
      by_cases eq : k=n
      · subst k
        rw [diag,Nat.sub_self,show fact 0 = 1 from rfl,Nat.mul_one,Nat.one_mul]
      have h₁ := ih k (by omega)
      have h₂ := ih (k+1) (by omega)
      rw [choose,Nat.add_mul,show fact (n+1) = (n+1)*fact n from rfl,Nat.succ_sub_succ]
      let a := n-(k+1)
      have e : n-k = a+1 := by unfold a; omega
      have u : choose n k * (fact (k+1) * fact (n-k)) = (k+1)*fact n := by
        rw [show fact (k+1) = (k+1)*fact k from rfl,← h₁]; ac_rfl
      have v : choose n (k+1) * (fact (k+1) * fact (n-k)) = (a+1)*fact n := by
        rw [e,show fact (a+1) = (a+1)*fact a from rfl,← h₂]; unfold a; ac_rfl
      rw [u,v,← Nat.add_mul,show k+1+(a+1)=n+1 by omega]

theorem nested (d t i : Nat) :
    choose (d+i) d * choose (d+t) (d+i) = choose (d+t) d * choose t i := by
  by_cases h : i ≤ t
  · have h1 := factChoose (d+i) d (by omega)
    have h2 := factChoose (d+t) (d+i) (by omega)
    have h3 := factChoose (d+t) d (by omega)
    have h4 := factChoose t i h
    rw [Nat.add_sub_cancel_left] at h1 h3
    rw [show d+t-(d+i)=t-i by omega] at h2
    have hp := Nat.mul_pos (factPos d) (Nat.mul_pos (factPos i) (factPos (t-i)))
    apply Nat.eq_of_mul_eq_mul_right hp
    calc
      _ = choose (d+t) (d+i) * ((choose (d+i) d * (fact d * fact i))*fact (t-i)) := by ac_rfl
      _ = fact (d+t) := by rw [h1,h2]
      _ = choose (d+t) d * (fact d*(choose t i * (fact i*fact (t-i)))) := by rw [h4,h3]
      _ = _ := by ac_rfl
  · rw [above (d+t) (d+i) (by omega),above t i (by omega),Nat.mul_zero,Nat.mul_zero]

def alt (d t : Nat) : Nat → Int
  | 0 => choose (d+t+1) d
  | i+1 => alt d t i + (-1:Int)^(i+1) *
      ((choose (d+(i+1)) d : Int) * choose (d+t+1) (d+(i+1)))

theorem alternating (d t c : Nat) :
    alt d t c = (-1:Int)^c * (choose (d+t+1) d : Int) * choose t c := by
  induction c with
  | zero => cases t <;> simp [alt,choose]
  | succ c ih =>
    rw [alt,ih,← Int.natCast_mul,Nat.add_assoc d t 1,nested,show choose (t+1) (c+1) = choose t c + choose t (c+1) from rfl,
        Int.natCast_mul,Int.natCast_add,Int.pow_succ]
    simp only [Int.mul_add,Int.mul_assoc,Int.neg_mul,Int.mul_neg,Int.one_mul,Int.mul_one]
    omega

theorem gapWeights (d t c : Nat) (even : c % 2 = 0) :
    alt d t c = (choose (d+t+1) d : Int) * choose t c ∧
    (t < c → alt d t c = 0) := by
  have h : (-1:Int)^c = 1 := by
    have aux (u : Nat) : (-1:Int)^(2*u)=1 := by
      induction u with
      | zero => rfl
      | succ u ih => rw [Nat.mul_add, Nat.mul_one, Int.pow_succ, Int.pow_succ, ih]; decide
    rw [show c = 2*(c/2) by omega,aux]
  rw [alternating,h,Int.one_mul]
  refine ⟨rfl,fun ht => ?_⟩
  rw [above t c ht]; simp

def sectors : Nat → Nat
  | 0 => 0
  | n+1 => sectors n + (2*n+1)

theorem fullRings (n : Nat) : sectors n = n*n := by
  induction n with
  | zero => rfl
  | succ n h => rw [sectors,h,Nat.add_mul,Nat.mul_add]; omega

theorem finalRing (n K : Nat) (lo : (n+1)*(n+1) ≤ K) (hi : K < (n+2)*(n+2)) :
    let last := K - n*n
    sectors n + last = K ∧ 2*n+1 ≤ last ∧ last < 4*(n+1) := by
  rw [fullRings]
  simp only [Nat.add_mul,Nat.mul_add] at *
  omega

def kept (d : Int) (x : Int) : Int := if d ≤ 2*x then 1 else 0

theorem cutoff (d x : Int) (h : 0 ≤ x) (l : x ≤ d) :
    (d*d)*kept d x ≤ d*x + 2*(x*(d-x)) := by
  unfold kept
  split
  · next a =>
    have p := Int.mul_nonneg (show 0 ≤ 2*x-d by omega) (show 0 ≤ d-x by omega)
    simp only [Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_one,Int.mul_comm x d] at *
    omega
  · rw [Int.mul_zero]
    have p := Int.mul_nonneg (show 0 ≤ d by omega) h
    have q := Int.mul_nonneg h (show 0 ≤ d-x by omega)
    omega

theorem rank27 (P : SumRule ι) (x : ι → Int) (d : Int)
    (h : ∀ i, 0 ≤ x i) (u : ∀ i, x i ≤ d) :
    (d*d)*P.S (fun i => kept d (x i)) ≤
    d*P.S x + 2*P.S (fun i => x i * (d-x i)) := by
  rw [← P.scale, ← P.scale, ← P.scale, ← P.add]
  exact monotone P _ _ (fun i => cutoff d _ (h i) (u i))

theorem pearsonPoint (q g z d u : Int)
    (hq : g ≤ q) (hg : 0 ≤ g) (hd : 0 < d) (hhalf : 2*u ≤ d)
    (lo : -(u*g) ≤ d*z) (hi : d*z ≤ u*g) :
    g ≤ 2*(q-z) ∧
    d*d*((q+z-(q-z))*(q+z-(q-z))) ≤ 8*(u*u*g)*(q-z) := by
  have z2 : 2*z ≤ g := by
    apply Int.le_of_mul_le_mul_left _ hd
    have := Int.mul_le_mul_of_nonneg_right hhalf hg
    rw [Int.mul_assoc] at this
    rw [Int.mul_left_comm]; omega
  have base : g ≤ 2*(q-z) := by omega
  have sq : (d*z)*(d*z) ≤ (u*g)*(u*g) := by
    have p := Int.mul_nonneg (show 0 ≤ u*g-d*z by omega) (show 0 ≤ u*g+d*z by omega)
    simp only [Int.sub_mul,Int.mul_add] at p
    rw [Int.mul_comm (d*z) (u*g)] at p
    omega
  have bound : (u*g)*(u*g) ≤ u*u*g * (2*(q-z)) := by
    have e : (u*g)*(u*g) = (u*u*g)*g := by ac_rfl
    rw [e]
    exact Int.mul_le_mul_of_nonneg_left base (Int.mul_nonneg (sqNonneg u) hg)
  have gap : d*d*((q+z-(q-z))*(q+z-(q-z))) = 4*((d*z)*(d*z)) := by
    rw [show q+z-(q-z)=z+z by omega]
    simp only [Int.mul_add,Int.add_mul]
    rw [show d*d*(z*z) = (d*z)*(d*z) by ac_rfl]
    omega
  refine ⟨base, ?_⟩
  rw [gap,Int.mul_assoc 8]
  rw [Int.mul_left_comm (u*u*g) 2] at bound
  omega

theorem pearson28 (P : SumRule ι) (q g z r : ι → Int) (d u c : Int)
    (hq : ∀ i, g i ≤ q i) (hg : ∀ i, 0 ≤ g i)
    (hd : 0 < d) (hhalf : 2*u ≤ d) (hc : 0 ≤ c)
    (lo : ∀ i, -(u*g i) ≤ d*z i) (hi : ∀ i, d*z i ≤ u*g i)
    (den : ∀ i, 0 < q i-z i)
    (hr : ∀ i, r i*(q i-z i) =
      c*((q i+z i-(q i-z i))*(q i+z i-(q i-z i)))) :
    (d*d)*P.S r ≤ (c*(8*(u*u)))*P.S g := by
  rw [← P.scale,← P.scale]
  apply monotone
  intro i
  apply Int.le_of_mul_le_mul_right _ (den i)
  have p := (pearsonPoint _ _ _ d u (hq i) (hg i) hd hhalf (lo i) (hi i)).2
  have step := Int.mul_le_mul_of_nonneg_left p hc
  rw [Int.mul_assoc (d*d),hr,Int.mul_left_comm (d*d) c]
  apply Int.le_trans step
  rw [show c*(8*(u*u*g i)*(q i-z i)) = c*(8*(u*u))*g i*(q i-z i) by ac_rfl]; omega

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

theorem pair29 (x y : Int) : (x-2*y)*(x-2*y)+(y+2*x)*(y+2*x) = 5*(x*x+y*y) := by
  simp only [Int.add_mul,Int.mul_add,Int.mul_sub,Int.sub_mul,Int.mul_assoc,
    Int.mul_comm x y,Int.mul_left_comm x 2,Int.mul_left_comm y 2]
  omega

theorem stepNorm (u : Quaternion) (v : Dir × Bool) : normQ (step u v) = 5*normQ u := by
  have f (x y : Int) :
      (x+2*y)*(x+2*y)+(y-2*x)*(y-2*x)=5*(x*x+y*y) := by
    have := pair29 y x
    omega
  rcases v with ⟨dir,b⟩
  cases dir <;> cases b <;>
    simp only [normQ,step,if_true,Bool.false_eq_true,if_false,Int.neg_mul,
      Int.sub_neg,Int.add_neg_eq_sub] <;>
    have ii := pair29 u.a u.b <;> have ii' := f u.a u.b <;>
    have ii2 := pair29 u.c u.d <;> have ii2' := f u.c u.d <;>
    have jj := pair29 u.a u.c <;> have jj' := f u.a u.c <;>
    have jj2 := pair29 u.b u.d <;> have jj2' := f u.b u.d <;>
    have kk := pair29 u.a u.d <;> have kk' := f u.a u.d <;>
    have kk2 := pair29 u.b u.c <;> have kk2' := f u.b u.c <;> omega

theorem wordNorm (w : Word) : normQ (quat w) = 5^w.length := by
  induction w with
  | nil => rfl
  | cons v w ih => rw [quat,stepNorm,ih,List.length_cons,Int.pow_succ,Int.mul_comm]

theorem oddNonsquare (x : Int) (n : Nat) (h : n % 2 = 1) : x*x ≠ 5^n := by
  have aux (k : Nat) : (5:Int)^(2*k+1)%3 = 2 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show 2*(k+1)+1=2*k+1+1+1 by omega,Int.pow_succ,Int.pow_succ]
      rw [Int.mul_emod,Int.mul_emod (5^(2*k+1)) 5,ih]
      decide
  intro bad
  have e : x*x%3 = 2 := by rw [bad,show n=2*(n/2)+1 by omega,aux]
  rw [Int.mul_emod] at e
  have cases3 : x%3 = 0 ∨ x%3 = 1 ∨ x%3 = 2 := by omega
  rcases cases3 with r|r|r <;> rw [r] at e <;> omega

theorem divSq (q x : Int) (div : q ∣ x) (hx : x ≠ 0) : q*q ≤ x*x := by
  obtain ⟨k,e⟩ := div
  have kn : k ≠ 0 := by intro h; rw [h,Int.mul_zero] at e; exact hx e
  have pos : 0 < k*k := by
    have a := sqNonneg k
    have ne : k*k ≠ 0 := fun z => (Int.mul_eq_zero.mp z).elim kn kn
    omega
  have b := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k*k by omega) (sqNonneg q)
  rw [Int.mul_one] at b
  rw [e,show q*k*(q*k)=q*q*(k*k) by ac_rfl]
  exact b

def trivialWord (q : Int) (w : Word) :=
  q ∣ (quat w).b ∧ q ∣ (quat w).c ∧ q ∣ (quat w).d

theorem oddRelation (q : Int) (w : Word) (h : w.length % 2 = 1) (ret : trivialWord q w) :
    q*q ≤ (5:Int)^w.length := by
  let v := quat w
  have val : v.a*v.a+v.b*v.b+v.c*v.c+v.d*v.d = (5:Int)^w.length := wordNorm w
  have p := sqNonneg v.a
  have u := sqNonneg v.b
  have y := sqNonneg v.c
  have z := sqNonneg v.d
  by_cases hb : v.b ≠ 0
  · have := divSq q v.b ret.1 hb; omega
  by_cases hc : v.c ≠ 0
  · have := divSq q v.c ret.2.1 hc; omega
  by_cases hd : v.d ≠ 0
  · have := divSq q v.d ret.2.2 hd; omega
  have e : v.b = 0 ∧ v.c = 0 ∧ v.d = 0 := by omega
  rw [e.1,e.2.1,e.2.2,Int.zero_mul,Int.add_zero,Int.add_zero,Int.add_zero] at val
  exact False.elim (oddNonsquare v.a _ h val)

theorem sameSign (q : Int) (w : Word) (short : (5:Int)^w.length < q*q)
    (ret : trivialWord q w) : (-1:Int)^w.length = 1 := by
  have ev : w.length % 2 = 0 := by
    by_cases e : w.length % 2 = 1
    · have := oddRelation q w e ret; omega
    · omega
  have aux (u : Nat) : (-1:Int)^(2*u)=1 := by
    induction u with
    | zero => rfl
    | succ u ih => rw [Nat.mul_add, Nat.mul_one, Int.pow_succ, Int.pow_succ, ih]; decide
  rw [show w.length = 2*(w.length/2) by omega,aux]

def stars (d k : Nat) := choose (d+k) d
def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m+1 => sumN f m + f m

theorem starZero (d : Nat) : stars d 0 = 1 := diag d
theorem starLeft (k : Nat) : stars 0 k = 1 := by cases k <;> simp [stars,choose]

theorem pascal (d k : Nat) :
    stars (d+1) (k+1) = stars d (k+1) + stars (d+1) k := by
  unfold stars
  rw [show d+1+(k+1) = (d+(k+1))+1 by omega,
    show d+1+k = d+(k+1) by omega,choose]

theorem hockey (h m : Nat) : sumN (stars h) (m+1) = stars (h+1) m := by
  induction m with
  | zero => simp [sumN,starZero]
  | succ m ih => rw [sumN,ih,pascal]; omega

theorem sumShift (f : Nat → Nat) (k : Nat) : sumN f (k+1) =
    f 0 + sumN (fun j => f (j+1)) k := by
  induction k with
  | zero => simp [sumN]
  | succ k ih =>
    rw [sumN,ih]
    conv => rhs; rhs; rw [sumN]
    omega

theorem sumAdd (f g : Nat → Nat) (k : Nat) :
    sumN (fun j => f j + g j) k = sumN f k + sumN g k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumN,ih]; omega

def convolution (a h m : Nat) :=
  sumN (fun j => stars h j * stars a (m-j)) (m+1)

theorem convZero (a m : Nat) : convolution a 0 m = stars (a+1) m := by
  induction m with
  | zero => simp [convolution,sumN,starZero]
  | succ m ih =>
    unfold convolution at *
    rw [sumShift,pascal,← ih]
    simp only [Nat.sub_zero, Nat.succ_sub_succ,starLeft,Nat.one_mul]

theorem convStep (a h m : Nat) :
    convolution a (h+1) (m+1) = convolution a h (m+1) + convolution a (h+1) m := by
  unfold convolution
  rw [sumShift, sumShift (fun j => stars h j * stars a (m+1-j))]
  simp only [starZero, Nat.sub_zero, Nat.succ_sub_succ, pascal h, Nat.add_mul]
  rw [sumAdd, Nat.add_assoc]

theorem vandermonde (a h m : Nat) : convolution a h m = stars (h+1+a) m := by
  induction h generalizing m with
  | zero => rw [convZero, show 0+1+a=a+1 by omega]
  | succ h ih =>
    induction m with
    | zero => simp [convolution,sumN,starZero]
    | succ m im =>
      rw [convStep,ih,im, show h+1+1+a=h+1+a+1 by omega, pascal]

theorem totalMass30 (a h m : Nat) :
    stars (h+1) a * convolution a h m = stars (h+1) (a+m) * stars a m := by
  rw [vandermonde]
  unfold stars
  rw [Nat.add_assoc (h+1) a m]
  exact nested (h+1) (a+m) a

theorem ordered30 (a m j : Nat) (h : j < m) :
    stars a (m-(j+1)) ≤ stars a (m-j) := by
  rw [show m-j=m-(j+1)+1 by omega]
  cases a with
  | zero => simp [starLeft]
  | succ a => rw [pascal]; omega

def den26 (m p q : Int) := p*(4*m*q-p)
def num26 (m p q y d : Int) := den26 m p q * (y*y) + (2*q*d-p*y)*(2*q*d-p*y)
def core26 (m p q y d : Int) := p*y*(m*y-d)+q*d*d

theorem clear26 (m p q y d : Int) :
    num26 m p q y d = 4*q*core26 m p q y d := by
  have two (x : Int) : 2*x=x+x := by omega
  have four (x : Int) : 4*x=x+x+x+x := by omega
  simp only [num26,core26,den26,two,four,Int.add_mul,Int.mul_add,Int.mul_sub,
    Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
  omega

theorem invariant26 (m p q y d z e : Int)
    (deriv : q*(d-e) = p*y) (recStep : m*(z-y) = e) :
    num26 m p q z e = num26 m p q y d := by
  rw [clear26,clear26]
  have h1 : m*z-e=m*y := by rw [Int.mul_sub] at recStep; omega
  have h2 : m*y+e=m*z := by omega
  have h3 : p*z*(m*y)=p*y*(m*y+e) := by rw [h2]; ac_rfl
  have h4 := congrArg (fun t => t*(d+e)) deriv
  change q*(d-e)*(d+e) = p*y*(d+e) at h4
  rw [Int.mul_assoc,Int.sub_mul,Int.mul_add d,Int.mul_add e,Int.mul_comm e d,
      show d*d+d*e-(d*e+e*e)=d*d-e*e by omega, Int.mul_sub, Int.mul_add] at h4
  unfold core26
  rw [h1,h3,Int.mul_add (p*y),Int.mul_sub,Int.mul_assoc q e,Int.mul_assoc q d]
  apply congrArg (fun u : Int => 4*q*u)
  omega

theorem under26 {m p q M y d : Int}
    (hp : 0 < p) (hm : p < 4*m*q) (h : num26 m p q y d < den26 m p q*M) :
    y*y < M := by
  have hd : 0 < den26 m p q := Int.mul_pos hp (by omega)
  have e := sqNonneg (2*q*d-p*y)
  by_cases b : M ≤ y*y
  · have u := Int.mul_le_mul_of_nonneg_left b (Int.le_of_lt hd)
    unfold num26 at h
    omega
  · omega

theorem next26 {m p q M y d : Int}
    (hp : 0 < p) (hq : 0 < q) (hm : p < 4*m*q)
    (h : num26 m p q y d < den26 m p q*M) :
    num26 (m+1) p q y d < den26 (m+1) p q*M := by
  have h1 := under26 hp hm h
  have mono : den26 m p q ≤ den26 (m+1) p q := by
    unfold den26
    apply Int.mul_le_mul_of_nonneg_left _ (Int.le_of_lt hp)
    rw [Int.mul_add,Int.add_mul,Int.mul_one]
    omega
  have h2 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt h1)
    (show 0 ≤ den26 (m+1) p q-den26 m p q by omega)
  rw [Int.sub_mul,Int.sub_mul] at h2
  unfold num26 at *
  omega

theorem laguerreTail26 (p q M : Int) (y d : Nat → Int) (m n : Nat)
    (hp : 0 < p) (hq : 0 < q) (hm : p < 4*(m:Int)*q)
    (start : num26 m p q (y m) (d m) < den26 m p q*M)
    (deriv : ∀ i, m ≤ i → i < n → q*(d i-d (i+1)) = p*y i)
    (recur : ∀ i, m ≤ i → i < n → ((i:Int)+1)*(y (i+1)-y i) = d (i+1))
    (le : m ≤ n) : y n * y n < M := by
  have aux (k : Nat) (hk : m ≤ k) (kn : k ≤ n) :
      p < 4*(k:Int)*q ∧ num26 k p q (y k) (d k) < den26 k p q*M := by
    induction k with
    | zero =>
      have eq : m=0 := by omega
      rw [← eq]
      exact ⟨hm,start⟩
    | succ k ih =>
      by_cases eq : m=k+1
      · rw [← eq]; exact ⟨hm,start⟩
      have h := ih (by omega) (by omega)
      rw [Int.natCast_succ]
      constructor
      · have u := h.1
        rw [Int.mul_add,Int.add_mul,Int.mul_one]
        omega
      · rw [invariant26 _ p q (y k) (d k) _ _ (deriv k (by omega) kn) (recur k (by omega) kn)]
        exact next26 hp hq h.1 h.2
  have h := aux n le (by omega)
  exact under26 hp h.1 h.2
end NewF
