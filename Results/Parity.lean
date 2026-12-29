import Std

namespace Parity

def choose : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, j+1 => choose n (j+1) + choose n j

def weight (n j : Nat) : Int := (-1 : Int)^j * (choose n j : Int)

def prefixSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k+1 => prefixSum f k + f k

def diff : Nat → (Nat → Int) → Nat → Int
  | 0, f, x => f x
  | n+1, f, x => diff n f x - diff n f (x+1)

theorem chooseAbove (n j : Nat) (hj : n < j) : choose n j = 0 := by
  induction n generalizing j with
  | zero => cases j with
    | zero => omega
    | succ j => rfl
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j => rw [choose, ih (j+1) (by omega), ih j (by omega)]

theorem weightZero (n : Nat) : weight n 0 = 1 := by
  cases n <;> simp [weight,choose]

theorem weightNext (n j : Nat) :
    weight (n+1) (j+1) = weight n (j+1) - weight n j := by
  unfold weight
  rw [choose, Int.natCast_add, Int.mul_add]
  rw [Int.pow_succ]
  simp only [Int.mul_neg, Int.mul_one, Int.neg_mul]
  omega

theorem shiftSum (n : Nat) (f : Nat → Int) (k : Nat) :
    prefixSum (fun j => weight (n+1) j * f j) (k+1) =
      prefixSum (fun j => weight n j * f j) (k+1) -
      prefixSum (fun j => weight n j * f (j+1)) k := by
  induction k with
  | zero => simp [prefixSum,weightZero]
  | succ k ih =>
    conv => rhs; lhs; rw [prefixSum]
    conv => rhs; rhs; rw [prefixSum]
    rw [prefixSum, ih, weightNext, Int.sub_mul]
    omega

theorem binomialDifference (n : Nat) (f : Nat → Int) (x : Nat) :
    prefixSum (fun j => weight n j * f (x+j)) (n+1) = diff n f x := by
  induction n generalizing x with
  | zero => simp [prefixSum,weightZero,diff]
  | succ n ih =>
    have last : weight n (n+1) = 0 := by
      simp [weight,chooseAbove n (n+1) (by omega)]
    have sh (j : Nat) : x + (j+1) = (x+1) + j := by omega
    rw [shiftSum n (fun j => f (x+j)) (n+1), prefixSum, last, ih, diff]
    have heq : (fun j => weight n j * f (x + (j+1))) =
        (fun j => weight n j * f (x+1+j)) := by
      funext j
      rw [sh j]
    rw [heq, ih, Int.zero_mul, Int.add_zero]

theorem diffAdd (n : Nat) (f g : Nat → Int) (x : Nat) :
    diff n (fun j => f j + g j) x = diff n f x + diff n g x := by
  induction n generalizing x with
  | zero => rfl
  | succ m ih => simp only [diff, ih]; omega

theorem diffScale (n : Nat) (a : Int) (f : Nat → Int) (x : Nat) :
    diff n (fun j => a * f j) x = a * diff n f x := by
  induction n generalizing x with
  | zero => rfl
  | succ m ih => simp only [diff, ih, Int.mul_sub]

theorem diffIndex (n : Nat) (f : Nat → Int) (x : Nat) :
    diff (n+1) (fun j => (j:Int) * f j) x =
    (x:Int) * diff (n+1) f x - ((n:Int)+1) * diff n f (x+1) := by
  induction n generalizing x with
  | zero =>
    simp only [diff, Int.natCast_zero, Int.natCast_add, Int.natCast_one, Int.add_mul,
      Int.mul_sub, Int.one_mul, Int.zero_mul]
    omega
  | succ m ih =>
    rw [diff, ih, ih]
    simp only [diff, Int.natCast_add, Int.natCast_one, Int.add_mul,
      Int.mul_sub, Int.one_mul]
    omega

def Gone (n : Nat) (f : Nat → Int) : Prop := ∀ x, diff n f x = 0

theorem goneLater {m n : Nat} {f : Nat → Int} (h : Gone m f)
    (hm : m ≤ n) : Gone n f := by
  induction hm with
  | refl => exact h
  | step _ ih =>
    intro x
    rw [diff, ih, ih, Int.sub_zero]

theorem goneIndex {m : Nat} {f : Nat → Int} (h : Gone m f) :
    Gone (m+1) (fun j => (j:Int) * f j) := by
  intro x
  rw [diffIndex, diff, h x, h (x+1)]
  simp

def eval : List Int → Nat → Int
  | [], _ => 0
  | a::p, j => a + (j:Int) * eval p j

theorem polynomialOrder (p : List Int) : Gone p.length (eval p) := by
  induction p with
  | nil => intro x; rfl
  | cons a p ih =>
    intro x
    have heq : eval (a::p) = (fun j : Nat => a + (j:Int) * eval p j) := rfl
    have hc : Gone 1 (fun _ => a) := by intro t; simp [diff]
    rw [heq, List.length_cons, diffAdd _ (fun _ => a) (fun j : Nat => (j:Int) * eval p j),
        goneIndex ih x, goneLater hc (show 1 ≤ p.length+1 by omega) x, Int.add_zero]

theorem goneProduct {m : Nat} {f : Nat → Int} (hf : Gone m f)
    (N : Nat) (q : List Int) (hq : q.length ≤ N+1) :
    Gone (N+m) (fun j => eval q j * f j) := by
  induction N generalizing q with
  | zero =>
    cases q with
    | nil =>
      intro x
      simp only [eval]
      rw [diffScale, Int.zero_mul]
    | cons a q =>
      have : q = [] := by simp at hq; exact hq
      subst q
      intro x
      simp only [Nat.zero_add, eval, Int.mul_zero, Int.add_zero]
      rw [diffScale, hf x, Int.mul_zero]
  | succ N ih =>
    cases q with
    | nil =>
      intro x
      simp only [eval]
      rw [diffScale, Int.zero_mul]
    | cons a q =>
      simp only [List.length_cons] at hq
      have gh := goneIndex (ih q (by omega))
      have heq : (fun j : Nat => eval (a::q) j * f j) =
          (fun j : Nat => a * f j + (j:Int) * (eval q j * f j)) := by
        funext j
        simp only [eval, Int.add_mul, Int.mul_assoc]
      intro x
      rw [heq, Nat.succ_add,
        diffAdd _ (fun j => a * f j) (fun j : Nat => (j:Int) * (eval q j * f j)),
        gh x, Int.add_zero, diffScale, goneLater hf (show m ≤ (N+m)+1 by omega) x, Int.mul_zero]

theorem alternatingKernel (N h : Nat) (p q : List Int)
    (hp : p.length ≤ h) (hq : q.length ≤ N+1) :
    prefixSum (fun j => weight (N+h) j * eval p j * eval q j) (N+h+1) = 0 := by
  have vanish := goneProduct (goneLater (polynomialOrder p) hp) N q hq
  have hv := binomialDifference (N+h) (fun j => eval q j * eval p j) 0
  rw [vanish 0] at hv
  simp only [Nat.zero_add] at hv
  have heq : (fun j => weight (N+h) j * eval p j * eval q j) =
             (fun j => weight (N+h) j * (eval q j * eval p j)) := by
    funext j
    rw [Int.mul_assoc, Int.mul_comm (eval p j)]
  rw [heq]
  exact hv

def perturb (n : Nat) (p : List Int) (base : Nat → Int) (j : Nat) : Int :=
  base j + weight n j * eval p j

theorem prefixAdd (f g : Nat → Int) (n : Nat) :
    prefixSum (fun j => f j + g j) n = prefixSum f n + prefixSum g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [prefixSum, ih]; omega

theorem preserveTests (N h : Nat) (p q : List Int) (base : Nat → Int)
    (hp : p.length ≤ h) (hq : q.length ≤ N+1) :
    prefixSum (fun j => perturb (N+h) p base j * eval q j) (N+h+1) =
      prefixSum (fun j => base j * eval q j) (N+h+1) := by
  simp only [perturb, Int.add_mul]
  rw [prefixAdd, alternatingKernel N h p q hp hq, Int.add_zero]

theorem weightNonzero (n j : Nat) (hj : j ≤ n) : weight n j ≠ 0 := by
  have pos : 0 < choose n j := by
    induction n generalizing j with
    | zero =>
      have : j = 0 := by omega
      subst j
      exact Nat.lt_succ_self _
    | succ n ih =>
      cases j with
      | zero => exact Nat.lt_succ_self _
      | succ j =>
        rw [choose]
        have := ih j (by omega)
        omega
  have sign (k : Nat) : (-1 : Int)^k ≠ 0 := by
    induction k with
    | zero => decide
    | succ k ih => rw [Int.pow_succ]; exact Int.mul_ne_zero ih (by decide)
  exact Int.mul_ne_zero (sign j) (Int.ofNat_ne_zero.mpr (by omega))

theorem leadingDifference (p : List Int) (a : Int) (ha : a ≠ 0) (x : Nat) :
    diff p.length (eval (p ++ [a])) x ≠ 0 := by
  induction p generalizing x with
  | nil => simpa [diff,eval]
  | cons b p ih =>
    have d : Gone (p.length+1) (eval (p ++ [a])) := by
      simpa only [List.length_append, List.length_cons, List.length_nil] using
        polynomialOrder (p ++ [a])
    have hc : Gone 1 (fun _ => b) := by intro t; simp [diff]
    have heq : eval ((b::p) ++ [a]) =
        (fun j : Nat => b + (j:Int) * eval (p ++ [a]) j) := rfl
    rw [List.length_cons, heq,
      diffAdd _ (fun _ => b) (fun j : Nat => (j:Int) * eval (p ++ [a]) j),
      goneLater hc (show 1 ≤ p.length+1 by omega) x, diffIndex, d x,
      Int.mul_zero, Int.zero_add, Int.zero_sub]
    exact Int.neg_ne_zero.mpr (Int.mul_ne_zero (by omega) (ih _))

theorem vanishingBlock (f : Nat → Int) (n x : Nat)
    (hz : ∀ j, x ≤ j → j ≤ x+n → f j = 0) : diff n f x = 0 := by
  induction n generalizing x with
  | zero => exact hz x (by omega) (by omega)
  | succ n ih =>
    rw [diff, ih x (by intros j h1 h2; exact hz j h1 (by omega)),
        ih (x+1) (by intros j h1 h2; exact hz j (by omega) (by omega))]
    rfl

theorem dropTrailing (p : List Int) (j : Nat) : eval (p ++ [0]) j = eval p j := by
  induction p with
  | nil => simp [eval]
  | cons a p ih => simp [eval,ih]

theorem noRelation (N h : Nat) (p : List Int) (hp : p.length ≤ h)
    (hz : ∀ j, j < h → weight (N+h) j * eval p j = 0) :
    ∀ c ∈ p, c = 0 := by
  have he (j : Nat) (hj : j < h) : eval p j = 0 := by
    by_cases e : eval p j = 0
    · exact e
    · exact False.elim (Int.mul_ne_zero (weightNonzero (N+h) j (by omega)) e (hz j hj))
  clear hz
  suffices aux : ∀ q : List Int, q.length ≤ h →
      (∀ j, j < h → eval q.reverse j = 0) → ∀ c ∈ q.reverse, c = 0 by
    simpa using aux p.reverse (by simpa using hp) (by simpa using he)
  intro q
  induction q with
  | nil => simp
  | cons a q ih =>
    intro qlen zero c hc
    simp only [List.reverse_cons] at zero hc
    have small : q.reverse.length < h := by simp only [List.length_reverse]; simp only [List.length_cons] at qlen; omega
    have ha : a = 0 := by
      by_cases e : a = 0
      · exact e
      · exact False.elim (leadingDifference q.reverse a e 0
          (vanishingBlock _ _ _ (by intros j h1 h2; exact zero j (by omega))))
    subst a
    simp only [dropTrailing] at zero
    rcases List.mem_append.mp hc with hq | last
    · exact ih (by simpa using Nat.le_of_lt small) zero c hq
    · simpa using last

def combine (a : Int) : List Int → List Int → List Int
  | [], _ => []
  | x::p, [] => x::p
  | x::p, y::q => (x+a*y) :: combine a p q

theorem combineSpec (a : Int) (p q : List Int) (hq : q.length ≤ p.length) (x : Nat) :
    (combine a p q).length = p.length ∧
    eval (combine a p q) x = eval p x + a * eval q x := by
  induction p generalizing q with
  | nil =>
    have : q = [] := by simpa using hq
    subst q
    simp [combine,eval]
  | cons b p ih =>
    cases q with
    | nil => simp [combine,eval]
    | cons c q =>
      obtain ⟨len, val⟩ := ih q (by simpa using hq)
      simp only [combine, List.length_cons, len, eval, val, Int.mul_add]
      have swap : (x:Int) * (a * eval q x) = a * ((x:Int) * eval q x) := by ac_rfl
      rw [swap]
      constructor
      · exact True.intro
      · omega

def timesRoot (r : Nat) (q : List Int) := combine (-(r:Int)) (0::q) q

theorem timesRootSpec (r : Nat) (q : List Int) (x : Nat) :
    (timesRoot r q).length = q.length+1 ∧
    eval (timesRoot r q) x = ((x:Int)-(r:Int)) * eval q x := by
  obtain ⟨len, val⟩ := combineSpec (-(r:Int)) (0::q) q (by simp) x
  exact ⟨len, by simpa only [timesRoot, Int.add_mul, eval,Int.zero_add,Int.neg_mul,Int.sub_mul,Int.sub_eq_add_neg] using val⟩

def annihilates (N h : Nat) (v : Nat → Int) : Prop :=
  ∀ q : List Int, q.length ≤ N+1 →
    prefixSum (fun j => v j * eval q j) (N+h+1) = 0

theorem lastZero (N h : Nat) (v : Nat → Int)
    (hv : annihilates N h v) (hz : ∀ j, j < N+h → v j = 0) : v (N+h) = 0 := by
  have sum0 (m : Nat) (hm : m ≤ N+h) : prefixSum v m = 0 := by
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [prefixSum, ih (by omega), hz k (by omega), Int.add_zero]
  have t := hv [1] (by simp)
  simp only [eval, Int.mul_zero, Int.add_zero, Int.mul_one] at t
  rw [prefixSum, sum0 _ (by omega), Int.zero_add] at t
  exact t

theorem firstCoordinates (N h : Nat) (v : Nat → Int)
    (hv : annihilates N h v) (hz : ∀ j, j < h → v j = 0) :
    ∀ j, j ≤ N+h → v j = 0 := by
  induction N generalizing v with
  | zero =>
    intro j hj
    have last := lastZero 0 h v hv (by intro i hi; exact hz i (by omega))
    by_cases equal : j = 0+h
    · rw [equal]; exact last
    · exact hz j (by omega)
  | succ n ih =>
    let t := n+h+1
    let w := fun j : Nat => v j * ((j:Int)-(t:Int))
    have hw : annihilates n h w := by
      intro q hq
      have test := hv (timesRoot t q) (by
        rw [(timesRootSpec t q 0).1]
        omega)
      rw [show n.succ+h = t by unfold t; omega, prefixSum] at test
      have same : (fun j => v j * eval (timesRoot t q) j) =
                  (fun j => w j * eval q j) := by
        funext j
        rw [(timesRootSpec t q j).2, ← Int.mul_assoc]
      rw [same, (timesRootSpec t q t).2, Int.sub_self, Int.zero_mul,
          Int.mul_zero, Int.add_zero] at test
      exact test
    have before : ∀ j, j < n.succ+h → v j = 0 := by
      intro j hj
      have eq := ih w hw (by intro i hi; unfold w; rw [hz i hi, Int.zero_mul]) j (by omega)
      by_cases e : v j = 0
      · exact e
      · exact False.elim (Int.mul_ne_zero e (show (j:Int)-(t:Int) ≠ 0 by unfold t; omega) eq)
    intro j hj
    by_cases e : j = n.succ+h
    · rw [e]; exact lastZero _ _ _ hv before
    · exact before j (by omega)

def nodePoly : Nat → List Int
  | 0 => [1]
  | n+1 => timesRoot n (nodePoly n)

theorem nodeLength (n : Nat) : (nodePoly n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nodePoly, (timesRootSpec _ _ 0).1, ih]

theorem nodeRoot (n x : Nat) (hx : x < n) : eval (nodePoly n) x = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [nodePoly, (timesRootSpec _ _ x).2]
    by_cases e : x = n
    · rw [e, Int.sub_self, Int.zero_mul]
    · rw [ih (by omega), Int.mul_zero]

theorem nodeNonzero (n x : Nat) (hx : n ≤ x) : eval (nodePoly n) x ≠ 0 := by
  induction n with
  | zero => simp [nodePoly,eval]
  | succ n ih =>
    rw [nodePoly, (timesRootSpec _ _ x).2]
    exact Int.mul_ne_zero (by omega) (ih (by omega))

theorem scaledEval (p : List Int) (a : Int) (x : Nat) :
    eval (p.map (fun c => a*c)) x = a * eval p x := by
  induction p with
  | nil => simp [eval]
  | cons c p ih =>
    simp only [List.map_cons, eval, ih, Int.mul_add]
    ac_rfl

theorem interpolate (T n : Nat) (v : Nat → Int) (hn : n ≤ T+1) :
    ∃ (d : Int) (p : List Int), d ≠ 0 ∧ p.length ≤ n ∧
      ∀ j, j < n → d * v j = weight T j * eval p j := by
  induction n with
  | zero => exact ⟨1,[],by decide, Nat.le_refl 0, fun j hj => by omega⟩
  | succ n ih =>
    obtain ⟨d,p,hd,hp,fit⟩ := ih (by omega)
    let a := d*v n - weight T n * eval p n
    let b := weight T n * eval (nodePoly n) n
    let q := (nodePoly n).map (fun c => a*c)
    have hb : b ≠ 0 := Int.mul_ne_zero (weightNonzero T n (by omega))
      (nodeNonzero n n (Nat.le_refl n))
    have lq : q.length = n+1 := by unfold q; rw [List.length_map, nodeLength]
    have spec (x : Nat) := combineSpec b q p (by omega) x
    refine ⟨b*d,combine b q p, Int.mul_ne_zero hb hd, by rw [(spec n).1,lq]; exact Nat.le_refl _, ?_⟩
    intro j hj
    rw [(spec j).2, Int.mul_assoc b d, Int.mul_add]
    unfold q
    rw [scaledEval]
    by_cases e : j = n
    · subst j
      have swap : weight T n * (a * eval (nodePoly n) n) = b * a := by
        unfold b
        ac_rfl
      have swap' : weight T n * (b * eval p n) = b * (weight T n * eval p n) := by ac_rfl
      rw [swap, swap']
      unfold a
      rw [Int.mul_sub]
      omega
    · rw [nodeRoot n j (by omega), Int.mul_zero, Int.mul_zero, Int.zero_add,
          fit j (by omega)]
      ac_rfl

theorem residualSum (n : Nat) (v w : Nat → Int) (d : Int) (q : List Int) :
    prefixSum (fun j => (d * v j - w j) * eval q j) n =
    d * prefixSum (fun j => v j * eval q j) n -
      prefixSum (fun j => w j * eval q j) n := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [prefixSum, ih]
    conv => rhs; lhs; rhs; rw [prefixSum]
    conv => rhs; rhs; rw [prefixSum]
    rw [Int.sub_mul, Int.mul_assoc d, Int.mul_add]
    omega

theorem zeroPrefix (n : Nat) (f : Nat → Int) (hf : ∀ j, j < n → f j = 0) :
    prefixSum f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixSum, ih (by intro i hi; exact hf i (by omega)), hf n (by omega), Int.add_zero]

theorem kernelClassification (N h : Nat) (v : Nat → Int) :
    annihilates N h v ↔
    ∃ (d : Int) (p : List Int), d ≠ 0 ∧ p.length ≤ h ∧
      ∀ j, j ≤ N+h → d * v j = weight (N+h) j * eval p j := by
  constructor
  · intro hv
    obtain ⟨d,p,hd,hp,fit⟩ := interpolate (N+h) h v (by omega)
    let w := fun j => weight (N+h) j * eval p j
    let r := fun j => d * v j - w j
    have hr : annihilates N h r := by
      intro q hq
      unfold r
      rw [residualSum, hv q hq]
      unfold w
      rw [alternatingKernel N h p q hp hq, Int.mul_zero, Int.sub_zero]
    have hz : ∀ j, j < h → r j = 0 := by
      intro j hj
      unfold r w
      rw [fit j hj, Int.sub_self]
    refine ⟨d,p,hd,hp,?_⟩
    intro j hj
    have diff0 := firstCoordinates N h r hr hz j hj
    unfold r w at diff0
    omega
  · rintro ⟨d,p,hd,hp,fit⟩ q hq
    let w := fun j => weight (N+h) j * eval p j
    have z := residualSum (N+h+1) v w d q
    have zero (j : Nat) (hj : j < N+h+1) : (d * v j - w j) * eval q j = 0 := by
      unfold w
      rw [fit j (by omega), Int.sub_self, Int.zero_mul]
    rw [zeroPrefix _ _ zero] at z
    unfold w at z
    rw [alternatingKernel N h p q hp hq, Int.sub_zero] at z
    by_cases e : prefixSum (fun j => v j * eval q j) (N+h+1) = 0
    · exact e
    · exact False.elim (Int.mul_ne_zero hd e z.symm)

theorem positiveKernel (N h : Nat) (v : Nat → Int) (hv : annihilates N h v) :
    ∃ (d : Int) (p : List Int), 0 < d ∧ p.length ≤ h ∧
      ∀ j, j ≤ N+h → d * v j = weight (N+h) j * eval p j := by
  obtain ⟨d,p,hd,hp,fit⟩ := (kernelClassification N h v).mp hv
  by_cases pos : 0 < d
  · exact ⟨d,p,pos,hp,fit⟩
  · refine ⟨-d,p.map (fun c => (-1:Int)*c),by omega,by simpa using hp,?_⟩
    intro j hj
    rw [scaledEval, Int.neg_mul, fit j hj, Int.neg_mul, Int.one_mul, Int.mul_neg]

theorem signPower (j : Nat) :
    (-1:Int)^j = if j % 2 = 0 then 1 else -1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Int.pow_succ, ih]
    split <;> split <;> first | omega | decide

def parityBound (T j : Nat) (d b z : Int) : Prop :=
  if j % 2 = 0 then -(d*b) ≤ (choose T j : Int) * z
  else (choose T j : Int) * z ≤ d*b

theorem signConstraint (T j : Nat) (d b v z : Int)
    (hd : 0 < d) (fit : d*v = weight T j * z) :
    0 ≤ b+v ↔ parityBound T j d b z := by
  have pos : 0 ≤ b+v ↔ 0 ≤ d*(b+v) := by
    constructor
    · exact fun hh => Int.mul_nonneg (by omega) hh
    · intro hh
      by_cases h : 0 ≤ b+v
      · exact h
      · have := Int.mul_neg_of_pos_of_neg hd (show b+v < 0 by omega)
        omega
  rw [pos, Int.mul_add, fit, weight, signPower, parityBound]
  split <;> simp only [Int.neg_mul, Int.one_mul] <;> omega

theorem feasibleKernel (N h : Nat) (base v : Nat → Int) :
    (annihilates N h v ∧ ∀ j, j ≤ N+h → 0 ≤ base j + v j) ↔
    ∃ (d : Int) (p : List Int), 0 < d ∧ p.length ≤ h ∧
      ∀ j, j ≤ N+h → d * v j = weight (N+h) j * eval p j ∧
        parityBound (N+h) j d (base j) (eval p j) := by
  constructor
  · rintro ⟨hv,nonneg⟩
    obtain ⟨d,p,hd,hp,fit⟩ := positiveKernel N h v hv
    refine ⟨d,p,hd,hp,?_⟩
    intro j hj
    exact ⟨fit j hj,(signConstraint _ _ _ _ _ _ hd (fit j hj)).mp (nonneg j hj)⟩
  · rintro ⟨d,p,hd,hp,fit⟩
    refine ⟨(kernelClassification N h v).mpr ⟨d,p,by omega,hp,fun j hj => (fit j hj).1⟩,?_⟩
    intro j hj
    exact (signConstraint _ _ _ _ _ _ hd (fit j hj).1).mpr (fit j hj).2

end Parity

namespace FixedSites
open Parity

def factor (m : Nat) (b : Bool) : List Int :=
  if b then [1,1] else [(m:Int)+1,-1]

theorem coin (m j : Nat) (hj : j ≤ m) :
    eval (factor m true) j = (j:Int)+1 ∧
    eval (factor m false) j = (m:Int)+1-j ∧
    0 < eval (factor m true) j ∧ 0 < eval (factor m false) j ∧
    eval (factor m true) j + eval (factor m false) j = (m:Int)+2 := by
  simp [factor,eval]
  omega

def word (m : Nat) : List Bool → Nat → Int
  | [], _ => 1
  | b :: bs, j => eval (factor m b) j * word m bs j

theorem wordOrder (m : Nat) (w : List Bool) : Gone (w.length+1) (word m w) := by
  induction w with
  | nil => intro x; simp [diff,word]
  | cons b w ih =>
    have h := goneProduct ih 1 (factor m b) (by cases b <;> simp [factor])
    rw [List.length_cons, show w.length+1+1 = 1+(w.length+1) by omega]
    exact h

def mass (m : Nat) (t : Int) (j : Nat) :=
  (choose m j : Int) + 1 + t * weight m j

theorem positive (m j : Nat) (t : Int) (ht : -1 ≤ t) (hu : t ≤ 1) :
    0 < mass m t j := by
  unfold mass weight
  rw [signPower]
  have : t = -1 ∨ t = 0 ∨ t = 1 := by omega
  rcases this with rfl|rfl|rfl <;> split <;> simp <;> omega

theorem distinct (m : Nat) (s t : Int) (h : mass m s 0 = mass m t 0) : s = t := by
  simp only [mass,weightZero,Int.mul_one] at h
  omega

def block (m : Nat) (t : Int) (w : List Bool) :=
  prefixSum (fun j => mass m t j * word m w j) (m+1)

theorem scale (t : Int) (f : Nat → Int) (k : Nat) :
    prefixSum (fun j => t * f j) k = t * prefixSum f k := by
  induction k with
  | zero => simp [prefixSum]
  | succ k ih => rw [prefixSum,ih,prefixSum,Int.mul_add]

theorem affine (m : Nat) (t : Int) (w : List Bool) :
    block m t w = block m 0 w + t * diff m (word m w) 0 := by
  have e := binomialDifference m (word m w) 0
  simp only [Nat.zero_add] at e
  unfold block
  simp only [mass, Int.zero_mul, Int.add_zero, Int.add_mul, Int.mul_assoc]
  rw [prefixAdd,scale t (fun j => weight m j * word m w j), e]

theorem short (m : Nat) (t : Int) (w : List Bool) (len : w.length < m) :
    block m t w = block m 0 w := by
  rw [affine,goneLater (wordOrder m w) len 0,Int.mul_zero,Int.add_zero]

theorem equalMass (m : Nat) (hm : 0 < m) (t : Int) :
    prefixSum (mass m t) (m+1) = prefixSum (mass m 0) (m+1) := by
  simpa [block,word] using short m t [] hm

theorem normalizer (m : Nat) : 0 < prefixSum (mass m 0) (m+1) := by
  have aux (n : Nat) : 0 ≤ prefixSum (mass m 0) n := by
    induction n with
    | zero => exact Int.le_refl _
    | succ n ih => rw [prefixSum]; have := positive m n 0 (by decide) (by decide); omega
  rw [prefixSum]
  have := positive m m 0 (by decide) (by decide)
  have := aux m
  omega

abbrev Leaf := List (List Bool)
def longCount (m : Nat) : Leaf → Nat
  | [] => 0
  | w::ws => (if w.length < m then 0 else 1) + longCount m ws

def likelihood (m : Nat) (t : Int) : Leaf → Int
  | [] => 1
  | w::ws => block m t w * likelihood m t ws

theorem unchanged (m : Nat) (t : Int) (ws : Leaf) (h : longCount m ws = 0) :
    likelihood m t ws = likelihood m 0 ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [longCount] at h
    have hw : w.length < m := by split at h <;> omega
    rw [likelihood,likelihood,short m t w hw,ih (by omega)]

theorem midpoint (m : Nat) (ws : Leaf) (h : longCount m ws ≤ 1) :
    likelihood m (-1) ws + likelihood m 1 ws =
      likelihood m 0 ws + likelihood m 0 ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [longCount] at h
    simp only [likelihood]
    by_cases hw : w.length < m
    · rw [short m (-1) w hw, short m 1 w hw, ← Int.mul_add, ← Int.mul_add, ih (by omega)]
    · rw [if_neg hw] at h
      have ht : longCount m ws = 0 := by omega
      have avg : block m (-1) w + block m 1 w = block m 0 w + block m 0 w := by
        rw [affine m (-1),affine m 1,Int.neg_mul,Int.one_mul]
        omega
      rw [unchanged m (-1) ws ht,unchanged m 1 ws ht,← Int.add_mul,avg,Int.add_mul]

def score (m : Nat) (t : Int) : List (Int × Leaf) → Int
  | [] => 0
  | p::ps => p.1 * likelihood m t p.2 + score m t ps

theorem midpointScore (m : Nat) (ps : List (Int × Leaf))
    (h : ∀ p ∈ ps, longCount m p.2 ≤ 1) :
    score m (-1) ps + score m 1 ps = score m 0 ps + score m 0 ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have a := congrArg (fun z => p.1*z) (midpoint m p.2 (h p (.head _)))
    simp only [Int.mul_add] at a
    have b := ih (fun q hq => h q (.tail _ hq))
    simp only [score]
    omega

theorem hidden (m : Nat) (ps : List (Int × Leaf))
    (h : ∀ p ∈ ps, longCount m p.2 ≤ 1) :
    score m 0 ps ≤ max (score m (-1) ps) (score m 1 ps) := by
  have := midpointScore m ps h
  omega

end FixedSites

namespace FixedSites

theorem threeSites :
    let hh := [true,true]
    let v (t : Int) := likelihood 2 t [hh,hh]
    (∀ t : Int, Parity.prefixSum (mass 2 t) (2+1) = 7) ∧
    ([mass 2 (-1) 0,mass 2 (-1) 1,mass 2 (-1) 2] = [1,5,1]) ∧
    ([mass 2 0 0,mass 2 0 1,mass 2 0 2] = [2,3,2]) ∧
    ([mass 2 1 0,mass 2 1 1,mass 2 1 2] = [3,1,3]) ∧
    ([block 2 (-1) hh,block 2 0 hh,block 2 1 hh] = [30,32,34]) ∧
    3136 * ((v (-1) + v 1) - 2*v 0) = 2*(7*4^2)^2 := by
  refine ⟨fun t => ?_,?_⟩
  · rw [equalMass 2 (by decide)]
    decide
  · decide

end FixedSites
