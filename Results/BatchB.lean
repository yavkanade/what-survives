import Std

namespace BatchB

def mismatches {I X : Type} [DecidableEq X] (f g : I → X) : List I → Nat
  | [] => 0
  | i :: xs => (if f i = g i then 0 else 1) + mismatches f g xs

theorem agreement {I X : Type} [DecidableEq X] (f y g : I → X)
    (xs : List I) (n m e s : Nat) (hlen : n ≤ xs.length + e)
    (budget : m + e + 2*s ≤ n)
    (hf : mismatches f y xs ≤ s) (hg : mismatches y g xs ≤ s) :
    m ≤ xs.length - mismatches f g xs := by
  have tri : ∀ l : List I,
      mismatches f g l ≤ mismatches f y l + mismatches y g l := by
    intro l
    induction l with
    | nil => simp [mismatches]
    | cons i l ih =>
      simp only [mismatches]
      by_cases h : f i = y i
      · simp only [h, if_true]
        omega
      · simp only [if_neg h]
        split <;> omega
  have ht := tri xs
  omega

def compatible {I X : Type} (f g : I → X) : List I → Nat → Nat → Nat → Prop
  | [], _, _, _ => True
  | i :: xs, e, s, t =>
      (f i = g i ∧ compatible f g xs e s t) ∨
      (0 < e ∧ compatible f g xs (e-1) s t) ∨
      (0 < s ∧ compatible f g xs e (s-1) t) ∨
      (0 < t ∧ compatible f g xs e s (t-1))

theorem errorCriterion {I X : Type} [DecidableEq X] (f g : I → X)
    (xs : List I) (e s t : Nat) :
    compatible f g xs e s t ↔ mismatches f g xs ≤ e + s + t := by
  induction xs generalizing e s t with
  | nil => simp [compatible, mismatches]
  | cons i xs ih =>
    by_cases he : f i = g i
    · simp only [compatible, mismatches, he, ih, if_true, true_and, eq_self]
      omega
    · simp only [compatible, mismatches, he, ih, if_false, false_and, false_or]
      omega

def received {I X : Type} [DecidableEq X] (f g : I → X) :
    List I → List (Option X) → Nat → Nat → Nat → Prop
  | [], [], _, _, _ => True
  | _::xs, none::ys, e, s, t =>
      0 < e ∧ received f g xs ys (e-1) s t
  | i::xs, (some z)::ys, e, s, t =>
      let a := if f i = z then 0 else 1
      let b := if g i = z then 0 else 1
      a ≤ s ∧ b ≤ t ∧ received f g xs ys e (s-a) (t-b)
  | _, _, _, _, _ => False

theorem wordCriterion {I X : Type} [DecidableEq X] (f g : I → X)
    (xs : List I) (e s t : Nat) :
    (∃ ys, received f g xs ys e s t) ↔ mismatches f g xs ≤ e+s+t := by
  induction xs generalizing e s t with
  | nil => exact ⟨fun _ => Nat.zero_le _, fun _ => ⟨[], trivial⟩⟩
  | cons i xs ih =>
    constructor
    · rintro ⟨ys, hy⟩
      cases ys with
      | nil => exact False.elim hy
      | cons z ys =>
        cases z with
        | none =>
          simp only [received] at hy
          have h := (ih (e-1) s t).mp ⟨ys, hy.2⟩
          simp only [mismatches]
          split <;> omega
        | some z =>
          simp only [received] at hy
          have h := (ih e (s - if f i = z then 0 else 1)
              (t - if g i = z then 0 else 1)).mp ⟨ys, hy.2.2⟩
          by_cases a : f i = z <;> by_cases b : g i = z <;>
            simp [a, b, mismatches] at hy h ⊢ <;> try omega
          all_goals split <;> omega
    · intro h
      simp only [mismatches] at h
      by_cases a : f i = g i
      · rw [if_pos a] at h
        obtain ⟨ys, hy⟩ := (ih e s t).mpr (by omega)
        exact ⟨some (g i) :: ys, by simp [received, a, hy]⟩
      rw [if_neg a] at h
      by_cases he : 0 < e
      · obtain ⟨ys, hy⟩ := (ih (e-1) s t).mpr (by omega)
        exact ⟨none :: ys, by simp [received, he, hy]⟩
      by_cases hs : 0 < s
      · obtain ⟨ys, hy⟩ := (ih e (s-1) t).mpr (by omega)
        exact ⟨some (g i) :: ys, by simp [received, a, hy]; omega⟩
      have ht : 0 < t := by omega
      obtain ⟨ys, hy⟩ := (ih e s (t-1)).mpr (by omega)
      exact ⟨some (f i) :: ys, by simp [received, Ne.symm a, hy]; omega⟩

def rayPow : Nat → Int × Int
  | 0 => (1,0)
  | n+1 => let p := rayPow n
           (-3*p.1 - 4*p.2, 4*p.1 - 3*p.2)

theorem modFive (n : Nat) (k : Int) :
    (rayPow n).1 + 3 * (rayPow n).2 ≠ 5 * k := by
  induction n generalizing k with
  | zero => simp only [rayPow]; omega
  | succ n ih =>
    intro h
    apply ih (2 * (rayPow n).1 - 2 * (rayPow n).2 - k)
    simp only [rayPow] at h
    omega

theorem infiniteOrder (n : Nat) : rayPow (n+1) ≠ ((5 : Int)^(n+1),0) := by
  intro h
  have hm := modFive (n+1) ((5 : Int)^n)
  rw [h] at hm
  apply hm
  simp [Int.pow_succ, Int.mul_comm]

def gmul (p q : Int × Int) : Int × Int :=
  (p.1*q.1 - p.2*q.2, p.1*q.2 + p.2*q.1)
def gpow (p : Int × Int) : Nat → Int × Int
  | 0 => (1, 0)
  | n+1 => gmul p (gpow p n)

theorem rotationOrder :
    gmul (-3,4) (1,-2) = gmul (5,0) (1,2) ∧
    ∀ n : Nat, gpow (-3,4) (n+1) ≠ gpow (5,0) (n+1) := by
  have p (n : Nat) : gpow (-3,4) n = rayPow n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [gpow, ih, rayPow]
      simp only [gmul, Int.neg_mul]
      apply Prod.ext <;> simp only <;> omega
  have q (n : Nat) : gpow (5,0) n = ((5 : Int)^n,0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [gpow, ih]
      simp [gmul, Int.pow_succ, Int.mul_comm]
  refine ⟨by decide, ?_⟩
  intro n
  rw [p, q]
  exact infiniteOrder n

inductive SignTree where
  | tip (guess : Nat)
  | ask (neg tie pos : SignTree)

def guesses : SignTree → List Nat
  | .tip i => [i]
  | .ask a b c => guesses a ++ guesses b ++ guesses c

def within : SignTree → Nat → Prop
  | .tip _, _ => True
  | .ask _ _ _, 0 => False
  | .ask a b c, n+1 => within a n ∧ within b n ∧ within c n

theorem signCapacity (n : Nat) (t : SignTree) (h : within t n) :
    (guesses t).length ≤ 3^n := by
  induction n generalizing t with
  | zero =>
    cases t with
    | tip i => simp [guesses]
    | ask a b c => exact False.elim h
  | succ n ih =>
    rw [Nat.pow_succ]
    cases t with
    | tip i =>
      have h1 := ih (.tip i) (by simp [within])
      omega
    | ask a b c =>
      simp only [within] at h
      have ha := ih a h.1
      have hb := ih b h.2.1
      have hc := ih c h.2.2
      simp only [guesses, List.length_append]
      omega

theorem decodedBound (n : Nat) (t : SignTree) (h : within t n)
    (correct : List Nat) (hu : correct.Nodup)
    (cover : ∀ i ∈ correct, i ∈ guesses t) : correct.length ≤ 3^n := by
  have count : ∀ xs ys : List Nat, xs.Nodup → (∀ i ∈ xs, i ∈ ys) →
      xs.length ≤ ys.length := by
    intro xs ys
    induction xs generalizing ys with
    | nil => simp
    | cons x xs ih =>
      intro hn hc
      obtain ⟨hx,ht⟩ := List.nodup_cons.mp hn
      have hm : x ∈ ys := hc x (by simp)
      have hp : 0 < ys.length := by
        cases ys with
        | nil => simp at hm
        | cons z zs => simp
      have h1 : xs.length ≤ (ys.erase x).length := by
        apply ih _ ht
        intro i hi
        have hne : i ≠ x := by
          intro he
          exact hx (he ▸ hi)
        exact (List.mem_erase_of_ne hne).mpr (hc i (by simp [hi]))
      rw [List.length_erase_of_mem hm] at h1
      simp only [List.length_cons]
      omega
  exact Nat.le_trans (count _ _ hu cover) (signCapacity n t h)

theorem fourCallTail :
    let u := 9801^14 * (10000 + 14*199)
    let v := 10000^15
    964*v < 1000*u ∧ 1000*u < 966*v := by decide

def mag (x : Int) := if x < 0 then -x else x

theorem magCases (x : Int) : (mag x = x ∧ 0 ≤ x) ∨ (mag x = -x ∧ x < 0) := by
  unfold mag
  split <;> omega

theorem amplitude (x y : Int) :
    (mag (mag x - mag y) = mag (x-y) ∧ mag (x-y) ≤ mag (x+y)) ∨
    (mag (mag x - mag y) = mag (x+y) ∧ mag (x+y) ≤ mag (x-y)) := by
  have hx := magCases x
  have hy := magCases y
  have hm := magCases (x-y)
  have hp := magCases (x+y)
  have hu := magCases (mag x - mag y)
  omega

def sq (x : Int) := x*x
def amp (x y : Int) := sq (mag x - mag y)
def signedCost (x y : Int) (takeDiff : Bool) := if takeDiff then sq (x-y) else sq (x+y)
def optSign (x y : Int) : Bool := decide (mag (x-y) ≤ mag (x+y))

theorem sqMag (x : Int) : sq (mag x) = sq x := by
  unfold mag sq
  split
  · exact Int.neg_mul_neg _ _
  · rfl

theorem sqMono {x y : Int} (h : mag x ≤ mag y) : sq x ≤ sq y := by
  have hx : 0 ≤ mag x := by have h' := magCases x; omega
  have hy : 0 ≤ mag y := Int.le_trans hx h
  rw [← sqMag x, ← sqMag y]
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left h hx)
    (Int.mul_le_mul_of_nonneg_right h hy)

theorem bestSign (x y : Int) :
    amp x y = signedCost x y (optSign x y) ∧
    ∀ b, amp x y ≤ signedCost x y b := by
  have ha := amplitude x y
  unfold amp optSign
  rw [← sqMag (mag x - mag y)]
  by_cases h : mag (x-y) ≤ mag (x+y)
  · have e : mag (mag x - mag y) = mag (x-y) := by omega
    rw [e, sqMag]
    constructor
    · simp [signedCost, h]
    · intro b
      cases b with
      | false => exact sqMono h
      | true => exact Int.le_refl _
  · have e : mag (mag x - mag y) = mag (x+y) := by omega
    have g : mag (x+y) ≤ mag (x-y) := by omega
    rw [e, sqMag]
    constructor
    · simp [signedCost, h]
    · intro b
      cases b with
      | false => exact Int.le_refl _
      | true => exact sqMono g

def totalCost {I : Type} (f : I → Int) : List I → Int
  | [] => 0
  | i::xs => f i + totalCost f xs

theorem partition {I : Type} (x y : I → Int) (rows : List I) :
    let A := totalCost (fun i => amp (x i) (y i)) rows
    let D := fun (b : I → Bool) =>
      totalCost (fun i => signedCost (x i) (y i) (b i)) rows
    (∃ b, A = D b) ∧ ∀ b, A ≤ D b := by
  constructor
  · refine ⟨fun i => optSign (x i) (y i), ?_⟩
    have hf : (fun i => amp (x i) (y i)) =
        (fun i => signedCost (x i) (y i) (optSign (x i) (y i))) :=
      funext fun i => (bestSign (x i) (y i)).1
    exact congrArg (fun f => totalCost f rows) hf
  · intro b
    induction rows with
    | nil => exact Int.le_refl 0
    | cons i xs ih => exact Int.add_le_add ((bestSign (x i) (y i)).2 (b i)) ih

def mon (a d : Int) (i : Nat) : Int := a^i * d^(14-i)
def rootFactor (p : Nat → Int) : Int :=
  p 0 + 6*p 2 + 17*p 4 - 3*p 5 + 30*p 6 - 8*p 7 + 32*p 8 -
  7*p 9 + 20*p 10 - 2*p 11 + 7*p 12 + p 14
def fScaled (a d : Int) := a * rootFactor (mon a d)

theorem sqNonneg (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    rw [← Int.neg_mul_neg]
    exact Int.mul_nonneg h' h'

theorem powAdd (a : Int) (i j : Nat) : a^(i+j) = a^i * a^j := by
  induction j with
  | zero => simp [Int.pow_zero]
  | succ j ih =>
    rw [Nat.add_succ, Int.pow_succ, ih, Int.pow_succ a j, Int.mul_assoc]

def halfMon (a d : Int) (i : Nat) := a^i * d^(7-i)

theorem prodMon (a d : Int) (i j : Nat) (hi : i ≤ 7) (hj : j ≤ 7) :
    halfMon a d i * halfMon a d j = mon a d (i+j) := by
  unfold halfMon mon
  rw [show 14 - (i+j) = 7-i + (7-j) by omega, powAdd, powAdd]
  ac_rfl

theorem evenPos (a d : Int) (i : Nat) (hi : i ≤ 7) :
    0 ≤ mon a d (i+i) := by
  rw [← prodMon a d i i hi hi]
  exact sqNonneg _

theorem oddBound (a d : Int) (i : Nat) (hi : i < 7) :
    2*mon a d (i+i+1) ≤ mon a d (i+i) + mon a d (i+i+2) := by
  have h : i ≤ 7 := by omega
  have t := sqNonneg (halfMon a d i - halfMon a d (i+1))
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, prodMon a d i i h h,
      prodMon a d i (i+1) h hi, prodMon a d (i+1) i hi h,
      prodMon a d (i+1) (i+1) hi hi] at t
  rw [show (i+1)+i = i+i+1 by omega,
      show (i+1)+(i+1) = i+i+2 by omega, ← Nat.add_assoc i i 1] at t
  omega

theorem polyBound (a d : Int) (hd : 0 < d) :
    let p := mon a d
    let lo := 2*p 0 + 12*p 2 + 31*p 4 + 49*p 6 + 49*p 8 +
      31*p 10 + 12*p 12 + 2*p 14
    0 < lo ∧ lo ≤ 2 * rootFactor p := by
  have h0 : 0 < mon a d 0 := by
    unfold mon
    rw [Int.pow_zero, Int.one_mul]
    exact Int.pow_pos hd
  have e1 : 0 ≤ mon a d 2 := evenPos a d 1 (by decide)
  have e2 : 0 ≤ mon a d 4 := evenPos a d 2 (by decide)
  have e3 : 0 ≤ mon a d 6 := evenPos a d 3 (by decide)
  have e4 : 0 ≤ mon a d 8 := evenPos a d 4 (by decide)
  have e5 : 0 ≤ mon a d 10 := evenPos a d 5 (by decide)
  have e6 : 0 ≤ mon a d 12 := evenPos a d 6 (by decide)
  have e7 : 0 ≤ mon a d 14 := evenPos a d 7 (by decide)
  have b2 : 2*mon a d 5 ≤ mon a d 4 + mon a d 6 := oddBound a d 2 (by decide)
  have b3 : 2*mon a d 7 ≤ mon a d 6 + mon a d 8 := oddBound a d 3 (by decide)
  have b4 : 2*mon a d 9 ≤ mon a d 8 + mon a d 10 := oddBound a d 4 (by decide)
  have b5 : 2*mon a d 11 ≤ mon a d 10 + mon a d 12 := oddBound a d 5 (by decide)
  dsimp only [rootFactor]
  constructor <;> omega

theorem rationalRoot (a d : Int) (hd : 0 < d) : fScaled a d = 0 ↔ a = 0 := by
  have h := polyBound a d hd
  rw [fScaled, Int.mul_eq_zero]
  omega

end BatchB
