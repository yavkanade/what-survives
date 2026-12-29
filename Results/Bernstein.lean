import Std

namespace Bernstein
abbrev Coeff := Nat → Int
def shift (a : Coeff) : Coeff := fun i => a (i+1)
def ev : Nat → Int → Int → Coeff → Int
 | 0, _, _, a => a 0
 | n+1, x, y, a => y * ev n x y a + x * ev n x y (shift a)

theorem ext (n : Nat) (x y : Int) (a b : Coeff) (h : ∀ i, i ≤ n → a i = b i) :
    ev n x y a = ev n x y b := by
  induction n generalizing a b with
  | zero => exact h 0 (by omega)
  | succ n ih =>
    rw [ev, ev, ih a b (fun i hi => h i (by omega)),
        ih (shift a) (shift b) (fun i hi => h (i+1) (by omega))]

theorem linear (n : Nat) (x y c : Int) (a b : Coeff) :
    ev n x y (fun i => c * a i + b i) = c * ev n x y a + ev n x y b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [ev,ev,ev,ih,show shift (fun i => c*a i+b i) = (fun i => c*shift a i+shift b i)
      by rfl,ih]
    simp only [Int.mul_add,Int.mul_left_comm y c,Int.mul_left_comm x c]
    omega

theorem add (n : Nat) (x y : Int) (a b : Coeff) :
    ev n x y (fun i => a i+b i) = ev n x y a + ev n x y b := by
  simpa using linear n x y 1 a b

theorem dbl (n : Nat) (x y : Int) (a : Coeff) :
    ev n x y (fun i => 2*a i) = 2*ev n x y a := by
  have twice (z : Int) : 2*z = z+z := by omega
  simpa only [twice] using add n x y a a

def left (n : Nat) (a : Coeff) : Coeff := fun i => 2^(n-i) * ev i 1 1 a

theorem leftValue (n : Nat) (x y : Int) (a : Coeff) :
    ev n x y (left n a) = ev n x (2*y+x) a := by
  induction n generalizing a with
  | zero => simp [left,ev]
  | succ n ih =>
    have h : ev n x y (left (n+1) a) = 2 * ev n x y (left n a) := by
      rw [← dbl]
      apply ext
      intro i hi
      unfold left
      rw [show n+1-i = n-i+1 by omega, Int.pow_succ, Int.mul_comm _ 2,Int.mul_assoc]
    have e : shift (left (n+1) a) = fun i => left n a i + left n (shift a) i := by
      funext i
      simp [shift,left,ev,Int.mul_add]
    rw [ev,ev,h,e,add,ih,ih,Int.add_mul,Int.mul_add, Int.mul_left_comm y 2,
      Int.mul_assoc 2]
    omega

def rev (n : Nat) (a : Coeff) : Coeff := fun i => a (n-i)
def right (n : Nat) (a : Coeff) := rev n (left n (rev n a))

theorem reversed (n : Nat) (x y : Int) (a : Coeff) :
    ev n x y (rev n a) = ev n y x a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have eq : ev n x y (rev (n+1) a) = ev n x y (rev n (shift a)) := by
      apply ext
      intro i hi
      simp only [rev,shift]
      rw [show n+1-i=n-i+1 by omega]
    have eq' : shift (rev (n+1) a) = rev n a := by funext i; simp [rev,shift]
    rw [ev,ev,eq,eq',ih,ih,Int.add_comm]

theorem rightValue (n : Nat) (x y : Int) (a : Coeff) :
    ev n x y (right n a) = ev n (2*x+y) y a := by
  rw [right,reversed,leftValue,reversed]

theorem hom (n : Nat) (x y : Int) (a : Coeff) :
    ev n (2*x) (2*y) a = 2^n * ev n x y a := by
  induction n generalizing a with
  | zero => simp [ev]
  | succ n ih =>
    rw [ev,ev,ih,ih,Int.mul_add,Int.pow_succ]
    simp only [Int.mul_assoc,Int.mul_left_comm y ((2:Int)^n),
      Int.mul_left_comm x ((2:Int)^n), Int.mul_left_comm 2 ((2:Int)^n)]

def Valid (n : Nat) (a : Coeff) : Prop :=
  ∀ x y : Int, 0 ≤ x → 0 ≤ y → 0 ≤ ev n x y a

theorem nonneg (n : Nat) (a : Coeff) (h : ∀ i, i ≤ n → 0 ≤ a i) :
    Valid n a := by
  intro x y hx hy
  induction n generalizing a with
  | zero => exact h _ (Nat.le_refl _)
  | succ n ih =>
    rw [ev]
    exact Int.add_nonneg (Int.mul_nonneg hy (ih a (fun i hi => h i (by omega))))
      (Int.mul_nonneg hx (ih (shift a) (fun i hi => h (i+1) (by omega))))

theorem split (n : Nat) (a : Coeff) (hl : Valid n (left n a)) (hr : Valid n (right n a)) :
    Valid n a := by
  intro x y hx hy
  apply Int.le_of_mul_le_mul_left _ (show 0 < (2:Int)^n by exact Int.pow_pos (by decide))
  rw [Int.mul_zero,← hom]
  by_cases h : x ≤ y
  · have w := hl (2*x) (y-x) (by omega) (by omega)
    rw [leftValue,show 2*(y-x)+2*x = 2*y by omega] at w
    exact w
  · have w := hr (x-y) (2*y) (by omega) (by omega)
    rw [rightValue,show 2*(x-y)+2*y = 2*x by omega] at w
    exact w

end Bernstein

namespace Bernstein

theorem scalarEv (n : Nat) (x y c : Int) (b : Coeff) :
    ev n x y (fun j => c * b j) = c * ev n x y b := by
  have z : ev n x y (fun _ => 0) = 0 := by
    have h := linear n x y 1 (fun _ => 0) (fun _ => 0)
    simp at h
    omega
  simpa only [Int.add_zero,z] using linear n x y c b (fun _ => 0)

theorem commute (n m : Nat) (x y u v : Int) (a : Nat → Coeff) :
    ev n x y (fun i => ev m u v (a i)) =
    ev m u v (fun j => ev n x y (fun i => a i j)) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [ev,ih,show shift (fun i => ev m u v (a i)) = (fun i => ev m u v (a (i+1))) from rfl,
        ih (fun i => a (i+1))]
    conv => rhs; arg 4; ext j; rw [ev]
    rw [linear]
    rw [scalarEv]
    rfl

abbrev Tensor := Nat → Nat → Coeff
def rotate (a : Tensor) : Tensor := fun k i j => a i j k
def subLeft (n : Nat) (a : Tensor) : Tensor :=
  fun i j k => left n (fun ℓ => a ℓ j k) i
def subRight (n : Nat) (a : Tensor) : Tensor :=
  fun i j k => right n (fun ℓ => a ℓ j k) i

inductive Certificate (n : Nat) : Tensor → Prop
  | leaf (a : Tensor) (h : ∀ i j k, i ≤ n → j ≤ n → k ≤ n → 0 ≤ a i j k) :
      Certificate n a
  | turn (a : Tensor) : Certificate n (rotate a) → Certificate n a
  | branch (a : Tensor) : Certificate n (subLeft n a) →
      Certificate n (subRight n a) → Certificate n a

def slice (n : Nat) (u v w z : Int) (a : Tensor) : Coeff :=
  fun i => ev n u v (fun j => ev n w z (a i j))

theorem leftSlice (n : Nat) (u v w z : Int) (a : Tensor) :
    slice n u v w z (subLeft n a) = left n (slice n u v w z a) := by
  funext i
  unfold slice subLeft left
  rw [commute i n 1 1 u v (fun l j => ev n w z (a l j)),← scalarEv]
  apply congrArg (ev n u v)
  funext j
  rw [scalarEv, commute n i w z 1 1 (fun k l => a l j k)]

theorem rightSlice (n : Nat) (u v w z : Int) (a : Tensor) :
    slice n u v w z (subRight n a) = right n (slice n u v w z a) := by
  have h := leftSlice n u v w z (fun i => a (n-i))
  funext i
  exact congrFun h (n-i)

theorem rotateValue (n : Nat) (x y u v w z : Int) (a : Tensor) :
    ev n w z (slice n x y u v (rotate a)) = ev n x y (slice n u v w z a) := by
  unfold slice rotate
  rw [commute n n w z x y (fun k i => ev n u v (fun j => a i j k))]
  apply congrArg (ev n x y)
  funext i
  exact commute n n w z u v (fun k j => a i j k)

theorem cubeSound (n : Nat) (a : Tensor) (h : Certificate n a) :
    ∀ u v w z : Int, 0 ≤ u → 0 ≤ v → 0 ≤ w → 0 ≤ z → Valid n (slice n u v w z a) := by
  induction h with
  | leaf a h =>
    intro u v w z hu hv hw hz
    apply nonneg
    intro i hi
    exact nonneg n _ (fun j hj => nonneg n (a i j)
      (fun k hk => h i j k hi hj hk) w z hw hz) u v hu hv
  | turn a _ ih =>
    intro u v w z hu hv hw hz x y hx hy
    rw [← rotateValue]
    exact ih x y u v hx hy hu hv w z hw hz
  | branch a _ _ il ir =>
    intro u v w z hu hv hw hz
    apply split
    · rw [← leftSlice]
      exact il u v w z hu hv hw hz
    · rw [← rightSlice]
      exact ir u v w z hu hv hw hz

end Bernstein
