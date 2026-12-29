import Std

namespace Bernstein
abbrev Coeff := Nat → Int
def shift (a : Coeff) : Coeff := fun i => a (i+1)
def ev : Nat → Int → Int → Coeff → Int
 | 0, _, _, a => a 0
 | n+1, x, y, a => y * ev n x y a + x * ev n x y (shift a)

theorem ext (n : Nat) (x y : Int) (a b : Coeff) (h : ∀ i, i ≤ n → a i = b i) :
    ev n x y a = ev n x y b := by sorry

theorem linear (n : Nat) (x y c : Int) (a b : Coeff) :
    ev n x y (fun i => c * a i + b i) = c * ev n x y a + ev n x y b := by sorry

theorem add (n : Nat) (x y : Int) (a b : Coeff) :
    ev n x y (fun i => a i+b i) = ev n x y a + ev n x y b := by sorry

theorem dbl (n : Nat) (x y : Int) (a : Coeff) :
    ev n x y (fun i => 2*a i) = 2*ev n x y a := by sorry

def left (n : Nat) (a : Coeff) : Coeff := fun i => 2^(n-i) * ev i 1 1 a

theorem leftValue (n : Nat) (x y : Int) (a : Coeff) :
    ev n x y (left n a) = ev n x (2*y+x) a := by sorry

def rev (n : Nat) (a : Coeff) : Coeff := fun i => a (n-i)
def right (n : Nat) (a : Coeff) := rev n (left n (rev n a))

theorem reversed (n : Nat) (x y : Int) (a : Coeff) :
    ev n x y (rev n a) = ev n y x a := by sorry

theorem rightValue (n : Nat) (x y : Int) (a : Coeff) :
    ev n x y (right n a) = ev n (2*x+y) y a := by sorry

theorem hom (n : Nat) (x y : Int) (a : Coeff) :
    ev n (2*x) (2*y) a = 2^n * ev n x y a := by sorry

def Valid (n : Nat) (a : Coeff) : Prop :=
  ∀ x y : Int, 0 ≤ x → 0 ≤ y → 0 ≤ ev n x y a

theorem nonneg (n : Nat) (a : Coeff) (h : ∀ i, i ≤ n → 0 ≤ a i) :
    Valid n a := by sorry

theorem split (n : Nat) (a : Coeff) (hl : Valid n (left n a)) (hr : Valid n (right n a)) :
    Valid n a := by sorry

end Bernstein

namespace Bernstein

theorem scalarEv (n : Nat) (x y c : Int) (b : Coeff) :
    ev n x y (fun j => c * b j) = c * ev n x y b := by sorry

theorem commute (n m : Nat) (x y u v : Int) (a : Nat → Coeff) :
    ev n x y (fun i => ev m u v (a i)) =
    ev m u v (fun j => ev n x y (fun i => a i j)) := by sorry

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
    slice n u v w z (subLeft n a) = left n (slice n u v w z a) := by sorry

theorem rightSlice (n : Nat) (u v w z : Int) (a : Tensor) :
    slice n u v w z (subRight n a) = right n (slice n u v w z a) := by sorry

theorem rotateValue (n : Nat) (x y u v w z : Int) (a : Tensor) :
    ev n w z (slice n x y u v (rotate a)) = ev n x y (slice n u v w z a) := by sorry

theorem cubeSound (n : Nat) (a : Tensor) (h : Certificate n a) :
    ∀ u v w z : Int, 0 ≤ u → 0 ≤ v → 0 ≤ w → 0 ≤ z → Valid n (slice n u v w z a) := by sorry

end Bernstein
