import Std
namespace Walks

def steps20 (T : Nat) (p : Nat → Nat) :=
  ∀ i, i < T → p (i+1) = p i + 1 ∨ p i = p (i+1) + 1

theorem walk_bound {T : Nat} {p : Nat → Nat} (h : steps20 T p)
    {a b : Nat} (hab : a ≤ b) (hb : b ≤ T) :
    p b ≤ p a + (b-a) ∧ p a ≤ p b + (b-a) := by sorry

def tent20 (n i : Nat) := if i ≤ 2*n then i else 4*n-i

theorem first_walk {n T : Nat} {p : Nat → Nat} (h : steps20 T p)
    (h0 : p 0 = 0) (hT : p T = 0)
    (hit : ∃ j, j ≤ T ∧ p j = 2*n) :
    4*n ≤ T ∧ (T = 4*n → ∀ i, i ≤ T → p i = tent20 n i) := by sorry

theorem first_walk_attained (n : Nat) :
    steps20 (4*n) (tent20 n) ∧ tent20 n 0 = 0 ∧ tent20 n (4*n) = 0 ∧
    ∃ j, j ≤ 4*n ∧ tent20 n j = 2*n := by sorry

def step20 (c : Int) (p q : List Int) : List Int :=
  List.zipWith (fun x y => 22*x - 22*c*y) (0 :: q) (p ++ [0,0])

def p2 := step20 36 [1] [0,22]
def p3 := step20 63 [0,22] p2
def p4 := step20 121 p2 p3
def p5 := step20 660 p3 p4

theorem parity2 :
    p4 = [9*22^4,0,-10*22^4,0,22^4] ∧
    p5 = [0,144*22^5,0,-40*22^5,0,22^5] ∧
    (11 : Nat) < 18 ∧ (18 : Nat) < 2*11 := by sorry

end Walks
