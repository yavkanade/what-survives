import Std
namespace Chord

def chordExcess (s t d x : Int) :=
  22 * (t*d + 2*(s-t)*x) * (d*d-x*d-x*x) +
  11 * s * (x*d*d+x*x*d) + (8*t-5*s)*(3*x*d*d+5*x*x*d) - 22*t*d*d*d

theorem chordFactor (s t d x : Int) :
    chordExcess s t d x =
    2*x*(d-2*x)*(11*(s-t)*x + (20*s-21*t)*d) := by
  simp only [chordExcess,Int.mul_sub,Int.mul_add,Int.sub_mul,Int.add_mul,Int.mul_assoc,
    Int.mul_left_comm x d, Int.mul_left_comm d s, Int.mul_left_comm d t,
    Int.mul_left_comm x s, Int.mul_left_comm x t,
    Int.mul_left_comm d 11,Int.mul_left_comm d 20,Int.mul_left_comm d 21,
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

end Chord
