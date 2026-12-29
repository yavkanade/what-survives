import Std
namespace Chord

def chordExcess (s t d x : Int) :=
  22 * (t*d + 2*(s-t)*x) * (d*d-x*d-x*x) +
  11 * s * (x*d*d+x*x*d) + (8*t-5*s)*(3*x*d*d+5*x*x*d) - 22*t*d*d*d

theorem chordFactor (s t d x : Int) :
    chordExcess s t d x =
    2*x*(d-2*x)*(11*(s-t)*x + (20*s-21*t)*d) := by sorry

theorem chordBound (s t d x : Int) (ht : 0 < t) (hr : 21*t ≤ 20*s)
    (hx : 0 ≤ x) (hd : 2*x ≤ d) : 0 ≤ chordExcess s t d x := by sorry

theorem thresholdRound :
    4020732004397^3 * 12403444557582^2 < 10^64 ∧
    10^64 < 4020732004411^3 * 12403444557524^2 ∧
    21^2 < 2*20^2 := by sorry

end Chord
