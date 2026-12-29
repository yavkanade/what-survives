import Std

namespace Sensitivity

def score (t u v : Int) := if t ≥ 0 then t*v else t*u

theorem perEdit (x y u v : Int) (hv : 0 < v) (hu : v ≤ u)
    (lo : -12 ≤ y) (span : x-y ≤ 20) :
    score x u v - score y u v ≤ 8*v + 12*u := by sorry

theorem envelope (P N u v : Int) (hv : 0 < v) (hu : v ≤ u)
    (ht : 4779*u ≤ 5009*v)
    (h1 : 230 ≤ P-N) (h2 : 5009*N ≤ 4779*P) :
    5009*v-4779*u ≤ P*v-N*u := by sorry

theorem weightAtWitness (u v : Int) :
    score 8 u v - score (-12) u v = 8*v+12*u := by sorry

theorem editSum (L : List (Int × Int)) (u v : Int)
    (hv : 0 < v) (hu : v ≤ u)
    (h : ∀ r ∈ L, -12 ≤ r.2 ∧ r.1-r.2 ≤ 20) :
    (L.map (fun r => score r.1 u v - score r.2 u v)).sum ≤
      (L.length : Int) * (8*v+12*u) := by sorry

end Sensitivity

namespace Sensitivity

theorem jointBound (P N u v : Int) (hv : 0 < v) (hu : v ≤ u)
    (ht : 4779*u ≤ 5009*v)
    (h1 : 230 ≤ P-N) (h2 : 5009*N ≤ 4779*P)
    (L : List (Int × Int)) (h : ∀ r ∈ L, -12 ≤ r.2 ∧ r.1-r.2 ≤ 20) :
    (5009 - 8 * (L.length : Int))*v - (4779 + 12 * (L.length : Int))*u ≤
      P*v - N*u - (L.map (fun r => score r.1 u v - score r.2 u v)).sum := by sorry

theorem witnessEquality (b : Nat) (u v : Int) :
    5009*v - 4779*u - (b : Int)*(score 8 u v - score (-12) u v) =
      (5009 - 8 * (b : Int))*v - (4779 + 12 * (b : Int))*u := by sorry

theorem minimumEdits (b : Nat) :
    5009 - 8*(b : Int) ≤ 4779 + 12*(b : Int) ↔ b ≥ 12 := by sorry

end Sensitivity
