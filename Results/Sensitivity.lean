import Std

namespace Sensitivity

def score (t u v : Int) := if t ≥ 0 then t*v else t*u

theorem perEdit (x y u v : Int) (hv : 0 < v) (hu : v ≤ u)
    (lo : -12 ≤ y) (span : x-y ≤ 20) :
    score x u v - score y u v ≤ 8*v + 12*u := by
  have h := Int.mul_le_mul_of_nonneg_right span (by omega : 0 ≤ v)
  have w := Int.mul_le_mul_of_nonneg_right lo (show 0 ≤ u-v by omega)
  simp only [Int.sub_mul, Int.mul_sub] at h w
  unfold score
  split <;> split
  · omega
  · omega
  · have a := Int.mul_le_mul_of_nonneg_right (by omega : x ≤ 0) (by omega : 0 ≤ u)
    have b := Int.mul_le_mul_of_nonneg_right (by omega : 0 ≤ y) (by omega : 0 ≤ v)
    simp only [Int.zero_mul] at a b
    omega
  · have a := Int.mul_le_mul_of_nonneg_right (by omega : x-y ≤ 12) (by omega : 0 ≤ u)
    rw [Int.sub_mul] at a
    omega

theorem envelope (P N u v : Int) (hv : 0 < v) (hu : v ≤ u)
    (ht : 4779*u ≤ 5009*v)
    (h1 : 230 ≤ P-N) (h2 : 5009*N ≤ 4779*P) :
    5009*v-4779*u ≤ P*v-N*u := by
  by_cases hn : N ≤ 4779
  · have a := Int.mul_le_mul_of_nonneg_right h1 (by omega : 0 ≤ v)
    have b := Int.mul_le_mul_of_nonneg_right hn (by omega : 0 ≤ u-v)
    simp only [Int.mul_sub, Int.sub_mul] at a b
    omega
  · have a := Int.mul_le_mul_of_nonneg_right h2 (by omega : 0 ≤ v)
    have b := Int.mul_le_mul_of_nonneg_right ht (by omega : 0 ≤ N-4779)
    simp only [Int.mul_assoc, Int.mul_sub] at a b
    rw [Int.mul_comm v N, Int.mul_comm u N, Int.mul_comm v 4779, Int.mul_comm u 4779] at b
    omega

theorem weightAtWitness (u v : Int) :
    score 8 u v - score (-12) u v = 8*v+12*u := by
  simp [score]
  <;> omega

theorem editSum (L : List (Int × Int)) (u v : Int)
    (hv : 0 < v) (hu : v ≤ u)
    (h : ∀ r ∈ L, -12 ≤ r.2 ∧ r.1-r.2 ≤ 20) :
    (L.map (fun r => score r.1 u v - score r.2 u v)).sum ≤
      (L.length : Int) * (8*v+12*u) := by
  induction L with
  | nil => simp
  | cons r t ih =>
    have hr := h r (by simp)
    have b := perEdit _ _ u v hv hu hr.1 hr.2
    have a := ih (by intro p hp; exact h p (by simp [hp]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,
       Int.natCast_one,Int.add_mul,Int.one_mul]
    omega
end Sensitivity

namespace Sensitivity

theorem jointBound (P N u v : Int) (hv : 0 < v) (hu : v ≤ u)
    (ht : 4779*u ≤ 5009*v)
    (h1 : 230 ≤ P-N) (h2 : 5009*N ≤ 4779*P)
    (L : List (Int × Int)) (h : ∀ r ∈ L, -12 ≤ r.2 ∧ r.1-r.2 ≤ 20) :
    (5009 - 8 * (L.length : Int))*v - (4779 + 12 * (L.length : Int))*u ≤
      P*v - N*u - (L.map (fun r => score r.1 u v - score r.2 u v)).sum := by
  have a := envelope _ _ _ _ hv hu ht h1 h2
  have b := editSum L u v hv hu h
  rw [Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc,
    Int.mul_comm _ 8, Int.mul_comm _ 12] at b
  rw [Int.sub_mul, Int.add_mul]
  omega

theorem witnessEquality (b : Nat) (u v : Int) :
    5009*v - 4779*u - (b : Int)*(score 8 u v - score (-12) u v) =
      (5009 - 8 * (b : Int))*v - (4779 + 12 * (b : Int))*u := by
  rw [weightAtWitness, Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc,
    Int.mul_comm _ 8, Int.mul_comm _ 12, Int.sub_mul, Int.add_mul]
  omega

theorem minimumEdits (b : Nat) :
    5009 - 8*(b : Int) ≤ 4779 + 12*(b : Int) ↔ b ≥ 12 := by omega

end Sensitivity
