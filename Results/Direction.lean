import Std
namespace Direction

def a : Nat := 406 * 658 * 39347
theorem exponentialPartialSum :
    60653 * (128 * 5040) < 100000 * (128*5040 - 64*5040 + 32*2520 - 16*840 + 8*210 - 4*42 + 2*7 - 1) := by decide
theorem margin : a*2393 < (11499640000 - 11248096840)*100000 := by decide

theorem forced (j d : Nat) (dpos : 0 < d)
    (h : 11499640000 * d < 11248096840 * d + a * j) : 2393 * d < 100000 * j := by
  unfold a at h
  omega
end Direction
