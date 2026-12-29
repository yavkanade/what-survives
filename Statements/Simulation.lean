import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace Simulation
theorem threshold_minimal {B q : ℕ} (h : 100 * q ≤ 249 * B) (k : 249 * B < 121 * q) :
    3 ≤ B ∧ 7 ≤ q := by sorry

theorem error_seven {r : ℝ} (hr : r ^ 2 = 6) :
    1 - (33 + 16 * r) ^ 2 / (747 * 7) = (868 - 352 * r) / 1743 := by sorry

theorem error_positive {r : ℝ} (hr : r ^ 2 = 6) :
    (0 : ℝ) < (868 - 352 * r) / 1743 := by sorry

theorem rank_two_split {r t : ℝ} (hr : r ^ 2 = 2) (ht : t ^ 2 = 3) (hp : 0 ≤ r) :
    (22 + 16 * t) ^ 2 < (40 + 7 * r) ^ 2 := by sorry

theorem endpoint {e s t a b : ℝ} (h : 0 < t) (hs : 0 ≤ s) (hb : 0 ≤ b)
    (ha : s*t ≤ a) (h₁ : |a^2 - b^2| ≤ e*t) :
    |2*s*a - 2*s*b| ≤ 2*e := by sorry

theorem grid_growth {u v s e gu gv ku kv : ℝ}
    (hl : s^4*(u-v)^2/4 ≤ gu-gv) (hk : ku ≤ kv)
    (hu : |gu-ku| ≤ 2*e^2) (hv : |gv-kv| ≤ 2*e^2) (he : 0 ≤ e) :
    s^2 * (u-v) ≤ 4*e := by sorry

theorem rounding {a b u v s δ e : ℝ} (h : s^2 * (u-v) ≤ 4*e)
    (ha : a-u ≤ δ) (hb : v-b ≤ δ) :
    s^2 * (a-b) ≤ 2*s^2*δ + 4*e := by sorry

theorem stability {x y a b δ e : ℝ}
    (h : x-y ≤ a-b) (ha : |a| ≤ 2*δ + 4*e) (hb : |b| ≤ 2*δ + 4*e) :
    x-y ≤ 4*δ + 8*e := by sorry

theorem grid_obstruction {p : ℝ} (h : 100 ≤ p) :
    (p+2)^2*(3*p/100-1) ≤ p/100*(3*p^2+6) ∧
    (3*p^2+6) ≤ ((p+2)^2-(p+1)^2)*2*p := by sorry

end Simulation
