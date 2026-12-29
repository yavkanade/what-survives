import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace Simulation
theorem threshold_minimal {B q : ℕ} (h : 100 * q ≤ 249 * B) (k : 249 * B < 121 * q) :
    3 ≤ B ∧ 7 ≤ q := by
  by_cases hB : B ≤ 2
  · have c : B = 0 ∨ B = 1 ∨ B = 2 := by omega
    rcases c with rfl | rfl | rfl <;> omega
  · omega
theorem error_seven {r : ℝ} (hr : r ^ 2 = 6) :
    1 - (33 + 16 * r) ^ 2 / (747 * 7) = (868 - 352 * r) / 1743 := by
  linarith
theorem error_positive {r : ℝ} (hr : r ^ 2 = 6) :
    (0 : ℝ) < (868 - 352 * r) / 1743 := by
  nlinarith [sq_nonneg (r - 49 / 20)]
theorem rank_two_split {r t : ℝ} (hr : r ^ 2 = 2) (ht : t ^ 2 = 3) (hp : 0 ≤ r) :
    (22 + 16 * t) ^ 2 < (40 + 7 * r) ^ 2 := by
  have x : 141/100 < r := by nlinarith
  have y : t < 7/4 := by nlinarith [sq_nonneg (t - 7/4)]
  nlinarith
theorem endpoint {e s t a b : ℝ} (h : 0 < t) (hs : 0 ≤ s) (hb : 0 ≤ b)
    (ha : s*t ≤ a) (h₁ : |a^2 - b^2| ≤ e*t) :
    |2*s*a - 2*s*b| ≤ 2*e := by
  have k : s*t ≤ |a+b| := le_trans (by linarith : s*t ≤ a+b) (le_abs_self _)
  have w := mul_le_mul_of_nonneg_left k (abs_nonneg (a-b))
  rw [← abs_mul, show (a-b)*(a+b) = a^2-b^2 by ring] at w
  rw [show 2*s*a - 2*s*b = 2*s*(a-b) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2*s)]
  apply (mul_le_mul_iff_left₀ h).mp
  nlinarith
theorem grid_growth {u v s e gu gv ku kv : ℝ}
    (hl : s^4*(u-v)^2/4 ≤ gu-gv) (hk : ku ≤ kv)
    (hu : |gu-ku| ≤ 2*e^2) (hv : |gv-kv| ≤ 2*e^2) (he : 0 ≤ e) :
    s^2 * (u-v) ≤ 4*e := by
  have h : (s^2*(u-v))^2 ≤ (4*e)^2 := by
    nlinarith [(abs_le.mp hu).2, (abs_le.mp hv).1]
  nlinarith
theorem rounding {a b u v s δ e : ℝ} (h : s^2 * (u-v) ≤ 4*e)
    (ha : a-u ≤ δ) (hb : v-b ≤ δ) :
    s^2 * (a-b) ≤ 2*s^2*δ + 4*e := by
  nlinarith [mul_le_mul_of_nonneg_left ha (sq_nonneg s), mul_le_mul_of_nonneg_left hb (sq_nonneg s)]
theorem stability {x y a b δ e : ℝ}
    (h : x-y ≤ a-b) (ha : |a| ≤ 2*δ + 4*e) (hb : |b| ≤ 2*δ + 4*e) :
    x-y ≤ 4*δ + 8*e := by
  linarith [(abs_le.mp ha).2, (abs_le.mp hb).1]
theorem grid_obstruction {p : ℝ} (h : 100 ≤ p) :
    (p+2)^2*(3*p/100-1) ≤ p/100*(3*p^2+6) ∧
    (3*p^2+6) ≤ ((p+2)^2-(p+1)^2)*2*p := by
  constructor <;> nlinarith
end Simulation
