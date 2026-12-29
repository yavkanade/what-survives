import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace GaussianEstimates
open Nat Finset

theorem choose_le_two_pow' (n k : ℕ) : n.choose k ≤ 2 ^ n := by sorry

theorem factorial_two_mul_le (j : ℕ) : (2 * j)! ≤ 4 ^ j * (j ! * j !) := by sorry

theorem count_ratio (N r q : ℕ) (hr : 1 ≤ r) (_hN : r + q - 1 ≤ N) :
    N.choose (r + q - 1) * r ^ q ≤ N ^ q * (N - q).choose (r - 1) := by sorry

theorem min_le_interp {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    min a b ≤ a ^ (1 - θ) * b ^ θ := by sorry

theorem beta_relvar_le {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    b / (a * (a + b + 1)) ≤ 1 / a := by sorry

theorem chernoff_algebra {s ν : ℝ} (hs0 : 0 < s) :
    Real.exp (((1 / s - 1) / 2) * ν * s) * (1 + 2 * ((1 / s - 1) / 2)) ^ (-(ν / 2))
      = (Real.exp (1 - s) * s) ^ (ν / 2) := by sorry

end GaussianEstimates
