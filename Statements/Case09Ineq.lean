import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Nat

theorem case09_factorial_two_mul_le (j : ℕ) : (2 * j)! ≤ 4 ^ j * (j ! * j !) := by sorry

theorem case09_count_ratio (N r q : ℕ) (hr : 1 ≤ r) :
    N.choose (r + q - 1) * r ^ q ≤ N ^ q * (N - q).choose (r - 1) := by sorry

theorem case09_min_le_interp {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    min a b ≤ a ^ (1 - θ) * b ^ θ := by sorry

theorem case09_beta_relvar_le {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    b / (a * (a + b + 1)) ≤ 1 / a := by sorry

theorem case09_chernoff_algebra {s ν : ℝ} (hs0 : 0 < s) :
    Real.exp (((1 / s - 1) / 2) * ν * s) * (1 + 2 * ((1 / s - 1) / 2)) ^ (-(ν / 2))
      = (Real.exp (1 - s) * s) ^ (ν / 2) := by sorry
