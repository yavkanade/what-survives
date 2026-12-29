import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace StarRepair
open Finset

theorem low_range {p m : ℝ} (hm : 1 ≤ m) (hp : 0 ≤ p) (h : m * p ≤ 1) :
    p ≤ min (1 / m) ((1 + m * p) / (m + 1)) := by sorry

theorem mass_budget {m p z u : ℝ} (hm : 1 ≤ m)
    (hu : u ≤ m * p) (hz : z ≤ min (1 / m) ((1 + m * p) / (m + 1))) :
    max u z + m * (z - p) ≤ 1 := by sorry

theorem singleton_bound {m p t q : ℝ} (hm : 1 ≤ m)
    (hq : 0 ≤ q) (hleaf : m * t ≤ 1 - q) (hhub : t ≤ m * p + q) :
    t ≤ min (1 / m) ((1 + m * p) / (m + 1)) := by sorry

theorem plateau {m p : ℝ} (hm : 1 ≤ m) (hp : 1 ≤ m * m * p) :
    min (1 / m) ((1 + m * p) / (m + 1)) = 1 / m := by sorry

theorem last_region {m p : ℝ} (hm : 1 ≤ m) (hp : m * m * p ≤ 1) :
    min (1 / m) ((1 + m * p) / (m + 1)) = (1 + m * p) / (m + 1) := by sorry

theorem mean_bound {m : ℕ} (v : Fin m → ℝ) (p : ℝ) (hm : 0 < m)
    (hs : ∑ i, v i ≤ (m : ℝ) * p) : ∃ i, v i ≤ p := by sorry

end StarRepair
