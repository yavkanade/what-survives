import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace StarRepair
open Finset

theorem low_range {p m : ℝ} (hm : 1 ≤ m) (hp : 0 ≤ p) (h : m * p ≤ 1) :
    p ≤ min (1 / m) ((1 + m * p) / (m + 1)) := by
  have h' : p ≤ 1 := by nlinarith
  exact le_min ((le_div_iff₀ (by linarith : 0 < m)).2 (by linarith))
    ((le_div_iff₀ (by linarith : 0 < m + 1)).2 (by linarith))

theorem mass_budget {m p z u : ℝ} (hm : 1 ≤ m)
    (hu : u ≤ m * p) (hz : z ≤ min (1 / m) ((1 + m * p) / (m + 1))) :
    max u z + m * (z - p) ≤ 1 := by
  have h₁ := (le_div_iff₀ (show 0 < m by linarith)).mp (le_min_iff.mp hz).1
  have h₂ := (le_div_iff₀ (show 0 < m + 1 by linarith)).mp (le_min_iff.mp hz).2
  rcases le_total u z with h | h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

theorem singleton_bound {m p t q : ℝ} (hm : 1 ≤ m)
    (hq : 0 ≤ q) (hleaf : m * t ≤ 1 - q) (hhub : t ≤ m * p + q) :
    t ≤ min (1 / m) ((1 + m * p) / (m + 1)) := by
  apply le_min
  · exact (le_div_iff₀ (by linarith : 0 < m)).2 (by linarith)
  · exact (le_div_iff₀ (by linarith : 0 < m + 1)).2 (by linarith)

theorem plateau {m p : ℝ} (hm : 1 ≤ m) (hp : 1 ≤ m * m * p) :
    min (1 / m) ((1 + m * p) / (m + 1)) = 1 / m := by
  have h : 0 < m := by linarith
  apply min_eq_left
  exact (div_le_div_iff₀ h (by linarith : 0 < m + 1)).2 (by nlinarith)

theorem last_region {m p : ℝ} (hm : 1 ≤ m) (hp : m * m * p ≤ 1) :
    min (1 / m) ((1 + m * p) / (m + 1)) = (1 + m * p) / (m + 1) := by
  have h : 0 < m := by linarith
  apply min_eq_right
  exact (div_le_div_iff₀ (by linarith : 0 < m + 1) h).2 (by nlinarith)

theorem mean_bound {m : ℕ} (v : Fin m → ℝ) (p : ℝ) (hm : 0 < m)
    (hs : ∑ i, v i ≤ (m : ℝ) * p) : ∃ i, v i ≤ p := by
  by_contra h
  have ht (i : Fin m) : p < v i :=
    lt_of_not_ge fun hi => h ⟨i, hi⟩
  have hh := sum_lt_sum_of_nonempty (s := univ)
    (show (univ : Finset (Fin m)).Nonempty from ⟨⟨0,hm⟩, mem_univ _⟩)
    (fun i _ => ht i)
  exact (not_le.mpr hh) (by simpa using hs)

end StarRepair
