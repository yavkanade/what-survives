import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace Replacement
open Finset

theorem grouped_mass {ι : Type*} [Fintype ι] (g q : ι → ℝ) (B : ℝ)
    (hg : ∀ i, 0 ≤ g i) (hs : ∑ i, g i = 1) (hq : ∀ i, q i ≤ B) :
    ∑ i, g i * q i ≤ B := by sorry

theorem rare_outcome {a s u b g q : ℝ} (hb : 0 < b) (hgb : b ≤ g)
    (hu : 0 ≤ u) (hq : 0 ≤ q) (hs : s ≤ a + 2 * u * q) :
    s ≤ a + 2 * u / b * q * g := by sorry

theorem branch_dominance {target s d post L : ℝ}
    (hn : 0 ≤ post) (hL : 0 < L) (hs : s ≤ d) (ht : target ≤ s * post) :
    target / L ≤ d / L * post := by sorry

theorem square_loss {a b e : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (he : 0 ≤ e) (h : a - b ≤ e) :
    a ^ 2 - 2 * e ≤ b ^ 2 := by sorry

theorem shift_average {f g s e x y p : ℝ} (hf : 0 ≤ f) (he : 0 ≤ e)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hgood : 1 - x ≤ p) (hcell : f - e ≤ (1 + y) * g)
    (hmean : p * g ≤ s) :
    (1 - x - y) * f - e ≤ s := by sorry

theorem fallback {f s a t c h e : ℝ} (hf : 0 ≤ f) (hc : 0 ≤ c)
    (hh : 0 ≤ h) (hh' : h ≤ 1) (he : 0 ≤ e)
    (hmean : (1 - c) * f - e ≤ s) (hpay : e ≤ h * a)
    (hmix : (1 - h) * s + h * a ≤ t) :
    (1 - c - h) * f ≤ t := by sorry

theorem pointwise {f g s a t x y p h e : ℝ} (hf : 0 ≤ f) (he : 0 ≤ e)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hgood : 1 - x ≤ p) (hcell : f - e ≤ (1 + y) * g)
    (hmean : p * g ≤ s) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hpay : e ≤ h * a) (hmix : (1 - h) * s + h * a ≤ t) :
    (1 - (x + y) - h) * f ≤ t := by sorry

end Replacement
