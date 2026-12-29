import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace Replacement
open Finset

theorem grouped_mass {ι : Type*} [Fintype ι] (g q : ι → ℝ) (B : ℝ)
    (hg : ∀ i, 0 ≤ g i) (hs : ∑ i, g i = 1) (hq : ∀ i, q i ≤ B) :
    ∑ i, g i * q i ≤ B := by
  calc
    ∑ i, g i * q i ≤ ∑ i, g i * B :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hq i) (hg i)
    _ = B := by rw [← Finset.sum_mul, hs, one_mul]

theorem rare_outcome {a s u b g q : ℝ} (hb : 0 < b) (hgb : b ≤ g)
    (hu : 0 ≤ u) (hq : 0 ≤ q) (hs : s ≤ a + 2 * u * q) :
    s ≤ a + 2 * u / b * q * g := by
  apply hs.trans
  apply add_le_add_right
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact (le_div_iff₀ hb).2 (mul_le_mul_of_nonneg_left hgb
    (mul_nonneg (by linarith : 0 ≤ 2 * u) hq))

theorem branch_dominance {target s d post L : ℝ}
    (hn : 0 ≤ post) (hL : 0 < L) (hs : s ≤ d) (ht : target ≤ s * post) :
    target / L ≤ d / L * post := by
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (ht.trans (mul_le_mul_of_nonneg_right hs hn)) hL.le

theorem square_loss {a b e : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (he : 0 ≤ e) (h : a - b ≤ e) :
    a ^ 2 - 2 * e ≤ b ^ 2 := by
  have h₁ := mul_le_mul_of_nonneg_right h (add_nonneg ha hb)
  have h₂ := mul_le_mul_of_nonneg_left (show a + b ≤ 2 by linarith) he
  linarith only [h₁, h₂]

theorem shift_average {f g s e x y p : ℝ} (hf : 0 ≤ f) (he : 0 ≤ e)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hgood : 1 - x ≤ p) (hcell : f - e ≤ (1 + y) * g)
    (hmean : p * g ≤ s) :
    (1 - x - y) * f - e ≤ s := by
  have hfac : (1 - x - y) * (1 + y) ≤ p := by
    nlinarith [mul_nonneg hx hy, sq_nonneg y]
  have h₁ := mul_le_mul_of_nonneg_right hfac hf
  have h₂ := mul_le_mul_of_nonneg_left hcell hp
  have h₃ := mul_le_mul_of_nonneg_right (show p ≤ 1 + y by linarith) he
  have h₄ := mul_le_mul_of_nonneg_left hmean (show 0 ≤ 1 + y by linarith)
  apply le_of_mul_le_mul_left _ (show 0 < 1 + y by linarith)
  linarith only [h₁, h₂, h₃, h₄]

theorem fallback {f s a t c h e : ℝ} (hf : 0 ≤ f) (hc : 0 ≤ c)
    (hh : 0 ≤ h) (hh' : h ≤ 1) (he : 0 ≤ e)
    (hmean : (1 - c) * f - e ≤ s) (hpay : e ≤ h * a)
    (hmix : (1 - h) * s + h * a ≤ t) :
    (1 - c - h) * f ≤ t := by
  have h₁ := mul_le_mul_of_nonneg_left hmean (sub_nonneg.mpr hh')
  have h₂ := mul_nonneg (mul_nonneg hh hc) hf
  have h₃ := mul_nonneg hh he
  linarith only [h₁, h₂, h₃, hpay, hmix]

theorem pointwise {f g s a t x y p h e : ℝ} (hf : 0 ≤ f) (he : 0 ≤ e)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hgood : 1 - x ≤ p) (hcell : f - e ≤ (1 + y) * g)
    (hmean : p * g ≤ s) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hpay : e ≤ h * a) (hmix : (1 - h) * s + h * a ≤ t) :
    (1 - (x + y) - h) * f ≤ t := by
  have H := shift_average hf he hx hy hp hp' hgood hcell hmean
  rw [sub_sub] at H
  exact fallback hf (add_nonneg hx hy) hh hh' he H hpay hmix

end Replacement
