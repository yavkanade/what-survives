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

theorem choose_le_two_pow' (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases hk : k ≤ n
  · rw [← Nat.sum_range_choose n]
    exact Finset.single_le_sum (f := fun i => n.choose i) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]
    exact Nat.zero_le _

theorem factorial_two_mul_le (j : ℕ) : (2 * j)! ≤ 4 ^ j * (j ! * j !) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
  have h2 : 2 * j - j = j := by omega
  rw [h2] at h
  have hc : (2 * j).choose j ≤ 2 ^ (2 * j) := choose_le_two_pow' (2 * j) j
  have h4 : (2 : ℕ) ^ (2 * j) = 4 ^ j := by rw [pow_mul]; norm_num
  calc (2 * j)! = (2 * j).choose j * j ! * j ! := h.symm
    _ ≤ 2 ^ (2 * j) * j ! * j ! := by gcongr
    _ = 4 ^ j * (j ! * j !) := by rw [h4, mul_assoc]

theorem count_ratio (N r q : ℕ) (hr : 1 ≤ r) (_hN : r + q - 1 ≤ N) :
    N.choose (r + q - 1) * r ^ q ≤ N ^ q * (N - q).choose (r - 1) := by
  have hsk : q ≤ r + q - 1 := by omega
  have hmul := Nat.choose_mul (n := N) hsk
  have hk : r + q - 1 - q = r - 1 := by omega
  rw [hk] at hmul
  have hid : N.choose (r + q - 1) * (r + q - 1).descFactorial q
      = N.descFactorial q * (N - q).choose (r - 1) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    calc N.choose (r + q - 1) * (q ! * (r + q - 1).choose q)
        = q ! * (N.choose (r + q - 1) * (r + q - 1).choose q) := by ring
      _ = q ! * (N.choose q * (N - q).choose (r - 1)) := by rw [hmul]
      _ = q ! * N.choose q * (N - q).choose (r - 1) := by ring
  have hlow : r ^ q ≤ (r + q - 1).descFactorial q := by
    have := Nat.pow_sub_le_descFactorial (r + q - 1) q
    have e : r + q - 1 + 1 - q = r := by omega
    rwa [e] at this
  calc N.choose (r + q - 1) * r ^ q
      ≤ N.choose (r + q - 1) * (r + q - 1).descFactorial q := by gcongr
    _ = N.descFactorial q * (N - q).choose (r - 1) := hid
    _ ≤ N ^ q * (N - q).choose (r - 1) := Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow N q)

theorem min_le_interp {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    min a b ≤ a ^ (1 - θ) * b ^ θ := by
  have hsum : (1 - θ) + θ ≠ 0 := by norm_num
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
    have hsplit : a = a ^ (1 - θ) * a ^ θ := by
      rw [← Real.rpow_add' ha hsum]; norm_num
    calc a = a ^ (1 - θ) * a ^ θ := hsplit
      _ ≤ a ^ (1 - θ) * b ^ θ := by
        gcongr
  · rw [min_eq_right hba]
    have hsplit : b = b ^ (1 - θ) * b ^ θ := by
      rw [← Real.rpow_add' hb hsum]; norm_num
    have h1' : 0 ≤ 1 - θ := by linarith
    calc b = b ^ (1 - θ) * b ^ θ := hsplit
      _ ≤ a ^ (1 - θ) * b ^ θ := by
        gcongr

theorem beta_relvar_le {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    b / (a * (a + b + 1)) ≤ 1 / a := by
  have hpos : 0 < a + b + 1 := by linarith
  have h1 : b / (a + b + 1) ≤ 1 := by rw [div_le_one hpos]; linarith
  have h2 : b / (a * (a + b + 1)) = 1 / a * (b / (a + b + 1)) := by
    field_simp
  rw [h2]
  have h3 : 0 ≤ 1 / a := by positivity
  calc 1 / a * (b / (a + b + 1)) ≤ 1 / a * 1 := by gcongr
    _ = 1 / a := by ring

theorem chernoff_algebra {s ν : ℝ} (hs0 : 0 < s) :
    Real.exp (((1 / s - 1) / 2) * ν * s) * (1 + 2 * ((1 / s - 1) / 2)) ^ (-(ν / 2))
      = (Real.exp (1 - s) * s) ^ (ν / 2) := by
  have hs : s ≠ 0 := hs0.ne'
  have e1 : 1 + 2 * ((1 / s - 1) / 2) = s⁻¹ := by
    field_simp
    ring
  have e2 : ((1 / s - 1) / 2) * ν * s = (1 - s) * (ν / 2) := by
    field_simp
  rw [e1, e2, Real.mul_rpow (Real.exp_pos _).le hs0.le, ← Real.exp_mul,
    Real.rpow_neg (inv_nonneg.mpr hs0.le), Real.inv_rpow hs0.le, inv_inv]
end GaussianEstimates
