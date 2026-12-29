import Mathlib.Tactic

namespace DevelopmentalCriticalPeriods

theorem paper1_two_stage_cauchy_schwarz_defect
    (t1 t2 s1 s2 : ℝ) (ht1 : 0 < t1) (ht2 : 0 < t2) :
    (t1 + t2) * (s1 ^ 2 / t1 + s2 ^ 2 / t2) - (s1 + s2) ^ 2 =
      (t1 * s2 - t2 * s1) ^ 2 / (t1 * t2) := by sorry

theorem paper1_two_stage_quadratic_bound
    (t1 t2 s : ℝ) (ht1 : 0 < t1) (ht2 : 0 < t2) :
    (2 * s) ^ 2 ≤ (t1 + t2) * (s ^ 2 / t1 + s ^ 2 / t2) := by sorry

lemma sum_range_pos_of_pos (t : ℕ → ℝ) (ht : ∀ i, 0 < t i) :
    ∀ k : ℕ, 0 < ∑ i ∈ Finset.range (k + 1), t i := by sorry

theorem paper1_m_stage_quadratic_bottleneck
    (m : ℕ) (t : ℕ → ℝ) (c : ℝ) (ht : ∀ i, 0 < t i) (hc : 0 ≤ c) :
    ((m : ℝ) ^ 2) * c ≤
      (∑ i ∈ Finset.range m, t i) * (∑ i ∈ Finset.range m, c / t i) := by sorry

theorem paper1_optimal_maturation_decomposition
    (u r k tau : ℝ) (htau : 0 < tau) :
    (u ^ 2 - tau) * (r ^ 2 - k ^ 2 / tau) =
      (u * r - k) ^ 2 - (tau * r - u * k) ^ 2 / tau := by sorry

theorem paper1_optimal_maturation_global_max
    (u r k tau : ℝ) (hu : 0 < u) (hr : 0 < r) (hk : 0 < k) (htau : 0 < tau) :
    (u ^ 2 - tau) * (r ^ 2 - k ^ 2 / tau) ≤ (u * r - k) ^ 2 ∧
      (u ^ 2 - (u * k / r)) * (r ^ 2 - k ^ 2 / (u * k / r)) = (u * r - k) ^ 2 := by sorry

theorem paper1_elasticity_halving_and_50_50_ceiling
    (u r sc m_star R_prime R0 tau_star : ℝ)
    (hu : 0 < u) (hr : 0 < r)
    (h_tau : tau_star * r = m_star * u * sc)
    (h_foc : u * R_prime = 2 * sc * r)
    (h_R0_nn : 0 ≤ R0)
    (h_concave : R0 ≤ r ^ 2 - m_star * R_prime) :
    tau_star / (u ^ 2) = (m_star * R_prime) / (2 * r ^ 2) ∧
      tau_star / (u ^ 2) ≤ 1 / 2 := by sorry

theorem paper1_power_law_benchmark_ratios (r : ℝ) (hr : 0 < r) :
    ((1 : ℝ) * r ^ 2) / (2 * r ^ 2) = 1 / 2 ∧
    (((2 / 3 : ℝ)) * r ^ 2) / (2 * r ^ 2) = 1 / 3 ∧
    (((13 / 20 : ℝ)) * r ^ 2) / (2 * r ^ 2) = 13 / 40 ∧
    (((1 / 2 : ℝ)) * r ^ 2) / (2 * r ^ 2) = 1 / 4 := by sorry

noncomputable def dyadicRecoil : ℕ → ℝ
  | 0 => 1
  | k + 1 => 1 - (1 / 2 : ℝ) * dyadicRecoil k

theorem paper2_dyadic_recoil_closed_form :
    ∀ L : ℕ, dyadicRecoil L = (2 / 3 : ℝ) + (1 / 3 : ℝ) * (- (1 / 2 : ℝ)) ^ L := by sorry

theorem paper2_dyadic_recoil_exact_levels :
    dyadicRecoil 1 = 1 / 2 ∧
    dyadicRecoil 2 = 3 / 4 ∧
    dyadicRecoil 3 = 5 / 8 ∧
    dyadicRecoil 4 = 11 / 16 := by sorry

lemma neg_half_pow_sq (L : ℕ) : ((- (1 / 2 : ℝ)) ^ L) ^ 2 = (1 / 4 : ℝ) ^ L := by sorry

theorem paper2_dyadic_quadratic_regret_4_inv_L (L : ℕ) :
    (dyadicRecoil L - 2 / 3) ^ 2 = (1 / 9 : ℝ) * ((1 / 4 : ℝ) ^ L) := by sorry

noncomputable def dyadicTotalLoss (A gamma : ℝ) (L : ℕ) : ℝ :=
  A * ((1 / 4 : ℝ) ^ L) + gamma * (L : ℝ)

theorem paper2_marginal_step_criterion (A gamma : ℝ) (L : ℕ) :
    dyadicTotalLoss A gamma (L + 1) ≤ dyadicTotalLoss A gamma L ↔
      gamma ≤ (3 / 4 : ℝ) * A * ((1 / 4 : ℝ) ^ L) := by sorry

theorem paper2_optimal_depth_trapped_in_2_to_4 (A : ℝ) (hA : 0 < A) :
    (dyadicTotalLoss A (0.05 * A) 2 < dyadicTotalLoss A (0.05 * A) 1 ∧
     dyadicTotalLoss A (0.05 * A) 2 < dyadicTotalLoss A (0.05 * A) 3) ∧
    (dyadicTotalLoss A (0.02 * A) 3 < dyadicTotalLoss A (0.02 * A) 2 ∧
     dyadicTotalLoss A (0.02 * A) 3 < dyadicTotalLoss A (0.02 * A) 4) ∧
    (dyadicTotalLoss A (0.01 * A) 4 < dyadicTotalLoss A (0.01 * A) 3 ∧
     dyadicTotalLoss A (0.01 * A) 4 < dyadicTotalLoss A (0.01 * A) 5) ∧
    (dyadicTotalLoss A (0.005 * A) 4 < dyadicTotalLoss A (0.005 * A) 3 ∧
     dyadicTotalLoss A (0.005 * A) 4 < dyadicTotalLoss A (0.005 * A) 5) := by sorry

theorem paper3_uninsulated_crosstalk_concentration :
    ∀ (k : ℕ) (delta : ℕ → ℝ),
      (∑ i ∈ Finset.range k, delta i) ^ 2 ≤
        (k : ℝ) * (∑ i ∈ Finset.range k, (delta i) ^ 2) := by sorry

theorem paper3_insulated_zero_child_interference
    (n : ℕ) (w_core h_core h_res delta_r : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, (w_core i * h_core i + (0 : ℝ) * (h_res i + delta_r i))) -
      (∑ i ∈ Finset.range n, (w_core i * h_core i + (0 : ℝ) * h_res i)) = 0 := by sorry

noncomputable def jointCompetence (A10 A21 s1 s2 k1 k2 r : ℝ) : ℝ :=
  ((A10 + s1 * r - (k1 / 2) * r ^ 2) +
   (A21 + s2 * (1 - r) - (k2 / 2) * (1 - r) ^ 2)) / 2

theorem paper3_insulated_interior_optimum
    (A10 A21 s1 s2 k1 k2 r : ℝ)
    (hk1 : 0 < k1) (hk2 : 0 < k2)
    (h_ret : s2 - k2 < s1) (h_nov : s1 - k1 < s2) :
    let r_star := (s1 - s2 + k2) / (k1 + k2)
    0 < r_star ∧ r_star < 1 ∧
    jointCompetence A10 A21 s1 s2 k1 k2 r_star -
      jointCompetence A10 A21 s1 s2 k1 k2 r =
        ((k1 + k2) / 4) * (r - r_star) ^ 2 ∧
    jointCompetence A10 A21 s1 s2 k1 k2 0 < jointCompetence A10 A21 s1 s2 k1 k2 r_star ∧
    jointCompetence A10 A21 s1 s2 k1 k2 1 < jointCompetence A10 A21 s1 s2 k1 k2 r_star := by sorry

theorem paper3_low_novelty_corner_100_0
    (A10 A21 s1 s2 k1 k2 r : ℝ)
    (hk1 : 0 < k1) (hk2 : 0 < k2)
    (h_low_nov : s2 ≤ s1 - k1) (hr_le : r ≤ 1) :
    jointCompetence A10 A21 s1 s2 k1 k2 r ≤ jointCompetence A10 A21 s1 s2 k1 k2 1 := by sorry

theorem paper3_back_to_front_dominates_uniform
    (a1 a2 a3 r1 r2 r3 r_bar a : ℝ)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) (_ha : 0 < a)
    (h_grad : r3 < r2 ∧ r2 < r1) :
    0 < (a1 / 2) * (r_bar - r1) ^ 2 + (a2 / 2) * (r_bar - r2) ^ 2 +
        (a3 / 2) * (r_bar - r3) ^ 2 ∧
    (a / 2) * ((3 / 4 : ℝ) - 1) ^ 2 + (a / 2) * ((3 / 4 : ℝ) - (3 / 4 : ℝ)) ^ 2 +
        (a / 2) * ((3 / 4 : ℝ) - (1 / 2 : ℝ)) ^ 2 = a / 16 := by sorry

end DevelopmentalCriticalPeriods
