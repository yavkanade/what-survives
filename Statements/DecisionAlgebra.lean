import Mathlib.Data.Real.Basic

import Mathlib.Tactic.Linarith

import Mathlib.Tactic.NormNum

import Mathlib.Tactic.FieldSimp

import Mathlib.Tactic.Ring

namespace DecisionAlgebra

set_option linter.unusedVariables false

theorem c20_binary_agreement_identity
    (p11 p10 p01 p00 pA pB A : ℝ)
    (h_norm : p11 + p10 + p01 + p00 = 1)
    (h_pA : p11 + p10 = pA)
    (h_pB : p11 + p01 = pB)
    (h_A : p11 + p00 = A) :
    p11 = (pA + pB + A - 1) / 2 := by sorry

theorem c20_multiclass_precision_shift
    (p11 p11' A : ℝ) (hA : A ≠ 0) :
    p11' / A - p11 / A = (p11' - p11) / A := by sorry

theorem c21_c27_binary_trio_two_for_one
    (p0 p1 p2 p3 q0 q1 q2 q3 : ℝ)
    (h_mu1 : p1 + 2 * p2 + 3 * p3 = q1 + 2 * q2 + 3 * q3)
    (h_mu2 : p1 + 4 * p2 + 9 * p3 = q1 + 4 * q2 + 9 * q3) :
    (q2 + q3) - (p2 + p3) = -2 * (q3 - p3) := by sorry

theorem c21_trio_kernel_structure
    (p0 p1 p2 p3 q0 q1 q2 q3 : ℝ)
    (h_sum : p0 + p1 + p2 + p3 = q0 + q1 + q2 + q3)
    (h_mu1 : p1 + 2 * p2 + 3 * p3 = q1 + 2 * q2 + 3 * q3)
    (h_mu2 : p1 + 4 * p2 + 9 * p3 = q1 + 4 * q2 + 9 * q3) :
    (q0 - p0 = -(q3 - p3)) ∧ (q1 - p1 = 3 * (q3 - p3)) ∧ (q2 - p2 = -3 * (q3 - p3)) := by sorry

theorem c31_c32_silent_zero_error_ratio :
    (10 : ℚ) / 96 = 5 / 48 := by sorry

theorem c31_frontier_marginal_slopes :
    ((10 - 0 : ℚ) / (10 - 0) = 1) ∧
    ((16 - 10 : ℚ) / (22 - 10) = 1 / 2) ∧
    ((24 - 16 : ℚ) / (96 - 22) = 4 / 37) ∧
    (1 > (1 / 2 : ℚ) ∧ (1 / 2 : ℚ) > 4 / 37) := by sorry

theorem d122b_singleton_threshold_iff
    (a K : ℝ) (hK : 1 < K) :
    ((1 - a) / (K - 1) ≤ a) ↔ (1 / K ≤ a) := by sorry

theorem d111_four_vs_five_class_boundary
    (w_top : ℝ) (h_low : 1 / 5 < w_top) (h_high : w_top < 1 / 4) :
    (w_top < (1 - w_top) / 3) ∧ ((1 - w_top) / 4 < w_top) := by sorry

theorem d127_interior_mixture_beats_all_vertices
    (m1_v1 m1_v2 m2_v1 m2_v2 : ℝ)
    (h_lose_v1 : m1_v1 < 0)
    (h_lose_v2 : m2_v2 < 0)
    (h_sum1 : 0 < m1_v1 + m1_v2)
    (h_sum2 : 0 < m2_v1 + m2_v2) :
    (0 < (m1_v1 + m1_v2) / 2) ∧ (0 < (m2_v1 + m2_v2) / 2) := by sorry

theorem d274_d275_occupancy_likelihood_invariance
    (L_site : ℝ) (alpha Z_y Z_dy : ℝ)
    (h_kernel : Z_dy = 0) :
    L_site + alpha * (Z_y + Z_dy) = L_site + alpha * Z_y := by sorry

theorem d139_prefix_mean_logprob_bound
    (S_prefix S_final T_final H : ℝ)
    (hS_neg : S_prefix ≤ 0)
    (hS_mono : S_final ≤ S_prefix)
    (hT_pos : 0 < T_final)
    (hT_cap : T_final ≤ H) :
    S_final / T_final ≤ S_prefix / H := by sorry

theorem d173_bicycle_lp_dual_certificate
    (x1 x2 x3 x4 T : ℚ)
    (h_terminal : 35 * x1 + 35 * x2 + 20 * x3 - 28 * x4 ≥ 1364)
    (h_drift : 35 * x1 + 35 * x2 + 20 * x3 - 28 * x4 ≤ 660 * T) :
    T ≥ 31 / 15 := by sorry

theorem d305_hausdorff_moment_endpoints :
    ((11 / 2 : ℚ) - 42 * (57 / 400) + 6 * (99 / 800) = 103 / 400) ∧
    ((11 / 2 : ℚ) - 42 * (43 / 300) + 6 * (19 / 150) = 6 / 25) ∧
    ((6 / 25 : ℚ) < 103 / 400) := by sorry

theorem d62_poset_comparison_doubling
    (L L1 L2 : ℝ) (hL : L ≠ 0) (hL1 : L1 ≠ 0) (hL2 : L2 ≠ 0) :
    (L1 / L) * (1 / L1) + (L2 / L) * (1 / L2) = 2 * (1 / L) := by sorry

theorem moment_parabola_gap (z : ℝ) :
    (-600*z^2 + 175*z - 1263/100) - (600*z^2 - 168*z + 297/25) =
      1200*(z-57/400)*(43/300-z) := by sorry

theorem seventh_moment_at_gauss (v : ℝ)
    (hl : 600*(57/400 : ℝ)^2 - 168*(57/400) + 297/25 ≤ v)
    (hu : v ≤ -600*(57/400 : ℝ)^2 + 175*(57/400) - 1263/100) : v = 99/800 := by sorry

theorem predictive_bounds_from_localizers (z v : ℝ)
    (hzl : 57/400 ≤ z) (hzu : z ≤ 43/300)
    (hl : 600*z^2 - 168*z + 297/25 ≤ v)
    (hu : v ≤ -600*z^2 + 175*z - 1263/100) :
    6/25 ≤ 11/2-42*z+6*v ∧ 11/2-42*z+6*v ≤ 103/400 ∧
    7/16 ≤ -43/2+180*z-30*v ∧ -43/2+180*z-30*v ≤ 1/2 := by sorry

theorem singleton_margin_from_bin_bound (K a b w rival : ℝ)
    (hK : 1 < K) (hweight : a+b ≤ w)
    (hbin : (K-1)*rival ≤ 1-w+(K-2)*b) :
    K*a-1+2*b ≤ (K-1)*(w-rival) := by sorry

theorem distinct_efforts_neutral (a b : ℝ) :
    (a+b*0)+(a+b*3) = (a+b*1)+(a+b*2) := by sorry

theorem mixed_prefix_margins :
    (1/4 : ℚ)*(-1/3)+(3/4)*(2/11) = 7/132 ∧
    (1/4 : ℚ)*(1/3)+(3/4)*(-1/11) = 1/66 := by sorry

theorem four_item_fault_example :
    ((3*(1/10 : ℚ)-1/10)/4 = 1/20) ∧ (1/10 : ℚ) < 2/4 := by sorry

theorem extremal_prefix_certificate :
    (9/31 : ℚ)*(-1/3)+(22/31)*(2/11) = 1/31 ∧
    (9/31 : ℚ)*(1/3)+(22/31)*(-1/11) = 1/31 ∧
    (14/31 : ℚ)*(-1/3)+(17/31)*(1/3) = 1/31 ∧
    (14/31 : ℚ)*(2/11)+(17/31)*(-1/11) = 1/31 := by sorry

theorem two_prefix_crossing_necessary (a b c d t s : ℝ)
    (hb : 0 < b) (ha : 0 < a) (hs : 0 < s)
    (hfirst : t*a < s*c) (hsecond : s*d < t*b) : a*d < b*c := by sorry

theorem two_prefix_crossing_sufficient (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (cross : a*d < b*c) :
    ∃ t s : ℝ, 0 < t ∧ 0 < s ∧ t*a < s*c ∧ s*d < t*b := by sorry

theorem two_linear_factor_parameters (a b c d : ℝ)
    (hs : a+b = c+d) (hp : a*b = c*d) : a=c ∨ a=d := by sorry

theorem binary_pooled_diagonal (w p q a p' q' a' : ℝ) :
    w*((p+q+a-1)/2)+(1-w)*((p'+q'+a'-1)/2) =
    ((w*p+(1-w)*p')+(w*q+(1-w)*q')+(w*a+(1-w)*a')-1)/2 := by sorry

theorem nonuniform_two_visit_moments :
    (1/3 : ℚ)+2/3*(1/2)^2=1/2 ∧ (8/9 : ℚ)*(3/4)^2=1/2 ∧
    (2/3 : ℚ)*(1/2)=1/3 ∧ (8/9 : ℚ)*(1/4)+1/9=1/3 ∧
    (2/3 : ℚ)*(1/2)^2=1/6 ∧ (8/9 : ℚ)*(1/4)^2+1/9=1/6 := by sorry

end DecisionAlgebra
