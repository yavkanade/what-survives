import Mathlib.Tactic

namespace DevelopmentalCriticalPeriods

theorem paper1_two_stage_cauchy_schwarz_defect
    (t1 t2 s1 s2 : ℝ) (ht1 : 0 < t1) (ht2 : 0 < t2) :
    (t1 + t2) * (s1 ^ 2 / t1 + s2 ^ 2 / t2) - (s1 + s2) ^ 2 =
      (t1 * s2 - t2 * s1) ^ 2 / (t1 * t2) := by
  have h1 : t1 ≠ 0 := ne_of_gt ht1
  have h2 : t2 ≠ 0 := ne_of_gt ht2
  field_simp [h1, h2]
  ring

theorem paper1_two_stage_quadratic_bound
    (t1 t2 s : ℝ) (ht1 : 0 < t1) (ht2 : 0 < t2) :
    (2 * s) ^ 2 ≤ (t1 + t2) * (s ^ 2 / t1 + s ^ 2 / t2) := by
  have h_id := paper1_two_stage_cauchy_schwarz_defect t1 t2 s s ht1 ht2
  have h_nonneg : 0 ≤ (t1 * s - t2 * s) ^ 2 / (t1 * t2) := by positivity
  have h2s : (s + s) ^ 2 = (2 * s) ^ 2 := by ring
  linarith

lemma sum_range_pos_of_pos (t : ℕ → ℝ) (ht : ∀ i, 0 < t i) :
    ∀ k : ℕ, 0 < ∑ i ∈ Finset.range (k + 1), t i
  | 0 => by simpa using ht 0
  | k + 1 => by
      rw [Finset.sum_range_succ]
      have hk := sum_range_pos_of_pos t ht k
      have htk := ht (k + 1)
      linarith

theorem paper1_m_stage_quadratic_bottleneck
    (m : ℕ) (t : ℕ → ℝ) (c : ℝ) (ht : ∀ i, 0 < t i) (hc : 0 ≤ c) :
    ((m : ℝ) ^ 2) * c ≤
      (∑ i ∈ Finset.range m, t i) * (∑ i ∈ Finset.range m, c / t i) := by
  suffices h_unit : ∀ n : ℕ, ((n : ℝ) ^ 2) ≤
      (∑ i ∈ Finset.range n, t i) * (∑ i ∈ Finset.range n, (1 : ℝ) / t i) by
    have h_factor : (∑ i ∈ Finset.range m, c / t i) =
        c * (∑ i ∈ Finset.range m, (1 : ℝ) / t i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    rw [h_factor]
    have h_mul := mul_le_mul_of_nonneg_right (h_unit m) hc
    linarith [show ((∑ i ∈ Finset.range m, t i) *
        (c * ∑ i ∈ Finset.range m, (1 : ℝ) / t i)) =
        ((∑ i ∈ Finset.range m, t i) *
        (∑ i ∈ Finset.range m, (1 : ℝ) / t i)) * c by ring]
  intro n
  induction n with
  | zero =>
      simp
  | succ m' ih =>
      cases m' with
      | zero =>
          simp only [Nat.zero_add, Nat.cast_one, Finset.range_one, Finset.sum_singleton]
          have h0 : t 0 ≠ 0 := ne_of_gt (ht 0)
          field_simp [h0] <;> exact le_rfl
      | succ k =>
          set S := ∑ i ∈ Finset.range (k + 1), t i
          set H := ∑ i ∈ Finset.range (k + 1), (1 : ℝ) / t i
          set tn := t (k + 1)
          have hS_succ : ∑ i ∈ Finset.range (k + 1 + 1), t i = S + tn := by
            rw [Finset.sum_range_succ]
          have hH_succ : ∑ i ∈ Finset.range (k + 1 + 1), (1 : ℝ) / t i = H + 1 / tn := by
            rw [Finset.sum_range_succ]
          rw [hS_succ, hH_succ]
          set M : ℝ := ((k + 1 : ℕ) : ℝ)
          have hS : 0 < S := sum_range_pos_of_pos t ht k
          have htn : 0 < tn := ht (k + 1)
          have htn_ne : tn ≠ 0 := ne_of_gt htn
          have hStn : 0 < S * tn := mul_pos hS htn
          have h_cast : (((k + 1 + 1 : ℕ) : ℝ)) = M + 1 := by
            simp [M]
          rw [h_cast]
          have h1 : M ^ 2 * (S * tn) ≤ (S * H) * (S * tn) :=
            mul_le_mul_of_nonneg_right ih (le_of_lt hStn)
          have h2 : M ^ 2 * tn ^ 2 ≤ (S * H) * tn ^ 2 :=
            mul_le_mul_of_nonneg_right ih (by positivity)
          have h3 : 0 ≤ (S - M * tn) ^ 2 := sq_nonneg (S - M * tn)
          have h_expand :
              (S + tn) * (H + 1 / tn) * (S * tn) - (M + 1) ^ 2 * (S * tn) =
                ((S * H) * (S * tn) - M ^ 2 * (S * tn)) +
                ((S * H) * tn ^ 2 - M ^ 2 * tn ^ 2) +
                (S - M * tn) ^ 2 := by
            field_simp [htn_ne]
            ring
          have h_prod_le : (M + 1) ^ 2 * (S * tn) ≤ (S + tn) * (H + 1 / tn) * (S * tn) := by
            linarith
          exact le_of_mul_le_mul_right h_prod_le hStn

theorem paper1_optimal_maturation_decomposition
    (u r k tau : ℝ) (htau : 0 < tau) :
    (u ^ 2 - tau) * (r ^ 2 - k ^ 2 / tau) =
      (u * r - k) ^ 2 - (tau * r - u * k) ^ 2 / tau := by
  have h : tau ≠ 0 := ne_of_gt htau
  field_simp [h]
  ring

theorem paper1_optimal_maturation_global_max
    (u r k tau : ℝ) (hu : 0 < u) (hr : 0 < r) (hk : 0 < k) (htau : 0 < tau) :
    (u ^ 2 - tau) * (r ^ 2 - k ^ 2 / tau) ≤ (u * r - k) ^ 2 ∧
      (u ^ 2 - (u * k / r)) * (r ^ 2 - k ^ 2 / (u * k / r)) = (u * r - k) ^ 2 := by
  constructor
  · have h_id := paper1_optimal_maturation_decomposition u r k tau htau
    have h_nn : 0 ≤ (tau * r - u * k) ^ 2 / tau := by positivity
    linarith
  · have h_tstar_pos : 0 < u * k / r := by positivity
    have h_id := paper1_optimal_maturation_decomposition u r k (u * k / r) h_tstar_pos
    have hr_ne : r ≠ 0 := ne_of_gt hr
    have h_zero : ((u * k / r) * r - u * k) = 0 := by
      field_simp [hr_ne] <;> ring
    rw [h_id, h_zero]
    ring

theorem paper1_elasticity_halving_and_50_50_ceiling
    (u r sc m_star R_prime R0 tau_star : ℝ)
    (hu : 0 < u) (hr : 0 < r)
    (h_tau : tau_star * r = m_star * u * sc)
    (h_foc : u * R_prime = 2 * sc * r)
    (h_R0_nn : 0 ≤ R0)
    (h_concave : R0 ≤ r ^ 2 - m_star * R_prime) :
    tau_star / (u ^ 2) = (m_star * R_prime) / (2 * r ^ 2) ∧
      tau_star / (u ^ 2) ≤ 1 / 2 := by
  have hu_ne : u ≠ 0 := ne_of_gt hu
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have h_eq : tau_star / (u ^ 2) = (m_star * R_prime) / (2 * r ^ 2) := by
    have h_cross : 2 * r ^ 2 * tau_star = u ^ 2 * (m_star * R_prime) := by
      calc
        2 * r ^ 2 * tau_star = (tau_star * r) * (2 * r) := by ring
        _ = (m_star * u * sc) * (2 * r) := by rw [h_tau]
        _ = m_star * u * (2 * sc * r) := by ring
        _ = m_star * u * (u * R_prime) := by rw [← h_foc]
        _ = u ^ 2 * (m_star * R_prime) := by ring
    field_simp [hu_ne, hr_ne]
    linarith
  refine ⟨h_eq, ?_⟩
  rw [h_eq]
  have h_diff : (1 / 2 : ℝ) - (m_star * R_prime) / (2 * r ^ 2) =
      (r ^ 2 - m_star * R_prime) / (2 * r ^ 2) := by
    field_simp [hr_ne]
  have h_num_nn : 0 ≤ r ^ 2 - m_star * R_prime := by linarith
  have h_quot_nn : 0 ≤ (r ^ 2 - m_star * R_prime) / (2 * r ^ 2) := by positivity
  linarith

theorem paper1_power_law_benchmark_ratios (r : ℝ) (hr : 0 < r) :
    ((1 : ℝ) * r ^ 2) / (2 * r ^ 2) = 1 / 2 ∧
    (((2 / 3 : ℝ)) * r ^ 2) / (2 * r ^ 2) = 1 / 3 ∧
    (((13 / 20 : ℝ)) * r ^ 2) / (2 * r ^ 2) = 13 / 40 ∧
    (((1 / 2 : ℝ)) * r ^ 2) / (2 * r ^ 2) = 1 / 4 := by
  have hr_ne : r ≠ 0 := ne_of_gt hr
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hr_ne] <;> ring

noncomputable def dyadicRecoil : ℕ → ℝ
  | 0 => 1
  | k + 1 => 1 - (1 / 2 : ℝ) * dyadicRecoil k

theorem paper2_dyadic_recoil_closed_form :
    ∀ L : ℕ, dyadicRecoil L = (2 / 3 : ℝ) + (1 / 3 : ℝ) * (- (1 / 2 : ℝ)) ^ L
  | 0 => by
      simp [dyadicRecoil]
      norm_num
  | k + 1 => by
      simp only [dyadicRecoil, paper2_dyadic_recoil_closed_form k, pow_succ]
      ring

theorem paper2_dyadic_recoil_exact_levels :
    dyadicRecoil 1 = 1 / 2 ∧
    dyadicRecoil 2 = 3 / 4 ∧
    dyadicRecoil 3 = 5 / 8 ∧
    dyadicRecoil 4 = 11 / 16 := by
  simp [dyadicRecoil]
  norm_num

lemma neg_half_pow_sq (L : ℕ) : ((- (1 / 2 : ℝ)) ^ L) ^ 2 = (1 / 4 : ℝ) ^ L := by
  rw [← pow_mul, mul_comm L 2, pow_mul]
  norm_num

theorem paper2_dyadic_quadratic_regret_4_inv_L (L : ℕ) :
    (dyadicRecoil L - 2 / 3) ^ 2 = (1 / 9 : ℝ) * ((1 / 4 : ℝ) ^ L) := by
  rw [paper2_dyadic_recoil_closed_form L]
  have h_alg : ((2 / 3 : ℝ) + (1 / 3 : ℝ) * (- (1 / 2 : ℝ)) ^ L - 2 / 3) ^ 2 =
      (1 / 9 : ℝ) * ((- (1 / 2 : ℝ)) ^ L) ^ 2 := by ring
  rw [h_alg, neg_half_pow_sq L]

noncomputable def dyadicTotalLoss (A gamma : ℝ) (L : ℕ) : ℝ :=
  A * ((1 / 4 : ℝ) ^ L) + gamma * (L : ℝ)

theorem paper2_marginal_step_criterion (A gamma : ℝ) (L : ℕ) :
    dyadicTotalLoss A gamma (L + 1) ≤ dyadicTotalLoss A gamma L ↔
      gamma ≤ (3 / 4 : ℝ) * A * ((1 / 4 : ℝ) ^ L) := by
  simp only [dyadicTotalLoss, pow_succ, Nat.cast_add, Nat.cast_one]
  constructor <;> intro h <;> linarith

theorem paper2_optimal_depth_trapped_in_2_to_4 (A : ℝ) (hA : 0 < A) :
    (dyadicTotalLoss A (0.05 * A) 2 < dyadicTotalLoss A (0.05 * A) 1 ∧
     dyadicTotalLoss A (0.05 * A) 2 < dyadicTotalLoss A (0.05 * A) 3) ∧
    (dyadicTotalLoss A (0.02 * A) 3 < dyadicTotalLoss A (0.02 * A) 2 ∧
     dyadicTotalLoss A (0.02 * A) 3 < dyadicTotalLoss A (0.02 * A) 4) ∧
    (dyadicTotalLoss A (0.01 * A) 4 < dyadicTotalLoss A (0.01 * A) 3 ∧
     dyadicTotalLoss A (0.01 * A) 4 < dyadicTotalLoss A (0.01 * A) 5) ∧
    (dyadicTotalLoss A (0.005 * A) 4 < dyadicTotalLoss A (0.005 * A) 3 ∧
     dyadicTotalLoss A (0.005 * A) 4 < dyadicTotalLoss A (0.005 * A) 5) := by
  unfold dyadicTotalLoss
  norm_num
  ring_nf
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
          ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem paper3_uninsulated_crosstalk_concentration :
    ∀ (k : ℕ) (delta : ℕ → ℝ),
      (∑ i ∈ Finset.range k, delta i) ^ 2 ≤
        (k : ℝ) * (∑ i ∈ Finset.range k, (delta i) ^ 2)
  | 0, _ => by simp
  | k + 1, delta => by
      cases k with
      | zero =>
          simp only [Nat.zero_add, Nat.cast_one, Finset.range_one, Finset.sum_singleton]
          linarith
      | succ m =>
          have ih := paper3_uninsulated_crosstalk_concentration (m + 1) delta
          set S := ∑ i ∈ Finset.range (m + 1), delta i
          set Q := ∑ i ∈ Finset.range (m + 1), (delta i) ^ 2
          set x := delta (m + 1)
          have hS_succ : ∑ i ∈ Finset.range (m + 1 + 1), delta i = S + x := by
            rw [Finset.sum_range_succ]
          have hQ_succ : ∑ i ∈ Finset.range (m + 1 + 1), (delta i) ^ 2 = Q + x ^ 2 := by
            rw [Finset.sum_range_succ]
          rw [hS_succ, hQ_succ]
          set K : ℝ := ((m + 1 : ℕ) : ℝ)
          have hK_pos : 0 < K := by positivity
          have h_cast : (((m + 1 + 1 : ℕ) : ℝ)) = K + 1 := by simp [K]
          rw [h_cast]
          have h_sq : 0 ≤ (S - K * x) ^ 2 := sq_nonneg (S - K * x)
          have h_ih_nn : 0 ≤ K * Q - S ^ 2 := by linarith
          have h_mul_nn : 0 ≤ (K + 1) * (K * Q - S ^ 2) :=
            mul_nonneg (by linarith) h_ih_nn
          have h_ident :
              K * ((K + 1) * (Q + x ^ 2) - (S + x) ^ 2) =
                (K + 1) * (K * Q - S ^ 2) + (S - K * x) ^ 2 := by ring
          have h_prod_nn : 0 ≤ K * ((K + 1) * (Q + x ^ 2) - (S + x) ^ 2) := by linarith
          have h_diff_nn : 0 ≤ (K + 1) * (Q + x ^ 2) - (S + x) ^ 2 :=
            nonneg_of_mul_nonneg_right h_prod_nn hK_pos
          exact sub_nonneg.mp h_diff_nn

theorem paper3_insulated_zero_child_interference
    (n : ℕ) (w_core h_core h_res delta_r : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, (w_core i * h_core i + (0 : ℝ) * (h_res i + delta_r i))) -
      (∑ i ∈ Finset.range n, (w_core i * h_core i + (0 : ℝ) * h_res i)) = 0 := by
  simp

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
    jointCompetence A10 A21 s1 s2 k1 k2 1 < jointCompetence A10 A21 s1 s2 k1 k2 r_star := by
  intro r_star
  have hsum_pos : 0 < k1 + k2 := by linarith
  have hsum_ne : k1 + k2 ≠ 0 := ne_of_gt hsum_pos
  have hr_pos : 0 < r_star := by
    dsimp [r_star]
    exact div_pos (by linarith) hsum_pos
  have hr_lt_one : r_star < 1 := by
    have h_1mr : 1 - r_star = (k1 - s1 + s2) / (k1 + k2) := by
      dsimp [r_star]
      field_simp [hsum_ne]
      ring
    have h_pos1mr : 0 < (k1 - s1 + s2) / (k1 + k2) := div_pos (by linarith) hsum_pos
    linarith
  have h_quad : ∀ x : ℝ,
      jointCompetence A10 A21 s1 s2 k1 k2 r_star -
        jointCompetence A10 A21 s1 s2 k1 k2 x =
          ((k1 + k2) / 4) * (x - r_star) ^ 2 := by
    intro x
    dsimp [jointCompetence, r_star]
    field_simp [hsum_ne]
    ring
  have h0 : jointCompetence A10 A21 s1 s2 k1 k2 0 <
      jointCompetence A10 A21 s1 s2 k1 k2 r_star := by
    have hq0 := h_quad 0
    have h_mul0 : 0 < r_star * r_star := mul_pos hr_pos hr_pos
    have h_sq0 : 0 < (0 - r_star) ^ 2 := by
      linarith [show (0 - r_star) ^ 2 = r_star * r_star by ring]
    have h_pos0 : 0 < ((k1 + k2) / 4) * (0 - r_star) ^ 2 := mul_pos (by linarith) h_sq0
    linarith
  have h1 : jointCompetence A10 A21 s1 s2 k1 k2 1 <
      jointCompetence A10 A21 s1 s2 k1 k2 r_star := by
    have hq1 := h_quad 1
    have h1mr : 0 < 1 - r_star := by linarith
    have h_mul1 : 0 < (1 - r_star) * (1 - r_star) := mul_pos h1mr h1mr
    have h_sq1 : 0 < (1 - r_star) ^ 2 := by
      linarith [show (1 - r_star) ^ 2 = (1 - r_star) * (1 - r_star) by ring]
    have h_pos1 : 0 < ((k1 + k2) / 4) * (1 - r_star) ^ 2 := mul_pos (by linarith) h_sq1
    linarith
  exact ⟨hr_pos, hr_lt_one, h_quad r, h0, h1⟩

theorem paper3_low_novelty_corner_100_0
    (A10 A21 s1 s2 k1 k2 r : ℝ)
    (hk1 : 0 < k1) (hk2 : 0 < k2)
    (h_low_nov : s2 ≤ s1 - k1) (hr_le : r ≤ 1) :
    jointCompetence A10 A21 s1 s2 k1 k2 r ≤ jointCompetence A10 A21 s1 s2 k1 k2 1 := by
  have h_diff :
      jointCompetence A10 A21 s1 s2 k1 k2 1 - jointCompetence A10 A21 s1 s2 k1 k2 r =
        (1 - r) * ((s1 - k1 - s2) + ((k1 + k2) / 2) * (1 - r)) / 2 := by
    unfold jointCompetence
    ring
  have h1mr : 0 ≤ 1 - r := by linarith
  have h_margin : 0 ≤ s1 - k1 - s2 := by linarith
  have h_curv : 0 ≤ ((k1 + k2) / 2) * (1 - r) := by positivity
  have h_nonneg : 0 ≤ (1 - r) * ((s1 - k1 - s2) + ((k1 + k2) / 2) * (1 - r)) / 2 := by
    positivity
  linarith

theorem paper3_back_to_front_dominates_uniform
    (a1 a2 a3 r1 r2 r3 r_bar a : ℝ)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) (_ha : 0 < a)
    (h_grad : r3 < r2 ∧ r2 < r1) :
    0 < (a1 / 2) * (r_bar - r1) ^ 2 + (a2 / 2) * (r_bar - r2) ^ 2 +
        (a3 / 2) * (r_bar - r3) ^ 2 ∧
    (a / 2) * ((3 / 4 : ℝ) - 1) ^ 2 + (a / 2) * ((3 / 4 : ℝ) - (3 / 4 : ℝ)) ^ 2 +
        (a / 2) * ((3 / 4 : ℝ) - (1 / 2 : ℝ)) ^ 2 = a / 16 := by
  constructor
  · by_cases h_mid : r_bar ≤ (r1 + r3) / 2
    · have hd1 : 0 < r1 - r_bar := by linarith [h_grad.1, h_grad.2]
      have hsq1 : 0 < (r_bar - r1) ^ 2 := by
        have hm1 : 0 < (r1 - r_bar) * (r1 - r_bar) := mul_pos hd1 hd1
        linarith [show (r_bar - r1) ^ 2 = (r1 - r_bar) * (r1 - r_bar) by ring]
      have ht1 : 0 < (a1 / 2) * (r_bar - r1) ^ 2 := mul_pos (by linarith) hsq1
      have ht2 : 0 ≤ (a2 / 2) * (r_bar - r2) ^ 2 := by positivity
      have ht3 : 0 ≤ (a3 / 2) * (r_bar - r3) ^ 2 := by positivity
      linarith
    · have hd3 : 0 < r_bar - r3 := by linarith [h_grad.1, h_grad.2]
      have hsq3 : 0 < (r_bar - r3) ^ 2 := by
        have hm3 : 0 < (r_bar - r3) * (r_bar - r3) := mul_pos hd3 hd3
        linarith [show (r_bar - r3) ^ 2 = (r_bar - r3) * (r_bar - r3) by ring]
      have ht3 : 0 < (a3 / 2) * (r_bar - r3) ^ 2 := mul_pos (by linarith) hsq3
      have ht1 : 0 ≤ (a1 / 2) * (r_bar - r1) ^ 2 := by positivity
      have ht2 : 0 ≤ (a2 / 2) * (r_bar - r2) ^ 2 := by positivity
      linarith
  · ring

end DevelopmentalCriticalPeriods
