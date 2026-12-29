import Mathlib.Tactic

namespace PessimisticLCBTokenCompiler

theorem darts_internal_confidence_minimax_floor
    (vhat_S vhat_B g : ℝ) :
    let pred := (1 - g) * vhat_S + g * vhat_B
    let delta := vhat_B - vhat_S
    (pred - vhat_B) ^ 2 + (pred - vhat_S) ^ 2 = ((1 - g) ^ 2 + g ^ 2) * delta ^ 2 ∧
    delta ^ 2 / 2 ≤ (pred - vhat_B) ^ 2 + (pred - vhat_S) ^ 2 := by
  intro pred delta
  have h_eq : (pred - vhat_B) ^ 2 + (pred - vhat_S) ^ 2 =
      ((1 - g) ^ 2 + g ^ 2) * delta ^ 2 := by
    dsimp [pred, delta]
    ring
  refine ⟨h_eq, ?_⟩
  rw [h_eq]
  have h_diff : ((1 - g) ^ 2 + g ^ 2) * delta ^ 2 - delta ^ 2 / 2 =
      ((2 * g - 1) ^ 2 / 2) * delta ^ 2 := by ring
  have h_nn : 0 ≤ ((2 * g - 1) ^ 2 / 2) * delta ^ 2 := by positivity
  linarith

theorem pessimistic_lcb_knapsack_safety_and_support_localization
    (M : ℕ) (delta delta_hat r s o : ℕ → ℝ)
    (h_conc_low : ∀ i ∈ Finset.range M, delta i - r i ≤ delta_hat i)
    (h_conc_high : ∀ i ∈ Finset.range M, delta_hat i ≤ delta i + r i)
    (hs_nn : ∀ i ∈ Finset.range M, 0 ≤ s i)
    (ho_nn : ∀ i ∈ Finset.range M, 0 ≤ o i)
    (hs_gate : ∀ i ∈ Finset.range M, 0 ≤ s i * (delta_hat i - r i))
    (hs_opt : (∑ i ∈ Finset.range M, o i * (delta_hat i - r i)) ≤
              (∑ i ∈ Finset.range M, s i * (delta_hat i - r i))) :
    0 ≤ (∑ i ∈ Finset.range M, s i * delta i) ∧
    (∑ i ∈ Finset.range M, o i * delta i) - (∑ i ∈ Finset.range M, s i * delta i) ≤
      2 * (∑ i ∈ Finset.range M, o i * r i) := by
  have hL_le_D : ∀ i ∈ Finset.range M, delta_hat i - r i ≤ delta i := by
    intro i hi
    have hh := h_conc_high i hi
    linarith
  have hD_le_L2r : ∀ i ∈ Finset.range M, delta i - (delta_hat i - r i) ≤ 2 * r i := by
    intro i hi
    have hl := h_conc_low i hi
    linarith
  constructor
  · refine Finset.sum_nonneg ?_
    intro i hi
    have h1 : 0 ≤ s i * (delta_hat i - r i) := hs_gate i hi
    have h2 : s i * (delta_hat i - r i) ≤ s i * delta i :=
      mul_le_mul_of_nonneg_left (hL_le_D i hi) (hs_nn i hi)
    linarith
  · have h_s_drop : (∑ i ∈ Finset.range M, s i * (delta_hat i - r i)) ≤
        (∑ i ∈ Finset.range M, s i * delta i) := by
      refine Finset.sum_le_sum ?_
      intro i hi
      exact mul_le_mul_of_nonneg_left (hL_le_D i hi) (hs_nn i hi)
    have h_o_step : (∑ i ∈ Finset.range M, o i * delta i) -
        (∑ i ∈ Finset.range M, o i * (delta_hat i - r i)) ≤
        ∑ i ∈ Finset.range M, o i * (2 * r i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum ?_
      intro i hi
      have h_sub : o i * delta i - o i * (delta_hat i - r i) =
          o i * (delta i - (delta_hat i - r i)) := by ring
      rw [h_sub]
      exact mul_le_mul_of_nonneg_left (hD_le_L2r i hi) (ho_nn i hi)
    have h_two_pull : (∑ i ∈ Finset.range M, o i * (2 * r i)) =
        2 * (∑ i ∈ Finset.range M, o i * r i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    linarith

lemma finset_range_cauchy_schwarz :
    ∀ (M : ℕ) (u v : ℕ → ℝ),
      (∑ i ∈ Finset.range M, u i * v i) ^ 2 ≤
        (∑ i ∈ Finset.range M, (u i) ^ 2) * (∑ i ∈ Finset.range M, (v i) ^ 2)
  | 0, _, _ => by simp
  | k + 1, u, v => by
      have ih := finset_range_cauchy_schwarz k u v
      set SU := ∑ i ∈ Finset.range k, (u i) ^ 2
      set SV := ∑ i ∈ Finset.range k, (v i) ^ 2
      set SP := ∑ i ∈ Finset.range k, u i * v i
      have hU_succ : ∑ i ∈ Finset.range (k + 1), (u i) ^ 2 = SU + (u k) ^ 2 := by
        rw [Finset.sum_range_succ]
      have hV_succ : ∑ i ∈ Finset.range (k + 1), (v i) ^ 2 = SV + (v k) ^ 2 := by
        rw [Finset.sum_range_succ]
      have hP_succ : ∑ i ∈ Finset.range (k + 1), u i * v i = SP + u k * v k := by
        rw [Finset.sum_range_succ]
      rw [hU_succ, hV_succ, hP_succ]
      have hSU_nn : 0 ≤ SU := Finset.sum_nonneg (fun i _ => sq_nonneg (u i))
      have hSV_nn : 0 ≤ SV := Finset.sum_nonneg (fun i _ => sq_nonneg (v i))
      by_cases hSU : SU = 0
      · have hSP_sq : SP ^ 2 ≤ 0 := by
          rw [hSU] at ih
          linarith
        have hSP_eq0 : SP ^ 2 = 0 := le_antisymm hSP_sq (sq_nonneg SP)
        have hSP0 : SP = 0 := by by_contra n; exact (pow_ne_zero 2 n) hSP_eq0
        rw [hSU, hSP0]
        have h_rem : 0 ≤ (u k) ^ 2 * SV := by positivity
        linarith [show (0 + (u k) ^ 2) * (SV + (v k) ^ 2) - (0 + u k * v k) ^ 2 =
            (u k) ^ 2 * SV by ring]
      · have hSU_pos : 0 < SU := lt_of_le_of_ne hSU_nn (Ne.symm hSU)
        have h_ih_diff : 0 ≤ SU * SV - SP ^ 2 := by linarith
        have h_sq_cross : 0 ≤ (SU * v k - SP * u k) ^ 2 := sq_nonneg _
        have h_t1 : 0 ≤ SU * (SU * SV - SP ^ 2) := mul_nonneg hSU_nn h_ih_diff
        have h_t3 : 0 ≤ (SU * SV - SP ^ 2) * (u k) ^ 2 := mul_nonneg h_ih_diff (sq_nonneg _)
        have h_lag :
            SU * ((SU + (u k) ^ 2) * (SV + (v k) ^ 2) - (SP + u k * v k) ^ 2) =
              SU * (SU * SV - SP ^ 2) + (SU * v k - SP * u k) ^ 2 +
              (SU * SV - SP ^ 2) * (u k) ^ 2 := by ring
        have h_prod_nn : 0 ≤ SU * ((SU + (u k) ^ 2) * (SV + (v k) ^ 2) - (SP + u k * v k) ^ 2) := by
          linarith
        have h_diff_nn : 0 ≤ (SU + (u k) ^ 2) * (SV + (v k) ^ 2) - (SP + u k * v k) ^ 2 :=
          nonneg_of_mul_nonneg_right h_prod_nn hSU_pos
        linarith

theorem simplex_sparse_bernstein_sqrt_K_regret
    (M : ℕ) (K : ℝ) (o q : ℕ → ℝ)
    (ho_nn : ∀ i ∈ Finset.range M, 0 ≤ o i)
    (ho_le1 : ∀ i ∈ Finset.range M, o i ≤ 1)
    (ho_sum : (∑ i ∈ Finset.range M, o i) ≤ K)
    (hq_simplex : (∑ i ∈ Finset.range M, (q i) ^ 2) ≤ 1) :
    (∑ i ∈ Finset.range M, o i * q i) ^ 2 ≤ K := by
  have h_cs := finset_range_cauchy_schwarz M o q
  have ho_sq_le : (∑ i ∈ Finset.range M, (o i) ^ 2) ≤ ∑ i ∈ Finset.range M, o i := by
    refine Finset.sum_le_sum ?_
    intro i hi
    have h0 := ho_nn i hi
    have h1 := ho_le1 i hi
    nlinarith
  have ho_sq_K : (∑ i ∈ Finset.range M, (o i) ^ 2) ≤ K := le_trans ho_sq_le ho_sum
  have hq_nn : 0 ≤ ∑ i ∈ Finset.range M, (q i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (q i))
  have ho_sq_nn : 0 ≤ ∑ i ∈ Finset.range M, (o i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (o i))
  have hK_nn : 0 ≤ K := le_trans ho_sq_nn ho_sq_K
  have h_prod1 : (∑ i ∈ Finset.range M, (o i) ^ 2) * (∑ i ∈ Finset.range M, (q i) ^ 2) ≤
      (∑ i ∈ Finset.range M, (o i) ^ 2) * 1 :=
    mul_le_mul_of_nonneg_left hq_simplex ho_sq_nn
  linarith

end PessimisticLCBTokenCompiler
