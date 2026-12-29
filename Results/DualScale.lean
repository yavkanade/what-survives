import Mathlib.Tactic

namespace DualScaleEmotionTokenizer

theorem thm1_dual_scale_pythagorean_loss
    (n : ℕ) (v_B v_S vhat_S : ℕ → ℝ)
    (h_orth : ∑ i ∈ Finset.range n, (v_B i - v_S i) * (v_S i - vhat_S i) = 0) :
    ∑ i ∈ Finset.range n, (v_B i - vhat_S i) ^ 2 =
      (∑ i ∈ Finset.range n, (v_S i - vhat_S i) ^ 2) +
      (∑ i ∈ Finset.range n, (v_B i - v_S i) ^ 2) := by
  have h_pt : ∀ i, (v_B i - vhat_S i) ^ 2 =
      ((v_S i - vhat_S i) ^ 2 + (v_B i - v_S i) ^ 2) +
      2 * ((v_B i - v_S i) * (v_S i - vhat_S i)) := by
    intro i
    ring
  have h_sum1 : ∑ i ∈ Finset.range n, (v_B i - vhat_S i) ^ 2 =
      ∑ i ∈ Finset.range n, (((v_S i - vhat_S i) ^ 2 + (v_B i - v_S i) ^ 2) +
        2 * ((v_B i - v_S i) * (v_S i - vhat_S i))) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    exact h_pt i
  rw [h_sum1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h_orth]
  ring

theorem thm2_unverified_imagination_misalignment_inflation
    (v_B vhat_S sigma_imag : ℝ) (h_mis : sigma_imag ≠ 0) :
    (((v_B + sigma_imag - vhat_S) ^ 2 + (v_B - sigma_imag - vhat_S) ^ 2) / 2) =
      (v_B - vhat_S) ^ 2 + sigma_imag ^ 2 ∧
    (v_B - vhat_S) ^ 2 <
      (((v_B + sigma_imag - vhat_S) ^ 2 + (v_B - sigma_imag - vhat_S) ^ 2) / 2) := by
  have h_eq : (((v_B + sigma_imag - vhat_S) ^ 2 + (v_B - sigma_imag - vhat_S) ^ 2) / 2) =
      (v_B - vhat_S) ^ 2 + sigma_imag ^ 2 := by ring
  refine ⟨h_eq, ?_⟩
  have h_pos : 0 < sigma_imag ^ 2 := sq_pos_of_ne_zero h_mis
  linarith

theorem thm3_dual_reality_loss_difference_isolates_true_advantage
    (v_true vhat_S vhat_B eps : ℝ) :
    ((v_true + eps - vhat_S) ^ 2 - (v_true + eps - vhat_B) ^ 2) =
      ((v_true - vhat_S) ^ 2 - (v_true - vhat_B) ^ 2) + 2 * eps * (vhat_B - vhat_S) ∧
    ((((v_true + eps - vhat_S) ^ 2 - (v_true + eps - vhat_B) ^ 2) +
      ((v_true - eps - vhat_S) ^ 2 - (v_true - eps - vhat_B) ^ 2)) / 2) =
      (v_true - vhat_S) ^ 2 - (v_true - vhat_B) ^ 2 := by
  constructor <;> ring

noncomputable def modelTokenizerLoss (sA sB sc N V : ℝ) : ℝ :=
  (sA ^ 2) / (N - (sc ^ 2) * V) + (sB ^ 2) / V

noncomputable def optimalVocab (sA sB sc N : ℝ) : ℝ :=
  (sB / (sc * (sA + sc * sB))) * N

theorem thm4_optimal_tokenizer_scales_with_model_budget
    (sA sB sc N V N1 N2 : ℝ)
    (hsA : 0 < sA) (hsB : 0 < sB) (hsc : 0 < sc)
    (hN : 0 < N) (hV : 0 < V) (h_feas : (sc ^ 2) * V < N)
    (hN1 : 0 < N1) (hN12 : N1 < N2)
    (h_big_feas : (sc ^ 2) * optimalVocab sA sB sc N2 < N1) :
    modelTokenizerLoss sA sB sc N V - ((sA + sc * sB) ^ 2) / N =
      ((sc ^ 2 * V * sA - (N - sc ^ 2 * V) * (sc * sB)) ^ 2) /
        ((N - sc ^ 2 * V) * (sc ^ 2 * V) * N) ∧
    modelTokenizerLoss sA sB sc N (optimalVocab sA sB sc N) =
      ((sA + sc * sB) ^ 2) / N ∧
    optimalVocab sA sB sc N1 < optimalVocab sA sB sc N2 ∧
    modelTokenizerLoss sA sB sc N1 (optimalVocab sA sB sc N1) <
      modelTokenizerLoss sA sB sc N1 (optimalVocab sA sB sc N2) := by
  have hu : 0 < N - sc ^ 2 * V := by linarith
  have hv : 0 < sc ^ 2 * V := by positivity
  have hu_ne : N - sc ^ 2 * V ≠ 0 := ne_of_gt hu
  have hV_ne : V ≠ 0 := ne_of_gt hV
  have hsc_ne : sc ≠ 0 := ne_of_gt hsc
  have hN_ne : N ≠ 0 := ne_of_gt hN
  have hden_sum : 0 < sA + sc * sB := by positivity
  have hden_sum_ne : sA + sc * sB ≠ 0 := ne_of_gt hden_sum
  have h_decomp : ∀ (M W : ℝ), M ≠ 0 → W ≠ 0 → M - sc ^ 2 * W ≠ 0 →
      modelTokenizerLoss sA sB sc M W - ((sA + sc * sB) ^ 2) / M =
        ((sc ^ 2 * W * sA - (M - sc ^ 2 * W) * (sc * sB)) ^ 2) /
          ((M - sc ^ 2 * W) * (sc ^ 2 * W) * M) := by
    intro M W hM hW hMW
    unfold modelTokenizerLoss
    field_simp [hM, hW, hMW, hsc_ne]
    ring
  have h_opt_val : modelTokenizerLoss sA sB sc N (optimalVocab sA sB sc N) =
      ((sA + sc * sB) ^ 2) / N := by
    have hVo_pos : 0 < optimalVocab sA sB sc N := by
      unfold optimalVocab
      positivity
    have hVo_feas : N - sc ^ 2 * optimalVocab sA sB sc N =
        (sA / (sA + sc * sB)) * N := by
      unfold optimalVocab
      field_simp [hsc_ne, hden_sum_ne]
      ring
    have hVo_rem_pos : 0 < N - sc ^ 2 * optimalVocab sA sB sc N := by
      rw [hVo_feas]
      positivity
    have hd := h_decomp N (optimalVocab sA sB sc N) hN_ne (ne_of_gt hVo_pos) (ne_of_gt hVo_rem_pos)
    have h_num_zero : sc ^ 2 * (optimalVocab sA sB sc N) * sA -
        (N - sc ^ 2 * (optimalVocab sA sB sc N)) * (sc * sB) = 0 := by
      unfold optimalVocab
      field_simp [hsc_ne, hden_sum_ne]
      ring
    rw [h_num_zero] at hd
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at hd
    linarith
  have h_mono : optimalVocab sA sB sc N1 < optimalVocab sA sB sc N2 := by
    unfold optimalVocab
    have h_coeff : 0 < sB / (sc * (sA + sc * sB)) := by positivity
    nlinarith
  have h_pen : modelTokenizerLoss sA sB sc N1 (optimalVocab sA sB sc N1) <
      modelTokenizerLoss sA sB sc N1 (optimalVocab sA sB sc N2) := by
    have hN2_pos : 0 < N2 := by linarith
    have hN1_ne : N1 ≠ 0 := ne_of_gt hN1
    have hVo1_pos : 0 < optimalVocab sA sB sc N1 := by unfold optimalVocab; positivity
    have hVo2_pos : 0 < optimalVocab sA sB sc N2 := by unfold optimalVocab; positivity
    have hVo1_rem : N1 - sc ^ 2 * optimalVocab sA sB sc N1 = (sA / (sA + sc * sB)) * N1 := by
      unfold optimalVocab; field_simp [hsc_ne, hden_sum_ne]; ring
    have hVo1_rem_pos : 0 < N1 - sc ^ 2 * optimalVocab sA sB sc N1 := by
      rw [hVo1_rem]; positivity
    have hd1 := h_decomp N1 (optimalVocab sA sB sc N1) hN1_ne (ne_of_gt hVo1_pos) (ne_of_gt hVo1_rem_pos)
    have hz1 : sc ^ 2 * (optimalVocab sA sB sc N1) * sA -
        (N1 - sc ^ 2 * (optimalVocab sA sB sc N1)) * (sc * sB) = 0 := by
      unfold optimalVocab; field_simp [hsc_ne, hden_sum_ne]; ring
    rw [hz1] at hd1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at hd1
    have hVo2_rem_pos : 0 < N1 - sc ^ 2 * optimalVocab sA sB sc N2 := by linarith
    have hd2 := h_decomp N1 (optimalVocab sA sB sc N2) hN1_ne (ne_of_gt hVo2_pos) (ne_of_gt hVo2_rem_pos)
    have h_num2 : sc ^ 2 * (optimalVocab sA sB sc N2) * sA -
        (N1 - sc ^ 2 * (optimalVocab sA sB sc N2)) * (sc * sB) =
          (sc * sB) * (N2 - N1) := by
      unfold optimalVocab; field_simp [hsc_ne, hden_sum_ne]; ring
    have h_num2_pos : 0 < sc ^ 2 * (optimalVocab sA sB sc N2) * sA -
        (N1 - sc ^ 2 * (optimalVocab sA sB sc N2)) * (sc * sB) := by
      rw [h_num2]
      have hdiff12 : 0 < N2 - N1 := by linarith
      positivity
    have h_sq2_pos : 0 < (sc ^ 2 * (optimalVocab sA sB sc N2) * sA -
        (N1 - sc ^ 2 * (optimalVocab sA sB sc N2)) * (sc * sB)) ^ 2 :=
      sq_pos_of_pos h_num2_pos
    have h_den2_pos : 0 < (N1 - sc ^ 2 * optimalVocab sA sB sc N2) *
        (sc ^ 2 * optimalVocab sA sB sc N2) * N1 := by positivity
    have h_quot2_pos : 0 < ((sc ^ 2 * (optimalVocab sA sB sc N2) * sA -
        (N1 - sc ^ 2 * (optimalVocab sA sB sc N2)) * (sc * sB)) ^ 2) /
          ((N1 - sc ^ 2 * optimalVocab sA sB sc N2) *
            (sc ^ 2 * optimalVocab sA sB sc N2) * N1) := div_pos h_sq2_pos h_den2_pos
    linarith
  exact ⟨h_decomp N V hN_ne hV_ne hu_ne, h_opt_val, h_mono, h_pen⟩

end DualScaleEmotionTokenizer
