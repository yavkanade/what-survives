import Mathlib.Tactic

namespace DualScaleEmotionTokenizer

theorem thm1_dual_scale_pythagorean_loss
    (n : ℕ) (v_B v_S vhat_S : ℕ → ℝ)
    (h_orth : ∑ i ∈ Finset.range n, (v_B i - v_S i) * (v_S i - vhat_S i) = 0) :
    ∑ i ∈ Finset.range n, (v_B i - vhat_S i) ^ 2 =
      (∑ i ∈ Finset.range n, (v_S i - vhat_S i) ^ 2) +
      (∑ i ∈ Finset.range n, (v_B i - v_S i) ^ 2) := by sorry

theorem thm2_unverified_imagination_misalignment_inflation
    (v_B vhat_S sigma_imag : ℝ) (h_mis : sigma_imag ≠ 0) :
    (((v_B + sigma_imag - vhat_S) ^ 2 + (v_B - sigma_imag - vhat_S) ^ 2) / 2) =
      (v_B - vhat_S) ^ 2 + sigma_imag ^ 2 ∧
    (v_B - vhat_S) ^ 2 <
      (((v_B + sigma_imag - vhat_S) ^ 2 + (v_B - sigma_imag - vhat_S) ^ 2) / 2) := by sorry

theorem thm3_dual_reality_loss_difference_isolates_true_advantage
    (v_true vhat_S vhat_B eps : ℝ) :
    ((v_true + eps - vhat_S) ^ 2 - (v_true + eps - vhat_B) ^ 2) =
      ((v_true - vhat_S) ^ 2 - (v_true - vhat_B) ^ 2) + 2 * eps * (vhat_B - vhat_S) ∧
    ((((v_true + eps - vhat_S) ^ 2 - (v_true + eps - vhat_B) ^ 2) +
      ((v_true - eps - vhat_S) ^ 2 - (v_true - eps - vhat_B) ^ 2)) / 2) =
      (v_true - vhat_S) ^ 2 - (v_true - vhat_B) ^ 2 := by sorry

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
      modelTokenizerLoss sA sB sc N1 (optimalVocab sA sB sc N2) := by sorry

end DualScaleEmotionTokenizer
