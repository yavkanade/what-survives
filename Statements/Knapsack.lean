import Mathlib.Tactic

namespace PessimisticLCBTokenCompiler

theorem darts_internal_confidence_minimax_floor
    (vhat_S vhat_B g : ℝ) :
    let pred := (1 - g) * vhat_S + g * vhat_B
    let delta := vhat_B - vhat_S
    (pred - vhat_B) ^ 2 + (pred - vhat_S) ^ 2 = ((1 - g) ^ 2 + g ^ 2) * delta ^ 2 ∧
    delta ^ 2 / 2 ≤ (pred - vhat_B) ^ 2 + (pred - vhat_S) ^ 2 := by sorry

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
      2 * (∑ i ∈ Finset.range M, o i * r i) := by sorry

lemma finset_range_cauchy_schwarz :
    ∀ (M : ℕ) (u v : ℕ → ℝ),
      (∑ i ∈ Finset.range M, u i * v i) ^ 2 ≤
        (∑ i ∈ Finset.range M, (u i) ^ 2) * (∑ i ∈ Finset.range M, (v i) ^ 2) := by sorry

theorem simplex_sparse_bernstein_sqrt_K_regret
    (M : ℕ) (K : ℝ) (o q : ℕ → ℝ)
    (ho_nn : ∀ i ∈ Finset.range M, 0 ≤ o i)
    (ho_le1 : ∀ i ∈ Finset.range M, o i ≤ 1)
    (ho_sum : (∑ i ∈ Finset.range M, o i) ≤ K)
    (hq_simplex : (∑ i ∈ Finset.range M, (q i) ^ 2) ≤ 1) :
    (∑ i ∈ Finset.range M, o i * q i) ^ 2 ≤ K := by sorry

end PessimisticLCBTokenCompiler
