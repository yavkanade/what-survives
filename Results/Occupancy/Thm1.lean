import Results.Occupancy.Generic

open Finset Real Polynomial

noncomputable section

namespace Occupancy

open Classical

variable {J O : Type*} [Fintype J] {q p : ℕ} (D : Design J O q p)

theorem thm1_class_counts (y y' : Table J O) (κ : ℝ)
    (hκ : ∀ θ : Param q p, lik D θ y' = κ * lik D θ y) (τ : DClass D) :
    ∑ j ∈ univ.filter (fun j => cls D j = τ), HInd D y j
      = ∑ j ∈ univ.filter (fun j => cls D j = τ), HInd D y' j := by
  obtain ⟨θs, hsep⟩ := exists_class_separating D
  let θz : ℝ → Param q p := fun z => ⟨Real.log z, θs.β, θs.α0, θs.α⟩
  let c : J → ℝ := fun j => exp (dot θs.β (D.x j)) * Qmiss D θs j
  have hc_pos : ∀ j, 0 < c j := fun j => mul_pos (exp_pos _) (Qmiss_pos D θs j)
  have hQz : ∀ z j, Qmiss D (θz z) j = Qmiss D θs j := fun z j => rfl
  let root : Table J O → J → ℝ := fun yy j => if Hdet D yy j then 0 else -(c j)⁻¹
  let lead : Table J O → J → ℝ := fun yy j =>
    if Hdet D yy j then c j * exp (θs.α0 * nDet D yy j + dot θs.α (sEff D yy j)) else c j
  let P : Table J O → ℝ[X] := fun yy => ∏ j, C (lead yy j) * (X - C (root yy j))
  have hlead : ∀ yy j, lead yy j ≠ 0 := by
    intro yy j
    simp only [lead]
    split_ifs
    · exact (mul_pos (hc_pos j) (exp_pos _)).ne'
    · exact (hc_pos j).ne'

  have heval : ∀ yy z, 0 < z →
      (P yy).eval z = lik D (θz z) yy * ∏ j, (1 + z * exp (dot θs.β (D.x j))) := by
    intro yy z hz
    rw [lik, ← Finset.prod_mul_distrib, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hpsi : psi D (θz z) j
        = z * exp (dot θs.β (D.x j)) / (1 + z * exp (dot θs.β (D.x j))) := by
      simp only [psi, θz]
      rw [sig_eq, exp_add, exp_log hz]
    have hden : 0 < 1 + z * exp (dot θs.β (D.x j)) := by positivity
    have hQ := Qmiss_pos D θs j
    simp only [eval_mul, eval_C, eval_sub, eval_X, lead, root, c]
    by_cases h : Hdet D yy j
    · rw [siteLik_of_Hdet D _ h, if_pos h, if_pos h, hpsi, hQz]
      field_simp
      simp only [θz]

      ring_nf
    · rw [siteLik_of_not_Hdet D _ h, if_neg h, if_neg h, hpsi, hQz]
      field_simp
      ring
  have hPeq : P y' = C κ * P y := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono _ (Set.Ioi_infinite (0:ℝ))
    intro z hz
    simp only [Set.mem_setOf_eq, eval_mul, eval_C]
    rw [heval y' z hz, heval y z hz, hκ]
    ring
  have hκ0 : κ ≠ 0 := by
    intro h0
    have := hκ θs
    rw [h0, zero_mul] at this
    exact (lik_pos D θs y').ne' this
  have hroots : ∀ yy, (P yy).roots = univ.val.map (root yy) := by
    intro yy
    have : P yy = C (∏ j, lead yy j) * ((univ.val.map (root yy)).map fun a => X - C a).prod := by
      simp only [P]
      rw [Finset.prod_mul_distrib, map_prod, Multiset.map_map]
      rfl
    rw [this, Polynomial.roots_C_mul _ (Finset.prod_ne_zero_iff.mpr fun j _ => hlead yy j),
      Polynomial.roots_multiset_prod_X_sub_C]
  have hrooteq : univ.val.map (root y') = univ.val.map (root y) := by
    rw [← hroots, ← hroots, hPeq, Polynomial.roots_C_mul _ hκ0]

  obtain ⟨k, hk⟩ := Quotient.exists_rep τ
  have hk' : cls D k = τ := hk
  subst hk'
  have hc_iff : ∀ j, c j = c k ↔ cls D j = cls D k := by
    intro j
    rw [cls_eq_iff]
    constructor
    · intro hjk
      by_contra hns
      apply hsep j k hns
      have := congrArg Real.log hjk
      simp only [c] at this
      rwa [Real.log_mul (exp_pos _).ne' (Qmiss_pos D θs j).ne',
        Real.log_mul (exp_pos _).ne' (Qmiss_pos D θs k).ne', Real.log_exp,
        Real.log_exp] at this
    · intro hjk
      simp only [c]
      rw [hjk.1, Qmiss_eq_of_map_eq D θs hjk.2]
  have hcount : ∀ yy, Multiset.count (-(c k)⁻¹) (univ.val.map (root yy))
      = ((univ.filter fun j => cls D j = cls D k).filter fun j => ¬ Hdet D yy j).card := by
    intro yy
    rw [Multiset.count_map, Finset.filter_filter, ← Finset.filter_val, Finset.card_val]
    congr 1
    refine Finset.filter_congr fun j _ => ?_
    simp only [root]
    by_cases h : Hdet D yy j
    · simp only [h, if_true, not_true_eq_false, and_false, iff_false]
      exact (neg_ne_zero.mpr (inv_ne_zero (hc_pos k).ne'))
    · simp only [h, if_false, not_false_eq_true, and_true]
      rw [neg_inj, inv_inj, eq_comm, hc_iff]
  have hsumH : ∀ yy, ∑ j ∈ univ.filter (fun j => cls D j = cls D k), HInd D yy j
      = ((univ.filter fun j => cls D j = cls D k).card : ℝ)
        - (((univ.filter fun j => cls D j = cls D k).filter
            fun j => ¬ Hdet D yy j).card : ℝ) := by
    intro yy
    have h := Finset.card_filter_add_card_filter_not
      (s := univ.filter fun j => cls D j = cls D k) (fun j => Hdet D yy j)
    beta_reduce at h
    simp only [HInd]
    rw [Finset.sum_boole]
    rw [← h]
    push_cast
    ring
  rw [hsumH, hsumH, ← hcount, ← hcount, hrooteq]

theorem thm1_part1 (y y' : Table J O) :
    (∃ κ : ℝ, ∀ θ : Param q p, lik D θ y' = κ * lik D θ y) ↔
      ((∀ τ : DClass D, ∑ j ∈ univ.filter (fun j => cls D j = τ), HInd D y j
                     = ∑ j ∈ univ.filter (fun j => cls D j = τ), HInd D y' j) ∧
       ∑ j, (nDet D y j : ℝ) = ∑ j, (nDet D y' j : ℝ) ∧ ∑ j, sEff D y j = ∑ j, sEff D y' j) := by
  constructor
  · rintro ⟨κ, hκ⟩
    have hH := thm1_class_counts D y y' κ hκ
    have hκpos : 0 < κ := by
      have h1 := hκ (detParam 0 0)
      have h2 := lik_pos D (detParam 0 0) y
      have h3 := lik_pos D (detParam 0 0) y'
      by_contra hneg
      push_neg at hneg
      nlinarith
    have hexp : ∀ (a0 : ℝ) (a : Fin p → ℝ),
        a0 * (∑ j, (nDet D y' j : ℝ) - ∑ j, (nDet D y j : ℝ))
          + dot a (∑ j, sEff D y' j - ∑ j, sEff D y j) = Real.log κ := by
      intro a0 a
      have h1 := congrArg Real.log (hκ (detParam a0 a))
      rw [Real.log_mul hκpos.ne' (lik_pos D _ y).ne', thm1_loglik_decomp,
        thm1_loglik_decomp] at h1
      have hg : ∀ j k, SameDesign D j k →
          Real.log (sig ((detParam a0 a : Param q p).β0 + dot (detParam a0 a : Param q p).β (D.x j)
              + Real.log (Qmiss D (detParam a0 a) j)))
            = Real.log (sig ((detParam a0 a : Param q p).β0
              + dot (detParam a0 a : Param q p).β (D.x k)
              + Real.log (Qmiss D (detParam a0 a) k))) := by
        intro j k hjk
        rw [hjk.1, Qmiss_eq_of_map_eq D _ hjk.2]
      have hmid := sum_mul_of_class_sums D (HInd D y) (HInd D y') _ hg hH
      rw [hmid] at h1
      rw [dot_sub, mul_sub]
      simp only [detParam] at h1 ⊢
      linarith
    obtain ⟨hD, hW⟩ := lin_const_zero hexp
    exact ⟨hH, (sub_eq_zero.mp hD).symm, (sub_eq_zero.mp hW).symm⟩
  · rintro ⟨hH, hn, hs⟩
    exact ⟨1, fun θ => by rw [one_mul]; exact thm1_part1_suff D y y' hH hn hs θ⟩

theorem thm1_part1_equal (y y' : Table J O)
    (h : ∃ κ : ℝ, ∀ θ : Param q p, lik D θ y' = κ * lik D θ y) (θ : Param q p) :
    lik D θ y' = lik D θ y := by
  obtain ⟨hH, hn, hs⟩ := (thm1_part1 D y y').mp h
  exact thm1_part1_suff D y y' hH hn hs θ

end Occupancy
