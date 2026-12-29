import Results.Occupancy.Basic

open Finset Real Polynomial

noncomputable section

namespace Occupancy

open Classical

theorem exists_dot_ne {m : ℕ} {ι : Type*} (S : Finset ι) (a : ι → Fin m → ℝ) (b : ι → ℝ)
    (ha : ∀ i ∈ S, a i ≠ 0) : ∃ v : Fin m → ℝ, ∀ i ∈ S, dot v (a i) ≠ b i := by
  let F : ι → MvPolynomial (Fin m) ℝ := fun i =>
    (∑ k, MvPolynomial.C (a i k) * MvPolynomial.X k) - MvPolynomial.C (b i)
  have hev : ∀ i v, MvPolynomial.eval v (F i) = dot v (a i) - b i := by
    intro i v
    simp only [F, dot, map_sub, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    congr 1
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hF : ∀ i ∈ S, F i ≠ 0 := by
    intro i hi h0
    apply ha i hi
    have hb : b i = 0 := by
      have := hev i 0
      rw [h0, map_zero, zero_dot] at this
      linarith
    funext k
    have := hev i (Pi.single k 1)
    rw [h0, map_zero, dot_single, hb, sub_zero] at this
    simpa using this.symm
  have hP : (∏ i ∈ S, F i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hF
  by_contra hcon
  push_neg at hcon
  apply hP
  apply MvPolynomial.funext
  intro v
  obtain ⟨i, hi, hvi⟩ := hcon v
  rw [map_prod, map_zero]
  apply Finset.prod_eq_zero hi
  rw [hev, hvi, sub_self]

theorem exists_pos_eval_ne {ι : Type*} (S : Finset ι) (f : ι → ℝ[X])
    (hf : ∀ i ∈ S, f i ≠ 0) : ∃ z : ℝ, 0 < z ∧ ∀ i ∈ S, (f i).eval z ≠ 0 := by
  have hF : (∏ i ∈ S, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hf
  obtain ⟨z, hz, hzr⟩ :=
    (Set.Ioi_infinite (0:ℝ)).exists_notMem_finset (∏ i ∈ S, f i).roots.toFinset
  refine ⟨z, hz, fun i hi h0 => hzr ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hF, Polynomial.IsRoot.def,
    Polynomial.eval_prod]
  exact Finset.prod_eq_zero hi h0

theorem map_eq_of_injOn {α β : Type*} [Nonempty α] {f : α → β} {A : Set α}
    (hf : Set.InjOn f A) {M M' : Multiset α} (hM : ∀ x ∈ M, x ∈ A) (hM' : ∀ x ∈ M', x ∈ A)
    (h : M.map f = M'.map f) : M = M' := by
  have key : ∀ N : Multiset α, (∀ x ∈ N, x ∈ A) →
      (N.map f).map (Function.invFunOn f A) = N := by
    intro N hN
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id N]
    exact Multiset.map_congr rfl fun x hx => hf.leftInvOn_invFunOn (hN x hx)
  rw [← key M hM, ← key M' hM', h]

def expPoly (M : Multiset ℝ) : ℝ[X] :=
  (M.map fun v => C (exp v) * (X - C (-exp (-v)))).prod

theorem expPoly_eval (M : Multiset ℝ) (ζ : ℝ) :
    (expPoly M).eval ζ = (M.map fun v => 1 + ζ * exp v).prod := by
  rw [expPoly, Polynomial.eval_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun v _ => ?_
  simp only [Function.comp, eval_mul, eval_C, eval_sub, eval_X]
  have : exp v * exp (-v) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  linear_combination this

theorem expPoly_eval_zero (M : Multiset ℝ) : (expPoly M).eval 0 = 1 := by
  rw [expPoly_eval]
  simp

theorem expPoly_roots (M : Multiset ℝ) : (expPoly M).roots = M.map fun v => -exp (-v) := by
  rw [expPoly, Polynomial.roots_multiset_prod]
  · rw [Multiset.bind_map]
    have : ∀ v : ℝ, (C (exp v) * (X - C (-exp (-v)))).roots = {-exp (-v)} := by
      intro v
      rw [Polynomial.roots_C_mul _ (exp_pos v).ne', Polynomial.roots_X_sub_C]
    simp only [this]
    exact Multiset.bind_singleton M fun v => -exp (-v)
  · rw [Multiset.mem_map]
    rintro ⟨v, _, hv⟩
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (exp_pos v).ne')
      (Polynomial.X_sub_C_ne_zero _) hv

theorem expPoly_inj {M M' : Multiset ℝ} (h : expPoly M = expPoly M') : M = M' := by
  have h2 := congrArg Polynomial.roots h
  rw [expPoly_roots, expPoly_roots] at h2
  refine Multiset.map_injective (fun a b hab => ?_) h2
  simpa using hab

theorem expPoly_ne_zero (M : Multiset ℝ) : expPoly M ≠ 0 := by
  intro h
  have := expPoly_eval_zero M
  rw [h, eval_zero] at this
  exact zero_ne_one this

variable {J O : Type*} [Fintype J] {q p : ℕ} (D : Design J O q p)

def effMS (j : J) : Multiset (Fin p → ℝ) := (D.T j).val.map (D.w j)

def effLin (a : Fin p → ℝ) (j : J) : Multiset ℝ := (D.T j).val.map fun t => dot a (D.w j t)

theorem effLin_eq (a : Fin p → ℝ) (j : J) : effLin D a j = (effMS D j).map (dot a) := by
  rw [effLin, effMS, Multiset.map_map]
  rfl

theorem card_effMS (j : J) : Multiset.card (effMS D j) = (D.T j).card := by
  simp [effMS]

theorem prod_one_sub_sig_eq_inv (a0 : ℝ) (a : Fin p → ℝ) (j : J) :
    (∏ t ∈ D.T j, (1 - sig (a0 + dot a (D.w j t))))
      = ((expPoly (effLin D a j)).eval (exp a0))⁻¹ := by
  rw [expPoly_eval, effLin, Multiset.map_map, Finset.prod_eq_multiset_prod,
    ← Multiset.prod_map_inv]
  congr 1
  refine Multiset.map_congr rfl fun t _ => ?_
  simp only [Function.comp, one_sub_sig, exp_add, one_div]

theorem Qmiss_eq_inv (θ : Param q p) (j : J) :
    Qmiss D θ j = ((expPoly (effLin D θ.α j)).eval (exp θ.α0))⁻¹ :=
  prod_one_sub_sig_eq_inv D θ.α0 θ.α j

def allEff : Finset (Fin p → ℝ) := univ.biUnion fun j => (D.T j).image (D.w j)

theorem mem_allEff {j : J} {v : Fin p → ℝ} (hv : v ∈ effMS D j) : v ∈ allEff D := by
  rw [effMS, Multiset.mem_map] at hv
  obtain ⟨t, ht, rfl⟩ := hv
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _ ht⟩

theorem exists_injOn_dot {m : ℕ} (W : Finset (Fin m → ℝ)) :
    ∃ a : Fin m → ℝ, Set.InjOn (dot a) (W : Set (Fin m → ℝ)) := by
  obtain ⟨a, ha⟩ := exists_dot_ne ((W ×ˢ W).filter fun pr => pr.1 ≠ pr.2)
    (fun pr => pr.1 - pr.2) (fun _ => 0) (by
      intro pr hpr
      rw [Finset.mem_filter] at hpr
      exact sub_ne_zero.mpr hpr.2)
  refine ⟨a, fun u hu v hv huv => ?_⟩
  by_contra hne
  have := ha (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hne⟩)
  apply this
  simp only [dot_sub]
  exact sub_eq_zero.mpr huv

theorem effMS_eq_of_effLin_eq {a : Fin p → ℝ} (ha : Set.InjOn (dot a) (allEff D : Set _))
    {j k : J} (h : effLin D a j = effLin D a k) : effMS D j = effMS D k := by
  rw [effLin_eq, effLin_eq] at h
  exact map_eq_of_injOn ha (fun v hv => mem_allEff D hv) (fun v hv => mem_allEff D hv) h

theorem exists_class_separating :
    ∃ θ : Param q p, ∀ j k, ¬ SameDesign D j k →
      dot θ.β (D.x j) + Real.log (Qmiss D θ j) ≠ dot θ.β (D.x k) + Real.log (Qmiss D θ k) := by
  obtain ⟨α, hα⟩ := exists_injOn_dot (allEff D)
  let S₁ : Finset (J × J) := (univ ×ˢ univ).filter fun jk =>
    D.x jk.1 = D.x jk.2 ∧ effMS D jk.1 ≠ effMS D jk.2
  have hpoly : ∀ jk ∈ S₁, expPoly (effLin D α jk.1) - expPoly (effLin D α jk.2) ≠ 0 := by
    intro jk hjk h0
    rw [Finset.mem_filter] at hjk
    exact hjk.2.2 (effMS_eq_of_effLin_eq D hα (expPoly_inj (sub_eq_zero.mp h0)))
  obtain ⟨ζ, hζ, hζne⟩ := exists_pos_eval_ne S₁ _ hpoly
  let S₂ : Finset (J × J) := (univ ×ˢ univ).filter fun jk => D.x jk.1 ≠ D.x jk.2
  obtain ⟨β, hβ⟩ := exists_dot_ne S₂ (fun jk => D.x jk.1 - D.x jk.2)
    (fun jk => Real.log (Qmiss D ⟨0, 0, Real.log ζ, α⟩ jk.2)
      - Real.log (Qmiss D ⟨0, 0, Real.log ζ, α⟩ jk.1)) (by
      intro jk hjk
      rw [Finset.mem_filter] at hjk
      exact sub_ne_zero.mpr hjk.2)
  refine ⟨⟨0, β, Real.log ζ, α⟩, fun j k hjk => ?_⟩
  have hQ : ∀ i, Qmiss D ⟨0, β, Real.log ζ, α⟩ i = Qmiss D ⟨0, 0, Real.log ζ, α⟩ i :=
    fun i => rfl
  simp only [hQ]
  by_cases hx : D.x j = D.x k
  · have hM : effMS D j ≠ effMS D k := fun h => hjk ⟨hx, h⟩
    have hmem : (j, k) ∈ S₁ := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hx, hM⟩
    have hne := hζne (j, k) hmem
    rw [hx]
    intro heq
    have hlog : Real.log (Qmiss D ⟨0, 0, Real.log ζ, α⟩ j)
        = Real.log (Qmiss D ⟨0, 0, Real.log ζ, α⟩ k) := by linarith
    have hQeq := Real.log_injOn_pos (Set.mem_Ioi.mpr (Qmiss_pos D _ j))
      (Set.mem_Ioi.mpr (Qmiss_pos D _ k)) hlog
    rw [Qmiss_eq_inv, Qmiss_eq_inv] at hQeq
    simp only [Real.exp_log hζ, inv_inj] at hQeq
    apply hne
    simp only [Polynomial.eval_sub, hQeq, sub_self]
  · have hmem : (j, k) ∈ S₂ := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hx⟩
    have := hβ (j, k) hmem
    simp only [dot_sub] at this
    intro heq
    apply this
    linarith

end Occupancy
