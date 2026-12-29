import Statements.Occupancy.Basic

open Finset Real Polynomial

noncomputable section

namespace Occupancy

open Classical

theorem exists_dot_ne {m : ℕ} {ι : Type*} (S : Finset ι) (a : ι → Fin m → ℝ) (b : ι → ℝ)
    (ha : ∀ i ∈ S, a i ≠ 0) : ∃ v : Fin m → ℝ, ∀ i ∈ S, dot v (a i) ≠ b i := by sorry

theorem exists_pos_eval_ne {ι : Type*} (S : Finset ι) (f : ι → ℝ[X])
    (hf : ∀ i ∈ S, f i ≠ 0) : ∃ z : ℝ, 0 < z ∧ ∀ i ∈ S, (f i).eval z ≠ 0 := by sorry

theorem map_eq_of_injOn {α β : Type*} [Nonempty α] {f : α → β} {A : Set α}
    (hf : Set.InjOn f A) {M M' : Multiset α} (hM : ∀ x ∈ M, x ∈ A) (hM' : ∀ x ∈ M', x ∈ A)
    (h : M.map f = M'.map f) : M = M' := by sorry

def expPoly (M : Multiset ℝ) : ℝ[X] :=
  (M.map fun v => C (exp v) * (X - C (-exp (-v)))).prod

theorem expPoly_eval (M : Multiset ℝ) (ζ : ℝ) :
    (expPoly M).eval ζ = (M.map fun v => 1 + ζ * exp v).prod := by sorry

theorem expPoly_eval_zero (M : Multiset ℝ) : (expPoly M).eval 0 = 1 := by sorry

theorem expPoly_roots (M : Multiset ℝ) : (expPoly M).roots = M.map fun v => -exp (-v) := by sorry

theorem expPoly_inj {M M' : Multiset ℝ} (h : expPoly M = expPoly M') : M = M' := by sorry

theorem expPoly_ne_zero (M : Multiset ℝ) : expPoly M ≠ 0 := by sorry

variable {J O : Type*} [Fintype J] {q p : ℕ} (D : Design J O q p)

def effMS (j : J) : Multiset (Fin p → ℝ) := (D.T j).val.map (D.w j)

def effLin (a : Fin p → ℝ) (j : J) : Multiset ℝ := (D.T j).val.map fun t => dot a (D.w j t)

theorem effLin_eq (a : Fin p → ℝ) (j : J) : effLin D a j = (effMS D j).map (dot a) := by sorry

theorem card_effMS (j : J) : Multiset.card (effMS D j) = (D.T j).card := by sorry

theorem prod_one_sub_sig_eq_inv (a0 : ℝ) (a : Fin p → ℝ) (j : J) :
    (∏ t ∈ D.T j, (1 - sig (a0 + dot a (D.w j t))))
      = ((expPoly (effLin D a j)).eval (exp a0))⁻¹ := by sorry

theorem Qmiss_eq_inv (θ : Param q p) (j : J) :
    Qmiss D θ j = ((expPoly (effLin D θ.α j)).eval (exp θ.α0))⁻¹ := by sorry

def allEff : Finset (Fin p → ℝ) := univ.biUnion fun j => (D.T j).image (D.w j)

theorem mem_allEff {j : J} {v : Fin p → ℝ} (hv : v ∈ effMS D j) : v ∈ allEff D := by sorry

theorem exists_injOn_dot {m : ℕ} (W : Finset (Fin m → ℝ)) :
    ∃ a : Fin m → ℝ, Set.InjOn (dot a) (W : Set (Fin m → ℝ)) := by sorry

theorem effMS_eq_of_effLin_eq {a : Fin p → ℝ} (ha : Set.InjOn (dot a) (allEff D : Set _))
    {j k : J} (h : effLin D a j = effLin D a k) : effMS D j = effMS D k := by sorry

theorem exists_class_separating :
    ∃ θ : Param q p, ∀ j k, ¬ SameDesign D j k →
      dot θ.β (D.x j) + Real.log (Qmiss D θ j) ≠ dot θ.β (D.x k) + Real.log (Qmiss D θ k) := by sorry

end Occupancy
