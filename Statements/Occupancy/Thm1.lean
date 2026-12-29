import Statements.Occupancy.Generic

open Finset Real Polynomial

noncomputable section

namespace Occupancy

open Classical

variable {J O : Type*} [Fintype J] {q p : ℕ} (D : Design J O q p)

theorem thm1_class_counts (y y' : Table J O) (κ : ℝ)
    (hκ : ∀ θ : Param q p, lik D θ y' = κ * lik D θ y) (τ : DClass D) :
    ∑ j ∈ univ.filter (fun j => cls D j = τ), HInd D y j
      = ∑ j ∈ univ.filter (fun j => cls D j = τ), HInd D y' j := by sorry

theorem thm1_part1 (y y' : Table J O) :
    (∃ κ : ℝ, ∀ θ : Param q p, lik D θ y' = κ * lik D θ y) ↔
      ((∀ τ : DClass D, ∑ j ∈ univ.filter (fun j => cls D j = τ), HInd D y j
                     = ∑ j ∈ univ.filter (fun j => cls D j = τ), HInd D y' j) ∧
       ∑ j, (nDet D y j : ℝ) = ∑ j, (nDet D y' j : ℝ) ∧ ∑ j, sEff D y j = ∑ j, sEff D y' j) := by sorry

theorem thm1_part1_equal (y y' : Table J O)
    (h : ∃ κ : ℝ, ∀ θ : Param q p, lik D θ y' = κ * lik D θ y) (θ : Param q p) :
    lik D θ y' = lik D θ y := by sorry

end Occupancy
