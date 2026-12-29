import Statements.Occupancy.Generic

open Finset Real

noncomputable section

namespace Occupancy

open Classical

def coincidences {U : Type*} [Fintype U] (Texp Timg : U → Finset ℕ) (ρ : Equiv.Perm U) : ℕ :=
  ∑ u, (Texp u ∩ Timg (ρ u)).card

def odds (v : ℝ) : ℝ := v / (1 - v)

theorem odds_ratio_eq {a b Q : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
    (hQ : 0 < Q) :
    odds b * (1 + odds a * Q) / (odds a * (1 + odds b * Q))
      = b * (1 - a + a * Q) / (a * (1 - b + b * Q)) := by sorry

variable {J O : Type*} [Fintype J] {q p : ℕ} (D : Design J O q p)

theorem siteLik_congr (θ : Param q p) {y y' : Table J O} {j : J} (h : y' j = y j) :
    siteLik D θ y' j = siteLik D θ y j := by sorry

theorem prop1_part2 (θ : Param q p) {A B : J} (hAB : A ≠ B)
    (hT : D.T A = D.T B) (hw : ∀ t ∈ D.T A, D.w A t = D.w B t)
    (y y' : Table J O) (hyA : Hdet D y A) (hyB : ∀ t ∈ D.T B, y B t = false)
    (hy'A : ∀ t ∈ D.T A, y' A t = false) (hy'B : ∀ t ∈ D.T B, y' B t = y A t)
    (hrest : ∀ j, j ≠ A → j ≠ B → y' j = y j) :
    lik D θ y' = lik D θ y * (odds (psi D θ B) * (1 + odds (psi D θ A) * Qmiss D θ A)
      / (odds (psi D θ A) * (1 + odds (psi D θ B) * Qmiss D θ A))) := by sorry

theorem sig_strictMono : StrictMono sig := by sorry

theorem sig_injective : Function.Injective sig := by sorry

theorem prop1_part3_mean {S : Type*} [Fintype S] {m : ℕ} (x : S → Fin m → ℝ)
    (ρ : Equiv.Perm S) (β0 : ℝ) (β : Fin m → ℝ) :
    (∑ j, sig (β0 + dot β (x (ρ j)))) / Fintype.card S
      = (∑ j, sig (β0 + dot β (x j))) / Fintype.card S := by sorry

theorem prop1_part3_counterexample :
    ∃ (x : Fin 2 → Fin 1 → ℝ) (ρ : Equiv.Perm (Fin 2)) (β0 : ℝ) (β : Fin 1 → ℝ) (j : Fin 2),
      x (ρ j) ≠ x j ∧ sig (β0 + dot β (x (ρ j))) = sig (β0 + dot β (x j)) := by sorry

theorem prop1_part3_counterexample' :
    ∃ (x : Fin 2 → Fin 2 → ℝ) (ρ : Equiv.Perm (Fin 2)) (β0 : ℝ) (β : Fin 2 → ℝ) (j : Fin 2),
      β ≠ 0 ∧ x (ρ j) ≠ x j ∧ sig (β0 + dot β (x (ρ j))) = sig (β0 + dot β (x j)) := by sorry

theorem prop1_part3_value_changes_iff {S : Type*} {m : ℕ} (x : S → Fin m → ℝ)
    (ρ : Equiv.Perm S) (β0 : ℝ) (β : Fin m → ℝ) (j : S) :
    sig (β0 + dot β (x (ρ j))) ≠ sig (β0 + dot β (x j)) ↔ dot β (x (ρ j) - x j) ≠ 0 := by sorry

theorem prop1_part3_generic_change {S : Type*} {m : ℕ} (x : S → Fin m → ℝ) (ρ : Equiv.Perm S)
    (j : S) (hx : x (ρ j) ≠ x j) (β0 : ℝ) :
    ∃ β : Fin m → ℝ, sig (β0 + dot β (x (ρ j))) ≠ sig (β0 + dot β (x j)) := by sorry

end Occupancy
