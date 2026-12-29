import Results.Occupancy.Generic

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
      = b * (1 - a + a * Q) / (a * (1 - b + b * Q)) := by
  have h1a : 1 - a ≠ 0 := (sub_pos.mpr ha1).ne'
  have h1b : 1 - b ≠ 0 := (sub_pos.mpr hb1).ne'
  have hoa : 0 < odds a := div_pos ha (sub_pos.mpr ha1)
  have hob : 0 < odds b := div_pos hb (sub_pos.mpr hb1)
  have hDb : 0 < 1 - b + b * Q := by nlinarith
  have hden1 : odds a * (1 + odds b * Q) ≠ 0 := (mul_pos hoa (by nlinarith)).ne'
  have hden2 : a * (1 - b + b * Q) ≠ 0 := (mul_pos ha hDb).ne'
  rw [div_eq_div_iff hden1 hden2]
  unfold odds
  field_simp

variable {J O : Type*} [Fintype J] {q p : ℕ} (D : Design J O q p)

theorem siteLik_congr (θ : Param q p) {y y' : Table J O} {j : J} (h : y' j = y j) :
    siteLik D θ y' j = siteLik D θ y j := by
  unfold siteLik histProb Hdet
  rw [h]

theorem prop1_part2 (θ : Param q p) {A B : J} (hAB : A ≠ B)
    (hT : D.T A = D.T B) (hw : ∀ t ∈ D.T A, D.w A t = D.w B t)
    (y y' : Table J O) (hyA : Hdet D y A) (hyB : ∀ t ∈ D.T B, y B t = false)
    (hy'A : ∀ t ∈ D.T A, y' A t = false) (hy'B : ∀ t ∈ D.T B, y' B t = y A t)
    (hrest : ∀ j, j ≠ A → j ≠ B → y' j = y j) :
    lik D θ y' = lik D θ y * (odds (psi D θ B) * (1 + odds (psi D θ A) * Qmiss D θ A)
      / (odds (psi D θ A) * (1 + odds (psi D θ B) * Qmiss D θ A))) := by
  have hQ : Qmiss D θ B = Qmiss D θ A := by
    unfold Qmiss
    rw [← hT]
    exact Finset.prod_congr rfl fun t ht => by rw [pdet, pdet, hw t ht]
  have hnotB : ¬ Hdet D y B := by
    rintro ⟨t, ht, hyt⟩
    rw [hyB t ht] at hyt
    exact Bool.false_ne_true hyt
  have hnot'A : ¬ Hdet D y' A := by
    rintro ⟨t, ht, hyt⟩
    rw [hy'A t ht] at hyt
    exact Bool.false_ne_true hyt
  have hdet'B : Hdet D y' B := by
    obtain ⟨t, ht, hyt⟩ := hyA
    exact ⟨t, hT ▸ ht, by rw [hy'B t (hT ▸ ht), hyt]⟩
  have hn : (nDet D y' B : ℝ) = nDet D y A := by
    rw [nDet_eq, nDet_eq, ← hT]
    exact Finset.sum_congr rfl fun t ht => by rw [hy'B t (hT ▸ ht)]
  have hs : sEff D y' B = sEff D y A := by
    unfold sEff
    rw [← hT]
    exact Finset.sum_congr rfl fun t ht => by rw [hy'B t (hT ▸ ht), hw t ht]
  have hsplit : ∀ yy : Table J O, lik D θ yy
      = siteLik D θ yy A * (siteLik D θ yy B * ∏ j ∈ (univ.erase A).erase B, siteLik D θ yy j) := by
    intro yy
    rw [lik, ← Finset.mul_prod_erase univ _ (Finset.mem_univ A),
      ← Finset.mul_prod_erase (univ.erase A) _ (Finset.mem_erase.mpr ⟨hAB.symm, Finset.mem_univ B⟩)]
  have hrst : ∏ j ∈ (univ.erase A).erase B, siteLik D θ y' j
      = ∏ j ∈ (univ.erase A).erase B, siteLik D θ y j :=
    Finset.prod_congr rfl fun j hj => siteLik_congr D θ (hrest j
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj))
  have hψA := psi_pos D θ A
  have hψA1 := psi_lt_one D θ A
  have hψB := psi_pos D θ B
  have hψB1 := psi_lt_one D θ B
  have hQA := Qmiss_pos D θ A
  have hDB : 0 < 1 - psi D θ B + psi D θ B * Qmiss D θ A := by nlinarith
  have key : lik D θ y' * (psi D θ A * (1 - psi D θ B + psi D θ B * Qmiss D θ A))
      = lik D θ y * (psi D θ B * (1 - psi D θ A + psi D θ A * Qmiss D θ A)) := by
    rw [hsplit y', hsplit y, hrst, siteLik_of_not_Hdet D θ hnot'A, siteLik_of_Hdet D θ hdet'B,
      siteLik_of_Hdet D θ hyA, siteLik_of_not_Hdet D θ hnotB, hQ, hn, hs]
    ring
  rw [odds_ratio_eq hψA hψA1 hψB hψB1 hQA, mul_div_assoc', eq_div_iff (mul_pos hψA hDB).ne']
  exact key

theorem sig_strictMono : StrictMono sig := by
  intro v w hvw
  unfold sig
  apply one_div_lt_one_div_of_lt (by positivity)
  have : exp (-w) < exp (-v) := exp_lt_exp.mpr (by linarith)
  linarith

theorem sig_injective : Function.Injective sig := sig_strictMono.injective

theorem prop1_part3_mean {S : Type*} [Fintype S] {m : ℕ} (x : S → Fin m → ℝ)
    (ρ : Equiv.Perm S) (β0 : ℝ) (β : Fin m → ℝ) :
    (∑ j, sig (β0 + dot β (x (ρ j)))) / Fintype.card S
      = (∑ j, sig (β0 + dot β (x j))) / Fintype.card S := by
  have h := Equiv.sum_comp ρ (fun k => sig (β0 + dot β (x k)))
  beta_reduce at h
  rw [h]

theorem prop1_part3_counterexample :
    ∃ (x : Fin 2 → Fin 1 → ℝ) (ρ : Equiv.Perm (Fin 2)) (β0 : ℝ) (β : Fin 1 → ℝ) (j : Fin 2),
      x (ρ j) ≠ x j ∧ sig (β0 + dot β (x (ρ j))) = sig (β0 + dot β (x j)) := by
  refine ⟨fun i _ => ((i : ℕ) : ℝ), Equiv.swap 0 1, 0, 0, 0, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · simp only [zero_dot]

theorem prop1_part3_counterexample' :
    ∃ (x : Fin 2 → Fin 2 → ℝ) (ρ : Equiv.Perm (Fin 2)) (β0 : ℝ) (β : Fin 2 → ℝ) (j : Fin 2),
      β ≠ 0 ∧ x (ρ j) ≠ x j ∧ sig (β0 + dot β (x (ρ j))) = sig (β0 + dot β (x j)) := by
  refine ⟨fun i k => if i = k then 1 else 0, Equiv.swap 0 1, 0, fun _ => 1, 0, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · simp [dot]

theorem prop1_part3_value_changes_iff {S : Type*} {m : ℕ} (x : S → Fin m → ℝ)
    (ρ : Equiv.Perm S) (β0 : ℝ) (β : Fin m → ℝ) (j : S) :
    sig (β0 + dot β (x (ρ j))) ≠ sig (β0 + dot β (x j)) ↔ dot β (x (ρ j) - x j) ≠ 0 := by
  rw [dot_sub, sub_ne_zero]
  constructor
  · intro h heq
    exact h (by rw [heq])
  · intro h heq
    exact h (by have := sig_injective heq; linarith)

theorem prop1_part3_generic_change {S : Type*} {m : ℕ} (x : S → Fin m → ℝ) (ρ : Equiv.Perm S)
    (j : S) (hx : x (ρ j) ≠ x j) (β0 : ℝ) :
    ∃ β : Fin m → ℝ, sig (β0 + dot β (x (ρ j))) ≠ sig (β0 + dot β (x j)) := by
  obtain ⟨β, hβ⟩ := exists_dot_ne ({()} : Finset Unit) (fun _ => x (ρ j) - x j) (fun _ => 0)
    (fun _ _ => sub_ne_zero.mpr hx)
  exact ⟨β, (prop1_part3_value_changes_iff x ρ β0 β j).mpr
    (hβ () (Finset.mem_singleton_self _))⟩

end Occupancy
