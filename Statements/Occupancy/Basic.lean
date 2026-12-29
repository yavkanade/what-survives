import Mathlib

open Finset Real

noncomputable section

namespace Occupancy

open Classical

def sig (v : ℝ) : ℝ := 1 / (1 + exp (-v))

theorem sig_eq (v : ℝ) : sig v = exp v / (1 + exp v) := by sorry

theorem one_sub_sig (v : ℝ) : 1 - sig v = 1 / (1 + exp v) := by sorry

theorem sig_pos (v : ℝ) : 0 < sig v := by sorry

theorem one_sub_sig_pos (v : ℝ) : 0 < 1 - sig v := by sorry

theorem sig_lt_one (v : ℝ) : sig v < 1 := by sorry

theorem sig_eq_mul_exp (v : ℝ) : sig v = (1 - sig v) * exp v := by sorry

theorem sig_add_log (v Q : ℝ) (hQ : 0 < Q) :
    sig (v + Real.log Q) = sig v * Q / (1 - sig v + sig v * Q) := by sorry

def dot {m : ℕ} (a b : Fin m → ℝ) : ℝ := ∑ k, a k * b k

theorem dot_add {m : ℕ} (a b c : Fin m → ℝ) : dot a (b + c) = dot a b + dot a c := by sorry

theorem dot_sub {m : ℕ} (a b c : Fin m → ℝ) : dot a (b - c) = dot a b - dot a c := by sorry

theorem dot_zero {m : ℕ} (a : Fin m → ℝ) : dot a 0 = 0 := by sorry

theorem zero_dot {m : ℕ} (a : Fin m → ℝ) : dot 0 a = 0 := by sorry

theorem dot_comm {m : ℕ} (a b : Fin m → ℝ) : dot a b = dot b a := by sorry

theorem dot_sum {m : ℕ} {ι : Type*} (s : Finset ι) (a : Fin m → ℝ) (v : ι → Fin m → ℝ) :
    dot a (∑ i ∈ s, v i) = ∑ i ∈ s, dot a (v i) := by sorry

theorem dot_smul {m : ℕ} (a : Fin m → ℝ) (c : ℝ) (v : Fin m → ℝ) :
    dot a (c • v) = c * dot a v := by sorry

theorem dot_single {m : ℕ} (k : Fin m) (v : Fin m → ℝ) : dot (Pi.single k 1) v = v k := by sorry

structure Design (J O : Type*) (q p : ℕ) where

  T : J → Finset O

  x : J → Fin q → ℝ

  w : J → O → Fin p → ℝ

structure Param (q p : ℕ) where
  β0 : ℝ
  β : Fin q → ℝ
  α0 : ℝ
  α : Fin p → ℝ

abbrev Table (J O : Type*) := J → O → Bool

def ind (b : Bool) : ℝ := if b then 1 else 0

variable {J O : Type*} [Fintype J] {q p : ℕ} (D : Design J O q p)

def psi (θ : Param q p) (j : J) : ℝ := sig (θ.β0 + dot θ.β (D.x j))

def pdet (θ : Param q p) (j : J) (t : O) : ℝ := sig (θ.α0 + dot θ.α (D.w j t))

def Qmiss (θ : Param q p) (j : J) : ℝ := ∏ t ∈ D.T j, (1 - pdet D θ j t)

def nDet (y : Table J O) (j : J) : ℕ := ((D.T j).filter fun t => y j t = true).card

def sEff (y : Table J O) (j : J) : Fin p → ℝ := ∑ t ∈ D.T j, ind (y j t) • D.w j t

def Hdet (y : Table J O) (j : J) : Prop := ∃ t ∈ D.T j, y j t = true

def HInd (y : Table J O) (j : J) : ℝ := if Hdet D y j then 1 else 0

def histProb (θ : Param q p) (y : Table J O) (j : J) : ℝ :=
  ∏ t ∈ D.T j, if y j t then pdet D θ j t else 1 - pdet D θ j t

def siteLik (θ : Param q p) (y : Table J O) (j : J) : ℝ :=
  psi D θ j * histProb D θ y j + (1 - psi D θ j) * (if Hdet D y j then 0 else 1)

def lik (θ : Param q p) (y : Table J O) : ℝ := ∏ j, siteLik D θ y j

theorem psi_def (θ : Param q p) (j : J) : sig (θ.β0 + dot θ.β (D.x j)) = psi D θ j := by sorry

theorem psi_pos (θ : Param q p) (j : J) : 0 < psi D θ j := by sorry

theorem psi_lt_one (θ : Param q p) (j : J) : psi D θ j < 1 := by sorry

theorem Qmiss_pos (θ : Param q p) (j : J) : 0 < Qmiss D θ j := by sorry

theorem nDet_eq (y : Table J O) (j : J) : (nDet D y j : ℝ) = ∑ t ∈ D.T j, ind (y j t) := by sorry

theorem not_Hdet_iff (y : Table J O) (j : J) : ¬ Hdet D y j ↔ ∀ t ∈ D.T j, y j t = false := by sorry

theorem nDet_of_not_Hdet {y : Table J O} {j : J} (h : ¬ Hdet D y j) : nDet D y j = 0 := by sorry

theorem sEff_of_not_Hdet {y : Table J O} {j : J} (h : ¬ Hdet D y j) : sEff D y j = 0 := by sorry

theorem Hdet_iff_one_le (y : Table J O) (j : J) : Hdet D y j ↔ 1 ≤ (nDet D y j : ℝ) := by sorry

theorem prod_sig_eq (y : Table J O) (j : J) (a0 : ℝ) (a : Fin p → ℝ) :
    (∏ t ∈ D.T j, if y j t then sig (a0 + dot a (D.w j t)) else 1 - sig (a0 + dot a (D.w j t)))
      = (∏ t ∈ D.T j, (1 - sig (a0 + dot a (D.w j t))))
          * exp (a0 * nDet D y j + dot a (sEff D y j)) := by sorry

theorem histProb_eq (θ : Param q p) (y : Table J O) (j : J) :
    histProb D θ y j = Qmiss D θ j * exp (θ.α0 * nDet D y j + dot θ.α (sEff D y j)) := by sorry

theorem siteLik_of_Hdet (θ : Param q p) {y : Table J O} {j : J} (h : Hdet D y j) :
    siteLik D θ y j
      = psi D θ j * Qmiss D θ j * exp (θ.α0 * nDet D y j + dot θ.α (sEff D y j)) := by sorry

theorem siteLik_of_not_Hdet (θ : Param q p) {y : Table J O} {j : J} (h : ¬ Hdet D y j) :
    siteLik D θ y j = 1 - psi D θ j + psi D θ j * Qmiss D θ j := by sorry

theorem siteLik_pos (θ : Param q p) (y : Table J O) (j : J) : 0 < siteLik D θ y j := by sorry

theorem lik_pos (θ : Param q p) (y : Table J O) : 0 < lik D θ y := by sorry

theorem log_siteLik (θ : Param q p) (y : Table J O) (j : J) :
    Real.log (siteLik D θ y j)
      = Real.log (1 - psi D θ j + psi D θ j * Qmiss D θ j)
        + HInd D y j * Real.log (sig (θ.β0 + dot θ.β (D.x j) + Real.log (Qmiss D θ j)))
        + (θ.α0 * nDet D y j + dot θ.α (sEff D y j)) := by sorry

theorem thm1_loglik_decomp (θ : Param q p) (y : Table J O) :
    Real.log (lik D θ y)
      = ∑ j, Real.log (1 - psi D θ j + psi D θ j * Qmiss D θ j)
        + ∑ j, HInd D y j * Real.log (sig (θ.β0 + dot θ.β (D.x j) + Real.log (Qmiss D θ j)))
        + θ.α0 * ∑ j, (nDet D y j : ℝ) + dot θ.α (∑ j, sEff D y j) := by sorry

def SameDesign (j k : J) : Prop :=
  D.x j = D.x k ∧ (D.T j).val.map (D.w j) = (D.T k).val.map (D.w k)

def designSetoid : Setoid J where
  r := SameDesign D
  iseqv :=
    { refl := fun _ => ⟨rfl, rfl⟩
      symm := fun h => ⟨h.1.symm, h.2.symm⟩
      trans := fun h1 h2 => ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩ }

def DClass : Type _ := Quotient (designSetoid D)

instance : Fintype (DClass D) := by unfold DClass; infer_instance

instance : DecidableEq (DClass D) := Classical.decEq _

def cls (j : J) : DClass D := Quotient.mk (designSetoid D) j

theorem cls_eq_iff {j k : J} : cls D j = cls D k ↔ SameDesign D j k := by sorry

theorem Qmiss_eq_of_map_eq (θ : Param q p) {j k : J}
    (h : (D.T j).val.map (D.w j) = (D.T k).val.map (D.w k)) : Qmiss D θ j = Qmiss D θ k := by sorry

theorem sum_mul_of_class_sums (a b g : J → ℝ) (hg : ∀ j k, SameDesign D j k → g j = g k)
    (hab : ∀ τ : DClass D, ∑ j ∈ univ.filter (fun j => cls D j = τ), a j
                        = ∑ j ∈ univ.filter (fun j => cls D j = τ), b j) :
    ∑ j, a j * g j = ∑ j, b j * g j := by sorry

theorem thm1_part1_suff (y y' : Table J O)
    (hH : ∀ τ : DClass D, ∑ j ∈ univ.filter (fun j => cls D j = τ), HInd D y j
                        = ∑ j ∈ univ.filter (fun j => cls D j = τ), HInd D y' j)
    (hn : ∑ j, (nDet D y j : ℝ) = ∑ j, (nDet D y' j : ℝ))
    (hs : ∑ j, sEff D y j = ∑ j, sEff D y' j) (θ : Param q p) :
    lik D θ y' = lik D θ y := by sorry

def jointSite (θ : Param q p) (y : Table J O) (j : J) (z : Bool) : ℝ :=
  if z then psi D θ j * histProb D θ y j
  else (1 - psi D θ j) * (if Hdet D y j then 0 else 1)

def joint (θ : Param q p) (y : Table J O) (Z : J → Bool) : ℝ := ∏ j, jointSite D θ y j (Z j)

theorem siteLik_eq_sum (θ : Param q p) (y : Table J O) (j : J) :
    siteLik D θ y j = jointSite D θ y j true + jointSite D θ y j false := by sorry

theorem jointSite_ratio (θ : Param q p) {y y' : Table J O} {j : J}
    (hH : Hdet D y j ↔ Hdet D y' j) (z : Bool) :
    jointSite D θ y' j z = jointSite D θ y j z
      * exp (θ.α0 * ((nDet D y' j : ℝ) - nDet D y j) + dot θ.α (sEff D y' j - sEff D y j)) := by sorry

theorem joint_all_true (θ : Param q p) (y : Table J O) :
    joint D θ y (fun _ => true)
      = (∏ j, psi D θ j * Qmiss D θ j)
        * exp (θ.α0 * ∑ j, (nDet D y j : ℝ) + dot θ.α (∑ j, sEff D y j)) := by sorry

theorem joint_all_true_pos (θ : Param q p) (y : Table J O) :
    0 < joint D θ y (fun _ => true) := by sorry

def detParam (a0 : ℝ) (a : Fin p → ℝ) : Param q p := ⟨0, 0, a0, a⟩

@[simp] theorem detParam_α0 (a0 : ℝ) (a : Fin p → ℝ) : (detParam a0 a : Param q p).α0 = a0 := by sorry

@[simp] theorem detParam_α (a0 : ℝ) (a : Fin p → ℝ) : (detParam a0 a : Param q p).α = a := by sorry

theorem lin_const_zero {d : ℝ} {w : Fin p → ℝ} {c : ℝ}
    (h : ∀ (a0 : ℝ) (a : Fin p → ℝ), a0 * d + dot a w = c) : d = 0 ∧ w = 0 := by sorry

theorem thm1_part2 (y y' : Table J O) :
    (∃ κ : ℝ, ∀ (θ : Param q p) (Z : J → Bool), joint D θ y' Z = κ * joint D θ y Z) ↔
      ((∀ j, Hdet D y j ↔ Hdet D y' j) ∧ ∑ j, (nDet D y j : ℝ) = ∑ j, (nDet D y' j : ℝ) ∧
        ∑ j, sEff D y j = ∑ j, sEff D y' j) := by sorry

def corrected (ym ye : Table J O) (u : J → O → Bool) : Table J O :=
  fun j t => if u j t then ye j t else ym j t

def delta (ym ye : Table J O) (j : J) (t : O) : ℝ := ind (ye j t) - ind (ym j t)

theorem ind_corrected (ym ye : Table J O) (u : J → O → Bool) (j : J) (t : O) :
    ind (corrected ym ye u j t) = ind (ym j t) + ind (u j t) * delta ym ye j t := by sorry

theorem nDet_corrected (ym ye : Table J O) (u : J → O → Bool) (j : J) :
    (nDet D (corrected ym ye u) j : ℝ)
      = ∑ t ∈ D.T j, (ind (ym j t) + ind (u j t) * delta ym ye j t) := by sorry

theorem sEff_corrected (ym ye : Table J O) (u : J → O → Bool) (j : J) :
    sEff D (corrected ym ye u) j
      = sEff D ym j + ∑ t ∈ D.T j, (ind (u j t) * delta ym ye j t) • D.w j t := by sorry

theorem cor1 (ym ye : Table J O) (u : J → O → Bool) :
    (∃ κ : ℝ, ∀ (θ : Param q p) (Z : J → Bool),
        joint D θ (corrected ym ye u) Z = κ * joint D θ ym Z) ↔
      ((∀ j, Hdet D ym j → 1 ≤ ∑ t ∈ D.T j, (ind (ym j t) + ind (u j t) * delta ym ye j t)) ∧
       (∀ j, ¬ Hdet D ym j → ∀ t ∈ D.T j, ye j t ≠ ym j t → u j t = false) ∧
       ∑ j, ∑ t ∈ D.T j, ind (u j t) * delta ym ye j t = 0 ∧
       ∑ j, ∑ t ∈ D.T j, (ind (u j t) * delta ym ye j t) • D.w j t = 0) := by sorry

end Occupancy
