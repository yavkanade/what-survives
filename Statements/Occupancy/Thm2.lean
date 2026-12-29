import Statements.Occupancy.Thm1

open Finset Real Polynomial

noncomputable section

namespace Occupancy

theorem map_eq_of_map_eq_of_iff {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {r : α → β} {key : α → γ} {M M' : Multiset α}
    (hiff : ∀ a ∈ M + M', ∀ b ∈ M + M', r a = r b ↔ key a = key b)
    (h : M.map r = M'.map r) : M.map key = M'.map key := by sorry

theorem C_mul_X_pow_mul_inj {c c' : ℝ} {n n' : ℕ} {F F' : ℝ[X]}
    (h : C c * X ^ n * F = C c' * X ^ n' * F') (hc : c ≠ 0) (hc' : c' ≠ 0)
    (hF : F.eval 0 = 1) (hF' : F'.eval 0 = 1) : n = n' ∧ c = c' ∧ F = F' := by sorry

structure ParamFP (q p : ℕ) where
  β0 : ℝ
  β : Fin q → ℝ
  α0 : ℝ
  α : Fin p → ℝ
  γ0 : ℝ
  γ : Fin p → ℝ

open Classical

variable {q p : ℕ}

namespace ParamFP

def occ (θ : ParamFP q p) : Param q p := ⟨θ.β0, θ.β, θ.α0, θ.α⟩

def fp (θ : ParamFP q p) : Param q p := ⟨θ.β0, θ.β, θ.γ0, θ.γ⟩

@[simp] theorem occ_α0 (θ : ParamFP q p) : θ.occ.α0 = θ.α0 := by sorry

@[simp] theorem occ_α (θ : ParamFP q p) : θ.occ.α = θ.α := by sorry

@[simp] theorem fp_α0 (θ : ParamFP q p) : θ.fp.α0 = θ.γ0 := by sorry

@[simp] theorem fp_α (θ : ParamFP q p) : θ.fp.α = θ.γ := by sorry

end ParamFP

variable {J O : Type*} [Fintype J] (D : Design J O q p)

def siteLikFP (θ : ParamFP q p) (y : Table J O) (j : J) : ℝ :=
  psi D θ.occ j * histProb D θ.occ y j + (1 - psi D θ.occ j) * histProb D θ.fp y j

def likFP (θ : ParamFP q p) (y : Table J O) : ℝ := ∏ j, siteLikFP D θ y j

def jointSiteFP (θ : ParamFP q p) (y : Table J O) (j : J) (z : Bool) : ℝ :=
  if z then psi D θ.occ j * histProb D θ.occ y j
  else (1 - psi D θ.occ j) * histProb D θ.fp y j

def jointFP (θ : ParamFP q p) (y : Table J O) (Z : J → Bool) : ℝ :=
  ∏ j, jointSiteFP D θ y j (Z j)

theorem siteLikFP_eq_sum (θ : ParamFP q p) (y : Table J O) (j : J) :
    siteLikFP D θ y j = jointSiteFP D θ y j true + jointSiteFP D θ y j false := by sorry

theorem jointSiteFP_true (θ : ParamFP q p) (y : Table J O) (j : J) :
    jointSiteFP D θ y j true = psi D θ.occ j * histProb D θ.occ y j := by sorry

theorem jointSiteFP_false (θ : ParamFP q p) (y : Table J O) (j : J) :
    jointSiteFP D θ y j false = (1 - psi D θ.occ j) * histProb D θ.fp y j := by sorry

theorem eq_fp (θ : ParamFP q p) (y : Table J O) (j : J) :
    siteLikFP D θ y j
      = psi D θ.occ j * Qmiss D θ.occ j * exp (θ.α0 * nDet D y j + dot θ.α (sEff D y j))
        + (1 - psi D θ.occ j) * Qmiss D θ.fp j
            * exp (θ.γ0 * nDet D y j + dot θ.γ (sEff D y j)) := by sorry

theorem histProb_pos (θ : Param q p) (y : Table J O) (j : J) : 0 < histProb D θ y j := by sorry

theorem jointSiteFP_pos (θ : ParamFP q p) (y : Table J O) (j : J) (z : Bool) :
    0 < jointSiteFP D θ y j z := by sorry

theorem siteLikFP_pos (θ : ParamFP q p) (y : Table J O) (j : J) : 0 < siteLikFP D θ y j := by sorry

theorem likFP_pos (θ : ParamFP q p) (y : Table J O) : 0 < likFP D θ y := by sorry

def FreeOn (S : Finset (Fin p)) (θ : ParamFP q p) : Prop := ∀ k ∉ S, θ.α k = 0 ∧ θ.γ k = 0

theorem dot_eq_of_free {S : Finset (Fin p)} {a v v' : Fin p → ℝ} (ha : ∀ k ∉ S, a k = 0)
    (hv : ∀ k ∈ S, v k = v' k) : dot a v = dot a v' := by sorry

theorem cross_of_joint_prop {θ : ParamFP q p} {y y' : Table J O} {κ : ℝ}
    (hκ : ∀ Z : J → Bool, jointFP D θ y' Z = κ * jointFP D θ y Z) (j : J) :
    jointSiteFP D θ y' j true * jointSiteFP D θ y j false
      = jointSiteFP D θ y j true * jointSiteFP D θ y' j false := by sorry

theorem exponent_identity {θ : ParamFP q p} {y y' : Table J O} {j : J}
    (h : jointSiteFP D θ y' j true * jointSiteFP D θ y j false
      = jointSiteFP D θ y j true * jointSiteFP D θ y' j false) :
    θ.α0 * nDet D y' j + dot θ.α (sEff D y' j) + (θ.γ0 * nDet D y j + dot θ.γ (sEff D y j))
      = θ.α0 * nDet D y j + dot θ.α (sEff D y j)
        + (θ.γ0 * nDet D y' j + dot θ.γ (sEff D y' j)) := by sorry

theorem thm2_part2_free (S : Finset (Fin p)) (y y' : Table J O) :
    (∃ κ : ℝ, ∀ θ : ParamFP q p, FreeOn S θ → ∀ Z : J → Bool,
        jointFP D θ y' Z = κ * jointFP D θ y Z) ↔
      ∀ j, nDet D y j = nDet D y' j ∧ ∀ k ∈ S, sEff D y j k = sEff D y' j k := by sorry

def FreeOn2 (Sa Sg : Finset (Fin p)) (θ : ParamFP q p) : Prop :=
  (∀ k ∉ Sa, θ.α k = 0) ∧ (∀ k ∉ Sg, θ.γ k = 0)

theorem thm2_part2_split (Sa Sg : Finset (Fin p)) (y y' : Table J O) :
    (∃ κ : ℝ, ∀ θ : ParamFP q p, FreeOn2 Sa Sg θ → ∀ Z : J → Bool,
        jointFP D θ y' Z = κ * jointFP D θ y Z) ↔
      ∀ j, nDet D y j = nDet D y' j ∧ ∀ k ∈ Sa ∪ Sg, sEff D y j k = sEff D y' j k := by sorry

theorem thm2_part2 (y y' : Table J O) :
    (∃ κ : ℝ, ∀ (θ : ParamFP q p) (Z : J → Bool), jointFP D θ y' Z = κ * jointFP D θ y Z) ↔
      ∀ j, nDet D y j = nDet D y' j ∧ sEff D y j = sEff D y' j := by sorry

theorem thm2_part3_repairs (ym ye : Table J O) (u : J → O → Bool)
    (h : ∃ κ : ℝ, ∀ (θ : ParamFP q p) (Z : J → Bool),
      jointFP D θ (corrected ym ye u) Z = κ * jointFP D θ ym Z) (j : J) :
    ((D.T j).filter fun t => u j t = true ∧ ym j t = false ∧ ye j t = true).card
        = ((D.T j).filter fun t => u j t = true ∧ ym j t = true ∧ ye j t = false).card ∧
      sEff D (corrected ym ye u) j = sEff D ym j := by sorry

theorem thm2_part3_constant_rates (y y' : Table J O) :
    (∃ κ : ℝ, ∀ θ : ParamFP q p, θ.α = 0 → θ.γ = 0 → ∀ Z : J → Bool,
        jointFP D θ y' Z = κ * jointFP D θ y Z) ↔
      ∀ j, nDet D y j = nDet D y' j := by sorry

theorem thm2_part3_mono {S S' : Finset (Fin p)} (hS : S ⊆ S') (y y' : Table J O)
    (h : ∃ κ : ℝ, ∀ θ : ParamFP q p, FreeOn S' θ → ∀ Z : J → Bool,
        jointFP D θ y' Z = κ * jointFP D θ y Z) :
    ∃ κ : ℝ, ∀ θ : ParamFP q p, FreeOn S θ → ∀ Z : J → Bool,
        jointFP D θ y' Z = κ * jointFP D θ y Z := by sorry

theorem fp_neutral_imp_zfp_neutral (y y' : Table J O)
    (h : ∃ κ : ℝ, ∀ (θ : ParamFP q p) (Z : J → Bool), jointFP D θ y' Z = κ * jointFP D θ y Z) :
    ∃ κ : ℝ, ∀ (θ : Param q p) (Z : J → Bool), joint D θ y' Z = κ * joint D θ y Z := by sorry

def keyMS (y : Table J O) : Multiset (DClass D × ℕ × (Fin p → ℝ)) :=
  univ.val.map fun j => (cls D j, nDet D y j, sEff D y j)

def pairsIn (y : Table J O) (τ : DClass D) : Multiset (ℕ × (Fin p → ℝ)) :=
  (univ.filter fun j => cls D j = τ).val.map fun j => (nDet D y j, sEff D y j)

theorem count_keyMS (y : Table J O) (τ : DClass D) (v : ℕ × (Fin p → ℝ)) :
    Multiset.count (τ, v) (keyMS D y) = Multiset.count v (pairsIn D y τ) := by sorry

theorem keyMS_eq_iff (y y' : Table J O) :
    keyMS D y = keyMS D y' ↔ ∀ τ, pairsIn D y τ = pairsIn D y' τ := by sorry

def siteFormula (θ : ParamFP q p) (k : J) (n : ℕ) (s : Fin p → ℝ) : ℝ :=
  psi D θ.occ k * Qmiss D θ.occ k * exp (θ.α0 * n + dot θ.α s)
    + (1 - psi D θ.occ k) * Qmiss D θ.fp k * exp (θ.γ0 * n + dot θ.γ s)

theorem siteFormula_congr (θ : ParamFP q p) {j k : J} (h : SameDesign D j k) (n : ℕ)
    (s : Fin p → ℝ) : siteFormula D θ j n s = siteFormula D θ k n s := by sorry

theorem likFP_eq_keyMS (θ : ParamFP q p) (y : Table J O) :
    likFP D θ y
      = ((keyMS D y).map fun κ => siteFormula D θ (Quotient.out κ.1) κ.2.1 κ.2.2).prod := by sorry

def zeroDet : Param q p := ⟨0, 0, 0, 0⟩

def fpRef (ζ : ℝ) (γ : Fin p → ℝ) : Param q p := ⟨0, 0, Real.log ζ, γ⟩

def zParam (z : ℝ) (β : Fin q → ℝ) (ζ : ℝ) (γ : Fin p → ℝ) : ParamFP q p :=
  ⟨Real.log z, β, 0, 0, Real.log ζ, γ⟩

def ptOf (yy : Table J O) (j : J) : J × ℕ × (Fin p → ℝ) := (j, nDet D yy j, sEff D yy j)

def keyOf (a : J × ℕ × (Fin p → ℝ)) : DClass D × ℕ × (Fin p → ℝ) := (cls D a.1, a.2.1, a.2.2)

def rootVal (β : Fin q → ℝ) (ζ : ℝ) (γ : Fin p → ℝ) (a : J × ℕ × (Fin p → ℝ)) : ℝ :=
  -(Qmiss D (fpRef ζ γ) a.1 * exp (Real.log ζ * a.2.1 + dot γ a.2.2)
      / (exp (dot β (D.x a.1)) * Qmiss D zeroDet a.1))

def lval (ζ : ℝ) (γ : Fin p → ℝ) (a : J × ℕ × (Fin p → ℝ)) : ℝ :=
  Real.log (Qmiss D (fpRef ζ γ) a.1) + (Real.log ζ * a.2.1 + dot γ a.2.2)
    - Real.log (Qmiss D zeroDet a.1)

def sepPoly (γ : Fin p → ℝ) (a b : J × ℕ × (Fin p → ℝ)) : ℝ[X] :=
  C (exp (dot γ a.2.2) * Qmiss D zeroDet b.1) * X ^ a.2.1 * expPoly (effLin D γ b.1)
    - C (exp (dot γ b.2.2) * Qmiss D zeroDet a.1) * X ^ b.2.1 * expPoly (effLin D γ a.1)

theorem Qmiss_fpRef {ζ : ℝ} (hζ : 0 < ζ) (γ : Fin p → ℝ) (j : J) :
    Qmiss D (fpRef ζ γ) j = ((expPoly (effLin D γ j)).eval ζ)⁻¹ := by sorry

theorem eval_expPoly_pos {ζ : ℝ} (hζ : 0 < ζ) (γ : Fin p → ℝ) (j : J) :
    0 < (expPoly (effLin D γ j)).eval ζ := by sorry

theorem siteLikFP_zParam {z : ℝ} (hz : 0 < z) (β : Fin q → ℝ) (ζ : ℝ) (γ : Fin p → ℝ)
    (yy : Table J O) (j : J) :
    siteLikFP D (zParam z β ζ γ) yy j * (1 + z * exp (dot β (D.x j)))
      = z * exp (dot β (D.x j)) * Qmiss D zeroDet j
        + Qmiss D (fpRef ζ γ) j * exp (Real.log ζ * nDet D yy j + dot γ (sEff D yy j)) := by sorry

theorem eval_site_factor {z : ℝ} (hz : 0 < z) (β : Fin q → ℝ) (ζ : ℝ) (γ : Fin p → ℝ)
    (yy : Table J O) (j : J) :
    (C (exp (dot β (D.x j)) * Qmiss D zeroDet j)
        * (X - C (rootVal D β ζ γ (ptOf D yy j)))).eval z
      = siteLikFP D (zParam z β ζ γ) yy j * (1 + z * exp (dot β (D.x j))) := by sorry

theorem log_neg_rootVal (β : Fin q → ℝ) (ζ : ℝ) (γ : Fin p → ℝ) (a : J × ℕ × (Fin p → ℝ)) :
    Real.log (-rootVal D β ζ γ a) = lval D ζ γ a - dot β (D.x a.1) := by sorry

theorem thm2_keys_of_prop (y y' : Table J O) (κ : ℝ)
    (hκ : ∀ θ : ParamFP q p, likFP D θ y' = κ * likFP D θ y) : keyMS D y' = keyMS D y := by sorry

theorem thm2_part1 (y y' : Table J O) :
    (∃ κ : ℝ, ∀ θ : ParamFP q p, likFP D θ y' = κ * likFP D θ y) ↔
      ∀ τ : DClass D,
        (univ.filter fun j => cls D j = τ).val.map (fun j => (nDet D y j, sEff D y j))
          = (univ.filter fun j => cls D j = τ).val.map (fun j => (nDet D y' j, sEff D y' j)) := by sorry

end Occupancy
