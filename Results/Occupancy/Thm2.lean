import Results.Occupancy.Thm1

open Finset Real Polynomial

noncomputable section

namespace Occupancy

theorem map_eq_of_map_eq_of_iff {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {r : α → β} {key : α → γ} {M M' : Multiset α}
    (hiff : ∀ a ∈ M + M', ∀ b ∈ M + M', r a = r b ↔ key a = key b)
    (h : M.map r = M'.map r) : M.map key = M'.map key := by
  apply Multiset.ext'
  intro c
  rw [Multiset.count_map, Multiset.count_map]
  by_cases hc : ∃ a₀ ∈ M + M', key a₀ = c
  · obtain ⟨a₀, ha₀, rfl⟩ := hc
    have hN : ∀ N : Multiset α, (∀ a ∈ N, a ∈ M + M') →
        N.filter (fun a => key a₀ = key a) = N.filter (fun a => r a₀ = r a) := fun N hN =>
      Multiset.filter_congr fun a ha => (hiff a₀ ha₀ a (hN a ha)).symm
    rw [hN M fun a ha => Multiset.mem_add.mpr (Or.inl ha),
      hN M' fun a ha => Multiset.mem_add.mpr (Or.inr ha),
      ← Multiset.count_map, ← Multiset.count_map, h]
  · simp only [not_exists, not_and] at hc
    have h0 : ∀ N : Multiset α, (∀ a ∈ N, a ∈ M + M') → N.filter (fun a => c = key a) = 0 :=
      fun N hN => Multiset.filter_eq_nil.mpr fun a ha hca => hc a (hN a ha) hca.symm
    rw [h0 M fun a ha => Multiset.mem_add.mpr (Or.inl ha),
      h0 M' fun a ha => Multiset.mem_add.mpr (Or.inr ha)]

theorem C_mul_X_pow_mul_inj {c c' : ℝ} {n n' : ℕ} {F F' : ℝ[X]}
    (h : C c * X ^ n * F = C c' * X ^ n' * F') (hc : c ≠ 0) (hc' : c' ≠ 0)
    (hF : F.eval 0 = 1) (hF' : F'.eval 0 = 1) : n = n' ∧ c = c' ∧ F = F' := by
  have hcoeff : ∀ (c : ℝ) (n d : ℕ) (F : ℝ[X]),
      (C c * X ^ n * F).coeff d = if n ≤ d then c * F.coeff (d - n) else 0 := by
    intro c n d F
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    split_ifs <;> simp
  have hle : ∀ {c c' : ℝ} {n n' : ℕ} {F F' : ℝ[X]}, C c * X ^ n * F = C c' * X ^ n' * F' →
      c ≠ 0 → F.eval 0 = 1 → n' ≤ n := by
    intro c c' n n' F F' h hc hF
    by_contra hlt
    have h2 := congrArg (fun P : ℝ[X] => P.coeff n) h
    simp only [hcoeff, le_refl, if_true, Nat.sub_self, if_neg hlt, coeff_zero_eq_eval_zero, hF,
      mul_one] at h2
    exact hc h2
  have hn : n = n' := le_antisymm (hle h.symm hc' hF') (hle h hc hF)
  rw [← hn] at h
  have h2 : C c * F = C c' * F' := by
    apply mul_left_cancel₀ (pow_ne_zero n (X_ne_zero : (X : ℝ[X]) ≠ 0))
    calc X ^ n * (C c * F) = C c * X ^ n * F := by ring
      _ = C c' * X ^ n * F' := h
      _ = X ^ n * (C c' * F') := by ring
  have hcc : c = c' := by
    have h3 := congrArg (eval 0) h2
    simp only [eval_mul, eval_C, hF, hF', mul_one] at h3
    exact h3
  rw [← hcc] at h2
  exact ⟨hn, hcc, mul_left_cancel₀ (C_ne_zero.mpr hc) h2⟩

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

@[simp] theorem occ_α0 (θ : ParamFP q p) : θ.occ.α0 = θ.α0 := rfl
@[simp] theorem occ_α (θ : ParamFP q p) : θ.occ.α = θ.α := rfl
@[simp] theorem fp_α0 (θ : ParamFP q p) : θ.fp.α0 = θ.γ0 := rfl
@[simp] theorem fp_α (θ : ParamFP q p) : θ.fp.α = θ.γ := rfl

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
    siteLikFP D θ y j = jointSiteFP D θ y j true + jointSiteFP D θ y j false := by
  simp [siteLikFP, jointSiteFP]

theorem jointSiteFP_true (θ : ParamFP q p) (y : Table J O) (j : J) :
    jointSiteFP D θ y j true = psi D θ.occ j * histProb D θ.occ y j := by
  simp [jointSiteFP]

theorem jointSiteFP_false (θ : ParamFP q p) (y : Table J O) (j : J) :
    jointSiteFP D θ y j false = (1 - psi D θ.occ j) * histProb D θ.fp y j := by
  simp [jointSiteFP]

theorem eq_fp (θ : ParamFP q p) (y : Table J O) (j : J) :
    siteLikFP D θ y j
      = psi D θ.occ j * Qmiss D θ.occ j * exp (θ.α0 * nDet D y j + dot θ.α (sEff D y j))
        + (1 - psi D θ.occ j) * Qmiss D θ.fp j
            * exp (θ.γ0 * nDet D y j + dot θ.γ (sEff D y j)) := by
  rw [siteLikFP, histProb_eq, histProb_eq, ParamFP.occ_α0, ParamFP.occ_α, ParamFP.fp_α0,
    ParamFP.fp_α]
  ring

theorem histProb_pos (θ : Param q p) (y : Table J O) (j : J) : 0 < histProb D θ y j := by
  rw [histProb_eq]
  exact mul_pos (Qmiss_pos D θ j) (exp_pos _)

theorem jointSiteFP_pos (θ : ParamFP q p) (y : Table J O) (j : J) (z : Bool) :
    0 < jointSiteFP D θ y j z := by
  have h1 := psi_pos D θ.occ j
  have h2 : 0 < 1 - psi D θ.occ j := sub_pos.mpr (psi_lt_one D θ.occ j)
  cases z
  · rw [jointSiteFP_false]
    exact mul_pos h2 (histProb_pos D _ y j)
  · rw [jointSiteFP_true]
    exact mul_pos h1 (histProb_pos D _ y j)

theorem siteLikFP_pos (θ : ParamFP q p) (y : Table J O) (j : J) : 0 < siteLikFP D θ y j := by
  rw [siteLikFP_eq_sum]
  exact add_pos (jointSiteFP_pos D θ y j true) (jointSiteFP_pos D θ y j false)

theorem likFP_pos (θ : ParamFP q p) (y : Table J O) : 0 < likFP D θ y :=
  Finset.prod_pos fun j _ => siteLikFP_pos D θ y j

def FreeOn (S : Finset (Fin p)) (θ : ParamFP q p) : Prop := ∀ k ∉ S, θ.α k = 0 ∧ θ.γ k = 0

theorem dot_eq_of_free {S : Finset (Fin p)} {a v v' : Fin p → ℝ} (ha : ∀ k ∉ S, a k = 0)
    (hv : ∀ k ∈ S, v k = v' k) : dot a v = dot a v' := by
  unfold dot
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ S
  · rw [hv k hk]
  · rw [ha k hk, zero_mul, zero_mul]

theorem cross_of_joint_prop {θ : ParamFP q p} {y y' : Table J O} {κ : ℝ}
    (hκ : ∀ Z : J → Bool, jointFP D θ y' Z = κ * jointFP D θ y Z) (j : J) :
    jointSiteFP D θ y' j true * jointSiteFP D θ y j false
      = jointSiteFP D θ y j true * jointSiteFP D θ y' j false := by
  have hsplit : ∀ (yy : Table J O) (b : Bool),
      jointFP D θ yy (Function.update (fun _ => true) j b)
        = jointSiteFP D θ yy j b * ∏ k ∈ univ.erase j, jointSiteFP D θ yy k true := by
    intro yy b
    rw [jointFP, ← Finset.mul_prod_erase univ _ (Finset.mem_univ j)]
    congr 1
    · rw [Function.update_self]
    · refine Finset.prod_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hR : 0 < ∏ k ∈ univ.erase j, jointSiteFP D θ y' k true :=
    Finset.prod_pos fun k _ => jointSiteFP_pos D θ y' k true
  have h1 := hκ (Function.update (fun _ => true) j true)
  have h2 := hκ (Function.update (fun _ => true) j false)
  rw [hsplit, hsplit] at h1 h2
  apply mul_right_cancel₀ hR.ne'
  calc jointSiteFP D θ y' j true * jointSiteFP D θ y j false
        * ∏ k ∈ univ.erase j, jointSiteFP D θ y' k true
      = jointSiteFP D θ y j false
          * (jointSiteFP D θ y' j true * ∏ k ∈ univ.erase j, jointSiteFP D θ y' k true) := by
        ring
    _ = jointSiteFP D θ y j false
          * (κ * (jointSiteFP D θ y j true * ∏ k ∈ univ.erase j, jointSiteFP D θ y k true)) := by
        rw [h1]
    _ = jointSiteFP D θ y j true
          * (κ * (jointSiteFP D θ y j false * ∏ k ∈ univ.erase j, jointSiteFP D θ y k true)) := by
        ring
    _ = jointSiteFP D θ y j true
          * (jointSiteFP D θ y' j false * ∏ k ∈ univ.erase j, jointSiteFP D θ y' k true) := by
        rw [h2]
    _ = jointSiteFP D θ y j true * jointSiteFP D θ y' j false
          * ∏ k ∈ univ.erase j, jointSiteFP D θ y' k true := by
        ring

theorem exponent_identity {θ : ParamFP q p} {y y' : Table J O} {j : J}
    (h : jointSiteFP D θ y' j true * jointSiteFP D θ y j false
      = jointSiteFP D θ y j true * jointSiteFP D θ y' j false) :
    θ.α0 * nDet D y' j + dot θ.α (sEff D y' j) + (θ.γ0 * nDet D y j + dot θ.γ (sEff D y j))
      = θ.α0 * nDet D y j + dot θ.α (sEff D y j)
        + (θ.γ0 * nDet D y' j + dot θ.γ (sEff D y' j)) := by
  simp only [jointSiteFP_true, jointSiteFP_false, histProb_eq, ParamFP.occ_α0, ParamFP.occ_α,
    ParamFP.fp_α0, ParamFP.fp_α] at h
  have hψ := psi_pos D θ.occ j
  have hψ1 : 0 < 1 - psi D θ.occ j := sub_pos.mpr (psi_lt_one D θ.occ j)
  have hQ := Qmiss_pos D θ.occ j
  have hR := Qmiss_pos D θ.fp j
  apply Real.exp_injective
  simp only [exp_add] at h ⊢
  apply mul_left_cancel₀ (mul_pos (mul_pos hψ hQ) (mul_pos hψ1 hR)).ne'
  linear_combination h

theorem thm2_part2_free (S : Finset (Fin p)) (y y' : Table J O) :
    (∃ κ : ℝ, ∀ θ : ParamFP q p, FreeOn S θ → ∀ Z : J → Bool,
        jointFP D θ y' Z = κ * jointFP D θ y Z) ↔
      ∀ j, nDet D y j = nDet D y' j ∧ ∀ k ∈ S, sEff D y j k = sEff D y' j k := by
  constructor
  · rintro ⟨κ, hκ⟩ j
    have hid : ∀ (a0 : ℝ) (a : Fin p → ℝ) (g0 : ℝ) (g : Fin p → ℝ),
        (∀ k ∉ S, a k = 0 ∧ g k = 0) →
        a0 * nDet D y' j + dot a (sEff D y' j) + (g0 * nDet D y j + dot g (sEff D y j))
          = a0 * nDet D y j + dot a (sEff D y j) + (g0 * nDet D y' j + dot g (sEff D y' j)) :=
      fun a0 a g0 g hfree => exponent_identity D (θ := ⟨0, 0, a0, a, g0, g⟩)
        (cross_of_joint_prop D (hκ ⟨0, 0, a0, a, g0, g⟩ hfree) j)
    refine ⟨?_, fun k hk => ?_⟩
    · have h := hid 1 0 0 0 (fun _ _ => ⟨rfl, rfl⟩)
      simp only [zero_dot] at h
      have h' : (nDet D y j : ℝ) = nDet D y' j := by linarith
      exact_mod_cast h'
    · have hfree : ∀ k' ∉ S, (Pi.single k 1 : Fin p → ℝ) k' = 0 ∧ (0 : Fin p → ℝ) k' = 0 :=
        fun k' hk' => ⟨Pi.single_eq_of_ne (fun h : k' = k => hk' (h ▸ hk)) 1, rfl⟩
      have h := hid 0 (Pi.single k 1) 0 0 hfree
      simp only [zero_dot, dot_single] at h
      linarith
  · intro h
    refine ⟨1, fun θ hθ Z => ?_⟩
    rw [one_mul]
    refine Finset.prod_congr rfl fun j _ => ?_
    obtain ⟨hn, hs⟩ := h j
    have hα : dot θ.α (sEff D y' j) = dot θ.α (sEff D y j) :=
      dot_eq_of_free (fun k hk => (hθ k hk).1) fun k hk => (hs k hk).symm
    have hγ : dot θ.γ (sEff D y' j) = dot θ.γ (sEff D y j) :=
      dot_eq_of_free (fun k hk => (hθ k hk).2) fun k hk => (hs k hk).symm
    cases Z j
    · rw [jointSiteFP_false, jointSiteFP_false, histProb_eq, histProb_eq, ParamFP.fp_α0,
        ParamFP.fp_α, hn, hγ]
    · rw [jointSiteFP_true, jointSiteFP_true, histProb_eq, histProb_eq, ParamFP.occ_α0,
        ParamFP.occ_α, hn, hα]

def FreeOn2 (Sa Sg : Finset (Fin p)) (θ : ParamFP q p) : Prop :=
  (∀ k ∉ Sa, θ.α k = 0) ∧ (∀ k ∉ Sg, θ.γ k = 0)

theorem thm2_part2_split (Sa Sg : Finset (Fin p)) (y y' : Table J O) :
    (∃ κ : ℝ, ∀ θ : ParamFP q p, FreeOn2 Sa Sg θ → ∀ Z : J → Bool,
        jointFP D θ y' Z = κ * jointFP D θ y Z) ↔
      ∀ j, nDet D y j = nDet D y' j ∧ ∀ k ∈ Sa ∪ Sg, sEff D y j k = sEff D y' j k := by
  constructor
  · rintro ⟨κ, hκ⟩ j
    have hid : ∀ (a0 : ℝ) (a : Fin p → ℝ) (g0 : ℝ) (g : Fin p → ℝ),
        (∀ k ∉ Sa, a k = 0) → (∀ k ∉ Sg, g k = 0) →
        a0 * nDet D y' j + dot a (sEff D y' j) + (g0 * nDet D y j + dot g (sEff D y j))
          = a0 * nDet D y j + dot a (sEff D y j) + (g0 * nDet D y' j + dot g (sEff D y' j)) :=
      fun a0 a g0 g ha hg => exponent_identity D (θ := ⟨0, 0, a0, a, g0, g⟩)
        (cross_of_joint_prop D (hκ ⟨0, 0, a0, a, g0, g⟩ ⟨ha, hg⟩) j)
    have hsingle : ∀ {S : Finset (Fin p)} {k : Fin p}, k ∈ S →
        ∀ k' ∉ S, (Pi.single k 1 : Fin p → ℝ) k' = 0 :=
      fun hk k' hk' => Pi.single_eq_of_ne (fun h : k' = _ => hk' (h ▸ hk)) 1
    refine ⟨?_, fun k hk => ?_⟩
    · have h := hid 1 0 0 0 (fun _ _ => rfl) (fun _ _ => rfl)
      simp only [zero_dot] at h
      have h' : (nDet D y j : ℝ) = nDet D y' j := by linarith
      exact_mod_cast h'
    · rcases Finset.mem_union.mp hk with hka | hkg
      · have h := hid 0 (Pi.single k 1) 0 0 (hsingle hka) (fun _ _ => rfl)
        simp only [zero_dot, dot_single] at h
        linarith
      · have h := hid 0 0 0 (Pi.single k 1) (fun _ _ => rfl) (hsingle hkg)
        simp only [zero_dot, dot_single] at h
        linarith
  · intro h
    refine ⟨1, fun θ hθ Z => ?_⟩
    rw [one_mul]
    refine Finset.prod_congr rfl fun j _ => ?_
    obtain ⟨hn, hs⟩ := h j
    have hα : dot θ.α (sEff D y' j) = dot θ.α (sEff D y j) :=
      dot_eq_of_free hθ.1 fun k hk => (hs k (Finset.mem_union_left _ hk)).symm
    have hγ : dot θ.γ (sEff D y' j) = dot θ.γ (sEff D y j) :=
      dot_eq_of_free hθ.2 fun k hk => (hs k (Finset.mem_union_right _ hk)).symm
    cases Z j
    · rw [jointSiteFP_false, jointSiteFP_false, histProb_eq, histProb_eq, ParamFP.fp_α0,
        ParamFP.fp_α, hn, hγ]
    · rw [jointSiteFP_true, jointSiteFP_true, histProb_eq, histProb_eq, ParamFP.occ_α0,
        ParamFP.occ_α, hn, hα]

theorem thm2_part2 (y y' : Table J O) :
    (∃ κ : ℝ, ∀ (θ : ParamFP q p) (Z : J → Bool), jointFP D θ y' Z = κ * jointFP D θ y Z) ↔
      ∀ j, nDet D y j = nDet D y' j ∧ sEff D y j = sEff D y' j := by
  have h := thm2_part2_free D Finset.univ y y'
  constructor
  · rintro ⟨κ, hκ⟩ j
    obtain ⟨hn, hs⟩ := h.mp ⟨κ, fun θ _ Z => hκ θ Z⟩ j
    exact ⟨hn, funext fun k => hs k (Finset.mem_univ k)⟩
  · intro hj
    obtain ⟨κ, hκ⟩ := h.mpr fun j => ⟨(hj j).1, fun k _ => congrFun (hj j).2 k⟩
    exact ⟨κ, fun θ Z => hκ θ (fun k hk => absurd (Finset.mem_univ k) hk) Z⟩

theorem thm2_part3_repairs (ym ye : Table J O) (u : J → O → Bool)
    (h : ∃ κ : ℝ, ∀ (θ : ParamFP q p) (Z : J → Bool),
      jointFP D θ (corrected ym ye u) Z = κ * jointFP D θ ym Z) (j : J) :
    ((D.T j).filter fun t => u j t = true ∧ ym j t = false ∧ ye j t = true).card
        = ((D.T j).filter fun t => u j t = true ∧ ym j t = true ∧ ye j t = false).card ∧
      sEff D (corrected ym ye u) j = sEff D ym j := by
  obtain ⟨hn, hs⟩ := (thm2_part2 D ym (corrected ym ye u)).mp h j
  refine ⟨?_, hs.symm⟩
  have hR : (((D.T j).filter fun t => u j t = true ∧ ym j t = false ∧ ye j t = true).card : ℝ)
      - (((D.T j).filter fun t => u j t = true ∧ ym j t = true ∧ ye j t = false).card : ℝ)
      = (nDet D (corrected ym ye u) j : ℝ) - nDet D ym j := by
    rw [Finset.natCast_card_filter, Finset.natCast_card_filter, nDet_eq, nDet_eq,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold corrected
    cases u j t <;> cases ym j t <;> cases ye j t <;> simp [ind]
  have h0 : (nDet D (corrected ym ye u) j : ℝ) = nDet D ym j := by exact_mod_cast hn.symm
  rw [h0, sub_self, sub_eq_zero] at hR
  exact_mod_cast hR

theorem thm2_part3_constant_rates (y y' : Table J O) :
    (∃ κ : ℝ, ∀ θ : ParamFP q p, θ.α = 0 → θ.γ = 0 → ∀ Z : J → Bool,
        jointFP D θ y' Z = κ * jointFP D θ y Z) ↔
      ∀ j, nDet D y j = nDet D y' j := by
  have h := thm2_part2_free D (∅ : Finset (Fin p)) y y'
  have hfree : ∀ θ : ParamFP q p, FreeOn ∅ θ ↔ θ.α = 0 ∧ θ.γ = 0 := by
    intro θ
    constructor
    · intro hθ
      exact ⟨funext fun k => (hθ k (Finset.notMem_empty k)).1,
        funext fun k => (hθ k (Finset.notMem_empty k)).2⟩
    · rintro ⟨ha, hg⟩ k _
      exact ⟨by rw [ha]; rfl, by rw [hg]; rfl⟩
  constructor
  · rintro ⟨κ, hκ⟩ j
    exact (h.mp ⟨κ, fun θ hθ => hκ θ ((hfree θ).mp hθ).1 ((hfree θ).mp hθ).2⟩ j).1
  · intro hj
    obtain ⟨κ, hκ⟩ := h.mpr fun j => ⟨hj j, fun k hk => absurd hk (Finset.notMem_empty k)⟩
    exact ⟨κ, fun θ ha hg => hκ θ ((hfree θ).mpr ⟨ha, hg⟩)⟩

theorem thm2_part3_mono {S S' : Finset (Fin p)} (hS : S ⊆ S') (y y' : Table J O)
    (h : ∃ κ : ℝ, ∀ θ : ParamFP q p, FreeOn S' θ → ∀ Z : J → Bool,
        jointFP D θ y' Z = κ * jointFP D θ y Z) :
    ∃ κ : ℝ, ∀ θ : ParamFP q p, FreeOn S θ → ∀ Z : J → Bool,
        jointFP D θ y' Z = κ * jointFP D θ y Z := by
  obtain ⟨κ, hκ⟩ := h
  exact ⟨κ, fun θ hθ => hκ θ fun k hk => hθ k fun hkS => hk (hS hkS)⟩

theorem fp_neutral_imp_zfp_neutral (y y' : Table J O)
    (h : ∃ κ : ℝ, ∀ (θ : ParamFP q p) (Z : J → Bool), jointFP D θ y' Z = κ * jointFP D θ y Z) :
    ∃ κ : ℝ, ∀ (θ : Param q p) (Z : J → Bool), joint D θ y' Z = κ * joint D θ y Z := by
  have hj := (thm2_part2 D y y').mp h
  refine (thm1_part2 D y y').mpr ⟨fun j => ?_, ?_, ?_⟩
  · rw [Hdet_iff_one_le, Hdet_iff_one_le, (hj j).1]
  · exact Finset.sum_congr rfl fun j _ => by rw [(hj j).1]
  · exact Finset.sum_congr rfl fun j _ => (hj j).2

def keyMS (y : Table J O) : Multiset (DClass D × ℕ × (Fin p → ℝ)) :=
  univ.val.map fun j => (cls D j, nDet D y j, sEff D y j)

def pairsIn (y : Table J O) (τ : DClass D) : Multiset (ℕ × (Fin p → ℝ)) :=
  (univ.filter fun j => cls D j = τ).val.map fun j => (nDet D y j, sEff D y j)

theorem count_keyMS (y : Table J O) (τ : DClass D) (v : ℕ × (Fin p → ℝ)) :
    Multiset.count (τ, v) (keyMS D y) = Multiset.count v (pairsIn D y τ) := by
  rw [keyMS, pairsIn, Multiset.count_map, Multiset.count_map, Finset.filter_val,
    Multiset.filter_filter]
  congr 1
  apply Multiset.filter_congr
  intro j _
  rw [Prod.mk.injEq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩, fun ⟨h2, h1⟩ => ⟨h1.symm, h2⟩⟩

theorem keyMS_eq_iff (y y' : Table J O) :
    keyMS D y = keyMS D y' ↔ ∀ τ, pairsIn D y τ = pairsIn D y' τ := by
  constructor
  · intro h τ
    apply Multiset.ext'
    intro v
    rw [← count_keyMS, ← count_keyMS, h]
  · intro h
    apply Multiset.ext'
    rintro ⟨τ, v⟩
    rw [count_keyMS, count_keyMS, h τ]

def siteFormula (θ : ParamFP q p) (k : J) (n : ℕ) (s : Fin p → ℝ) : ℝ :=
  psi D θ.occ k * Qmiss D θ.occ k * exp (θ.α0 * n + dot θ.α s)
    + (1 - psi D θ.occ k) * Qmiss D θ.fp k * exp (θ.γ0 * n + dot θ.γ s)

theorem siteFormula_congr (θ : ParamFP q p) {j k : J} (h : SameDesign D j k) (n : ℕ)
    (s : Fin p → ℝ) : siteFormula D θ j n s = siteFormula D θ k n s := by
  have hpsi : psi D θ.occ j = psi D θ.occ k := by
    unfold psi
    rw [h.1]
  rw [siteFormula, siteFormula, hpsi, Qmiss_eq_of_map_eq D θ.occ h.2,
    Qmiss_eq_of_map_eq D θ.fp h.2]

theorem likFP_eq_keyMS (θ : ParamFP q p) (y : Table J O) :
    likFP D θ y
      = ((keyMS D y).map fun κ => siteFormula D θ (Quotient.out κ.1) κ.2.1 κ.2.2).prod := by
  rw [keyMS, Multiset.map_map, likFP, Finset.prod_eq_multiset_prod]
  congr 1
  refine Multiset.map_congr rfl fun j _ => ?_
  simp only [Function.comp]
  rw [eq_fp]
  exact (siteFormula_congr D θ
    ((cls_eq_iff D (j := Quotient.out (cls D j)) (k := j)).mp (Quotient.out_eq _)) _ _).symm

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
    Qmiss D (fpRef ζ γ) j = ((expPoly (effLin D γ j)).eval ζ)⁻¹ := by
  rw [Qmiss_eq_inv]
  show ((expPoly (effLin D γ j)).eval (exp (Real.log ζ)))⁻¹ = _
  rw [exp_log hζ]

theorem eval_expPoly_pos {ζ : ℝ} (hζ : 0 < ζ) (γ : Fin p → ℝ) (j : J) :
    0 < (expPoly (effLin D γ j)).eval ζ := by
  have h := Qmiss_pos D (fpRef ζ γ) j
  rw [Qmiss_fpRef D hζ] at h
  exact inv_pos.mp h

theorem siteLikFP_zParam {z : ℝ} (hz : 0 < z) (β : Fin q → ℝ) (ζ : ℝ) (γ : Fin p → ℝ)
    (yy : Table J O) (j : J) :
    siteLikFP D (zParam z β ζ γ) yy j * (1 + z * exp (dot β (D.x j)))
      = z * exp (dot β (D.x j)) * Qmiss D zeroDet j
        + Qmiss D (fpRef ζ γ) j * exp (Real.log ζ * nDet D yy j + dot γ (sEff D yy j)) := by
  have hpsi : psi D (zParam z β ζ γ).occ j
      = z * exp (dot β (D.x j)) / (1 + z * exp (dot β (D.x j))) := by
    show sig (Real.log z + dot β (D.x j)) = _
    rw [sig_eq, exp_add, exp_log hz]
  have hden : 0 < 1 + z * exp (dot β (D.x j)) := by positivity
  have e1 : psi D (zParam z β ζ γ).occ j * (1 + z * exp (dot β (D.x j)))
      = z * exp (dot β (D.x j)) := by
    rw [hpsi]
    exact div_mul_cancel₀ _ hden.ne'
  have e2 : (1 - psi D (zParam z β ζ γ).occ j) * (1 + z * exp (dot β (D.x j))) = 1 := by
    rw [sub_mul, e1]
    ring
  have hQo : Qmiss D (zParam z β ζ γ).occ j = Qmiss D zeroDet j := rfl
  have hQf : Qmiss D (zParam z β ζ γ).fp j = Qmiss D (fpRef ζ γ) j := rfl
  have h0 : (zParam z β ζ γ).α0 = 0 := rfl
  have h1 : (zParam z β ζ γ).α = 0 := rfl
  have h2 : (zParam z β ζ γ).γ0 = Real.log ζ := rfl
  have h3 : (zParam z β ζ γ).γ = γ := rfl
  rw [eq_fp, hQo, hQf, h0, h1, h2, h3, zero_mul, zero_dot, add_zero, exp_zero, mul_one]
  linear_combination Qmiss D zeroDet j * e1
    + Qmiss D (fpRef ζ γ) j * exp (Real.log ζ * nDet D yy j + dot γ (sEff D yy j)) * e2

theorem eval_site_factor {z : ℝ} (hz : 0 < z) (β : Fin q → ℝ) (ζ : ℝ) (γ : Fin p → ℝ)
    (yy : Table J O) (j : J) :
    (C (exp (dot β (D.x j)) * Qmiss D zeroDet j)
        * (X - C (rootVal D β ζ γ (ptOf D yy j)))).eval z
      = siteLikFP D (zParam z β ζ γ) yy j * (1 + z * exp (dot β (D.x j))) := by
  rw [siteLikFP_zParam D hz]
  simp only [eval_mul, eval_C, eval_sub, eval_X, rootVal, ptOf]
  have hξ := exp_pos (dot β (D.x j))
  have hA := Qmiss_pos D (zeroDet : Param q p) j
  field_simp
  ring

theorem log_neg_rootVal (β : Fin q → ℝ) (ζ : ℝ) (γ : Fin p → ℝ) (a : J × ℕ × (Fin p → ℝ)) :
    Real.log (-rootVal D β ζ γ a) = lval D ζ γ a - dot β (D.x a.1) := by
  rw [rootVal, neg_neg, lval,
    Real.log_div (mul_pos (Qmiss_pos D _ a.1) (exp_pos _)).ne'
      (mul_pos (exp_pos _) (Qmiss_pos D _ a.1)).ne',
    Real.log_mul (Qmiss_pos D _ a.1).ne' (exp_pos _).ne',
    Real.log_mul (exp_pos _).ne' (Qmiss_pos D _ a.1).ne', Real.log_exp, Real.log_exp]
  ring

theorem thm2_keys_of_prop (y y' : Table J O) (κ : ℝ)
    (hκ : ∀ θ : ParamFP q p, likFP D θ y' = κ * likFP D θ y) : keyMS D y' = keyMS D y := by

  let Pts : Finset (J × ℕ × (Fin p → ℝ)) := univ.image (ptOf D y) ∪ univ.image (ptOf D y')
  have hPy : ∀ j, ptOf D y j ∈ Pts := fun j =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hPy' : ∀ j, ptOf D y' j ∈ Pts := fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

  obtain ⟨γ, hγ⟩ := exists_injOn_dot (allEff D ∪ Pts.image fun a => a.2.2)
  have hγA : Set.InjOn (dot γ) (allEff D : Set (Fin p → ℝ)) := fun u hu v hv huv =>
    hγ (Finset.mem_union_left _ hu) (Finset.mem_union_left _ hv) huv
  have hγs : ∀ a ∈ Pts, ∀ b ∈ Pts, dot γ a.2.2 = dot γ b.2.2 → a.2.2 = b.2.2 :=
    fun a ha b hb hab => hγ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb)) hab

  have hG : ∀ a ∈ Pts, ∀ b ∈ Pts, D.x a.1 = D.x b.1 → keyOf D a ≠ keyOf D b →
      sepPoly D γ a b ≠ 0 := by
    intro a ha b hb hx hne h0
    rw [sepPoly, sub_eq_zero] at h0
    obtain ⟨hn, hc, hE⟩ := C_mul_X_pow_mul_inj h0
      (mul_pos (exp_pos _) (Qmiss_pos D _ _)).ne' (mul_pos (exp_pos _) (Qmiss_pos D _ _)).ne'
      (expPoly_eval_zero _) (expPoly_eval_zero _)
    have hM : effMS D b.1 = effMS D a.1 := effMS_eq_of_effLin_eq D hγA (expPoly_inj hE)
    have hsd : SameDesign D a.1 b.1 := ⟨hx, hM.symm⟩
    have hAab : Qmiss D zeroDet a.1 = Qmiss D zeroDet b.1 := Qmiss_eq_of_map_eq D _ hsd.2
    rw [hAab] at hc
    have hs := hγs a ha b hb (Real.exp_injective (mul_right_cancel₀ (Qmiss_pos D _ _).ne' hc))
    exact hne (Prod.ext ((cls_eq_iff D).mpr hsd) (Prod.ext hn hs))

  obtain ⟨ζ, hζ, hζne⟩ := exists_pos_eval_ne
    ((Pts ×ˢ Pts).filter fun ab => D.x ab.1.1 = D.x ab.2.1 ∧ keyOf D ab.1 ≠ keyOf D ab.2)
    (fun ab => sepPoly D γ ab.1 ab.2) (by
      intro ab hab
      rw [Finset.mem_filter, Finset.mem_product] at hab
      exact hG ab.1 hab.1.1 ab.2 hab.1.2 hab.2.1 hab.2.2)

  obtain ⟨β, hβ⟩ := exists_dot_ne ((Pts ×ˢ Pts).filter fun ab => D.x ab.1.1 ≠ D.x ab.2.1)
    (fun ab => D.x ab.1.1 - D.x ab.2.1) (fun ab => lval D ζ γ ab.1 - lval D ζ γ ab.2) (by
      intro ab hab
      rw [Finset.mem_filter] at hab
      exact sub_ne_zero.mpr hab.2)

  have hiff : ∀ a ∈ Pts, ∀ b ∈ Pts,
      rootVal D β ζ γ a = rootVal D β ζ γ b ↔ keyOf D a = keyOf D b := by
    intro a ha b hb
    constructor
    · intro hr
      by_cases hx : D.x a.1 = D.x b.1
      · by_contra hk
        apply hζne (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hx, hk⟩)
        show (sepPoly D γ a b).eval ζ = 0
        have hu := hr
        simp only [rootVal, neg_inj] at hu
        rw [hx] at hu
        have hRaE : Qmiss D (fpRef ζ γ) a.1 * (expPoly (effLin D γ a.1)).eval ζ = 1 := by
          rw [Qmiss_fpRef D hζ]
          exact inv_mul_cancel₀ (eval_expPoly_pos D hζ γ a.1).ne'
        have hRbE : Qmiss D (fpRef ζ γ) b.1 * (expPoly (effLin D γ b.1)).eval ζ = 1 := by
          rw [Qmiss_fpRef D hζ]
          exact inv_mul_cancel₀ (eval_expPoly_pos D hζ γ b.1).ne'
        have hpow : ∀ (n : ℕ) (s : Fin p → ℝ),
            exp (Real.log ζ * n + dot γ s) = ζ ^ n * exp (dot γ s) := by
          intro n s
          rw [exp_add, mul_comm (Real.log ζ), Real.exp_natCast_mul, exp_log hζ]
        have hAa := Qmiss_pos D (zeroDet : Param q p) a.1
        have hAb := Qmiss_pos D (zeroDet : Param q p) b.1
        have hξ := exp_pos (dot β (D.x b.1))
        rw [hpow, hpow, div_eq_div_iff (mul_pos hξ hAa).ne' (mul_pos hξ hAb).ne'] at hu
        simp only [sepPoly, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
        apply mul_left_cancel₀ hξ.ne'
        rw [mul_zero]
        linear_combination
          ((expPoly (effLin D γ a.1)).eval ζ * (expPoly (effLin D γ b.1)).eval ζ) * hu
          - (ζ ^ a.2.1 * exp (dot γ a.2.2) * exp (dot β (D.x b.1)) * Qmiss D zeroDet b.1
              * (expPoly (effLin D γ b.1)).eval ζ) * hRaE
          + (ζ ^ b.2.1 * exp (dot γ b.2.2) * exp (dot β (D.x b.1)) * Qmiss D zeroDet a.1
              * (expPoly (effLin D γ a.1)).eval ζ) * hRbE
      · exfalso
        have h1 := hβ (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hx⟩)
        have h2 := log_neg_rootVal D β ζ γ a
        rw [hr, log_neg_rootVal] at h2
        apply h1
        show dot β (D.x a.1 - D.x b.1) = lval D ζ γ a - lval D ζ γ b
        rw [dot_sub]
        linarith
    · intro hk
      simp only [keyOf, Prod.mk.injEq] at hk
      obtain ⟨hcls, hn, hs⟩ := hk
      have hsd := (cls_eq_iff D).mp hcls
      simp only [rootVal]
      rw [hsd.1, Qmiss_eq_of_map_eq D (fpRef ζ γ) hsd.2, Qmiss_eq_of_map_eq D zeroDet hsd.2,
        hn, hs]

  let P : Table J O → ℝ[X] := fun yy =>
    ∏ j, C (exp (dot β (D.x j)) * Qmiss D zeroDet j) * (X - C (rootVal D β ζ γ (ptOf D yy j)))
  have hc0 : ∀ j, exp (dot β (D.x j)) * Qmiss D (zeroDet : Param q p) j ≠ 0 :=
    fun j => (mul_pos (exp_pos _) (Qmiss_pos D _ j)).ne'
  have heval : ∀ yy z, 0 < z →
      (P yy).eval z = likFP D (zParam z β ζ γ) yy * ∏ j, (1 + z * exp (dot β (D.x j))) := by
    intro yy z hz
    rw [likFP, ← Finset.prod_mul_distrib, Polynomial.eval_prod]
    exact Finset.prod_congr rfl fun j _ => eval_site_factor D hz β ζ γ yy j
  have hPeq : P y' = C κ * P y := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono _ (Set.Ioi_infinite (0:ℝ))
    intro z hz
    simp only [Set.mem_setOf_eq, eval_mul, eval_C]
    rw [heval y' z hz, heval y z hz, hκ]
    ring
  have hκ0 : κ ≠ 0 := by
    intro h0
    have h1 := hκ (zParam 1 β ζ γ)
    rw [h0, zero_mul] at h1
    exact (likFP_pos D _ y').ne' h1
  have hroots : ∀ yy, (P yy).roots = univ.val.map fun j => rootVal D β ζ γ (ptOf D yy j) := by
    intro yy
    have h1 : P yy = C (∏ j, exp (dot β (D.x j)) * Qmiss D zeroDet j)
        * ((univ.val.map fun j => rootVal D β ζ γ (ptOf D yy j)).map fun a => X - C a).prod := by
      simp only [P]
      rw [Finset.prod_mul_distrib, map_prod, Multiset.map_map]
      rfl
    rw [h1, Polynomial.roots_C_mul _ (Finset.prod_ne_zero_iff.mpr fun j _ => hc0 j),
      Polynomial.roots_multiset_prod_X_sub_C]
  have hrooteq : (univ.val.map (ptOf D y')).map (rootVal D β ζ γ)
      = (univ.val.map (ptOf D y)).map (rootVal D β ζ γ) := by
    rw [Multiset.map_map, Multiset.map_map]
    have h1 := hroots y'
    rw [hPeq, Polynomial.roots_C_mul _ hκ0, hroots y] at h1
    exact h1.symm

  have hmem : ∀ c ∈ univ.val.map (ptOf D y') + univ.val.map (ptOf D y), c ∈ Pts := by
    intro c hc
    rcases Multiset.mem_add.mp hc with h | h
    · obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp h
      exact hPy' j
    · obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp h
      exact hPy j
  have hkey := map_eq_of_map_eq_of_iff (r := rootVal D β ζ γ) (key := keyOf D)
    (fun a ha b hb => hiff a (hmem a ha) b (hmem b hb)) hrooteq
  rw [Multiset.map_map, Multiset.map_map] at hkey
  exact hkey

theorem thm2_part1 (y y' : Table J O) :
    (∃ κ : ℝ, ∀ θ : ParamFP q p, likFP D θ y' = κ * likFP D θ y) ↔
      ∀ τ : DClass D,
        (univ.filter fun j => cls D j = τ).val.map (fun j => (nDet D y j, sEff D y j))
          = (univ.filter fun j => cls D j = τ).val.map (fun j => (nDet D y' j, sEff D y' j)) := by
  constructor
  · rintro ⟨κ, hκ⟩ τ
    exact (keyMS_eq_iff D y y').mp (thm2_keys_of_prop D y y' κ hκ).symm τ
  · intro h
    have hk : keyMS D y = keyMS D y' := (keyMS_eq_iff D y y').mpr h
    exact ⟨1, fun θ => by rw [one_mul, likFP_eq_keyMS, likFP_eq_keyMS, hk]⟩

end Occupancy
