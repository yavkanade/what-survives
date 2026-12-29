import Mathlib

open Finset Real

noncomputable section

namespace Occupancy

open Classical

def sig (v : ℝ) : ℝ := 1 / (1 + exp (-v))

theorem sig_eq (v : ℝ) : sig v = exp v / (1 + exp v) := by
  unfold sig
  have he : exp v * exp (-v) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination -he

theorem one_sub_sig (v : ℝ) : 1 - sig v = 1 / (1 + exp v) := by
  rw [sig_eq]
  have h : (1 + exp v) ≠ 0 := by positivity
  field_simp
  ring

theorem sig_pos (v : ℝ) : 0 < sig v := by rw [sig_eq]; positivity

theorem one_sub_sig_pos (v : ℝ) : 0 < 1 - sig v := by rw [one_sub_sig]; positivity

theorem sig_lt_one (v : ℝ) : sig v < 1 := by linarith [one_sub_sig_pos v]

theorem sig_eq_mul_exp (v : ℝ) : sig v = (1 - sig v) * exp v := by
  rw [one_sub_sig, sig_eq]; ring

theorem sig_add_log (v Q : ℝ) (hQ : 0 < Q) :
    sig (v + Real.log Q) = sig v * Q / (1 - sig v + sig v * Q) := by
  rw [one_sub_sig, sig_eq, sig_eq, exp_add, exp_log hQ]
  have h1 : 0 < exp v := exp_pos v
  have h2 : (0:ℝ) < 1 + exp v := by positivity
  have h3 : (0:ℝ) < 1 + exp v * Q := by positivity
  field_simp

def dot {m : ℕ} (a b : Fin m → ℝ) : ℝ := ∑ k, a k * b k

theorem dot_add {m : ℕ} (a b c : Fin m → ℝ) : dot a (b + c) = dot a b + dot a c := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dot_sub {m : ℕ} (a b c : Fin m → ℝ) : dot a (b - c) = dot a b - dot a c := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem dot_zero {m : ℕ} (a : Fin m → ℝ) : dot a 0 = 0 := by simp [dot]

theorem zero_dot {m : ℕ} (a : Fin m → ℝ) : dot 0 a = 0 := by simp [dot]

theorem dot_comm {m : ℕ} (a b : Fin m → ℝ) : dot a b = dot b a := by
  simp only [dot, mul_comm]

theorem dot_sum {m : ℕ} {ι : Type*} (s : Finset ι) (a : Fin m → ℝ) (v : ι → Fin m → ℝ) :
    dot a (∑ i ∈ s, v i) = ∑ i ∈ s, dot a (v i) := by
  simp only [dot, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem dot_smul {m : ℕ} (a : Fin m → ℝ) (c : ℝ) (v : Fin m → ℝ) :
    dot a (c • v) = c * dot a v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem dot_single {m : ℕ} (k : Fin m) (v : Fin m → ℝ) : dot (Pi.single k 1) v = v k := by
  simp [dot, Pi.single_apply]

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

theorem psi_def (θ : Param q p) (j : J) : sig (θ.β0 + dot θ.β (D.x j)) = psi D θ j := rfl

theorem psi_pos (θ : Param q p) (j : J) : 0 < psi D θ j := sig_pos _

theorem psi_lt_one (θ : Param q p) (j : J) : psi D θ j < 1 := sig_lt_one _

theorem Qmiss_pos (θ : Param q p) (j : J) : 0 < Qmiss D θ j :=
  Finset.prod_pos fun _ _ => one_sub_sig_pos _

theorem nDet_eq (y : Table J O) (j : J) : (nDet D y j : ℝ) = ∑ t ∈ D.T j, ind (y j t) := by
  rw [nDet, Finset.card_filter]
  push_cast
  rfl

theorem not_Hdet_iff (y : Table J O) (j : J) : ¬ Hdet D y j ↔ ∀ t ∈ D.T j, y j t = false := by
  simp [Hdet]

theorem nDet_of_not_Hdet {y : Table J O} {j : J} (h : ¬ Hdet D y j) : nDet D y j = 0 := by
  rw [nDet, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht
  simp [(not_Hdet_iff D y j).mp h t ht]

theorem sEff_of_not_Hdet {y : Table J O} {j : J} (h : ¬ Hdet D y j) : sEff D y j = 0 := by
  rw [sEff]
  apply Finset.sum_eq_zero
  intro t ht
  simp [(not_Hdet_iff D y j).mp h t ht, ind]

theorem Hdet_iff_one_le (y : Table J O) (j : J) : Hdet D y j ↔ 1 ≤ (nDet D y j : ℝ) := by
  rw [Nat.one_le_cast, Nat.one_le_iff_ne_zero, Ne, nDet, Finset.card_eq_zero,
    ← Finset.not_nonempty_iff_eq_empty, not_not, Finset.filter_nonempty_iff]
  rfl

theorem prod_sig_eq (y : Table J O) (j : J) (a0 : ℝ) (a : Fin p → ℝ) :
    (∏ t ∈ D.T j, if y j t then sig (a0 + dot a (D.w j t)) else 1 - sig (a0 + dot a (D.w j t)))
      = (∏ t ∈ D.T j, (1 - sig (a0 + dot a (D.w j t))))
          * exp (a0 * nDet D y j + dot a (sEff D y j)) := by
  have hfac : ∀ t, (if y j t then sig (a0 + dot a (D.w j t)) else 1 - sig (a0 + dot a (D.w j t)))
      = (1 - sig (a0 + dot a (D.w j t))) * exp (ind (y j t) * (a0 + dot a (D.w j t))) := by
    intro t
    cases y j t
    · simp [ind]
    · simp only [ind, if_true, one_mul]
      exact sig_eq_mul_exp _
  rw [Finset.prod_congr rfl fun t _ => hfac t, Finset.prod_mul_distrib, ← Real.exp_sum]
  congr 2
  rw [nDet_eq, sEff, dot_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [dot_smul]
  ring

theorem histProb_eq (θ : Param q p) (y : Table J O) (j : J) :
    histProb D θ y j = Qmiss D θ j * exp (θ.α0 * nDet D y j + dot θ.α (sEff D y j)) :=
  prod_sig_eq D y j θ.α0 θ.α

theorem siteLik_of_Hdet (θ : Param q p) {y : Table J O} {j : J} (h : Hdet D y j) :
    siteLik D θ y j
      = psi D θ j * Qmiss D θ j * exp (θ.α0 * nDet D y j + dot θ.α (sEff D y j)) := by
  rw [siteLik, if_pos h, histProb_eq]; ring

theorem siteLik_of_not_Hdet (θ : Param q p) {y : Table J O} {j : J} (h : ¬ Hdet D y j) :
    siteLik D θ y j = 1 - psi D θ j + psi D θ j * Qmiss D θ j := by
  rw [siteLik, if_neg h, histProb_eq, nDet_of_not_Hdet D h, sEff_of_not_Hdet D h]
  simp [dot_zero]
  ring

theorem siteLik_pos (θ : Param q p) (y : Table J O) (j : J) : 0 < siteLik D θ y j := by
  have h1 := psi_pos D θ j
  have h2 := psi_lt_one D θ j
  have h3 := Qmiss_pos D θ j
  by_cases h : Hdet D y j
  · rw [siteLik_of_Hdet D θ h]; positivity
  · rw [siteLik_of_not_Hdet D θ h]; nlinarith

theorem lik_pos (θ : Param q p) (y : Table J O) : 0 < lik D θ y :=
  Finset.prod_pos fun j _ => siteLik_pos D θ y j

theorem log_siteLik (θ : Param q p) (y : Table J O) (j : J) :
    Real.log (siteLik D θ y j)
      = Real.log (1 - psi D θ j + psi D θ j * Qmiss D θ j)
        + HInd D y j * Real.log (sig (θ.β0 + dot θ.β (D.x j) + Real.log (Qmiss D θ j)))
        + (θ.α0 * nDet D y j + dot θ.α (sEff D y j)) := by
  have hψ := psi_pos D θ j
  have hψ1 := psi_lt_one D θ j
  have hQ := Qmiss_pos D θ j
  have hden : 0 < 1 - psi D θ j + psi D θ j * Qmiss D θ j := by nlinarith
  by_cases h : Hdet D y j
  · rw [siteLik_of_Hdet D θ h, HInd, if_pos h, one_mul, sig_add_log _ _ hQ, psi_def,
      Real.log_div (by positivity) hden.ne', Real.log_mul (by positivity) (exp_pos _).ne',
      Real.log_exp]
    ring
  · rw [siteLik_of_not_Hdet D θ h, HInd, if_neg h, nDet_of_not_Hdet D h,
      sEff_of_not_Hdet D h]
    simp [dot_zero]

theorem thm1_loglik_decomp (θ : Param q p) (y : Table J O) :
    Real.log (lik D θ y)
      = ∑ j, Real.log (1 - psi D θ j + psi D θ j * Qmiss D θ j)
        + ∑ j, HInd D y j * Real.log (sig (θ.β0 + dot θ.β (D.x j) + Real.log (Qmiss D θ j)))
        + θ.α0 * ∑ j, (nDet D y j : ℝ) + dot θ.α (∑ j, sEff D y j) := by
  rw [lik, Real.log_prod fun j _ => (siteLik_pos D θ y j).ne']
  simp only [log_siteLik, Finset.sum_add_distrib, Finset.mul_sum, dot_sum]
  ring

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

theorem cls_eq_iff {j k : J} : cls D j = cls D k ↔ SameDesign D j k :=
  Quotient.eq (r := designSetoid D)

theorem Qmiss_eq_of_map_eq (θ : Param q p) {j k : J}
    (h : (D.T j).val.map (D.w j) = (D.T k).val.map (D.w k)) : Qmiss D θ j = Qmiss D θ k := by
  have key : ∀ i, Qmiss D θ i = (((D.T i).val.map (D.w i)).map
      fun v => 1 - sig (θ.α0 + dot θ.α v)).prod := by
    intro i
    rw [Qmiss, Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  rw [key j, key k, h]

theorem sum_mul_of_class_sums (a b g : J → ℝ) (hg : ∀ j k, SameDesign D j k → g j = g k)
    (hab : ∀ τ : DClass D, ∑ j ∈ univ.filter (fun j => cls D j = τ), a j
                        = ∑ j ∈ univ.filter (fun j => cls D j = τ), b j) :
    ∑ j, a j * g j = ∑ j, b j * g j := by
  rw [← Finset.sum_fiberwise univ (cls D) (fun j => a j * g j),
    ← Finset.sum_fiberwise univ (cls D) (fun j => b j * g j)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  obtain ⟨k, hk⟩ := Quotient.exists_rep τ
  have hk' : cls D k = τ := hk
  subst hk'
  have hgk : ∀ j ∈ univ.filter (fun j => cls D j = cls D k), g j = g k := fun j hj =>
    hg j k ((cls_eq_iff D).mp (Finset.mem_filter.mp hj).2)
  calc ∑ j ∈ univ.filter (fun j => cls D j = cls D k), a j * g j
      = ∑ j ∈ univ.filter (fun j => cls D j = cls D k), a j * g k :=
        Finset.sum_congr rfl fun j hj => by rw [hgk j hj]
    _ = (∑ j ∈ univ.filter (fun j => cls D j = cls D k), a j) * g k := by rw [Finset.sum_mul]
    _ = (∑ j ∈ univ.filter (fun j => cls D j = cls D k), b j) * g k := by rw [hab]
    _ = ∑ j ∈ univ.filter (fun j => cls D j = cls D k), b j * g k := by rw [Finset.sum_mul]
    _ = ∑ j ∈ univ.filter (fun j => cls D j = cls D k), b j * g j :=
        Finset.sum_congr rfl fun j hj => by rw [hgk j hj]

theorem thm1_part1_suff (y y' : Table J O)
    (hH : ∀ τ : DClass D, ∑ j ∈ univ.filter (fun j => cls D j = τ), HInd D y j
                        = ∑ j ∈ univ.filter (fun j => cls D j = τ), HInd D y' j)
    (hn : ∑ j, (nDet D y j : ℝ) = ∑ j, (nDet D y' j : ℝ))
    (hs : ∑ j, sEff D y j = ∑ j, sEff D y' j) (θ : Param q p) :
    lik D θ y' = lik D θ y := by
  have hg : ∀ j k, SameDesign D j k →
      Real.log (sig (θ.β0 + dot θ.β (D.x j) + Real.log (Qmiss D θ j)))
        = Real.log (sig (θ.β0 + dot θ.β (D.x k) + Real.log (Qmiss D θ k))) := by
    intro j k hjk
    rw [hjk.1, Qmiss_eq_of_map_eq D θ hjk.2]
  have hmid := sum_mul_of_class_sums D (HInd D y) (HInd D y') _ hg hH
  have hlog : Real.log (lik D θ y') = Real.log (lik D θ y) := by
    rw [thm1_loglik_decomp, thm1_loglik_decomp, hmid, hn, hs]
  exact Real.log_injOn_pos (Set.mem_Ioi.mpr (lik_pos D θ y'))
    (Set.mem_Ioi.mpr (lik_pos D θ y)) hlog

def jointSite (θ : Param q p) (y : Table J O) (j : J) (z : Bool) : ℝ :=
  if z then psi D θ j * histProb D θ y j
  else (1 - psi D θ j) * (if Hdet D y j then 0 else 1)

def joint (θ : Param q p) (y : Table J O) (Z : J → Bool) : ℝ := ∏ j, jointSite D θ y j (Z j)

theorem siteLik_eq_sum (θ : Param q p) (y : Table J O) (j : J) :
    siteLik D θ y j = jointSite D θ y j true + jointSite D θ y j false := by
  simp [siteLik, jointSite]

theorem jointSite_ratio (θ : Param q p) {y y' : Table J O} {j : J}
    (hH : Hdet D y j ↔ Hdet D y' j) (z : Bool) :
    jointSite D θ y' j z = jointSite D θ y j z
      * exp (θ.α0 * ((nDet D y' j : ℝ) - nDet D y j) + dot θ.α (sEff D y' j - sEff D y j)) := by
  cases z
  · by_cases h : Hdet D y j
    · simp [jointSite, h, hH.mp h]
    · have h' : ¬ Hdet D y' j := fun h' => h (hH.mpr h')
      simp [jointSite, h, h', nDet_of_not_Hdet D h, nDet_of_not_Hdet D h',
        sEff_of_not_Hdet D h, sEff_of_not_Hdet D h', dot_zero]
  · simp only [jointSite, if_true, histProb_eq, dot_sub]
    rw [mul_assoc, mul_assoc, ← exp_add]
    congr 3
    ring

theorem joint_all_true (θ : Param q p) (y : Table J O) :
    joint D θ y (fun _ => true)
      = (∏ j, psi D θ j * Qmiss D θ j)
        * exp (θ.α0 * ∑ j, (nDet D y j : ℝ) + dot θ.α (∑ j, sEff D y j)) := by
  simp only [joint, jointSite, if_true, histProb_eq]
  rw [Finset.mul_sum, dot_sum, ← Finset.sum_add_distrib, Real.exp_sum,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by ring

theorem joint_all_true_pos (θ : Param q p) (y : Table J O) :
    0 < joint D θ y (fun _ => true) := by
  rw [joint_all_true]
  have : 0 < ∏ j, psi D θ j * Qmiss D θ j :=
    Finset.prod_pos fun j _ => mul_pos (psi_pos D θ j) (Qmiss_pos D θ j)
  positivity

def detParam (a0 : ℝ) (a : Fin p → ℝ) : Param q p := ⟨0, 0, a0, a⟩

@[simp] theorem detParam_α0 (a0 : ℝ) (a : Fin p → ℝ) : (detParam a0 a : Param q p).α0 = a0 := rfl

@[simp] theorem detParam_α (a0 : ℝ) (a : Fin p → ℝ) : (detParam a0 a : Param q p).α = a := rfl

theorem lin_const_zero {d : ℝ} {w : Fin p → ℝ} {c : ℝ}
    (h : ∀ (a0 : ℝ) (a : Fin p → ℝ), a0 * d + dot a w = c) : d = 0 ∧ w = 0 := by
  have hc : c = 0 := by simpa [zero_dot] using (h 0 0).symm
  refine ⟨?_, ?_⟩
  · simpa [zero_dot, hc] using h 1 0
  · funext k
    simpa [dot_single, hc] using h 0 (Pi.single k 1)

theorem thm1_part2 (y y' : Table J O) :
    (∃ κ : ℝ, ∀ (θ : Param q p) (Z : J → Bool), joint D θ y' Z = κ * joint D θ y Z) ↔
      ((∀ j, Hdet D y j ↔ Hdet D y' j) ∧ ∑ j, (nDet D y j : ℝ) = ∑ j, (nDet D y' j : ℝ) ∧
        ∑ j, sEff D y j = ∑ j, sEff D y' j) := by
  constructor
  · rintro ⟨κ, hκ⟩

    have hκpos : 0 < κ := by
      have h1 := hκ (detParam 0 0) (fun _ => true)
      have h2 := joint_all_true_pos D (detParam 0 0) y
      have h3 := joint_all_true_pos D (detParam 0 0) y'
      by_contra hneg
      push_neg at hneg
      nlinarith
    have hHeq : ∀ j, Hdet D y j ↔ Hdet D y' j := by
      intro j
      by_contra hne
      set Z : J → Bool := Function.update (fun _ => true) j false with hZ
      have hsplit : ∀ yy : Table J O, joint D (detParam 0 0) yy Z
          = jointSite D (detParam 0 0) yy j false
            * ∏ k ∈ univ.erase j, jointSite D (detParam 0 0) yy k true := by
        intro yy
        rw [joint, ← Finset.mul_prod_erase univ _ (Finset.mem_univ j)]
        congr 1
        · simp [hZ]
        · refine Finset.prod_congr rfl fun k hk => ?_
          simp [hZ, Finset.ne_of_mem_erase hk]
      have hrest : ∀ yy : Table J O,
          0 < ∏ k ∈ univ.erase j, jointSite D (detParam 0 0) yy k true := by
        intro yy
        refine Finset.prod_pos fun k _ => ?_
        simp only [jointSite, if_true, histProb_eq]
        have := psi_pos D (detParam 0 0) k
        have := Qmiss_pos D (detParam 0 0) k
        positivity
      have hpsi1 : 0 < 1 - psi D (detParam 0 0) j := by linarith [psi_lt_one D (detParam 0 0) j]
      have hfalse : ∀ yy : Table J O, jointSite D (detParam 0 0) yy j false
          = (1 - psi D (detParam 0 0) j) * (if Hdet D yy j then 0 else 1) := fun yy => by
        simp [jointSite]
      have hZκ := hκ (detParam 0 0) Z
      rw [hsplit, hsplit, hfalse, hfalse] at hZκ
      by_cases hy : Hdet D y j
      · have hy' : ¬ Hdet D y' j := fun h' => hne ⟨fun _ => h', fun _ => hy⟩
        rw [if_pos hy, if_neg hy', mul_zero, zero_mul, mul_zero] at hZκ
        have hpos : 0 < (1 - psi D (detParam 0 0) j) * 1
            * ∏ k ∈ univ.erase j, jointSite D (detParam 0 0) y' k true :=
          mul_pos (mul_pos hpsi1 one_pos) (hrest y')
        linarith
      · have hy' : Hdet D y' j := by
          by_contra h'
          exact hne ⟨fun h => absurd h hy, fun h => absurd h h'⟩
        rw [if_neg hy, if_pos hy', mul_zero, zero_mul] at hZκ
        have hpos : 0 < κ * ((1 - psi D (detParam 0 0) j) * 1
            * ∏ k ∈ univ.erase j, jointSite D (detParam 0 0) y k true) :=
          mul_pos hκpos (mul_pos (mul_pos hpsi1 one_pos) (hrest y))
        linarith

    have hexp : ∀ (a0 : ℝ) (a : Fin p → ℝ),
        a0 * (∑ j, (nDet D y' j : ℝ) - ∑ j, (nDet D y j : ℝ))
          + dot a (∑ j, sEff D y' j - ∑ j, sEff D y j) = Real.log κ := by
      intro a0 a
      have h1 := hκ (detParam a0 a) (fun _ => true)
      rw [joint_all_true, joint_all_true, detParam_α0, detParam_α] at h1
      have hP : 0 < ∏ j, psi D (detParam a0 a) j * Qmiss D (detParam a0 a) j :=
        Finset.prod_pos fun j _ => mul_pos (psi_pos D _ j) (Qmiss_pos D _ j)
      have h2 : exp (a0 * ∑ j, (nDet D y' j : ℝ) + dot a (∑ j, sEff D y' j))
          = κ * exp (a0 * ∑ j, (nDet D y j : ℝ) + dot a (∑ j, sEff D y j)) := by
        apply mul_left_cancel₀ hP.ne'
        rw [h1]
        ring
      rw [dot_sub, mul_sub]
      have h3 := congrArg Real.log h2
      rw [Real.log_exp, Real.log_mul hκpos.ne' (exp_pos _).ne', Real.log_exp] at h3
      linarith
    obtain ⟨hD, hW⟩ := lin_const_zero hexp
    exact ⟨hHeq, (sub_eq_zero.mp hD).symm, (sub_eq_zero.mp hW).symm⟩
  · rintro ⟨hH, hn, hs⟩
    refine ⟨1, fun θ Z => ?_⟩
    rw [one_mul, joint, joint, Finset.prod_congr rfl fun j _ => jointSite_ratio D θ (hH j) (Z j),
      Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← dot_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hn, hs, sub_self, sub_self,
      mul_zero, dot_zero, add_zero, exp_zero, mul_one]

def corrected (ym ye : Table J O) (u : J → O → Bool) : Table J O :=
  fun j t => if u j t then ye j t else ym j t

def delta (ym ye : Table J O) (j : J) (t : O) : ℝ := ind (ye j t) - ind (ym j t)

theorem ind_corrected (ym ye : Table J O) (u : J → O → Bool) (j : J) (t : O) :
    ind (corrected ym ye u j t) = ind (ym j t) + ind (u j t) * delta ym ye j t := by
  unfold corrected delta
  cases u j t <;> simp [ind]

theorem nDet_corrected (ym ye : Table J O) (u : J → O → Bool) (j : J) :
    (nDet D (corrected ym ye u) j : ℝ)
      = ∑ t ∈ D.T j, (ind (ym j t) + ind (u j t) * delta ym ye j t) := by
  rw [nDet_eq]
  exact Finset.sum_congr rfl fun t _ => ind_corrected ym ye u j t

theorem sEff_corrected (ym ye : Table J O) (u : J → O → Bool) (j : J) :
    sEff D (corrected ym ye u) j
      = sEff D ym j + ∑ t ∈ D.T j, (ind (u j t) * delta ym ye j t) • D.w j t := by
  rw [sEff, sEff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [ind_corrected, add_smul]

theorem cor1 (ym ye : Table J O) (u : J → O → Bool) :
    (∃ κ : ℝ, ∀ (θ : Param q p) (Z : J → Bool),
        joint D θ (corrected ym ye u) Z = κ * joint D θ ym Z) ↔
      ((∀ j, Hdet D ym j → 1 ≤ ∑ t ∈ D.T j, (ind (ym j t) + ind (u j t) * delta ym ye j t)) ∧
       (∀ j, ¬ Hdet D ym j → ∀ t ∈ D.T j, ye j t ≠ ym j t → u j t = false) ∧
       ∑ j, ∑ t ∈ D.T j, ind (u j t) * delta ym ye j t = 0 ∧
       ∑ j, ∑ t ∈ D.T j, (ind (u j t) * delta ym ye j t) • D.w j t = 0) := by
  rw [thm1_part2]
  have hn : ∀ j, (nDet D (corrected ym ye u) j : ℝ)
      = nDet D ym j + ∑ t ∈ D.T j, ind (u j t) * delta ym ye j t := by
    intro j
    rw [nDet_corrected, Finset.sum_add_distrib, nDet_eq]
  have hHiff : ∀ j, (Hdet D ym j ↔ Hdet D (corrected ym ye u) j) ↔
      ((Hdet D ym j → 1 ≤ ∑ t ∈ D.T j, (ind (ym j t) + ind (u j t) * delta ym ye j t)) ∧
       (¬ Hdet D ym j → ∀ t ∈ D.T j, ye j t ≠ ym j t → u j t = false)) := by
    intro j
    by_cases hm : Hdet D ym j
    · have : Hdet D (corrected ym ye u) j ↔
          1 ≤ ∑ t ∈ D.T j, (ind (ym j t) + ind (u j t) * delta ym ye j t) := by
        rw [Hdet_iff_one_le, nDet_corrected]
      simp only [hm, true_iff, not_true_eq_false, false_imp_iff, and_true, forall_const]
      exact this
    · have hz := (not_Hdet_iff D ym j).mp hm
      simp only [hm, false_iff, not_false_eq_true, forall_const, false_imp_iff, true_and]
      constructor
      · intro hc t ht hne
        by_contra hu
        have hu' : u j t = true := by simpa using hu
        apply hc
        refine ⟨t, ht, ?_⟩
        have hym := hz t ht
        rw [hym] at hne
        simp only [corrected, hu', if_true]
        simpa using hne
      · rintro hall ⟨t, ht, hct⟩
        have hym := hz t ht
        by_cases hu : u j t = true
        · have hne : ye j t ≠ ym j t := by
            simp only [corrected, hu, if_true] at hct
            rw [hct, hym]; simp
          have := hall t ht hne
          rw [hu] at this
          exact absurd this (by simp)
        · simp only [corrected, hu, Bool.false_eq_true, if_false] at hct
          rw [hym] at hct
          exact absurd hct (by simp)
  constructor
  · rintro ⟨hH, hD, hW⟩
    refine ⟨fun j => ((hHiff j).mp (hH j)).1, fun j => ((hHiff j).mp (hH j)).2, ?_, ?_⟩
    · have := hD
      simp only [hn, Finset.sum_add_distrib] at this
      linarith
    · have := hW
      simp only [sEff_corrected, Finset.sum_add_distrib] at this
      have h2 := congrArg (fun v => v - ∑ j, sEff D ym j) this
      simp only [add_sub_cancel_left, sub_self] at h2
      exact h2.symm
  · rintro ⟨h1, h2, hD, hW⟩
    refine ⟨fun j => (hHiff j).mpr ⟨h1 j, h2 j⟩, ?_, ?_⟩
    · simp only [hn, Finset.sum_add_distrib, hD, add_zero]
    · simp only [sEff_corrected, Finset.sum_add_distrib, hW, add_zero]

end Occupancy
