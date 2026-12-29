import Mathlib.Tactic

namespace AmortizedDevelopmentalCompilation

noncomputable def costCoast (H p l_S : ℝ) : ℝ :=
  H * p * l_S

noncomputable def costHesitate (H p l_B c_B k_trig : ℝ) : ℝ :=
  k_trig + H * p * (l_B + c_B)

noncomputable def costHabit (H p l_B eps_approx k_hab : ℝ) : ℝ :=
  k_hab + H * p * (l_B + eps_approx)

theorem thm_d1_three_regime_habit_hesitation_coast
    (H p l_S l_B c_B eps_approx k_trig k_hab : ℝ)
    (hH : 0 < H) (hp : 0 < p)
    (hcB : 0 ≤ c_B) (heps : 0 ≤ eps_approx)
    (hktrig : 0 < k_trig) (hkhab : k_trig < k_hab) :
    (l_S - l_B ≤ 0 →
      costCoast H p l_S < costHesitate H p l_B c_B k_trig ∧
      costCoast H p l_S < costHabit H p l_B eps_approx k_hab) ∧
    ((costHesitate H p l_B c_B k_trig < costCoast H p l_S ↔
        k_trig < H * p * (l_S - l_B - c_B)) ∧
     (costHesitate H p l_B c_B k_trig < costHabit H p l_B eps_approx k_hab ↔
        0 < (k_hab - k_trig) + H * p * (eps_approx - c_B))) ∧
    ((eps_approx < c_B ∧
      k_hab - k_trig < H * p * (c_B - eps_approx) ∧
      k_hab < H * p * (l_S - l_B - eps_approx)) →
        costHabit H p l_B eps_approx k_hab < costHesitate H p l_B c_B k_trig ∧
        costHabit H p l_B eps_approx k_hab < costCoast H p l_S) := by sorry

theorem thm_d2_endogenous_critical_period_and_back_to_front
    (T t k_hab delta H mu d1 d2 d3 r : ℝ)
    (hdelta : 0 < delta) (hH : 0 < H) (hmu : 0 < mu)
    (hd : 0 < d3 ∧ d3 < d2 ∧ d2 < d1) :
    (k_hab < (T - t) * delta ↔ t < T - k_hab / delta) ∧
    (let r1 := (H / mu) * d1
     let r2 := (H / mu) * d2
     let r3 := (H / mu) * d3
     0 < r3 ∧ r3 < r2 ∧ r2 < r1 ∧
     (H * d1 * r1 - (mu / 2) * r1 ^ 2) - (H * d1 * r - (mu / 2) * r ^ 2) =
       (mu / 2) * (r - r1) ^ 2) := by sorry

def stageSynergyUtility (r_prev r_next : ℝ) : ℝ :=
  r_next * (1 - r_next) + (1 - r_prev) * r_next

theorem thm_d3_strategic_substitutes_derives_dyadic_recoil
    (r_prev r_next : ℝ) :
    let r_opt := 1 - (1 / 2 : ℝ) * r_prev
    stageSynergyUtility r_prev r_opt - stageSynergyUtility r_prev r_next =
      (r_next - r_opt) ^ 2 ∧
    stageSynergyUtility r_prev r_next ≤ stageSynergyUtility r_prev r_opt := by sorry

theorem thm_d4_bidirectional_grounding_geometric_decay
    (b0 eta : ℝ) (t : ℕ) (heta0 : 0 < eta) (heta1 : eta < 1) (hb : b0 ≠ 0) :
    (((1 - eta) * b0) ^ 2 < b0 ^ 2) ∧
    (((1 - eta) ^ t * b0) ^ 2 = ((1 - eta) ^ (2 * t)) * (b0 ^ 2)) := by sorry

end AmortizedDevelopmentalCompilation
