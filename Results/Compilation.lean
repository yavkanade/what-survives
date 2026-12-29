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
        costHabit H p l_B eps_approx k_hab < costCoast H p l_S) := by
  have hHp : 0 < H * p := mul_pos hH hp
  refine ⟨?_, ?_, ?_⟩
  · intro h_mis
    unfold costCoast costHesitate costHabit
    have h1 : H * p * (l_S - l_B) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hHp) h_mis
    have h2 : 0 ≤ H * p * c_B := by positivity
    have h3 : 0 ≤ H * p * eps_approx := by positivity
    constructor <;> linarith
  · unfold costCoast costHesitate costHabit
    constructor
    · constructor <;> intro h <;> linarith
    · constructor <;> intro h <;> linarith
  · intro h_hab
    rcases h_hab with ⟨_, h_vs_hes, h_vs_coast⟩
    unfold costCoast costHesitate costHabit
    constructor <;> linarith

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
       (mu / 2) * (r - r1) ^ 2) := by
  have hd_ne : delta ≠ 0 := ne_of_gt hdelta
  have hmu_ne : mu ≠ 0 := ne_of_gt hmu
  constructor
  · constructor
    · intro h
      have h_div : k_hab / delta < T - t := by
        have h_diff : T - t - k_hab / delta = ((T - t) * delta - k_hab) / delta := by
          field_simp [hd_ne]
        have h_pos : 0 < ((T - t) * delta - k_hab) / delta :=
          div_pos (by linarith) hdelta
        linarith
      linarith
    · intro h
      have h_sub : 0 < T - t - k_hab / delta := by linarith
      have h_mul : 0 < (T - t - k_hab / delta) * delta := mul_pos h_sub hdelta
      have h_eq : (T - t - k_hab / delta) * delta = (T - t) * delta - k_hab := by
        field_simp [hd_ne]
      linarith
  · dsimp
    have hHmu : 0 < H / mu := div_pos hH hmu
    have hr3 : 0 < (H / mu) * d3 := mul_pos hHmu hd.1
    have hr32 : (H / mu) * d3 < (H / mu) * d2 := by
      have hd32 : 0 < d2 - d3 := by linarith [hd.2.1]
      have hp32 : 0 < (H / mu) * (d2 - d3) := mul_pos hHmu hd32
      linarith
    have hr21 : (H / mu) * d2 < (H / mu) * d1 := by
      have hd21 : 0 < d1 - d2 := by linarith [hd.2.2]
      have hp21 : 0 < (H / mu) * (d1 - d2) := mul_pos hHmu hd21
      linarith
    have h_opt : (H * d1 * ((H / mu) * d1) - (mu / 2) * ((H / mu) * d1) ^ 2) -
        (H * d1 * r - (mu / 2) * r ^ 2) = (mu / 2) * (r - (H / mu) * d1) ^ 2 := by
      field_simp [hmu_ne]
      ring
    exact ⟨hr3, hr32, hr21, h_opt⟩

def stageSynergyUtility (r_prev r_next : ℝ) : ℝ :=
  r_next * (1 - r_next) + (1 - r_prev) * r_next

theorem thm_d3_strategic_substitutes_derives_dyadic_recoil
    (r_prev r_next : ℝ) :
    let r_opt := 1 - (1 / 2 : ℝ) * r_prev
    stageSynergyUtility r_prev r_opt - stageSynergyUtility r_prev r_next =
      (r_next - r_opt) ^ 2 ∧
    stageSynergyUtility r_prev r_next ≤ stageSynergyUtility r_prev r_opt := by
  intro r_opt
  have h_id : stageSynergyUtility r_prev r_opt - stageSynergyUtility r_prev r_next =
      (r_next - r_opt) ^ 2 := by
    dsimp [stageSynergyUtility, r_opt]
    ring
  refine ⟨h_id, ?_⟩
  have h_nn : 0 ≤ (r_next - r_opt) ^ 2 := sq_nonneg _
  linarith

theorem thm_d4_bidirectional_grounding_geometric_decay
    (b0 eta : ℝ) (t : ℕ) (heta0 : 0 < eta) (heta1 : eta < 1) (hb : b0 ≠ 0) :
    (((1 - eta) * b0) ^ 2 < b0 ^ 2) ∧
    (((1 - eta) ^ t * b0) ^ 2 = ((1 - eta) ^ (2 * t)) * (b0 ^ 2)) := by
  constructor
  · have h_1m_pos : 0 < 1 - eta := by linarith
    have h_diff : b0 ^ 2 - ((1 - eta) * b0) ^ 2 = eta * (2 - eta) * (b0 ^ 2) := by ring
    have hb2 : 0 < b0 ^ 2 := sq_pos_of_ne_zero hb
    have h2e : 0 < 2 - eta := by linarith
    have h_rhs : 0 < eta * (2 - eta) * (b0 ^ 2) := by positivity
    linarith
  · rw [mul_pow, ← pow_mul, mul_comm t 2]

end AmortizedDevelopmentalCompilation
