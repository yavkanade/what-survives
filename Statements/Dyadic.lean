namespace CoreDyadicProofs

def pow2 : Nat → Int
  | 0 => 1
  | k + 1 => 2 * pow2 k

def recoilNum : Nat → Int
  | 0 => 1
  | k + 1 => pow2 (k + 1) - recoilNum k

def altSign : Nat → Int
  | 0 => 1
  | k + 1 => - altSign k

theorem recoil_num_closed_form :
    ∀ L : Nat, 3 * recoilNum L = 2 * pow2 L + altSign L := by sorry

theorem alt_sign_pm_one : ∀ L : Nat, altSign L = 1 ∨ altSign L = -1 := by sorry

theorem recoil_residual_sq_one (L : Nat) :
    (3 * recoilNum L - 2 * pow2 L) * (3 * recoilNum L - 2 * pow2 L) = 1 := by sorry

theorem recoil_exact_first_four_levels :
    recoilNum 1 = 1 ∧
    recoilNum 2 = 3 ∧
    recoilNum 3 = 5 ∧
    recoilNum 4 = 11 := by sorry

def scaledLoss (gammaPer1000A : Nat) (L : Nat) : Nat :=
  1000 * (4 ^ (6 - L)) + gammaPer1000A * 4096 * L

theorem optimal_depth_band_2_to_4 :
    (scaledLoss 50 2 < scaledLoss 50 1 ∧ scaledLoss 50 2 < scaledLoss 50 3) ∧
    (scaledLoss 20 3 < scaledLoss 20 2 ∧ scaledLoss 20 3 < scaledLoss 20 4) ∧
    (scaledLoss 10 4 < scaledLoss 10 3 ∧ scaledLoss 10 4 < scaledLoss 10 5) ∧
    (scaledLoss 5  4 < scaledLoss 5  3 ∧ scaledLoss 5  4 < scaledLoss 5  5) := by sorry

end CoreDyadicProofs
