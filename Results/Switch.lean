import Std
namespace Switch

def D : Nat := 10^13
def lhs (C z : Nat) := C^2*z^3
def rhs (q z : Nat) := 4*q^2*10^14*D^2*(2*D-z)
def bracket (C q z : Nat) : Prop :=
    z+1 ≤ D ∧ lhs C z < rhs q z ∧ rhs q (z+1) < lhs C (z+1)

instance (C q z : Nat) : Decidable (bracket C q z) := by unfold bracket; infer_instance

theorem switchRoots :
    bracket 151573935 2 4737002246479 ∧ bracket 151573935 3 6027159895198 ∧
    bracket 151573936 2 4737002227597 ∧ bracket 151573936 3 6027159872021 := by decide

def top (z : Nat) := 2*(D-z)^2
def bot (z : Nat) := D*(2*D-z)
def negativeBox (x y : Nat) : Prop :=
    4*top x * bot y < (bot y + 2*top (y+1)) * bot (x+1)
def positiveBox (x y : Nat) : Prop :=
    (bot (y+1) + 2*top y) * bot x < 4*top (x+1) * bot (y+1)

theorem switchSigns :
    negativeBox 4737002246479 6027159895198 ∧
    positiveBox 4737002227597 6027159872021 := by
  unfold negativeBox positiveBox
  decide

theorem cubicStrict (C q a b : Nat) (ha : lhs C a < rhs q a)
    (hb : rhs q b < lhs C b) : a < b := by
  by_cases cmp : b ≤ a
  · have p : lhs C b ≤ lhs C a :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cmp 3)
    have r : rhs q a ≤ rhs q b := Nat.mul_le_mul_left _ (Nat.sub_le_sub_left cmp _)
    omega
  · omega

theorem qOneEliminated (a b n : Nat) (h : 4*a < 4*b+n) (ha : a ≤ n) :
    5*n+6*a < 8*n+4*b := by omega

theorem sixWitness :
    lhs 200000000 (2*D/5) = rhs 2 (2*D/5) ∧
    20*top (2*D/5) = 9*bot (2*D/5) ∧
    5*(8*20+4*9) = 49*20 ∧
    15*2^2 = 4*5*(5-2) ∧
    400*3 = 40*30 ∧ 4*5+12+17 = 49 ∧ 49-8*5 = 9 := by decide

end Switch
