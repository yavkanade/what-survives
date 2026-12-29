import Std
namespace Poisson

abbrev Poly := List Nat

def val (k : Nat) : Poly → Nat
  | [] => 0
  | b::bs => b + k * val k bs

def plus : Poly → Poly → Poly
  | [],v => v
  | p,[] => p
  | a::as',b::bs => (a+b)::plus as' bs

def times : Poly → Poly → Poly
  | [],_ => []
  | a::p,q => plus (q.map fun b => a*b) (0::times p q)

theorem valuePlus (k : Nat) (p q : Poly) : val k (plus p q) = val k p + val k q := by
  induction p generalizing q with
  | nil => simp [plus,val]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,val]
    | cons b q => rw [plus,val,ih,val,val,Nat.mul_add]; omega

theorem valueScale (k a : Nat) (q : Poly) :
    val k (q.map fun b => a*b) = a * val k q := by
  induction q with
  | nil => simp [val]
  | cons b q ih =>
    rw [List.map_cons,val,ih,val,Nat.mul_add,Nat.mul_left_comm k]

theorem valueTimes (k : Nat) (p q : Poly) : val k (times p q) = val k p * val k q := by
  induction p with
  | nil => simp [times,val]
  | cons a p ih =>
    rw [times,valuePlus,valueScale,val,ih,val,Nat.add_mul,Nat.mul_assoc,Nat.zero_add]

def rising (a : Nat) : Nat → Poly
  | 0 => [1]
  | i+1 => times [i+1,a] (rising a i)

def product (a : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => (a+(i+1)) * product a i

theorem valueRising (k a i : Nat) : val k (rising a i) = product (k*a) i := by
  induction i with
  | zero => simp [rising,product,val]
  | succ i ih => rw [rising,valueTimes,ih,product]; simp [val, Nat.add_comm]

def num (l i j : Nat) : Poly :=
  times [2^(l+i+j)] (times (rising 3 i) (rising 3 j))
def den (l i j : Nat) : Poly :=
  times [3^(i+j)] (times (rising 2 (l/2)) (rising 4 l))

def excess (l : Nat) : Poly :=
  match l with
  | 0 => [0]
  | 1 => [1]
  | 2 => [5,24,36]
  | _ => [13,36,36]

def divisor (l : Nat) : Poly :=
  match l with
  | 0 => [1]
  | 1 => times [3] [1,4]
  | 2 => times [27] (times (times [1,2] [1,2]) [1,4])
  | _ => times [81] (times (times [1,2] [1,2]) (times [1,4] [3,4]))

def blockOK (l i j : Nat) :=
  times (num l i j) (divisor l) == times (den l i j) (plus (divisor l) (excess l))

theorem blockChecks :
    blockOK 0 0 0 = true ∧ blockOK 1 0 1 = true ∧
    blockOK 2 1 2 = true ∧ blockOK 3 2 2 = true ∧ blockOK 4 3 3 = true := by decide

theorem blockRatio (l i j k : Nat) (h : blockOK l i j = true) :
    (2^(l+i+j) * (product (k*3) i * product (k*3) j)) * val k (divisor l) =
    (3^(i+j) * (product (k*2) (l/2) * product (k*4) l)) *
      (val k (divisor l) + val k (excess l)) := by
  unfold blockOK at h
  have h' := congrArg (val k) (eq_of_beq h)
  simpa only [num,den,valueTimes,valuePlus,valueRising,val,Nat.mul_zero,Nat.add_zero] using h'

theorem monotoneBlock (k : Nat) :
    3^6 * (product (k*2) 2 * product (k*4) 4) <
    2^10 * (product (k*3) 3 * product (k*3) 3) := by
  have e := blockRatio 4 3 3 k blockChecks.2.2.2.2
  have pos (a n : Nat) : 0 < product a n := by
    induction n with
    | zero => exact Nat.zero_lt_one
    | succ n ih => rw [product]; exact Nat.mul_pos (by omega) ih
  have A := Nat.mul_pos (show 0 < 3^(3+3) by decide)
    (Nat.mul_pos (pos (k*2) (4/2)) (pos (k*4) 4))
  have B : 0 < val k (excess 4) := by simp [excess,val]; omega
  have h := Nat.mul_pos A B
  rw [Nat.mul_add] at e
  apply Nat.lt_of_mul_lt_mul_right (a:=val k (divisor 4))
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h) (Nat.le_of_eq e.symm)

theorem doublingEndpoints :
    2*6803477^2 < (962157*10)^2 ∧ (962164*10)^2 < 2*6803527^2 := by decide

theorem sharperUpper : 962163506^2 < 2*(6803524*100)^2 := by decide

end Poisson
