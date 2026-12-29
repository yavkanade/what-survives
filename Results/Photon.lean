import Std

namespace PhotonInterval

def add : List Int → List Int → List Int
  | [], ys => ys
  | x::xs, [] => x::xs
  | x::xs, y::ys => (x+y)::add xs ys

def scale (c : Int) (xs : List Int) := xs.map (fun x => c*x)
def sub (a b : List Int) := add a (scale (-1) b)
def mul : List Int → List Int → List Int
  | [], _ => []
  | x::xs, ys => add (scale x ys) (0::mul xs ys)

def power (a : List Int) : Nat → List Int
  | 0 => [1]
  | n+1 => mul a (power a n)
def hom : List Int → List Int
  | [] => []
  | [a] => [a]
  | a::b::bs =>
    add (scale a (power [10,10] (bs.length+1))) (mul [36,41] (hom (b::bs)))

def L0 : List Int := [120]
def L1 : List Int := [120,-120]
def L2 : List Int := [120,-240,60]
def L3 : List Int := [120,-360,180,-20]
def L4 : List Int := [120,-480,360,-80,5]
def L5 : List Int := [120,-600,600,-200,25,-1]

def lagRec (j : Int) (a b c : List Int) : Prop :=
  scale (j+1) c = sub (mul [2*j+1,-1] b) (scale j a)

theorem recurrence :
    lagRec 1 L0 L1 L2 ∧ lagRec 2 L1 L2 L3 ∧
    lagRec 3 L2 L3 L4 ∧ lagRec 4 L3 L4 L5 := by
  unfold lagRec
  decide

def energy :=
  let z := sub (scale 10 (sub L5 L4)) (mul [0,1] L5)
  sub (mul [0,20,-1] (sub (mul L3 L3) (mul L5 L5))) (mul z z)

def test (p : List Int) (d : Nat) (a b t : Int) : Bool :=
  (p.length == d+1) && (hom p).all (fun c => decide (a*t ≤ b*c))
    && (hom p).any (fun c => a*t == b*c)

set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

theorem minima :
    test (sub L3 L0) 3 108 125 (120*10^3) = true ∧
    test (sub L3 L1) 3 558 125 (120*10^3) = true ∧
    test (sub L3 L2) 3 7339 6000 (120*10^3) = true ∧
    test (sub L3 L4) 4 306 625 (120*10^4) = true ∧
    energy.drop 10 = [0,0,0] ∧
    test (energy.take 10) 9 29350188 1953125 (120*120*10^9) = true := by
  decide

def val (u v : Int) : List Int → Int
  | [] => 0
  | c::cs => c * v^cs.length + u * val u v cs

theorem positive (u v : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) (hn : 0 < u + v)
    (p : List Int) (hp : p ≠ []) (h : p.all (fun c => decide (0 < c)) = true) :
    0 < val u v p := by
  induction p with
  | nil => exact False.elim (hp rfl)
  | cons c cs ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [val]
    cases cs with
    | nil => simpa [val] using h.1
    | cons a as =>
      have e := ih (by simp) h.2
      have p0 (k : Nat) : 0 ≤ v^k := by
        induction k with
        | zero => simp
        | succ k hk => rw [Int.pow_succ]; exact Int.mul_nonneg hk hv
      by_cases hz : 0 < u
      · have := Int.mul_pos hz e
        have := Int.mul_nonneg (Int.le_of_lt h.1) (p0 (a::as).length)
        omega
      · have p1 (k : Nat) : 0 < v^k := by
          induction k with
          | zero => simp
          | succ k hk => rw [Int.pow_succ]; exact Int.mul_pos hk (by omega)
        have := Int.mul_pos h.1 (p1 (a::as).length)
        rw [show u = 0 by omega,Int.zero_mul,Int.add_zero]
        exact this

theorem intervalSigns (u v : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) (hn : 0 < u + v) :
    0 < val u v (hom (sub L3 L0)) ∧ 0 < val u v (hom (sub L3 L1)) ∧
    0 < val u v (hom (sub L3 L2)) ∧ 0 < val u v (hom (sub L3 L4)) ∧
    0 < val u v (hom (energy.take 10)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals apply positive u v hu hv hn <;> decide

end PhotonInterval
