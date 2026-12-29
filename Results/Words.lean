import Std
namespace Words
theorem sqNonneg (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

inductive Dir where
  | i | j | k
abbrev Word := List (Dir × Bool)
structure Quaternion where
  a : Int
  b : Int
  c : Int
  d : Int

def step (u : Quaternion) (v : Dir × Bool) : Quaternion :=
  let e : Int := if v.2 then 2 else -2
  match v.1 with
  | .i => ⟨u.a-e*u.b,u.b+e*u.a,u.c+e*u.d,u.d-e*u.c⟩
  | .j => ⟨u.a-e*u.c,u.b-e*u.d,u.c+e*u.a,u.d+e*u.b⟩
  | .k => ⟨u.a-e*u.d,u.b+e*u.c,u.c-e*u.b,u.d+e*u.a⟩

def normQ (u : Quaternion) := u.a*u.a+u.b*u.b+u.c*u.c+u.d*u.d
def quat : Word → Quaternion
  | [] => ⟨1,0,0,0⟩
  | v::vs => step (quat vs) v

theorem pair29 (x y : Int) : (x-2*y)*(x-2*y)+(y+2*x)*(y+2*x) = 5*(x*x+y*y) := by
  simp only [Int.add_mul,Int.mul_add,Int.mul_sub,Int.sub_mul,Int.mul_assoc,
    Int.mul_comm x y,Int.mul_left_comm x 2,Int.mul_left_comm y 2]
  omega

theorem stepNorm (u : Quaternion) (v : Dir × Bool) : normQ (step u v) = 5*normQ u := by
  have f (x y : Int) :
      (x+2*y)*(x+2*y)+(y-2*x)*(y-2*x)=5*(x*x+y*y) := by
    have := pair29 y x
    omega
  rcases v with ⟨dir,b⟩
  cases dir <;> cases b <;>
    simp only [normQ,step,ite_true,Bool.false_eq_true,ite_false,Int.neg_mul,
      Int.sub_neg,Int.add_neg_eq_sub] <;>
    have ii := pair29 u.a u.b <;> have ii' := f u.a u.b <;>
    have ii2 := pair29 u.c u.d <;> have ii2' := f u.c u.d <;>
    have jj := pair29 u.a u.c <;> have jj' := f u.a u.c <;>
    have jj2 := pair29 u.b u.d <;> have jj2' := f u.b u.d <;>
    have kk := pair29 u.a u.d <;> have kk' := f u.a u.d <;>
    have kk2 := pair29 u.b u.c <;> have kk2' := f u.b u.c <;> omega

theorem wordNorm (w : Word) : normQ (quat w) = 5^w.length := by
  induction w with
  | nil => rfl
  | cons v w ih => rw [quat,stepNorm,ih,List.length_cons,Int.pow_succ,Int.mul_comm]

theorem oddNonsquare (x : Int) (n : Nat) (h : n % 2 = 1) : x*x ≠ 5^n := by
  have aux (k : Nat) : (5:Int)^(2*k+1)%3 = 2 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show 2*(k+1)+1=2*k+1+1+1 by omega,Int.pow_succ,Int.pow_succ]
      rw [Int.mul_emod,Int.mul_emod (5^(2*k+1)) 5,ih]
      decide
  intro bad
  have e : x*x%3 = 2 := by rw [bad,show n=2*(n/2)+1 by omega,aux]
  rw [Int.mul_emod] at e
  have cases3 : x%3 = 0 ∨ x%3 = 1 ∨ x%3 = 2 := by omega
  rcases cases3 with r|r|r <;> rw [r] at e <;> omega

theorem divSq (q x : Int) (div : q ∣ x) (hx : x ≠ 0) : q*q ≤ x*x := by
  obtain ⟨k,e⟩ := div
  have kn : k ≠ 0 := by intro h; rw [h,Int.mul_zero] at e; exact hx e
  have pos : 0 < k*k := by
    have a := sqNonneg k
    have ne : k*k ≠ 0 := fun z => (Int.mul_eq_zero.mp z).elim kn kn
    omega
  have b := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k*k by omega) (sqNonneg q)
  rw [Int.mul_one] at b
  rw [e,show q*k*(q*k)=q*q*(k*k) by ac_rfl]
  exact b

def trivialWord (q : Int) (w : Word) :=
  q ∣ (quat w).b ∧ q ∣ (quat w).c ∧ q ∣ (quat w).d

theorem oddRelation (q : Int) (w : Word) (h : w.length % 2 = 1) (ret : trivialWord q w) :
    q*q ≤ (5:Int)^w.length := by
  let v := quat w
  have val : v.a*v.a+v.b*v.b+v.c*v.c+v.d*v.d = (5:Int)^w.length := wordNorm w
  have p := sqNonneg v.a
  have u := sqNonneg v.b
  have y := sqNonneg v.c
  have z := sqNonneg v.d
  by_cases hb : v.b ≠ 0
  · have := divSq q v.b ret.1 hb; omega
  by_cases hc : v.c ≠ 0
  · have := divSq q v.c ret.2.1 hc; omega
  by_cases hd : v.d ≠ 0
  · have := divSq q v.d ret.2.2 hd; omega
  have e : v.b = 0 ∧ v.c = 0 ∧ v.d = 0 := by omega
  rw [e.1,e.2.1,e.2.2,Int.zero_mul,Int.add_zero,Int.add_zero,Int.add_zero] at val
  exact False.elim (oddNonsquare v.a _ h val)

theorem sameSign (q : Int) (w : Word) (short : (5:Int)^w.length < q*q)
    (ret : trivialWord q w) : (-1:Int)^w.length = 1 := by
  have ev : w.length % 2 = 0 := by
    by_cases e : w.length % 2 = 1
    · have := oddRelation q w e ret; omega
    · omega
  have aux (u : Nat) : (-1:Int)^(2*u)=1 := by
    induction u with
    | zero => rfl
    | succ u ih => rw [Nat.mul_add, Nat.mul_one, Int.pow_succ, Int.pow_succ, ih]; decide
  rw [show w.length = 2*(w.length/2) by omega,aux]

end Words
