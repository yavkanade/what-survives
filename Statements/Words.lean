import Std
namespace Words
theorem sqNonneg (x : Int) : 0 ≤ x*x := by sorry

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

theorem pair29 (x y : Int) : (x-2*y)*(x-2*y)+(y+2*x)*(y+2*x) = 5*(x*x+y*y) := by sorry

theorem stepNorm (u : Quaternion) (v : Dir × Bool) : normQ (step u v) = 5*normQ u := by sorry

theorem wordNorm (w : Word) : normQ (quat w) = 5^w.length := by sorry

theorem oddNonsquare (x : Int) (n : Nat) (h : n % 2 = 1) : x*x ≠ 5^n := by sorry

theorem divSq (q x : Int) (div : q ∣ x) (hx : x ≠ 0) : q*q ≤ x*x := by sorry

def trivialWord (q : Int) (w : Word) :=
  q ∣ (quat w).b ∧ q ∣ (quat w).c ∧ q ∣ (quat w).d

theorem oddRelation (q : Int) (w : Word) (h : w.length % 2 = 1) (ret : trivialWord q w) :
    q*q ≤ (5:Int)^w.length := by sorry

theorem sameSign (q : Int) (w : Word) (short : (5:Int)^w.length < q*q)
    (ret : trivialWord q w) : (-1:Int)^w.length = 1 := by sorry

end Words
