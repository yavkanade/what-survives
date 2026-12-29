import Std
namespace Moments

abbrev Atoms := List (Int × Int)
def moment (xs : Atoms) : Nat → Int := fun k => (xs.map (fun p => p.1*p.2^k)).sum
def tilt (xs : Atoms) (a b : Int) : Atoms :=
  xs.map (fun p => (p.1*(a + b*p.2),p.2))

theorem tilted (xs : Atoms) (a b : Int) (k : Nat) :
    moment (tilt xs a b) k = a*moment xs k + b*moment xs (k+1) := by sorry

def repair (xs : Atoms) (d : Int) : Atoms :=
  tilt xs (moment xs 2 - d * moment xs 1) (moment xs 0*d-moment xs 1)

def varianceNum (xs : Atoms) := moment xs 0 * moment xs 2 - moment xs 1 * moment xs 1

theorem repairFormula (A B C d X : Int) :
    A*(C-d*B+(A*d-B)*X) = (A*C-B*B)+(A*d-B)*(A*X-B) := by sorry

theorem exactPower (xs : Atoms) (d : Int) :
    moment (repair xs d) 0 = varianceNum xs ∧
    moment (repair xs d) 1 = d * varianceNum xs := by sorry

theorem repairPositive (xs : Atoms) (d : Int)
    (pos : ∀ p ∈ xs, 0 < p.1)
    (margin : ∀ p ∈ xs, 0 < moment xs 2-d*moment xs 1+(moment xs 0*d-moment xs 1)*p.2) :
    ∀ p ∈ repair xs d, 0 < p.1 := by sorry

abbrev VectorI := Nat → Int
def dot : Nat → VectorI → VectorI → Int
  | 0,_,_ => 0
  | n+1,r,v => dot n r v + r n * v n

theorem dotCongr (n : Nat) (r v w : VectorI) (h : ∀ i, i < n → v i = w i) :
    dot n r v = dot n r w := by sorry

theorem dotZero (n : Nat) (r v : VectorI) (h : ∀ i, i < n → v i = 0) :
    dot n r v = 0 := by sorry

theorem crossDot (a b : Int) (n : Nat) (r s v : VectorI) :
    dot n (fun i => a*r i - b*s i) v = dot n r (fun i => a*v i) - b*dot n s v := by sorry

theorem missingDirection (n : Nat) (rows : List VectorI) (fewer : rows.length < n) :
    ∃ v : VectorI, (∃ i, i < n ∧ v i ≠ 0) ∧ ∀ r ∈ rows, dot n r v = 0 := by sorry

theorem sqPositive (a : Int) : 0 ≤ a*a ∧ (a*a = 0 → a = 0) := by sorry

theorem normPositive (v : VectorI) (n i : Nat) (lt : i < n) (ne : v i ≠ 0) :
    0 < dot n v v := by sorry

def gramQuadratic (n : Nat) (rows : List VectorI) (w : VectorI → Int) (v : VectorI) : Int :=
  (rows.map (fun r => w r * dot n r v * dot n r v)).sum

theorem gramObstruction (n : Nat) (rows : List VectorI) (h : rows.length ≤ n) :
    ∃ v : VectorI, 0 < dot (n+1) v v ∧
      ∀ w : VectorI → Int, gramQuadratic (n+1) rows w v = 0 := by sorry

end Moments
