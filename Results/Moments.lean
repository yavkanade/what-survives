import Std
namespace Moments

abbrev Atoms := List (Int × Int)
def moment (xs : Atoms) : Nat → Int := fun k => (xs.map (fun p => p.1*p.2^k)).sum
def tilt (xs : Atoms) (a b : Int) : Atoms :=
  xs.map (fun p => (p.1*(a + b*p.2),p.2))

theorem tilted (xs : Atoms) (a b : Int) (k : Nat) :
    moment (tilt xs a b) k = a*moment xs k + b*moment xs (k+1) := by
  induction xs with
  | nil => simp [moment,tilt]
  | cons p xs ih =>
    simp only [tilt,moment,List.map_cons,List.sum_cons,Int.mul_add] at *
    rw [ih,Int.add_mul,Int.pow_succ]
    ac_rfl

def repair (xs : Atoms) (d : Int) : Atoms :=
  tilt xs (moment xs 2 - d * moment xs 1) (moment xs 0*d-moment xs 1)

def varianceNum (xs : Atoms) := moment xs 0 * moment xs 2 - moment xs 1 * moment xs 1

theorem repairFormula (A B C d X : Int) :
    A*(C-d*B+(A*d-B)*X) = (A*C-B*B)+(A*d-B)*(A*X-B) := by
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul]
  suffices (A*(d*B) = (A*d)*B) ∧ (A*(A*d*X) = A*d*(A*X)) ∧
    (A*(B*X) = B*(A*X)) by omega
  constructor
  · ac_rfl
  constructor <;> ac_rfl

theorem exactPower (xs : Atoms) (d : Int) :
    moment (repair xs d) 0 = varianceNum xs ∧
    moment (repair xs d) 1 = d * varianceNum xs := by
  unfold repair varianceNum
  rw [tilted,tilted]
  generalize moment xs 0 = A
  generalize moment xs 1 = B
  generalize moment xs 2 = C
  simp only [Int.mul_sub,Int.sub_mul]
  rw [Int.mul_comm C A,Int.mul_comm C B]
  have e : d * B * A = A * d * B := by ac_rfl
  have f : A*d*C = d*(A*C) := by ac_rfl
  rw [e,f,Int.mul_assoc d B B]
  omega

theorem repairPositive (xs : Atoms) (d : Int)
    (pos : ∀ p ∈ xs, 0 < p.1)
    (margin : ∀ p ∈ xs, 0 < moment xs 2-d*moment xs 1+(moment xs 0*d-moment xs 1)*p.2) :
    ∀ p ∈ repair xs d, 0 < p.1 := by
  intro p hp
  obtain ⟨p',h,rfl⟩ := List.mem_map.mp hp
  exact Int.mul_pos (pos p' h) (margin p' h)

abbrev VectorI := Nat → Int
def dot : Nat → VectorI → VectorI → Int
  | 0,_,_ => 0
  | n+1,r,v => dot n r v + r n * v n

theorem dotCongr (n : Nat) (r v w : VectorI) (h : ∀ i, i < n → v i = w i) :
    dot n r v = dot n r w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [dot,dot,ih (fun i hi => h i (by omega)), h n (by omega)]

theorem dotZero (n : Nat) (r v : VectorI) (h : ∀ i, i < n → v i = 0) :
    dot n r v = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dot,ih (fun i hi => h i (by omega)), h n (by omega),Int.mul_zero,Int.add_zero]

theorem crossDot (a b : Int) (n : Nat) (r s v : VectorI) :
    dot n (fun i => a*r i - b*s i) v = dot n r (fun i => a*v i) - b*dot n s v := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot,dot,dot,ih,Int.mul_add,Int.sub_mul]
    rw [show a * r n * v n = r n * (a*v n) by ac_rfl,Int.mul_assoc b]
    omega

theorem missingDirection (n : Nat) (rows : List VectorI) (fewer : rows.length < n) :
    ∃ v : VectorI, (∃ i, i < n ∧ v i ≠ 0) ∧ ∀ r ∈ rows, dot n r v = 0 := by
  classical
  induction n generalizing rows with
  | zero => omega
  | succ n ih =>
    by_cases pivot : ∃ s ∈ rows, s n ≠ 0
    · obtain ⟨s,hs,nonzero⟩ := pivot
      let reduce := fun (r : VectorI) (i : Nat) => s n * r i - r n * s i
      let smaller := (rows.erase s).map reduce
      have hlen : smaller.length < n := by
        have pos : 0 < rows.length := by cases rows <;> simp_all
        unfold smaller
        rw [List.length_map,List.length_erase_of_mem hs]
        omega
      obtain ⟨v,⟨i,hi,hv⟩,hz⟩ := ih smaller hlen
      let w := fun j => if j = n then -dot n s v else s n * v j
      refine ⟨w, ⟨i,by omega,?_⟩, ?_⟩
      · simp only [w,ite_eq_right (show i ≠ n by omega)]
        exact Int.mul_ne_zero nonzero hv
      intro r hr
      have key : dot n (reduce r) v = 0 := by
        by_cases eq : r = s
        · subst r
          have h : reduce s = fun _ => 0 := by funext j; simp [reduce]
          rw [h]
          suffices ∀ k, dot k (fun _ => 0) v = 0 from this n
          intro k
          induction k with
          | zero => rfl
          | succ k h => simp [dot,h]
        · exact hz _ (List.mem_map.mpr ⟨r,(List.mem_erase_of_ne eq).mpr hr,rfl⟩)
      unfold reduce at key
      rw [crossDot] at key
      rw [dot,dotCongr n r w (fun j => s n * v j) (by
        intro j hj; simp [w,show j ≠ n by omega])]
      rw [show w n = -dot n s v by simp [w],Int.mul_neg]
      omega
    · let v := fun j => if j = n then (1:Int) else 0
      refine ⟨v,⟨n,by omega,by simp [v]⟩,?_⟩
      intro r hr
      have h : r n = 0 := by exact Classical.byContradiction (fun h => pivot ⟨r,hr,h⟩)
      rw [dot,dotZero n r v (by intro i hi; simp [v,show i ≠ n by omega]),h,Int.zero_mul,Int.add_zero]

theorem sqPositive (a : Int) : 0 ≤ a*a ∧ (a*a = 0 → a = 0) := by
  constructor
  · by_cases h : 0 ≤ a
    · exact Int.mul_nonneg h h
    · rw [← Int.neg_mul_neg]; exact Int.mul_nonneg (by omega) (by omega)
  · intro e
    exact Classical.byContradiction (fun h => Int.mul_ne_zero h h e)

theorem normPositive (v : VectorI) (n i : Nat) (lt : i < n) (ne : v i ≠ 0) :
    0 < dot n v v := by
  suffices h : ∀ m, 0 ≤ dot m v v ∧ (i < m → 0 < dot m v v) from (h n).2 lt
  intro m
  induction m with
  | zero => simp [dot]
  | succ m ih =>
    obtain ⟨h,k⟩ := sqPositive (v m)
    rw [dot]
    by_cases e : i = m
    · subst i;omega
    · omega

def gramQuadratic (n : Nat) (rows : List VectorI) (w : VectorI → Int) (v : VectorI) : Int :=
  (rows.map (fun r => w r * dot n r v * dot n r v)).sum

theorem gramObstruction (n : Nat) (rows : List VectorI) (h : rows.length ≤ n) :
    ∃ v : VectorI, 0 < dot (n+1) v v ∧
      ∀ w : VectorI → Int, gramQuadratic (n+1) rows w v = 0 := by
  obtain ⟨v,⟨i,hi,ne⟩,hz⟩ := missingDirection (n+1) rows (by omega)
  refine ⟨v,normPositive v (n+1) i hi ne,?_⟩
  intro w
  clear h
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have z := hz r (.head _)
    have u := ih (fun t ht => hz t (.tail _ ht))
    simp only [gramQuadratic,List.map_cons,List.sum_cons,z,Int.mul_zero,Int.zero_add]
    exact u

end Moments
