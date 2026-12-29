import Std

namespace NewB

theorem coverSubset {X : Type} [DecidableEq X] (xs ys : List X)
    (nd : xs.Nodup) (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨no,nd'⟩ := List.nodup_cons.mp nd
    have hx := sub x (.head _)
    have pos : 0 < ys.length := by cases ys <;> simp_all
    have h := ih (ys.erase x) nd' (by
      intro z hz
      exact (List.mem_erase_of_ne (show z ≠ x from fun h => no (h ▸ hz))).mpr
        (sub z (.tail _ hz)))
    rw [List.length_erase_of_mem hx] at h
    simp only [List.length_cons]
    omega

theorem packingBound {X Y : Type} [DecidableEq X] (fine : List X)
    (coarse : List Y) (ball : Y → List X) (k : Nat)
    (nd : fine.Nodup) (cover : ∀ x ∈ fine, ∃ y ∈ coarse, x ∈ ball y)
    (cap : ∀ y ∈ coarse, (ball y).length ≤ k) :
    fine.length ≤ coarse.length * k := by
  have h : (coarse.flatMap ball).length ≤ coarse.length * k := by
    clear cover
    induction coarse with
    | nil => simp
    | cons y ys ih =>
      have hz := ih (fun z hz => cap z (.tail _ hz))
      have hy := cap y (.head _)
      simp only [List.flatMap_cons, List.length_append,List.length_cons,Nat.succ_mul]
      omega
  exact Nat.le_trans (coverSubset fine _ nd (fun x hx => List.mem_flatMap.mpr (cover x hx))) h

theorem powerDifference (a k : Nat) (ha : 0 < a) :
    a^(k+1) ≤ (a-1)^(k+1) + (k+1)*a^k := by
  induction k with
  | zero => simp; omega
  | succ k ih =>
    have h := Nat.mul_le_mul_right a ih
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_succ] at h
    change a^(k+1+1) ≤ (a-1)^(k+1)*a + (k+1)*a^(k+1) at h
    have hz := Nat.pow_le_pow_left (Nat.sub_le a 1) (k+1)
    rw [Nat.pow_succ (a-1),Nat.mul_sub,Nat.mul_one,Nat.succ_mul]
    omega

theorem listFidelity (m : Nat) (hm : 0 < m) :
    (2*m)^m ≤ 2*((2*m-1)^m) := by
  cases m with
  | zero => omega
  | succ k =>
    have h := powerDifference (2*(k+1)) k (by omega)
    have h' : (2*(k+1))^(k+1) = 2*((k+1)*(2*(k+1))^k) := by
      rw [Nat.pow_succ,Nat.mul_comm _ (2*(k+1)), Nat.mul_assoc]
    omega

inductive SortPlan (X : Type) where
  | stop
  | ask (i j : X) (next : Bool → SortPlan X)

def exchange {X Y : Type} [DecidableEq X] (a : X → Y) (i j k : X) :=
  if k = i then a j else if k = j then a i else a k

def run {X Y : Type} [DecidableEq X] (key : Y → Nat) :
    SortPlan X → (X → Y) → List (X × X × Bool)
  | .stop, _ => []
  | .ask i j next, a =>
    let b := decide (key (a i) > key (a j))
    (i,j,b) :: run key (next b) (if b then exchange a i j else a)

theorem effectiveBoard {X Y : Type} [DecidableEq X] (key : Y → Nat)
    (plan : SortPlan X) (a : X → Y) :
    run key plan a = run id plan (key ∘ a) := by
  induction plan generalizing a with
  | stop => rfl
  | ask i j next ih =>
    have swap : key ∘ exchange a i j = exchange (key ∘ a) i j := by
      funext k
      simp only [Function.comp_apply,exchange]
      split <;> first | rfl | split <;> rfl
    simp only [run, Function.comp_apply,id_eq]
    rw [ih]
    split <;> first | rfl | rw [swap]

theorem replayIdentity (I J : Nat → Nat) (inv : ∀ x, J (I x) = x)
    (rev : ∀ x, I (J x) = x) (plan : SortPlan Nat) :
    run J plan I = run id plan id ∧ run J plan id = run id plan J ∧
    (J = I ↔ ∀ x, I (I x) = x) := by
  refine ⟨?_, effectiveBoard J plan id, ?_⟩
  · rw [effectiveBoard J, show J ∘ I = id from funext inv]
  · constructor
    · rintro rfl; exact inv
    · intro h
      funext x
      have hx := h (J x)
      rw [rev] at hx
      exact hx.symm

def queries {X : Type} (l : List (X × X × Bool)) := l.map (fun p => (p.1,p.2.1))
def answers {X : Type} (l : List (X × X × Bool)) := l.map (fun p => p.2.2)

theorem firstDifference {X Y : Type} [DecidableEq X] (key : Y → Nat)
    (plan : SortPlan X) (a b : X → Y) (k : Nat)
    (h : (answers (run key plan a)).take k = (answers (run key plan b)).take k) :
    (queries (run key plan a)).take (k+1) = (queries (run key plan b)).take (k+1) := by
  induction plan generalizing a b k with
  | stop => rfl
  | ask i j next ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [answers,run,List.map_cons,List.take_succ_cons,List.cons.injEq] at h
      simp only [queries,run,List.map_cons,List.take_succ_cons,h.1]
      rw [h.1] at h
      exact congrArg (List.cons (i,j)) (ih _ _ _ k h.2)

def predetermined {X : Type} : List (X × X) → SortPlan X
  | [] => .stop
  | (i,j)::xs => .ask i j (fun _ => predetermined xs)

theorem oblivious {X Y : Type} [DecidableEq X] (key : Y → Nat)
    (a : X → Y) (xs : List (X × X)) :
    queries (run key (predetermined xs) a) = xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons pair xs ih =>
    obtain ⟨i,j⟩ := pair
    exact congrArg (List.cons (i,j)) (ih _)

def admissible (x y z w B C R a b c d : Int) :=
  0 ≤ a ∧ a ≤ x ∧ 0 ≤ b ∧ b ≤ y ∧ 0 ≤ c ∧ c ≤ z ∧ 0 ≤ d ∧ d ≤ w ∧
  B = a+b+c+d ∧ C = a+(y-b)+c+(w-d) ∧ R = a+b+(z-c)+(w-d)
def lower (y z w B C R : Int) :=
  max (max (-w) (B-C-y)) (max (B-R-z) (y+z+w-C-R))
def upper (x y z w B C R : Int) :=
  min (min w (B-C+y)) (min (B-R+z) (2*x+y+z+w-C-R))

theorem binaryRange (x y z w B C R g : Int)
    (consistent : ∃ a b c d, admissible x y z w B C R a b c d) :
    (∃ a b c d, admissible x y z w B C R a b c d ∧ 2*d-w = g) ↔
      lower y z w B C R ≤ g ∧ g ≤ upper x y z w B C R ∧ ∃ t : Int, g = 2*t-w := by
  simp only [lower,upper,Int.max_le,Int.le_min]
  constructor
  · rintro ⟨a,b,c,d,h,rfl⟩
    unfold admissible at h
    exact ⟨by omega, by omega, d, rfl⟩
  · rintro ⟨lo,hi,t,rfl⟩
    obtain ⟨a,b,c,d,h⟩ := consistent
    refine ⟨a+t-d,b+d-t,c+d-t,t,?_,rfl⟩
    unfold admissible at *
    omega

theorem binaryEndpoints (x y z w B C R : Int)
    (consistent : ∃ a b c d, admissible x y z w B C R a b c d) :
    ∀ g, g = lower y z w B C R ∨ g = upper x y z w B C R →
      ∃ a b c d, admissible x y z w B C R a b c d ∧ 2*d-w = g := by
  obtain ⟨a,b,c,d,h⟩ := consistent
  have e := binaryRange x y z w B C R (2*d-w) ⟨a,b,c,d,h⟩
  obtain ⟨lo,hi,_⟩ := e.mp ⟨a,b,c,d,h,rfl⟩
  intro g hg
  apply (binaryRange x y z w B C R g ⟨a,b,c,d,h⟩).mpr
  refine ⟨by omega,by omega,(g+w)/2,?_⟩
  unfold lower upper at hg
  unfold admissible at h
  omega

def fits (u v x : Int) : Prop := u ≤ x ∧ x ≤ v

theorem splitIntervals (a b c d K : Int) (ab : a ≤ b) (cd : c ≤ d) :
    fits (a+c) (b+d) K ↔ ∃ x y : Int, fits a b x ∧ fits c d y ∧ x+y = K := by
  unfold fits
  constructor
  · intro h
    exact ⟨max a (K-d),K-max a (K-d),by omega,by omega,by omega⟩
  · rintro ⟨x,y,hx,hy,rfl⟩
    omega

structure Cell where
  zero : Int
  one : Int
  base : Int
  sign : Int
def errors (c : Cell) (t : Int) := c.base + c.sign*t
def valid (c : Cell) (t : Int) := 0 ≤ c.zero ∧ 0 ≤ c.one ∧ 0 ≤ errors c t ∧ errors c t ≤ c.zero+c.one
def left (c : Cell) (t : Int) := max 0 (errors c t - c.one)
def right (c : Cell) (t : Int) := min (errors c t) c.zero
def minimum (cs : List Cell) (t : Int) := (cs.map (fun c => left c t)).sum
def maximum (cs : List Cell) (t : Int) := (cs.map (fun c => right c t)).sum

def allocation (t : Int) : List Cell → Int → Prop
  | [],K => K = 0
  | c::cs,K => ∃ x y : Int, 0 ≤ x ∧ x ≤ c.zero ∧ 0 ≤ y ∧ y ≤ c.one ∧
           x+y = errors c t ∧ allocation t cs (K-x)

theorem nonemptyRanges (cs : List Cell) (t : Int) (h : ∀ c ∈ cs, valid c t) :
    minimum cs t ≤ maximum cs t := by
  induction cs with
  | nil => exact Int.le_refl 0
  | cons c cs ih =>
    have hc := h c (.head _)
    have htail := ih (fun z hz => h z (.tail _ hz))
    simp only [minimum,maximum,List.map_cons,List.sum_cons] at *
    apply Int.add_le_add _ htail
    unfold valid at hc
    unfold left right
    omega

theorem priorRange (cs : List Cell) (t K : Int) (h : ∀ c ∈ cs, valid c t) :
    allocation t cs K ↔ fits (minimum cs t) (maximum cs t) K := by
  induction cs generalizing K with
  | nil =>
    simp only [minimum, maximum, List.map_nil, List.sum_nil, allocation, fits]
    omega
  | cons c cs ih =>
    have hc := h c (.head _)
    have tail := fun z hz => h z (List.mem_cons_of_mem c hz)
    have ab : left c t ≤ right c t := by
      unfold valid at hc; unfold left right; omega
    change _ ↔ fits (left c t + minimum cs t) (right c t + maximum cs t) K
    rw [splitIntervals _ _ _ _ K ab (nonemptyRanges cs t tail), allocation]
    constructor
    · rintro ⟨x,y,hx,hx',hy,hy',sum,w⟩
      exact ⟨x,K-x,by unfold fits left right;omega,(ih _ tail).mp w,by omega⟩
    · rintro ⟨x,z,hx,hz,e⟩
      simp only [fits,left,right,Int.max_le,Int.le_min] at hx
      refine ⟨x,errors c t-x,by omega,by omega,by omega,by omega,by omega,?_⟩
      rw [show K-x=z by omega]
      exact (ih _ tail).mpr hz

theorem goldTotal (cs : List Cell) (t P N E : Int) (h : ∀ c ∈ cs, valid c t) :
    (∃ K, allocation t cs K ∧ P=N-(E-K)+K) ↔
    ∃ K, 2*K=P-N+E ∧ fits (minimum cs t) (maximum cs t) K := by
  constructor
  · rintro ⟨K,hk,e⟩
    exact ⟨K,by omega,(priorRange _ _ _ h).mp hk⟩
  · rintro ⟨K,e,hk⟩
    exact ⟨K,(priorRange _ _ _ h).mpr hk,by omega⟩

def support (f : Int → Int) : Prop :=
  ∀ t, ∃ s : Int, ∀ u, f t + s*(u-t) ≤ f u

theorem lowerSupport (c : Cell) : support (left c) := by
  intro t
  unfold left
  by_cases h : errors c t ≤ c.one
  · refine ⟨0,?_⟩
    intro u
    rw [Int.zero_mul]
    omega
  · refine ⟨c.sign,?_⟩
    intro u
    unfold errors at *
    rw [Int.mul_sub]
    omega

theorem upperSupport (c : Cell) : support (fun t => -right c t) := by
  intro t
  unfold right
  by_cases h : c.zero ≤ errors c t
  · refine ⟨0,?_⟩
    intro u
    dsimp only
    rw [Int.zero_mul]
    omega
  · refine ⟨-c.sign,?_⟩
    intro u
    dsimp only
    unfold errors at *
    rw [Int.neg_mul,Int.mul_sub]
    omega

theorem sumSupport (f g : Int → Int) (hf : support f) (hg : support g) :
    support (fun t => f t + g t) := by
  intro t
  obtain ⟨a,ha⟩ := hf t
  obtain ⟨b,hb⟩ := hg t
  refine ⟨a+b,?_⟩
  intro u
  have := ha u
  dsimp only
  have := hb u
  rw [Int.add_mul]
  omega

theorem globalSupport (cs : List Cell) :
    support (minimum cs) ∧ support (fun t => -maximum cs t) := by
  induction cs with
  | nil =>
    constructor <;> intro t <;> refine ⟨0,?_⟩ <;> simp [minimum,maximum]
  | cons c cs ih =>
    constructor
    · exact sumSupport _ _ (lowerSupport c) ih.1
    · have h : (fun t => -maximum (c::cs) t) =
          (fun t => -right c t + -maximum cs t) := by
        funext t
        simp only [maximum,List.map_cons,List.sum_cons]
        omega
      rw [h]
      exact sumSupport _ _ (upperSupport c) ih.2

theorem interval (f : Int → Int) (h : support f) (a b t k : Int)
    (lo : a ≤ t) (hi : t ≤ b) (fa : f a ≤ k) (fb : f b ≤ k) : f t ≤ k := by
  obtain ⟨s,hs⟩ := h t
  by_cases p : 0 ≤ s
  · have := Int.mul_nonneg p (show 0 ≤ b-t by omega)
    have := hs b
    omega
  · have hn := Int.mul_nonneg (show 0 ≤ -s by omega) (show 0 ≤ -(a-t) by omega)
    rw [Int.neg_mul_neg] at hn
    have := hs a
    omega

theorem validBetween (c : Cell) (a b t : Int)
    (lo : a ≤ t) (hi : t ≤ b) (ha : valid c a) (hb : valid c b) :
    valid c t := by
  unfold valid errors at *
  by_cases p : 0 ≤ c.sign
  · have := Int.mul_le_mul_of_nonneg_left lo p
    have := Int.mul_le_mul_of_nonneg_left hi p
    omega
  · have h1 := Int.mul_le_mul_of_nonneg_left lo (show 0 ≤ -c.sign by omega)
    have h2 := Int.mul_le_mul_of_nonneg_left hi (show 0 ≤ -c.sign by omega)
    simp only [Int.neg_mul] at h1 h2
    omega

theorem priorInterval (cs : List Cell) (a b t K : Int)
    (lo : a ≤ t) (hi : t ≤ b) (ha : ∀ c ∈ cs, valid c a) (hb : ∀ c ∈ cs, valid c b)
    (wa : allocation a cs K) (wb : allocation b cs K) :
    allocation t cs K := by
  apply (priorRange cs t K (fun c hc => validBetween _ a b t lo hi (ha c hc) (hb c hc))).mpr
  obtain ⟨a1,a2⟩ := (priorRange _ _ _ ha).mp wa
  obtain ⟨b1,b2⟩ := (priorRange _ _ _ hb).mp wb
  obtain ⟨l,r⟩ := globalSupport cs
  refine ⟨interval _ l a b t K lo hi a1 b1,?_⟩
  have := interval _ r a b t (-K) lo hi (by omega) (by omega)
  omega

theorem thermalFactor (d q g x y : Int) (qd : q < d) (dq : 0 ≤ q) (dg : d < g)
    (xx : x*x = g*d) (yy : y*y = q*(g-d+q)) (xp : 0 < x) (_yp : 0 ≤ y) :
    y < x ∧ (x-y)*(x+y) = (d-q)*(g+q) := by
  have key : (x-y)*(x+y) = (d-q)*(g+q) := by
    simp only [Int.sub_mul,Int.mul_add,Int.mul_sub,Int.mul_comm y x,
      Int.mul_comm d g,Int.mul_comm q d] at *
    omega
  have hp := Int.mul_pos (show 0 < d-q by omega) (show 0 < g+q by omega)
  rw [← key] at hp
  refine ⟨?_,key⟩
  by_cases h : y < x
  · exact h
  · have hz := Int.mul_nonpos_of_nonpos_of_nonneg (show x-y ≤ 0 by omega)
      (show 0 ≤ x+y by omega)
    omega

def geom (x y : Int) : Nat → Int
  | 0 => 0
  | n+1 => x^n + y*geom x y n

theorem thermalSum (x y : Int) (n : Nat) :
    (x-y) * geom x y n = x^n - y^n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom,Int.mul_add,Int.mul_left_comm (x-y) y,ih,Int.sub_mul,Int.mul_sub,
       Int.pow_succ,Int.pow_succ,Int.mul_comm x (x^n),Int.mul_comm y (y^n)]
    omega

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
      · simp only [w,if_neg (show i ≠ n by omega)]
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

inductive Rule where
  | done (guess : Int)
  | query (r : VectorI) (next : Int → Rule)

def zeroPath : Rule → List VectorI
  | .done _ => []
  | .query r next => r :: zeroPath (next 0)

def decision (f : VectorI → Int) : Rule → Int
  | .done a => a
  | .query r next => decision f (next (f r))

theorem zeroBranch (R : Rule) (f : VectorI → Int)
    (h : ∀ r ∈ zeroPath R, f r = 0) :
    decision f R = decision (fun _ => 0) R := by
  induction R with
  | done => rfl
  | query r next ih =>
    rw [decision,h r (.head _),decision]
    exact ih 0 (fun s hs => h s (.tail _ hs))

def testSquare (n : Nat) (v r : VectorI) := dot (n+1) r v * dot (n+1) r v

theorem adaptiveError (R : Rule) (n : Nat) (h : (zeroPath R).length ≤ n) :
    ∃ v : VectorI,
      let target := dot (n+1) v v
      let pos := decision (testSquare n v) R
      let neg := decision (fun r => -testSquare n v r) R
      0 < target ∧ pos = neg ∧ (target ≤ target-pos ∨ target ≤ neg-(-target)) := by
  obtain ⟨v,⟨i,hi,hv⟩,hz⟩ := missingDirection (n+1) (zeroPath R) (by omega)
  have vanish : ∀ r ∈ zeroPath R, testSquare n v r = 0 := by
    intro r hr; simp [testSquare,hz r hr]
  have a := zeroBranch R (testSquare n v) vanish
  have b := zeroBranch R (fun r => -testSquare n v r) (by
    intro r hr; simp [vanish r hr])
  refine ⟨v,normPositive v (n+1) i hi hv,a.trans b.symm,?_⟩
  omega

theorem hermiteStep (k d z a b : Int) :
    ((z*a-b)*(z*a-b) + (k+1)*d*d*a*a - z*a*(z*a-b)) =
    (k*d*d*a*a + b*b - z*a*b) + d*d*a*a := by
  simp only [Int.add_mul, Int.sub_mul, Int.mul_sub,Int.one_mul,Int.mul_comm b (z*a)]
  omega

theorem hermiteSquare (k d z a b : Int) :
    4*(k*d*d*a*a+b*b-z*a*b) - (4*k*d*d-z*z)*(a*a) =
      (2*b-z*a)*(2*b-z*a) := by
  have e : z*a*(z*a) = z*z*(a*a) := by ac_rfl
  have f : z*a*(2*b) = 2*b*(z*a) := by ac_rfl
  simp only [Int.sub_mul,Int.mul_add,Int.mul_sub,f,e,Int.mul_assoc,
    Int.mul_left_comm b 2, Int.mul_left_comm z 2, Int.mul_left_comm a 2,
    Int.mul_left_comm b z, Int.mul_comm b a]
  omega

theorem propagatedBound (X E G : Nat → Nat) (n k c : Nat)
    (positive : ∀ i, n ≤ i → 0 < G i)
    (step : ∀ i, n ≤ i → E (i+1) = E i + c*X i)
    (shift : ∀ i, n ≤ i → G (i+1) = G i + c)
    (sq : ∀ i, n ≤ i → G i * X i ≤ E i)
    (le : n ≤ k) :
    G n * E k ≤ G k * E n ∧ G n * X k ≤ E n := by
  have aux (j : Nat) (h : n ≤ j) (b : G n * E j ≤ G j * E n) :
      G n * X j ≤ E n := by
    apply Nat.le_of_mul_le_mul_left _ (positive j h)
    rw [Nat.mul_left_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left (G n) (sq j h)) b
  suffices key : G n * E k ≤ G k * E n from ⟨key,aux k le key⟩
  induction le with
  | refl => exact Nat.le_refl _
  | @step k hk ih =>
    rw [step k hk, shift k hk, Nat.mul_add, Nat.add_mul, Nat.mul_left_comm (G n) c]
    exact Nat.add_le_add ih (Nat.mul_le_mul_left c (aux k hk ih))

def hermiteEdge (n : Nat) : Nat → Int
  | 0 => 1
  | 1 => 2*n
  | j+2 => 2*(n:Int)*hermiteEdge n (j+1) - (n:Int)*((j:Int)+1)*hermiteEdge n j

theorem hermiteRatio (n j : Nat) (hn : 0 < n) (h : j < n) :
    0 < hermiteEdge n j ∧
    (n:Int) * hermiteEdge n j ≤ hermiteEdge n (j+1) := by
  induction j with
  | zero => simp [hermiteEdge]; omega
  | succ j ih =>
    obtain ⟨p,q⟩ := ih (by omega)
    have v := Int.mul_pos (show 0 < (n:Int) by omega) p
    refine ⟨by omega,?_⟩
    have u := Int.mul_le_mul_of_nonneg_right (show (j:Int)+1 ≤ n by omega) (Int.le_of_lt p)
    have w := Int.mul_le_mul_of_nonneg_left (Int.le_trans u q) (show 0 ≤ (n:Int) by omega)
    rw [hermiteEdge,Int.mul_assoc,Int.mul_assoc]
    omega

def tm : Nat → List Bool
  | 0 => [true]
  | q+1 => tm q ++ (tm q).map (!·)

theorem tmLength (q : Nat) : (tm q).length = 2^q := by
  induction q with
  | zero => rfl
  | succ q ih => simp only [tm,List.length_append,List.length_map,ih,Nat.pow_succ];omega

def signedEval : List Bool → (Nat → Int) → Nat → Int
  | [],_,_ => 0
  | b::bs,f,j => (if b then f j else -f j) + signedEval bs f (j+1)

theorem tmAppend (u v : List Bool) (f : Nat → Int) (j : Nat) :
    signedEval (u++v) f j = signedEval u f j + signedEval v f (j+u.length) := by
  induction u generalizing j with
  | nil => simp [signedEval]
  | cons b bs ih =>
    simp only [List.cons_append, signedEval,ih,List.length_cons]
    rw [show j+1+bs.length=j+(bs.length+1) by omega,Int.add_assoc]

theorem tmFlip (u : List Bool) (f : Nat → Int) (j : Nat) :
    signedEval (u.map (!·)) f j = -signedEval u f j := by
  induction u generalizing j with
  | nil => simp [signedEval]
  | cons b bs ih => cases b <;> simp [signedEval,ih] <;> omega

def mixedDiff : Nat → (Nat → Int) → Nat → Int
  | 0,f,j => f j
  | q+1,f,j => mixedDiff q f j - mixedDiff q f (j+2^q)

theorem tmDifference (q : Nat) (f : Nat → Int) (j : Nat) :
    signedEval (tm q) f j = mixedDiff q f j := by
  induction q generalizing j with
  | zero => simp [tm,signedEval,mixedDiff]
  | succ q ih =>
    rw [tm,tmAppend,tmFlip,tmLength,ih,ih,mixedDiff,Int.sub_eq_add_neg]

theorem tmMoments (q j : Nat) :
    signedEval (tm (q+2)) (fun _ => 1) j = 0 ∧
    signedEval (tm (q+2)) (fun k => k) j = 0 := by
  simp only [tmDifference]
  induction q generalizing j with
  | zero => simp [mixedDiff];omega
  | succ q ih =>
    rw [mixedDiff]
    conv => rhs; lhs; rw [mixedDiff]
    have := ih j
    have := ih (j+2^(q+2))
    omega

def pairDiff (a b : Bool) : Int :=
  if a && b then 1 else if !a && !b then -1 else 0

def lag : List Bool → Int
  | [] => 0
  | [_] => 0
  | a::b::bs => pairDiff a b + lag (b::bs)

theorem lagJoin (u v : List Bool) (b : Bool) :
    lag (u ++ b :: v) = lag u + lag (b::v) +
       pairDiff (u.getLastD (!b)) b := by
  induction u with
  | nil => cases b <;> simp [lag,pairDiff]
  | cons x xs ih =>
    cases xs with
    | nil =>
      change pairDiff x b + lag (b::v) = 0 + lag (b::v) + pairDiff x b
      omega
    | cons y ys =>
      simp only [List.cons_append,lag]
      simp only [List.cons_append] at ih
      rw [ih]
      change _ = _ + pairDiff ((y::ys).getLastD (!b)) b
      omega

theorem lagFlip (u : List Bool) : lag (u.map (!·)) = -lag u := by
  induction u with
  | nil => simp [lag]
  | cons x xs ih =>
    cases xs with
    | nil => simp [lag]
    | cons y ys =>
      have p : pairDiff (!x) (!y) = -pairDiff x y := by cases x <;> cases y <;> decide
      simp only [List.map_cons, lag, p] at *
      omega

theorem tmEnds (q : Nat) : ∃ bs, tm q = true::bs ∧
    (tm q).getLastD false = decide (q%2 = 0) := by
  induction q with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ q ih =>
    obtain ⟨bs,h,e⟩ := ih

    rw [tm]
    refine ⟨bs ++ (tm q).map (!·), by rw [h];rfl, ?_⟩
    have p : (!decide (q%2 = 0)) = decide ((q+1)%2 = 0) := by
      by_cases z : q%2 = 0
      · simp [z,show (q+1)%2 ≠ 0 by omega]
      · simp [z,show (q+1)%2 = 0 by omega]
    rw [← p, ← e]
    rw [h]
    have hlast := List.getLast_append_of_ne_nil (l := true::bs) (l' := (true::bs).map (!·)) (by simp) (by simp)
    rw [List.getLast_map] at hlast
    exact hlast

theorem tmLag (q : Nat) (h : q%2 = 1) : lag (tm q) = 0 := by
  cases q with
  | zero => omega
  | succ q =>
    obtain ⟨bs,hb,he⟩ := tmEnds q
    have endBit : (tm q).getLastD false = true := by rw [he];simp;omega
    have front : (tm q).map (!·) = false::(bs.map (!·)) := by rw [hb];rfl
    have e := lagFlip (tm q)
    rw [front] at e
    rw [tm,front,lagJoin]
    have last : (tm q).getLastD (!false) = true := by
      rw [hb] at endBit ⊢
      exact endBit
    rw [last,e]
    simp [pairDiff]; omega

inductive PartialTree where
  | leaf (extra : Nat)
  | split (l r : PartialTree)
def population : PartialTree → Nat
  | .leaf k => k+1
  | .split l r => population l + population r
def leaves : PartialTree → Nat
  | .leaf _ => 1
  | .split l r => leaves l + leaves r
def charged : PartialTree → Nat
  | .leaf _ => 0
  | .split l r => population l + population r + charged l + charged r
def totals : Nat → PartialTree → Nat × Nat
  | d,.leaf k => (1, (k+1)*d)
  | d,.split l r =>
    let a := totals (d+1) l
    let b := totals (d+1) r
    (a.1 + b.1, a.2 + b.2)
theorem leafLaw (T : PartialTree) (d : Nat) :
    totals d T = (leaves T, (population T)*d + charged T) ∧ leaves T ≤ population T := by
  induction T generalizing d with
  | leaf k => simp [totals,leaves,population,charged]
  | split l r ih jh =>
    obtain ⟨a,b⟩ := ih (d+1)
    obtain ⟨c,e⟩ := jh (d+1)
    simp only [totals,a,c,leaves,charged,population,Nat.mul_add,Nat.add_mul,Nat.mul_one,
      Prod.mk.injEq]
    exact ⟨⟨True.intro,by omega⟩,by omega⟩

def win (N S d p : Int) := max 0 (d*N-p*S)

theorem chordIdentity (N S k C d p : Int) :
    N*(d*k-p*C) + p*(N*C-k*S) = k*(d*N-p*S) := by
  simp only [Int.mul_sub]
  rw [show N*(d*k)=k*(d*N) by ac_rfl,show p*(N*C)=N*(p*C) by ac_rfl,
    show p*(k*S)=k*(p*S) by ac_rfl]
  omega

theorem extreme (N k e : Int) (hk : 0 ≤ k) (hN : k ≤ N) :
    k*e ≤ N*max 0 e := by
  have m : 0 ≤ max 0 e := by omega
  exact Int.le_trans
    (Int.mul_le_mul_of_nonneg_left (show e ≤ max 0 e by omega) hk)
    (Int.mul_le_mul_of_nonneg_right hN m)

theorem chord (N S k C : Int) (hn : 0 < N) (hs : 0 < S) (hk : 0 ≤ k) (hnk : k ≤ N) :
    k*S ≤ N*C ↔ ∀ d p : Int, 0 < d → 0 < p → d*k-p*C ≤ win N S d p := by
  constructor
  · intro cut d p _ hp
    have h := chordIdentity N S k C d p
    have hi := extreme N k (d*N-p*S) hk hnk
    have h' := Int.mul_nonneg (Int.le_of_lt hp) (show 0 ≤ N*C-k*S by omega)
    unfold win
    apply Int.le_of_mul_le_mul_left _ hn
    omega
  · intro h
    have z := h S N hs hn
    unfold win at z
    rw [Int.mul_comm S N,Int.mul_comm S k] at z
    omega

theorem strictChord (N S k C : Int) (hn : 0 < N) (hs : 0 < S) (hk : 0 ≤ k) (hnk : k ≤ N) :
    k*S < N*C ↔ ∀ d p : Int, 0 < d → 0 < p → d*k-p*C < win N S d p := by
  constructor
  · intro cut d p _ hp
    have h := chordIdentity N S k C d p
    have hi := extreme N k (d*N-p*S) hk hnk
    have h' := Int.mul_pos hp (show 0 < N*C-k*S by omega)
    unfold win
    apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt hn)
    omega
  · intro h
    have z := h S N hs hn
    unfold win at z
    rw [Int.mul_comm S N,Int.mul_comm S k] at z
    omega

def fall (a : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => (a-j) * fall a j

def rise : Nat → Nat → Nat
  | _,0 => 1
  | a,j+1 => a*rise (a+1) j

def fac : Nat → Nat
  | 0 => 1
  | i+1 => (i+1)*fac i

theorem fallingFac (a j : Nat) (h : j ≤ a) :
    fall a j * fac (a-j) = fac a := by
  induction j with
  | zero => simp [fall]
  | succ j ih =>
    rw [fall,Nat.mul_right_comm,Nat.mul_comm _ (fall a j)]
    have shift : fac (a-j) = (a-j)*fac (a-(j+1)) := by
      conv => lhs; rw [show a-j = a-(j+1)+1 by omega,fac]
      rw [show a-(j+1)+1 = a-j by omega]
    rw [← shift,ih (by omega)]

theorem risingFac (a j : Nat) : rise (a+1) j * fac a = fac (a+j) := by
  induction j generalizing a with
  | zero => simp [rise]
  | succ j ih =>
    rw [rise, Nat.mul_comm _ (rise _ _),Nat.mul_assoc, show (a+1)*fac a = fac (a+1) by rfl,ih]
    rw [show a+1+j=a+(j+1) by omega]

def eigen (n j : Nat) := fall n j * rise (n+j+2) (n-j)

theorem eigenFac (n j : Nat) (hj : j ≤ n) :
    eigen n j * (fac (n-j)*fac (n+j+1)) = fac n * fac (2*n+1) := by
  have h := risingFac (n+j+1) (n-j)
  rw [show n+j+1+(n-j)=2*n+1 by omega] at h
  unfold eigen
  rw [← h, ← fallingFac n j hj]
  ac_rfl

theorem eigenPositive (n j : Nat) (hj : j ≤ n) : 0 < eigen n j := by
  have pos (t : Nat) : 0 < fac t := by
    induction t with
    | zero => decide
    | succ t ih => exact Nat.mul_pos (by omega) ih
  have h := Nat.mul_pos (pos n) (pos (2*n+1))
  rw [← eigenFac n j hj] at h
  exact Nat.pos_of_ne_zero (fun e => by rw [e,Nat.zero_mul] at h; omega)

theorem eigenRatio (n j : Nat) (hj : j < n) :
    (n+j+2)*eigen n (j+1) = (n-j)*eigen n j := by
  unfold eigen
  rw [fall]
  conv => rhs; rw [show n-j=n-(j+1)+1 by omega, rise]
  rw [show n-(j+1)+1=n-j by omega,show n+(j+1)+2=n+j+2+1 by omega]
  ac_rfl

theorem eigenDecreases (n j : Nat) (hj : j < n) :
    eigen n (j+1) < eigen n j := by
  rw [← Nat.mul_lt_mul_left (show 0 < n+j+2 by omega),eigenRatio n j hj]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (eigenPositive n j (by omega))

def spectralTail (n : Nat) : Nat → Nat → Nat
  | j,0 => (2*j+1)*eigen n j
  | j,k+1 => (2*j+1)*eigen n j + spectralTail n (j+1) k

theorem eigenTail (n j k : Nat) (h : j+k=n) :
    spectralTail n j k = (n+j+1)*eigen n j := by
  induction k generalizing j with
  | zero =>
    rw [spectralTail,show 2*j+1=n+j+1 by omega]
  | succ k ih =>
    rw [spectralTail,ih (j+1) (by omega),show n+(j+1)+1=n+j+2 by omega,
      eigenRatio n j (by omega),← Nat.add_mul,show 2*j+1+(n-j)=n+j+1 by omega]

def walk (x p : Int) : Nat → (Int → Int) → Int → Int
  | 0,g,u => g u
  | n+1,g,u => x*walk x p n g (u+1) + p*walk x p n g (u-1)

def delta (g : Int → Int) (u : Int) := g (u+1) - g (u-1)

theorem walkDelta (x p : Int) (n : Nat) (g : Int → Int) (u : Int) :
    walk x p n (delta g) u = walk x p n g (u+1) - walk x p n g (u-1) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    simp only [walk,ih,Int.mul_sub,show u+1-1=u by omega,show u-1+1=u by omega]
    omega

theorem steinStep (x p u v a b : Int) :
    x*(((x+p)*(u+1)+v)*a) + p*(((x+p)*(u-1)+v)*b) =
    ((x+p)*u+(v+(x-p)))*(x*a+p*b)+2*x*p*(a-b) := by
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_one,Int.mul_assoc,
    Int.mul_left_comm p x, Int.mul_left_comm u x, Int.mul_left_comm u p,
    Int.mul_left_comm v x, Int.mul_left_comm v p]
  omega

theorem stein (x p : Int) (n : Nat) (g : Int → Int) (u : Int) :
    (x+p) * walk x p (n+1) (fun y => y*g y) u =
      ((x+p)*u + ((n:Int)+1)*(x-p))*walk x p (n+1) g u +
      2*x*p*((n:Int)+1)*walk x p n (delta g) u := by
  induction n generalizing u with
  | zero =>
    simp only [walk,delta,Int.natCast_zero,Int.zero_add,Int.one_mul,Int.mul_one,
      Int.mul_add (x+p),Int.mul_left_comm (x+p) x,Int.mul_left_comm (x+p) p,
      ← Int.mul_assoc (x+p)]
    simpa only [Int.add_zero,Int.zero_add,Int.mul_add (x+p) u 1,Int.mul_one] using steinStep x p u 0 (g (u+1)) (g (u-1))
  | succ n ih =>
    conv => lhs; rw [walk,Int.mul_add,Int.mul_left_comm (x+p) x,Int.mul_left_comm (x+p) p,ih,ih]
    let c := 2*x*p*((n:Int)+1)
    let v := ((n:Int)+1)*(x-p)
    have step := steinStep x p u v (walk x p (n+1) g (u+1)) (walk x p (n+1) g (u-1))
    have hd := walkDelta x p (n+1) g u
    have rearr (a b A B : Int) :
        x*(a+c*A)+p*(b+c*B) = (x*a+p*b)+c*(x*A+p*B) := by
      rw [Int.mul_add,Int.mul_add p,Int.mul_add c,Int.mul_left_comm x c,Int.mul_left_comm p c]
      omega
    rw [rearr,step,← hd]
    have dd : x*walk x p n (delta g) (u+1) + p*walk x p n (delta g) (u-1) = walk x p (n+1) (delta g) u := rfl
    have ee : x*walk x p (n+1) g (u+1) + p*walk x p (n+1) g (u-1) = walk x p (n+1+1) g u := rfl
    rw [dd,ee]
    have r : ((n.succ:Int)+1)*(x-p) = v+(x-p) := by rw [Int.add_mul,Int.one_mul];rfl
    have r' : 2*x*p*((n.succ:Int)+1) = c+2*x*p := by rw [Int.mul_add,Int.mul_one];rfl
    rw [r,r', Int.add_mul c]
    omega

end NewB
