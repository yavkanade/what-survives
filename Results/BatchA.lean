import Std

namespace BatchA

def mass {X : Type} (f : X → Nat) : List X → Nat
  | [] => 0
  | x :: xs => f x + mass f xs

theorem saturation {X : Type} (f g : X → Nat) (h : ∀ x, f x ≤ g x) (xs : List X) :
    mass f xs ≤ mass g xs ∧
    (mass f xs = mass g xs → ∀ x ∈ xs, f x = g x) := by
  induction xs with
  | nil => simp [mass]
  | cons y ys ih =>
    have hy := h y
    have ht := ih.1
    simp only [mass]
    constructor
    · omega
    · intro he x hx
      rcases List.mem_cons.mp hx with hxy | hmem
      · rw [hxy]
        omega
      · exact ih.2 (by omega) x hmem

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem inv101 :
  ∀ n : Fin 101, n.val = 0 ∨ ((n.val : Int)^99 * (n.val : Int)) % 101 = 1 := by
  decide

theorem cancel101 (a b : Int) (ha : a%101 ≠ 0) (hab : (a*b)%101 = 0) :
    b%101 = 0 := by
  let n : Fin 101 := ⟨(a%101).toNat, by omega⟩
  have hw : (n.val : Int) = a%101 := Int.toNat_of_nonneg (by omega)
  have hi := inv101 n
  rcases hi with zero | unit
  · omega
  · let z := (n.val : Int)^99
    have hu : (z*a)%101 = 1 := by
      rw [Int.mul_emod, ← hw]
      have hz : (z*(n.val : Int))%101 = 1 := unit
      rw [Int.mul_emod] at hz
      have h : (n.val : Int)%101 = (n.val : Int) := by omega
      rw [h] at hz
      exact hz
    have h : (z*(a*b))%101 = 0 := by
      rw [Int.mul_emod, hab, Int.mul_zero]
      decide
    rw [← Int.mul_assoc, Int.mul_emod, hu, Int.one_mul, Int.emod_emod] at h
    exact h

def quad101 (a b x : Int) : Int := (x*x + a*x + b)%101

theorem partner101 (a b x y : Int) (h : quad101 a b x = quad101 a b y)
    (hxy : x%101 ≠ y%101) : (x+y+a)%101 = 0 := by
  unfold quad101 at h
  have fac : (x-y)*(x+y+a) = (x*x + a*x + b) - (y*y + a*y + b) := by
    simp only [Int.sub_mul, Int.mul_add]
    rw [Int.mul_comm y x, Int.mul_comm x a, Int.mul_comm y a]
    omega
  apply cancel101 (x-y)
  · exact fun hz => hxy (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hz)
  · rw [fac]
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h

theorem intersections101 (a b c d x y z : Int)
    (hx : quad101 a b x = (c*x+d)%101)
    (hy : quad101 a b y = (c*y+d)%101)
    (hz : quad101 a b z = (c*z+d)%101) :
    x%101 = y%101 ∨ x%101 = z%101 ∨ y%101 = z%101 := by
  have root (w : Int) (hw : quad101 a b w = (c*w+d)%101) :
      quad101 (a-c) (b-d) w = 0 := by
    unfold quad101 at *
    rw [Int.sub_mul, show w*w+(a*w-c*w)+(b-d) = (w*w+a*w+b)-(c*w+d) by omega]
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hw
  by_cases hxy : x%101 = y%101
  · exact Or.inl hxy
  by_cases hxz : x%101 = z%101
  · exact Or.inr (Or.inl hxz)
  have u := partner101 (a-c) (b-d) x y ((root x hx).trans (root y hy).symm) hxy
  have v := partner101 (a-c) (b-d) x z ((root x hx).trans (root z hz).symm) hxz
  omega

def raiseLine (u v : Int) (p : Int × Int) : Int × Int :=
  ((p.1-u-v)%101, (p.2+u*v)%101)

def lowerQuad (u v : Int) (p : Int × Int) : Int × Int :=
  ((p.1+u+v)%101, (p.2-u*v)%101)

theorem inverse101 (u v c d : Int) (hc : c%101 = c) (hd : d%101 = d) :
    lowerQuad u v (raiseLine u v (c,d)) = (c,d) ∧
    raiseLine u v (lowerQuad u v (c,d)) = (c,d) := by
  simp only [lowerQuad, raiseLine, Prod.mk.injEq]
  omega

theorem lift101 (u v c d x : Int) :
    quad101 (raiseLine u v (c,d)).1 (raiseLine u v (c,d)).2 x =
      (c*x+d + (x-u)*(x-v))%101 := by
  have hm : (((c-u-v)%101)*x)%101 = ((c-u-v)*x)%101 := by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  have alg : c*x+d+(x-u)*(x-v) = x*x+(c-u-v)*x+(d+u*v) := by
    simp only [Int.sub_mul, Int.mul_sub]
    rw [Int.mul_comm x v]
    omega
  rw [alg]
  simp only [quad101, raiseLine]
  omega

theorem exactCross (u v c d x : Int) :
    quad101 (raiseLine u v (c,d)).1 (raiseLine u v (c,d)).2 x = (c*x+d)%101
      ↔ x%101 = u%101 ∨ x%101 = v%101 := by
  rw [lift101, Int.emod_eq_emod_iff_emod_sub_eq_zero,
      show c*x+d+(x-u)*(x-v)-(c*x+d) = (x-u)*(x-v) by omega]
  constructor
  · intro h
    by_cases hx : x%101 = u%101
    · exact Or.inl hx
    · right
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      apply cancel101 (x-u) _ _ h
      exact fun hz => hx (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hz)
  · intro h
    rw [Int.mul_emod]
    rcases h with l | r
    · rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mp l, Int.zero_mul]; decide
    · rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mp r, Int.mul_zero]; decide

theorem ternaryRow (a b c d e f n t q : Nat)
    (size : n = a+b+c+d+e+f)
    (hit : t = d+e+f)
    (rest : b+2*c+e+2*f+t = n)
    (rule : q = 4*a+b+10*d+6*e+4*f) :
    q ≤ 12*t+2*n ∧ 12*t ≤ q+2*n := by
  omega

theorem oddLower (n a b c x y z : Nat) (blank : a+b+c=n) :
    n ≤ 3*(a+x) ∨ n ≤ 3*(b+y) ∨ n ≤ 3*(c+z) := by
  omega

theorem evenLower (n a b c d e f x y z : Nat)
    (ab : a+b+x ≤ n) (ac : c+d+y ≤ n) (bc : e+f+z ≤ n) :
    2*a+2*c+x+y ≤ 2*n ∨ 2*b+2*e+x+z ≤ 2*n ∨ 2*d+2*f+y+z ≤ 2*n := by
  omega

def oddCost {R : Type} (plus : R → R → R) (c : R) : Nat → R
  | 0 => c
  | n+1 => plus (plus (oddCost plus c n) c) c

def oddWalk {V : Type} (edge : V → V → Prop) : Nat → V → V → Prop
  | 0, x, y => edge x y
  | n+1, x, y => ∃ u v, oddWalk edge n x u ∧ edge u v ∧ edge v y

theorem oddPath {V R : Type} (near : R → V → V → Prop)
    (flip : V → V) (plus : R → R → R)
    (inv : ∀ x, flip (flip x) = x)
    (iso : ∀ a x y, near a (flip x) (flip y) ↔ near a x y)
    (join : ∀ a b x z, near (plus a b) x z ↔
      ∃ y, near a x y ∧ near b y z)
    (c : R) (n : Nat) (x z : V) :
    oddWalk (fun u v => near c u (flip v)) n x z ↔
      near (oddCost plus c n) x (flip z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [oddWalk, oddCost, join]
    constructor
    · rintro ⟨u, v, path, huv, hvz⟩
      refine ⟨v, ?_, hvz⟩
      apply (join _ _ _ _).mpr
      refine ⟨flip u, (ih u).mp path, ?_⟩
      have h := (iso c u (flip v)).mpr huv
      rw [inv] at h
      exact h
    · rintro ⟨v, path, hvz⟩
      obtain ⟨w, hxw, hwv⟩ := (join _ _ _ _).mp path
      refine ⟨flip w, v, (ih (flip w)).mpr ?_, (iso c w v).mpr hwv, hvz⟩
      rw [inv]
      exact hxw

theorem twoRows (a b c d e f n x y z : Nat)
    (u : a+b+c = n) (v : d+e+f = n)
    (hx : x ≤ a ∨ x ≤ d) (hy : y ≤ b ∨ y ≤ e) (hz : z ≤ c ∨ z ≤ f) :
    ((2*a ≤ n ∧ 2*d ≤ n) ∨ (2*b ≤ n ∧ 2*e ≤ n) ∨ (2*c ≤ n ∧ 2*f ≤ n)) ∧
    x+y+z ≤ 2*n := by
  constructor
  · clear hx hy hz
    omega
  · omega

def wins (n b : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => if n < b*x then wins n b xs + 1 else wins n b xs

theorem winsCost (n b : Nat) (row : List Nat) :
    (n+1)*wins n b row ≤ b*row.sum := by
  induction row with
  | nil => simp [wins]
  | cons y ys ih =>
    rw [wins, List.sum_cons, Nat.mul_add]
    split
    · rw [Nat.mul_succ]
      omega
    · omega

theorem rowQuota (n b : Nat) (hb : 0 < b) (row : List Nat) (hr : row.sum = n) :
    wins n b row ≤ b-1 := by
  have u := winsCost n b row
  rw [hr] at u
  by_cases q : b ≤ wins n b row
  · have h := Nat.mul_le_mul_left (n+1) q
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm n b] at h
    omega
  · omega

theorem allQuotas (n b : Nat) (hb : 0 < b) (rows : List (List Nat))
    (hr : ∀ row ∈ rows, row.sum = n) :
    (rows.map (wins n b)).sum ≤ rows.length*(b-1) := by
  induction rows with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun row h => hr row (List.mem_cons_of_mem _ h))
    have head := rowQuota n b hb x (hr x (by simp))
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

def column (t : Int) : Nat → Int × Int
  | 0 => (1, 0)
  | k+1 =>
    let p := column t k
    (4*p.1+p.2, p.1+(4+t)*p.2)

theorem moments (t : Int) :
    (column t 1).1 = 4 ∧ (column t 2).1 = 17 ∧
    (column t 3).1 = 76+t ∧ (column t 4).1 = 353+16*t+t*t := by
  simp only [column, Int.mul_add, Int.add_mul, Int.mul_one, Int.mul_zero,
    Int.add_zero, Int.zero_add, Int.mul_comm t 4]
  constructor
  · trivial
  omega

theorem coinPenalties (t : Int) :
    ((column t 3).1 - 76)*((column t 3).1 - 76) = t*t ∧
    (column t 4).1 - 16*(column t 3).1 + 94*(column t 2).1 -
      240*(column t 1).1 + 225 = t*t := by
  obtain ⟨h1,h2,h3,h4⟩ := moments t
  rw [h1,h2,h3,h4,show 76+t-76 = t by omega]
  omega

def linearTest (a b c d t : Int) : Int :=
  a*(column t 1).1+b*(column t 2).1+c*(column t 3).1+d

theorem middleHidden (a b c d : Int) :
    linearTest a b c d 0 ≤ linearTest a b c d (-1) ∨
    linearTest a b c d 0 ≤ linearTest a b c d 1 := by
  unfold linearTest
  simp only [column]
  omega

theorem deletion {X D : Type} (far : X → X → Prop) (beats : D → X → X → Prop)
    (strict : ∀ d x, ¬ beats d x x) :
    (∀ C B : X → Prop, (∃ y, B y) →
      (∃ x, C x ∧ ∀ y, B y → far x y) →
      ∃ d z, C z ∧ ∀ y, B y → beats d z y) ↔
    (∀ x, (∃ y, far x y) →
      ∃ d z, (z = x ∨ far x z) ∧ ∀ y, far x y → beats d z y) := by
  constructor
  · intro h x ne
    exact h (fun z => z = x ∨ far x z) (far x) ne
      ⟨x, Or.inl rfl, fun _ hy => hy⟩
  · intro h C B ne apart
    obtain ⟨y, hy⟩ := ne
    obtain ⟨x, hx, sep⟩ := apart
    obtain ⟨d, z, hz, win⟩ := h x ⟨y, sep y hy⟩
    rcases hz with he | hf
    · subst z
      exact ⟨d, x, hx, fun b hb => win b (sep b hb)⟩
    · exact False.elim (strict d z (win z hf))

theorem budgets (r L T : Nat) (hr : 1 ≤ r) :
    ((2*r-1 ≤ L ∧ 2*(2*r-1) ≤ T) ∨
      (2*r ≤ L ∧ 2*r ≤ T ∧ r-1 ≤ L ∧ 2*(r-1) ≤ T)) ↔
    ((L = 2*r-1 ∧ 4*r-2 ≤ T) ∨ (2*r ≤ L ∧ 2*r ≤ T)) := by
  omega

end BatchA
