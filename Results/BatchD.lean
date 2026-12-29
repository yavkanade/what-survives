import Std

namespace BatchD

theorem rank3_max (a k u x : Nat) (hx : x ≤ k) :
    2*a + (if a ≤ x-u then a else x-u) ≤
    2*a + (if a ≤ k-u then a else k-u) := by
  split <;> split <;> omega

theorem rank3_table (a k u : Nat) (hu : 0 < u) :
    (2*a + (if a ≤ k-u then a else k-u) = u) ↔
    ((k ≤ u → 2*a = u) ∧
     (u ≤ k ∧ 3*k ≤ 4*u → 2*a + k = 2*u) ∧
     (4*u ≤ 3*k → 3*a = u)) := by
  split <;> omega

theorem rank3_solution (k u : Nat) (hu : 0 < u) :
    ∃ a : Nat, 2*a + (if a ≤ 6*k-6*u then a else 6*k-6*u) = 6*u ∧
      ∀ b : Nat, 2*b + (if b ≤ 6*k-6*u then b else 6*k-6*u) = 6*u → b = a := by
  let m := if k ≤ u then 3*u else if 3*k ≤ 4*u then 6*u-3*k else 2*u
  have hm : 2*m + (if m ≤ 6*k-6*u then m else 6*k-6*u) = 6*u := by
    rw [rank3_table _ _ _ (by omega)]
    unfold m
    split
    · omega
    · split <;> omega
  refine ⟨m, hm, ?_⟩
  intro b hb
  rw [rank3_table _ _ _ (by omega)] at hb hm
  omega

def wordSum (f : Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, a, b => f a b
  | n+1, a, b => wordSum f n (a+1) b + wordSum f n a (b+1)

def diag (a _b : Nat) := a * (a+1)
def off (a b : Nat) := a * b

theorem diag_recurrence (a n : Nat) :
    (2*(a+1)+n)*(2*(a+1)+n) + 4*(a+1) + 3*n +
      ((2*a+n)*(2*a+n)+4*a+3*n) =
      2*((2*a+(n+1))*(2*a+(n+1))+4*a+3*(n+1)) := by
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.two_mul]
  simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] <;> omega

theorem off_recurrence (a b n : Nat) :
    (2*(a+1)+n)*(2*b+n) + (2*a+n)*(2*(b+1)+n) + 2 =
      2*((2*a+(n+1))*(2*b+(n+1))) := by
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.two_mul]
  simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] <;> omega

theorem diag_closed (n a b : Nat) :
    4*wordSum diag n a b = 2^n * ((2*a+n)*(2*a+n)+4*a+3*n) := by
  induction n generalizing a b with
  | zero =>
    simp [wordSum, diag, Nat.mul_add, Nat.add_mul,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]
  | succ n ih =>
    rw [wordSum, Nat.mul_add, ih, ih, ← Nat.mul_add, diag_recurrence, Nat.pow_succ, Nat.mul_assoc (2^n)]

theorem off_closed (n a b : Nat) :
    4*wordSum off n a b + 2^n*n = 2^n*((2*a+n)*(2*b+n)) := by
  induction n generalizing a b with
  | zero =>
    simp [wordSum, off, Nat.mul_add, Nat.add_mul,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]
  | succ n ih =>
    have aux := congrArg (fun v => 2^n*v) (off_recurrence a b n)
    change 2^n*_ = 2^n*_ at aux
    rw [Nat.mul_add, Nat.mul_add, ← ih, ← ih] at aux
    rw [wordSum, Nat.pow_succ, Nat.mul_add (2^n*2) n 1, Nat.mul_one, Nat.mul_assoc (2^n) 2 ((2*a+(n+1))*(2*b+(n+1))), Nat.mul_two, Nat.add_mul (2^n) (2^n) n, Nat.mul_add]
    omega

theorem word_flip (f : Nat → Nat → Nat) (n a b : Nat) :
    wordSum (fun x y => f y x) n a b = wordSum f n b a := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => rw [wordSum, ih, ih, wordSum, Nat.add_comm]

def delta4 (D x : Nat) := (4*x-D) + (D-4*x)

def previewDen (n : Nat) := 2^n * ((n+4)*(n+5))

def previewScaledL1 (n : Nat) :=
  delta4 (previewDen n) (wordSum diag n 2 2) +
  delta4 (previewDen n) (wordSum off n 2 2) +
  delta4 (previewDen n) (wordSum (fun x y => off y x) n 2 2) +
  delta4 (previewDen n) (wordSum (fun x y => diag y x) n 2 2)

theorem preview_joint (n : Nat) :
    4*wordSum diag n 2 2 = previewDen n + 2^n*(2*(n+2)) ∧
    4*wordSum off n 2 2 + 2^n*(2*(n+2)) = previewDen n := by
  have e1 : (2*2+n)*(2*2+n)+4*2+3*n = (n+4)*(n+5)+2*(n+2) := by
    simp only [Nat.mul_add,Nat.add_mul,Nat.two_mul]
    omega
  have e2 : (2*2+n)*(2*2+n)+2*(n+2) = (n+4)*(n+5)+n := by
    simp only [Nat.mul_add,Nat.add_mul,Nat.two_mul]
    omega
  unfold previewDen
  constructor
  · rw [diag_closed, e1, Nat.mul_add (2^n) ((n+4)*(n+5))]
  · have e := congrArg (fun x => 2^n*x) e2
    change 2^n*_ = 2^n*_ at e
    rw [Nat.mul_add, ← off_closed, Nat.mul_add (2^n) ((n+4)*(n+5))] at e
    omega

theorem preview_tv (n : Nat) :
    previewScaledL1 n * ((n+4)*(n+5)) = (8 * previewDen n) * (n+2) := by
  have p := preview_joint n
  have e : previewScaledL1 n = 8 * (2^n * (n+2)) := by
    unfold previewScaledL1
    rw [word_flip off, word_flip diag]
    unfold delta4
    rw [Nat.mul_left_comm (2^n) 2] at p
    omega
  rw [e, previewDen]
  ac_rfl

def preview4 (f : Nat → Nat → Nat) : Nat :=
  f 2 6 + 4*f 3 5 + 6*f 4 4 + 4*f 5 3 + f 6 2

theorem preview4_joint :
    preview4 (fun a _ => a*(a+1)) = 336 ∧
    preview4 (fun a b => a*b) = 240 ∧
    preview4 (fun a b => b*a) = 240 ∧
    preview4 (fun _ b => b*(b+1)) = 336 ∧
    (2*(336-288) + 2*(288-240)) * (4+4)*(4+5) =
      2*(16*8*9)*(4+2) := by decide

theorem bell_excess (v w b r : Nat) :
    (r+1)*(v+w+b+r*v)*(v+w) =
    (v+w+r*v)*(v+w+b+r*(v+w)) + r*w*b := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
  ac_rfl

theorem antisym_excess (v w b s : Nat) :
    (v+w+(v+w))*(v+w+b+v) + s*(v+w)*(v+(v+w)) =
    (v+w+b+(s+1)*(v+w))*(v+(v+w)) + w*b := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
  ac_rfl

theorem square_gap (a b : Nat) :
    a*a + b*b = a*b + b*a + (a-b)*(a-b) + (b-a)*(b-a) := by
  by_cases h : a ≤ b
  · have hb : b = a+(b-a) := by omega
    rw [Nat.sub_eq_zero_of_le h, Nat.zero_mul, Nat.add_zero]
    generalize hz : b-a = c at *
    rw [hb]
    simp only [Nat.mul_add, Nat.add_mul]
    ac_rfl
  · have ha : a = b+(a-b) := by omega
    rw [Nat.sub_eq_zero_of_le (show b ≤ a by omega), Nat.zero_mul, Nat.add_zero]
    generalize hz : a-b = c at *
    rw [ha]
    simp only [Nat.mul_add, Nat.add_mul]
    ac_rfl

theorem filter_optimum (x y u v r : Nat) :
    (u+r*v)*(x*x*v+r*u*y*y) =
    u*v*(x+r*y)*(x+r*y) + r*((x*v-u*y)*(x*v-u*y)+(u*y-x*v)*(u*y-x*v)) := by
  calc
    _ = u*v*x*x + r*r*u*v*y*y + r*((x*v)*(x*v)+(u*y)*(u*y)) := by
      simp only [Nat.add_mul,Nat.mul_add]
      ac_rfl
    _ = _ := by
      rw [square_gap (x*v) (u*y)]
      simp only [Nat.add_mul,Nat.mul_add]
      ac_rfl

theorem filter_equality (x y u v r : Nat) (hr : 0 < r) :
    (u+r*v)*(x*x*v+r*u*y*y) = u*v*(x+r*y)*(x+r*y) ↔ x*v = u*y := by
  rw [filter_optimum]
  constructor
  · intro he
    by_cases h : x*v = u*y
    · exact h
    have hg : 0 < (x*v-u*y)*(x*v-u*y) + (u*y-x*v)*(u*y-x*v) := by
      by_cases h₁ : x*v < u*y
      · have hp : 0 < u*y-x*v := by omega
        have := Nat.mul_pos hp hp
        omega
      · have hp : 0 < x*v-u*y := by omega
        have := Nat.mul_pos hp hp
        omega
    have := Nat.mul_pos hr hg
    omega
  · intro h
    rw [h]
    simp

theorem run_union (r i : Nat) (hr : 0 < r) :
    (i < r ∨ ∃ j : Nat, j < r ∧ i = j+1) ↔ i < r+1 := by
  constructor
  · intro h
    rcases h with h | ⟨j, hj, hji⟩ <;> omega
  · intro h
    by_cases h0 : i < r
    · exact Or.inl h0
    · exact Or.inr ⟨i-1, by omega, by omega⟩

def fits (L : Nat) : Nat → Nat → Prop
  | 0, r => r ≤ L
  | t+1, r => r ≤ L ∧ fits L t (r+1)

theorem run_horizon (L t r : Nat) :
    fits L t r ↔ r+t ≤ L := by
  induction t generalizing r with
  | zero => simp [fits]
  | succ t ih =>
    rw [fits, ih]
    omega

theorem horizon_exact (L r : Nat) (hr : r ≤ L) :
    fits L (L-r) r ∧ (∀ t, fits L t r → t + 1 ≤ L-r+1) := by
  constructor
  · rw [run_horizon]
    omega
  · intro t h
    rw [run_horizon] at h
    omega

def steps20 (T : Nat) (p : Nat → Nat) :=
  ∀ i, i < T → p (i+1) = p i + 1 ∨ p i = p (i+1) + 1

theorem walk_bound {T : Nat} {p : Nat → Nat} (h : steps20 T p)
    {a b : Nat} (hab : a ≤ b) (hb : b ≤ T) :
    p b ≤ p a + (b-a) ∧ p a ≤ p b + (b-a) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst a
    omega
  | succ b ih =>
    by_cases h0 : a ≤ b
    · have e := ih h0 (by omega)
      have f := h b (by omega)
      omega
    · have ha : a = b+1 := by omega
      subst a
      omega

def tent20 (n i : Nat) := if i ≤ 2*n then i else 4*n-i

theorem first_walk {n T : Nat} {p : Nat → Nat} (h : steps20 T p)
    (h0 : p 0 = 0) (hT : p T = 0)
    (hit : ∃ j, j ≤ T ∧ p j = 2*n) :
    4*n ≤ T ∧ (T = 4*n → ∀ i, i ≤ T → p i = tent20 n i) := by
  obtain ⟨j, hj, hjp⟩ := hit
  have left := walk_bound h (Nat.zero_le j) hj
  have right := walk_bound h hj (Nat.le_refl T)
  constructor
  · omega
  · intro eq i hi
    have lo := walk_bound h (Nat.zero_le i) hi
    have up := walk_bound h hi (Nat.le_refl T)
    unfold tent20
    split
    · have e := walk_bound h (show i ≤ j by omega) hj
      omega
    · have e := walk_bound h (show j ≤ i by omega) hi
      omega

theorem first_walk_attained (n : Nat) :
    steps20 (4*n) (tent20 n) ∧ tent20 n 0 = 0 ∧ tent20 n (4*n) = 0 ∧
    ∃ j, j ≤ 4*n ∧ tent20 n j = 2*n := by
  refine ⟨?_, ?_, ?_, 2*n, by omega, ?_⟩
  · intro i hi
    unfold tent20
    split <;> split <;> omega
  · unfold tent20
    split <;> omega
  · unfold tent20
    split <;> omega
  · unfold tent20
    split <;> omega

def step20 (c : Int) (p q : List Int) : List Int :=
  List.zipWith (fun x y => 22*x - 22*c*y) (0 :: q) (p ++ [0,0])

def p2 := step20 36 [1] [0,22]
def p3 := step20 63 [0,22] p2
def p4 := step20 121 p2 p3
def p5 := step20 660 p3 p4

theorem parity2 :
    p4 = [9*22^4,0,-10*22^4,0,22^4] ∧
    p5 = [0,144*22^5,0,-40*22^5,0,22^5] ∧
    (11 : Nat) < 18 ∧ (18 : Nat) < 2*11 := by decide

end BatchD
