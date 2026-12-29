import Std

namespace BatchF

theorem cycleMask (a b c d : Nat) (ab : a < b) (bc : b < c) (cd : c < d) :
    ¬ (c > d ↔ d > c) ∧ ¬ (b > a ↔ a > b) ∧
    (c > b ↔ d > a) ∧ (c > a ↔ d > b) ∧
    (d > b ↔ c > a) ∧ (d > a ↔ c > b) := by
  omega

def pos4 (a b c j : Fin 4) : Fin 4 :=
  if j = a then 0 else if j = b then 1 else if j = c then 2 else 3

set_option synthInstance.maxSize 2000 in
set_option maxHeartbeats 1000000 in
theorem upperFour : ∀ a b c d : Fin 4,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (a > b ↔ pos4 a b c 0 > pos4 a b c 1) →
    (c > d ↔ pos4 a b c 2 > pos4 a b c 3) →
    a = pos4 a b c 0 ∧ b = pos4 a b c 1 ∧
    c = pos4 a b c 2 ∧ d = pos4 a b c 3 := by decide

def get4 (a b c d j : Fin 4) : Fin 4 :=
  if j = 0 then a else if j = 1 then b else if j = 2 then c else d

set_option synthInstance.maxSize 2000 in
set_option maxHeartbeats 2000000 in
theorem inverseFour : ∀ a b c d : Fin 4,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∀ i : Fin 4, pos4 a b c (get4 a b c d i) = i ∧
      get4 a b c d (pos4 a b c i) = i := by decide

def misses (a b c d i j : Fin 4) : Bool :=
  decide (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    (a ≠ pos4 a b c 0 ∨ b ≠ pos4 a b c 1) ∧
    (get4 a b c d i > get4 a b c d j ↔ pos4 a b c i > pos4 a b c j))

theorem lowerFour : ∀ i j : Fin 4, i < j →
    (misses 2 3 1 0 i j || misses 0 2 3 1 i j || misses 1 2 0 3 i j) = true := by
  decide

theorem laguerreLoss (n q : Nat) (p : Nat → Nat) (j : Nat) (start : p 0 = q)
    (cap : ∀ i, i < j → p i ≤ q) (step : ∀ i, i < j → n * p (i+1) = (n-i) * p i) :
    n*q + n*q ≤ n*p j + n*p j + j*(j-1)*q := by
  induction j with
  | zero => simp [start]
  | succ j ih =>
    have h := Nat.mul_le_mul_right (p j) (show n ≤ n-j+j by omega)
    rw [Nat.add_mul, ← step j (by omega)] at h
    have hq := Nat.mul_le_mul_left j (cap j (by omega))
    have aux : j*j = j*(j-1)+j := by
      cases j with
      | zero => rfl
      | succ k => rw [Nat.succ_sub_one, Nat.mul_succ]
    have eq : Nat.succ j*(Nat.succ j-1)*q = j*(j-1)*q + j*q + j*q := by
      rw [Nat.succ_sub_one, Nat.succ_mul, aux, Nat.add_mul, Nat.add_mul]
    have prev := ih (fun i h => cap i (by omega)) (fun i h => step i (by omega))
    rw [eq]
    omega

def falling (n : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => (n-i) * falling n i

theorem laguerreProduct (n j : Nat) :
    n*n^j + n*n^j ≤ n*falling n j + n*falling n j + j*(j-1)*n^j := by
  have cap (i : Nat) : falling n i ≤ n^i := by
    induction i with
    | zero => simp [falling]
    | succ i ih =>
      rw [falling, Nat.pow_succ']
      exact Nat.mul_le_mul (by omega) ih
  let p := fun i => falling n i * n^(j-i)
  have start : p 0 = n^j := by simp [p, falling]
  have hi (i : Nat) (h : i < j) : p i ≤ n^j := by
    have he := Nat.mul_le_mul_right (n^(j-i)) (cap i)
    rw [← Nat.pow_add, show i+(j-i) = j by omega] at he
    exact he
  have step (i : Nat) (h : i < j) : n*p (i+1) = (n-i)*p i := by
    dsimp [p]
    rw [falling, show j-i = (j-(i+1))+1 by omega, Nat.pow_succ]
    ac_rfl
  have res := laguerreLoss n (n^j) p j start hi step
  simpa [p] using res

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def Hscaled (i j : Nat) : Nat :=
  choose (i+j) i * 10^(j+1) * 11^(4-(i+j))

def mulThree (a b : Nat → Nat → Nat) (i j : Nat) : Nat :=
  a i 0 * b 0 j + a i 1 * b 1 j + a i 2 * b 2 j

def cubeH := mulThree (mulThree Hscaled Hscaled) Hscaled

set_option maxHeartbeats 1000000 in
theorem cubeBox : ∀ j : Fin 3,
    let q := (cubeH 0 j.val)^2
    let x := 10 * (cubeH 1 j.val)^2
    let y := 100 * (cubeH 2 j.val)^2
    0 < q ∧ 99*q < 1000*x ∧ 1000*x < 103*q ∧
    98*q < 10000*y ∧ 10000*y < 104*q := by decide

theorem discriminant (x y q : Nat) (hx : 10000*x < 1030*q)
    (hy : 98*q < 10000*y) (hz : 10000*y < 104*q) :
    (x+2*y)*(x+2*y) < (q+x+y)*(2*y) := by
  let m := x+2*y
  have h : m ≤ 8*(2*y) := by omega
  have k : 8*m < q+x+y := by omega
  calc
    m*m ≤ m*(8*(2*y)) := Nat.mul_le_mul_left m h
    _ = 8*m*(2*y) := by rw [← Nat.mul_assoc, Nat.mul_comm m 8]
    _ < (q+x+y)*(2*y) := Nat.mul_lt_mul_of_pos_right k (by omega)

def mix (a b c : Nat) (f : Nat → Nat) : Nat := a*f 0+b*f 1+c*f 2

theorem mixPreserves (a b c : Nat) (ha : 0 < a) (u v : Nat)
    (f g : Nat → Nat) (h : ∀ j : Fin 3, u * f j.val < v * g j.val) :
    u * mix a b c f < v * mix a b c g := by
  have h0 : u*f 0 < v*g 0 := h 0
  have h1 : u*f 1 < v*g 1 := h 1
  have h2 : u*f 2 < v*g 2 := h 2
  have e0 := Nat.mul_lt_mul_of_pos_left h0 ha
  have e1 := Nat.mul_le_mul_left b (Nat.le_of_lt h1)
  have e2 := Nat.mul_le_mul_left c (Nat.le_of_lt h2)
  simp only [mix, Nat.mul_add, Nat.mul_left_comm u a, Nat.mul_left_comm u b,
    Nat.mul_left_comm u c, Nat.mul_left_comm v a, Nat.mul_left_comm v b, Nat.mul_left_comm v c]
  omega

theorem coneComparison (a b c : Nat) (ha : 0 < a) (u v : Nat)
    (f g : Nat → Nat) (h : ∀ i j : Fin 3, u * (f i.val * f j.val) < v * (g i.val * g j.val)) :
    u * (mix a b c f * mix a b c f) < v * (mix a b c g * mix a b c g) := by
  have expand (x : Nat) (l : Nat → Nat) :
      mix a b c (fun i => l i * x) = mix a b c l * x := by
    simp only [mix, Nat.add_mul, Nat.mul_assoc]
  have step (i : Fin 3) :
      u * (f i.val * mix a b c f) < v * (g i.val * mix a b c g) := by
    rw [Nat.mul_comm (f i.val), Nat.mul_comm (g i.val), ← expand, ← expand (g i.val)]
    apply mixPreserves a b c ha
    intro j
    exact h j i
  rw [← expand, ← expand (mix a b c g)]
  exact mixPreserves a b c ha u v _ _ step

set_option maxHeartbeats 2000000 in
theorem coneDiscriminant (a b c : Nat) (ha : 0 < a) :
    let q := mix a b c (cubeH 0) ^ 2
    let x := 10 * mix a b c (cubeH 1) ^ 2
    let y := 100 * mix a b c (cubeH 2) ^ 2
    (x+2*y)*(x+2*y) < (q+x+y)*(2*y) := by
  dsimp only
  apply discriminant
  · simp only [Nat.pow_two, ← Nat.mul_assoc 10000 10]
    apply coneComparison a b c ha
    decide
  · simp only [Nat.pow_two, ← Nat.mul_assoc 10000 100]
    apply coneComparison a b c ha
    decide
  · simp only [Nat.pow_two, ← Nat.mul_assoc 10000 100]
    apply coneComparison a b c ha
    decide

def mass (p : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => mass p i + p i

theorem testingGap (n w : Nat) (p q t : Nat → Nat) (hw : 0 < w)
    (cap : ∀ i, t i ≤ w)
    (e₁ : 3 * mass (fun i => (w-t i)*p i) n ≤ w * mass p n)
    (e₂ : 3 * mass (fun i => t i*q i) n ≤ w * mass p n) :
    mass p n ≤ 3 * mass (fun i => p i - q i) n := by
  have bound (k : Nat) : w * mass p k ≤
      mass (fun i => (w-t i)*p i) k +
      mass (fun i => t i*q i) k +
      w * mass (fun i => p i - q i) k := by
    induction k with
    | zero => simp [mass]
    | succ k ih =>
      have split : (w-t k)*p k + t k*p k = w*p k := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (cap k)]
      have h := Nat.mul_le_mul_left (t k) (show p k ≤ q k + (p k - q k) by omega)
      rw [Nat.mul_add] at h
      have h' := Nat.mul_le_mul_right (p k - q k) (cap k)
      simp only [mass, Nat.mul_add]
      omega
  have hn := bound n
  apply Nat.le_of_mul_le_mul_left _ hw
  rw [Nat.mul_left_comm w 3]
  omega

theorem testingL1 (n w : Nat) (p q t : Nat → Nat) (hw : 0 < w)
    (eq : mass p n = mass q n) (cap : ∀ i, t i ≤ w)
    (e₁ : 3 * mass (fun i => (w-t i)*p i) n ≤ w * mass p n)
    (e₂ : 3 * mass (fun i => t i*q i) n ≤ w * mass p n) :
    2 * mass p n ≤ 3 * mass (fun i => (p i-q i)+(q i-p i)) n := by
  have gap := testingGap n w p q t hw cap e₁ e₂
  have iden (k : Nat) :
      2 * mass (fun i => p i-q i) k + mass q k =
      mass (fun i => (p i-q i)+(q i-p i)) k + mass p k := by
    induction k with
    | zero => simp [mass]
    | succ k ih =>
      simp only [mass]
      omega
  have hd := iden n
  omega

theorem ratioReduction (D m b : Nat) (hd : 0 < D)
    (hm : m + D = D*D) (hb : b < m) :
    m*(D+1+b)*(b+1) < (m-b)*D*(b+2) ↔
    D*((b+1)*(b+1)) < m+1 := by
  have prod : Nat.succ (b*(b+2)) = (b+1)*(b+1) := by
    rw [Nat.add_mul b 1, Nat.one_mul, Nat.mul_succ, Nat.mul_succ]
    omega
  have left : m*(D+1+b)*(b+1) + b*D*(b+2) + D =
      m*D*(b+1) + D*(D*((b+1)*(b+1))) := by
    rw [show D+1+b = D+(b+1) by omega, Nat.mul_add m D, Nat.add_mul (m*D)]
    rw [Nat.mul_assoc m (b+1), Nat.mul_comm b D, Nat.mul_assoc D b,
        Nat.add_assoc (m*D*(b+1) + _)]
    rw [← Nat.mul_succ, prod, Nat.add_assoc, ← Nat.add_mul, hm, Nat.mul_assoc D D]
  have right : (m-b)*D*(b+2) + b*D*(b+2) + D =
      m*D*(b+1) + D*(m+1) := by
    rw [← Nat.add_mul, ← Nat.add_mul, Nat.sub_add_cancel (by omega), Nat.mul_succ,
        Nat.mul_succ D m, Nat.mul_comm D m, Nat.add_assoc]
  rw [← Nat.add_lt_add_iff_right (k := b*D*(b+2)), ← Nat.add_lt_add_iff_right (k := D),
      left, right, Nat.add_lt_add_iff_left, Nat.mul_lt_mul_left hd]

theorem squareThreshold (s b : Nat) (hs : 2 ≤ s) :
    (s*s)*((b+1)*(b+1)) < (s*s)*(s*s-1)+1 ↔ b+1 < s := by
  have hp : 0 < s := by omega
  have hd : 0 < s*s := Nat.mul_pos hp hp
  constructor
  · intro h
    apply Nat.lt_of_not_le
    intro he
    have hi := Nat.mul_le_mul_left (s*s) (Nat.mul_le_mul he he)
    have hlo := Nat.mul_lt_mul_of_pos_left (show s*s-1 < s*s by omega) hd
    omega
  · intro h
    have h1 := Nat.mul_lt_mul_of_pos_right h (show 0 < b+1 by omega)
    have h2 := Nat.mul_lt_mul_of_pos_left h hp
    have h3 := Nat.mul_le_mul_left (s*s) (show (b+1)*(b+1) ≤ s*s-1 by omega)
    omega

theorem orbitPeak (s m : Nat) (hs : 2 ≤ s) (hm : m + s*s = s*s*(s*s))
    (R : Nat → Nat) (hpos : ∀ b, b ≤ m → 0 < R b)
    (hrat : ∀ b, b < m →
      R (b+1) * (m*(s*s+1+b)*(b+1)) = R b * ((m-b)*(s*s)*(b+2)))
    (j : Nat) (hj : j ≤ m) :
    R j ≤ R (s-1) := by
  have hp : 0 < s := by omega
  have hd : 0 < s*s := Nat.mul_pos hp hp
  have md : m = s*s*(s*s-1) := by rw [Nat.mul_sub, Nat.mul_one]; omega
  have sm : s-1 ≤ m := by
    have hdt := Nat.mul_le_mul_left s (show 1 ≤ s by omega)
    rw [Nat.mul_one] at hdt
    have hm' := Nat.mul_le_mul_left (s*s) (show 1 ≤ s*s-1 by omega)
    rw [Nat.mul_one] at hm'
    omega
  have larger (b : Nat) (hb : b < m) : R b < R (b+1) ↔ b+1 < s := by
    have hden : 0 < m*(s*s+1+b)*(b+1) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    rw [← Nat.mul_lt_mul_right hden, hrat b hb, Nat.mul_lt_mul_left (hpos b (by omega)),
      ratioReduction (s*s) m b hd hm hb, md, squareThreshold s b hs]
  have first (k : Nat) (hk : s-1 ≤ k) (hk' : k ≤ m) : R k ≤ R (s-1) := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases he : k+1 = s-1
      · simp [he]
      · have cmp := larger k (by omega)
        have prev := ih (by omega) (by omega)
        omega
  by_cases h : s-1 ≤ j
  · exact first j h hj
  · have incr (i : Nat) (hij : j ≤ i) (hi : i ≤ s-1) : R j ≤ R i := by
      induction i with
      | zero => have h0 : j = 0 := by omega
                simp [h0]
      | succ i ih =>
        by_cases eq : j = i+1
        · simp [eq]
        · have prev := ih (by omega) (by omega)
          have cmp := larger i (by omega)
          omega
    exact incr _ (by omega) (by omega)

end BatchF
