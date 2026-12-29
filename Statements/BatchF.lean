import Std

namespace BatchF

theorem cycleMask (a b c d : Nat) (ab : a < b) (bc : b < c) (cd : c < d) :
    ¬ (c > d ↔ d > c) ∧ ¬ (b > a ↔ a > b) ∧
    (c > b ↔ d > a) ∧ (c > a ↔ d > b) ∧
    (d > b ↔ c > a) ∧ (d > a ↔ c > b) := by sorry

def pos4 (a b c j : Fin 4) : Fin 4 :=
  if j = a then 0 else if j = b then 1 else if j = c then 2 else 3

set_option synthInstance.maxSize 2000 in
set_option maxHeartbeats 1000000 in
theorem upperFour : ∀ a b c d : Fin 4,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (a > b ↔ pos4 a b c 0 > pos4 a b c 1) →
    (c > d ↔ pos4 a b c 2 > pos4 a b c 3) →
    a = pos4 a b c 0 ∧ b = pos4 a b c 1 ∧
    c = pos4 a b c 2 ∧ d = pos4 a b c 3 := by sorry

def get4 (a b c d j : Fin 4) : Fin 4 :=
  if j = 0 then a else if j = 1 then b else if j = 2 then c else d

set_option synthInstance.maxSize 2000 in
set_option maxHeartbeats 2000000 in
theorem inverseFour : ∀ a b c d : Fin 4,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∀ i : Fin 4, pos4 a b c (get4 a b c d i) = i ∧
      get4 a b c d (pos4 a b c i) = i := by sorry

def misses (a b c d i j : Fin 4) : Bool :=
  decide (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    (a ≠ pos4 a b c 0 ∨ b ≠ pos4 a b c 1) ∧
    (get4 a b c d i > get4 a b c d j ↔ pos4 a b c i > pos4 a b c j))

theorem lowerFour : ∀ i j : Fin 4, i < j →
    (misses 2 3 1 0 i j || misses 0 2 3 1 i j || misses 1 2 0 3 i j) = true := by sorry

theorem laguerreLoss (n q : Nat) (p : Nat → Nat) (j : Nat) (start : p 0 = q)
    (cap : ∀ i, i < j → p i ≤ q) (step : ∀ i, i < j → n * p (i+1) = (n-i) * p i) :
    n*q + n*q ≤ n*p j + n*p j + j*(j-1)*q := by sorry

def falling (n : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => (n-i) * falling n i

theorem laguerreProduct (n j : Nat) :
    n*n^j + n*n^j ≤ n*falling n j + n*falling n j + j*(j-1)*n^j := by sorry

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
    98*q < 10000*y ∧ 10000*y < 104*q := by sorry

theorem discriminant (x y q : Nat) (hx : 10000*x < 1030*q)
    (hy : 98*q < 10000*y) (hz : 10000*y < 104*q) :
    (x+2*y)*(x+2*y) < (q+x+y)*(2*y) := by sorry

def mix (a b c : Nat) (f : Nat → Nat) : Nat := a*f 0+b*f 1+c*f 2

theorem mixPreserves (a b c : Nat) (ha : 0 < a) (u v : Nat)
    (f g : Nat → Nat) (h : ∀ j : Fin 3, u * f j.val < v * g j.val) :
    u * mix a b c f < v * mix a b c g := by sorry

theorem coneComparison (a b c : Nat) (ha : 0 < a) (u v : Nat)
    (f g : Nat → Nat) (h : ∀ i j : Fin 3, u * (f i.val * f j.val) < v * (g i.val * g j.val)) :
    u * (mix a b c f * mix a b c f) < v * (mix a b c g * mix a b c g) := by sorry

set_option maxHeartbeats 2000000 in
theorem coneDiscriminant (a b c : Nat) (ha : 0 < a) :
    let q := mix a b c (cubeH 0) ^ 2
    let x := 10 * mix a b c (cubeH 1) ^ 2
    let y := 100 * mix a b c (cubeH 2) ^ 2
    (x+2*y)*(x+2*y) < (q+x+y)*(2*y) := by sorry

def mass (p : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => mass p i + p i

theorem testingGap (n w : Nat) (p q t : Nat → Nat) (hw : 0 < w)
    (cap : ∀ i, t i ≤ w)
    (e₁ : 3 * mass (fun i => (w-t i)*p i) n ≤ w * mass p n)
    (e₂ : 3 * mass (fun i => t i*q i) n ≤ w * mass p n) :
    mass p n ≤ 3 * mass (fun i => p i - q i) n := by sorry

theorem testingL1 (n w : Nat) (p q t : Nat → Nat) (hw : 0 < w)
    (eq : mass p n = mass q n) (cap : ∀ i, t i ≤ w)
    (e₁ : 3 * mass (fun i => (w-t i)*p i) n ≤ w * mass p n)
    (e₂ : 3 * mass (fun i => t i*q i) n ≤ w * mass p n) :
    2 * mass p n ≤ 3 * mass (fun i => (p i-q i)+(q i-p i)) n := by sorry

theorem ratioReduction (D m b : Nat) (hd : 0 < D)
    (hm : m + D = D*D) (hb : b < m) :
    m*(D+1+b)*(b+1) < (m-b)*D*(b+2) ↔
    D*((b+1)*(b+1)) < m+1 := by sorry

theorem squareThreshold (s b : Nat) (hs : 2 ≤ s) :
    (s*s)*((b+1)*(b+1)) < (s*s)*(s*s-1)+1 ↔ b+1 < s := by sorry

theorem orbitPeak (s m : Nat) (hs : 2 ≤ s) (hm : m + s*s = s*s*(s*s))
    (R : Nat → Nat) (hpos : ∀ b, b ≤ m → 0 < R b)
    (hrat : ∀ b, b < m →
      R (b+1) * (m*(s*s+1+b)*(b+1)) = R b * ((m-b)*(s*s)*(b+2)))
    (j : Nat) (hj : j ≤ m) :
    R j ≤ R (s-1) := by sorry

end BatchF
