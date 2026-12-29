import Std

namespace Jacobi

def walks (n : Nat) (t : Int) : Nat → Nat → Int
  | 0, i => if i = 0 then 1 else 0
  | k+1, i =>
    (if i = 0 then 0 else walks n t k (i-1)) +
    (if i = n then 4+t else 4) * walks n t k i +
    (if i = n then 0 else walks n t k (i+1))

theorem firstVisit (n : Nat) (t : Int) (k i : Nat) (hi : i ≤ n) (hk : k ≤ i) :
    walks n t k i = if k = i then 1 else 0 := by
  induction k generalizing i with
  | zero => simp [walks, eq_comm]
  | succ k ih =>
    have left : i-1 ≤ n := by omega
    have same : walks n t k i = 0 := by
      rw [ih i hi (by omega), if_neg (by omega)]
    rw [walks, if_neg (show i ≠ 0 by omega), ih _ left (by omega), same]
    have right : (if i = n then 0 else walks n t k (i+1)) = 0 := by
      split
      · rfl
      · rw [ih (i+1) (by omega) (by omega), if_neg (by omega)]
    rw [right, Int.mul_zero, Int.add_zero, Int.add_zero]
    split <;> split <;> omega

theorem perturbation (n : Nat) (t : Int) (k i : Nat)
    (hi : i ≤ n) (hk : k+i ≤ 2*n+1) :
    walks n t k i = walks n 0 k i + (if k+i = 2*n+1 then t else 0) := by
  induction k generalizing i with
  | zero =>
    rw [walks, walks, if_neg (show 0+i ≠ 2*n+1 by omega), Int.add_zero]
  | succ k ih =>
    have old (j : Nat) (hj : j ≤ n) (hs : k+j < 2*n+1) :
        walks n t k j = walks n 0 k j := by
      rw [ih j hj (by omega), if_neg (by omega), Int.add_zero]
    rw [walks, walks, old (i-1) (by omega) (by omega), old i hi (by omega)]
    by_cases hb : i = n
    · subst i
      have base := firstVisit n 0 k n (by omega) (by omega)
      simp only [if_true, base]
      split <;> split <;> simp only [Int.mul_one, Int.mul_zero] <;> omega
    · have ht : k+(i+1) = k+1+i := by omega
      simp only [if_neg hb]
      rw [ih (i+1) (by omega) (by omega), ht]
      omega

def dot : Nat → (Nat → Int) → (Nat → Int) → Int
  | 0, _, _ => 0
  | k+1, f, g => dot k f g + f k * g k

def spot (i : Nat) (a : Int) (j : Nat) : Int :=
  if j = i then a else 0

def entry (n : Nat) (t : Int) (i j : Nat) : Int :=
  spot (i-1) (if i = 0 then 0 else 1) j +
  spot i (if i = n then 4+t else 4) j +
  spot (i+1) 1 j

def powerColumn (size : Nat) (M : Nat → Nat → Int) : Nat → Nat → Int
  | 0, i => if i = 0 then 1 else 0
  | k+1, i => dot size (M i) (powerColumn size M k)

theorem dotAdd (size : Nat) (f h g : Nat → Int) :
    dot size (fun x => f x + h x) g = dot size f g + dot size h g := by
  induction size with
  | zero => simp [dot]
  | succ k ih =>
    simp only [dot, ih, Int.add_mul]
    omega

theorem dotSpot (size i : Nat) (a : Int) (g : Nat → Int) :
    dot size (spot i a) g = if i < size then a * g i else 0 := by
  induction size with
  | zero => simp [dot]
  | succ k ih =>
    rw [dot, ih]
    unfold spot
    by_cases he : k = i
    · subst k
      simp
    · rw [if_neg he, Int.zero_mul]
      split <;> split <;> omega

theorem dotEntry (n : Nat) (t : Int) (i : Nat) (hi : i ≤ n) (g : Nat → Int) :
    dot (n+1) (entry n t i) g =
      (if i = 0 then 0 else g (i-1)) +
      (if i = n then 4+t else 4) * g i +
      (if i = n then 0 else g (i+1)) := by
  unfold entry
  rw [dotAdd, dotAdd, dotSpot, dotSpot, dotSpot,
      if_pos (show i-1 < n+1 by omega), if_pos (show i < n+1 by omega)]
  by_cases h : i = n
  · rw [if_neg (show ¬ i+1 < n+1 by omega), if_pos h]
    split <;> simp_all
  · rw [if_pos (show i+1 < n+1 by omega), if_neg h]
    split <;> simp_all

theorem powerEq (n : Nat) (t : Int) (k i : Nat) (hi : i ≤ n) :
    powerColumn (n+1) (entry n t) k i = walks n t k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [powerColumn, walks, dotEntry n t i hi,
        ih (i-1) (by omega), ih i hi]
    by_cases he : i = n
    · simp [he]
    · rw [ih (i+1) (by omega)]

def moment (r : Nat) (t : Int) (j : Nat) := walks (r-1) t j 0

theorem matrixMoment (r : Nat) (hr : 1 ≤ r) (t : Int) (j : Nat) :
    powerColumn r (entry (r-1) t) j 0 = moment r t j := by
  have h := powerEq (r-1) t j 0 (by omega)
  rw [show r-1+1 = r by omega] at h
  exact h

theorem firstMoment (r : Nat) (hr : 1 ≤ r) (t : Int) :
    (∀ j, j < 2*r-1 → moment r t j = moment r 0 j) ∧
    moment r t (2*r-1) = moment r 0 (2*r-1) + t := by
  unfold moment
  constructor
  · intro j hj
    rw [perturbation _ t _ _ (by omega) (by omega), if_neg (by omega), Int.add_zero]
  · rw [perturbation _ t _ _ (by omega) (by omega), if_pos (by omega)]

theorem threeLaws (r : Nat) (hr : 1 ≤ r) :
    (∀ j, j < 2*r-1 →
      moment r (-1) j = moment r 0 j ∧ moment r 1 j = moment r 0 j) ∧
    moment r (-1) (2*r-1) + 1 = moment r 0 (2*r-1) ∧
    moment r 0 (2*r-1) + 1 = moment r 1 (2*r-1) := by
  have lo := firstMoment r hr (-1)
  have hi := firstMoment r hr 1
  refine ⟨fun j hj => ⟨lo.1 j hj, hi.1 j hj⟩, ?_, hi.2.symm⟩
  rw [lo.2]
  omega

def block (r : Nat) (t : Int) : List Bool → Nat → Int
  | [], j => moment r t j
  | true :: w, j => block r t w (j+1)
  | false :: w, j => 8 * block r t w j - block r t w (j+1)

def signed (t : Int) : List Bool → Int
  | [] => t
  | true :: w => signed t w
  | false :: w => -signed t w

theorem blockLaw (r : Nat) (hr : 1 ≤ r) (t : Int) (w : List Bool)
    (j : Nat) (size : j + w.length ≤ 2*r-1) :
    block r t w j = block r 0 w j +
      (if j + w.length = 2*r-1 then signed t w else 0) := by
  induction w generalizing j with
  | nil =>
    simp only [block, List.length_nil, Nat.add_zero, signed] at *
    split
    · subst j
      exact (firstMoment r hr t).2
    · rw [Int.add_zero]
      exact (firstMoment r hr t).1 j (by omega)
  | cons b w ih =>
    simp only [List.length_cons] at *
    have h : j+1+w.length = j+(w.length+1) := by omega
    cases b with
    | true =>
      rw [block, block, signed, ih (j+1) (by omega), h]
    | false =>
      rw [block, block, signed, ih j (by omega),
        if_neg (show j+w.length ≠ 2*r-1 by omega), ih (j+1) (by omega), h]
      split <;> omega

theorem blockConstant (r : Nat) (hr : 1 ≤ r) (t : Int) (w : List Bool)
    (short : w.length < 2*r-1) : block r t w 0 = block r 0 w 0 := by
  rw [blockLaw r hr t w 0 (by omega), if_neg (by omega), Int.add_zero]

theorem blockPair (r : Nat) (hr : 1 ≤ r) (t : Int) (w : List Bool)
    (size : w.length ≤ 2*r-1) :
    block r (-t) w 0 + block r t w 0 = 2 * block r 0 w 0 := by
  have opp : signed (-t) w = -signed t w := by
    clear size
    induction w with
    | nil => rfl
    | cons b w ih => cases b <;> simp only [signed, ih]
  rw [blockLaw r hr (-t) w 0 (by omega), blockLaw r hr t w 0 (by omega), opp]
  split <;> omega

abbrev Leaf := List (List Bool)

def leaf (r : Nat) (t : Int) : Leaf → Int
  | [] => 1
  | w :: ws => block r t w 0 * leaf r t ws

def critical (s : Nat) : Leaf → Nat
  | [] => 0
  | w :: ws => (if w.length = s then 1 else 0) + critical s ws

def fits (r : Nat) (ws : Leaf) : Prop :=
  (∀ w ∈ ws, w.length ≤ 2*r-1) ∧ critical (2*r-1) ws ≤ 1

theorem leafConstant (r : Nat) (hr : 1 ≤ r) (t : Int) (ws : Leaf)
    (bound : ∀ w ∈ ws, w.length ≤ 2*r-1)
    (none : critical (2*r-1) ws = 0) : leaf r t ws = leaf r 0 ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have size := bound w (by simp)
    rw [critical] at none
    have hs : w.length < 2*r-1 := by split at none <;> omega
    have ht : critical (2*r-1) ws = 0 := by omega
    have hb := ih (fun v hv => bound v (List.mem_cons_of_mem _ hv)) ht
    rw [leaf, leaf, blockConstant r hr t w hs, hb]

theorem leafPair (r : Nat) (hr : 1 ≤ r) (t : Int) (ws : Leaf)
    (admissible : fits r ws) :
    leaf r (-t) ws + leaf r t ws = 2 * leaf r 0 ws := by
  induction ws with
  | nil => simp only [leaf]; decide
  | cons w ws ih =>
    obtain ⟨bound, few⟩ := admissible
    have size := bound w (by simp)
    have tail : ∀ v ∈ ws, v.length ≤ 2*r-1 :=
      fun v hv => bound v (List.mem_cons_of_mem _ hv)
    rw [critical] at few
    simp only [leaf]
    by_cases h : w.length = 2*r-1
    · rw [if_pos h] at few
      have ht : critical (2*r-1) ws = 0 := by omega
      rw [leafConstant r hr (-t) ws tail ht, leafConstant r hr t ws tail ht,
        ← Int.add_mul, blockPair r hr t w size, Int.mul_assoc]
    · have hs : w.length < 2*r-1 := by omega
      have htail := ih ⟨tail, by omega⟩
      rw [blockConstant r hr (-t) w hs, blockConstant r hr t w hs,
          ← Int.mul_add, htail, Int.mul_left_comm]

def score (r : Nat) (t : Int) : List (Int × Leaf) → Int
  | [] => 0
  | p :: ps => p.1 * leaf r t p.2 + score r t ps

theorem scorePair (r : Nat) (hr : 1 ≤ r) (t : Int) (ps : List (Int × Leaf))
    (bound : ∀ p ∈ ps, fits r p.2) :
    score r (-t) ps + score r t ps = 2 * score r 0 ps := by
  induction ps with
  | nil => simp only [score]; decide
  | cons p ps ih =>
    have tail := ih (fun q hq => bound q (List.mem_cons_of_mem _ hq))
    have pair := leafPair r hr t p.2 (bound p (by simp))
    have hs := congrArg (fun x => p.1 * x) pair

    rw [Int.mul_add, Int.mul_left_comm] at hs
    simp only [score]
    omega

theorem hidden (r : Nat) (hr : 1 ≤ r) (ps : List (Int × Leaf))
    (bound : ∀ p ∈ ps, fits r p.2) :
    max (max (score r (-1) ps) (score r 1 ps)) (score r 0 ps) =
      max (score r (-1) ps) (score r 1 ps) := by
  have h := scorePair r hr 1 ps bound
  omega

theorem evenBefore (n : Nat) (t : Int) (k i : Nat)
    (hi : i ≤ n) (hk : k+i < 2*n+2) :
    walks n (-t) k i + walks n t k i = 2 * walks n 0 k i := by
  rw [perturbation n (-t) k i hi (by omega), perturbation n t k i hi (by omega)]
  split <;> omega

theorem evenArrival (n : Nat) (t : Int) (k i : Nat)
    (hi : i ≤ n) (hk : k+i = 2*n+2) :
    walks n (-t) k i + walks n t k i = 2 * walks n 0 k i + 2 * (t*t) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    have left :
        (if i = 0 then 0 else walks n (-t) k (i-1)) +
        (if i = 0 then 0 else walks n t k (i-1)) =
          2 * (if i = 0 then 0 else walks n 0 k (i-1)) := by
      split
      · decide
      · exact evenBefore _ _ _ _ (by omega) (by omega)
    have middle := evenBefore n t k i hi (by omega)
    rw [walks, walks, walks]
    by_cases h : i = n
    · subst i
      simp only [if_true]
      have lo : walks n (-t) k n = walks n 0 k n + -t := by
        rw [perturbation n (-t) k n (by omega) (by omega), if_pos (by omega)]
      have up : walks n t k n = walks n 0 k n + t := by
        rw [perturbation n t k n (by omega) (by omega), if_pos (by omega)]
      rw [lo, up]
      simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
      omega
    · have right := ih (i+1) (by omega) (by omega)
      simp only [if_neg h]
      omega

theorem nextMoment (r : Nat) (hr : 1 ≤ r) (t : Int) :
    moment r (-t) (2*r) + moment r t (2*r) = 2 * moment r 0 (2*r) + 2 * (t*t) := by
  exact evenArrival (r-1) t (2*r) 0 (by omega) (by omega)

def shortScore (r : Nat) (t : Int) : Int :=
  let m := moment r t (2*r-1) - moment r 0 (2*r-1)
  (-(m*m))

def longScore (r : Nat) (t : Int) : Int :=
  (moment r 1 (2*r) - moment r (-1) (2*r)) * moment r t (2*r-1) -
    2 * moment r t (2*r)

theorem revealed (r : Nat) (hr : 1 ≤ r) :
    shortScore r 0 = 0 ∧ shortScore r (-1) = -1 ∧ shortScore r 1 = -1 ∧
    longScore r 0 = longScore r (-1) + 2 ∧
    longScore r 0 = longScore r 1 + 2 := by
  have h := nextMoment r hr 1
  have lo := (firstMoment r hr (-1)).2
  have up := (firstMoment r hr 1).2
  unfold shortScore longScore
  simp only [lo, up, Int.mul_add, Int.mul_neg, Int.mul_one, Int.sub_self]
  omega

def allYes : Nat → List Bool
  | 0 => []
  | n+1 => true :: allYes n

theorem yesLength (n : Nat) : (allYes n).length = n := by
  induction n <;> simp_all [allYes]

theorem yesMoment (r : Nat) (t : Int) (n j : Nat) :
    block r t (allYes n) j = moment r t (j+n) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [allYes, block, ih, show j+1+n = j+(n+1) by omega]

def shortList (r : Nat) : List (Int × Leaf) :=
  let s := 2*r-1
  let q := moment r 0 s
  [(-1, [allYes s, allYes s]), (2*q, [allYes s]), (-(q*q), [])]

def longList (r : Nat) : List (Int × Leaf) :=
  [(moment r 1 (2*r) - moment r (-1) (2*r), [allYes (2*r-1)]),
   (-2, [allYes (2*r)])]

theorem scores (r : Nat) (t : Int) :
    score r t (shortList r) = shortScore r t ∧
    score r t (longList r) = longScore r t := by
  simp only [shortList, longList, score, shortScore, longScore, leaf,
    yesMoment, Nat.zero_add, Int.mul_one, Int.neg_mul, Int.one_mul,
    Int.mul_sub, Int.sub_mul, Int.mul_assoc]
  rw [Int.mul_comm (moment r t (2*r-1)) (moment r 0 (2*r-1))]
  omega

def cost : Leaf → Nat
  | [] => 0
  | w :: ws => w.length + cost ws

theorem lengthBounds (s : Nat) (ws : Leaf) :
    s * critical s ws ≤ cost ws ∧ ∀ w ∈ ws, w.length ≤ cost ws := by
  induction ws with
  | nil => simp [critical, cost]
  | cons w ws ih =>
    rw [critical, cost, Nat.mul_add]
    constructor
    · have h := ih.1
      split <;> simp only [Nat.mul_zero, Nat.mul_one] <;> omega
    · intro v hv
      rcases List.mem_cons.mp hv with h | h
      · subst v
        omega
      · have h' := ih.2 v h
        omega

def legal (L T : Nat) (ps : List (Int × Leaf)) : Prop :=
  ∀ p ∈ ps, cost p.2 ≤ T ∧ ∀ w ∈ p.2, w.length ≤ L

theorem noCritical (s : Nat) (ws : Leaf) (h : ∀ w ∈ ws, w.length < s) :
    critical s ws = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have lt := h w (by simp)
    rw [critical, if_neg (by omega), ih (fun v hv => h v (List.mem_cons_of_mem _ hv))]

theorem threshold (r L T : Nat) (hr : 1 ≤ r) :
    (∃ ps, legal L T ps ∧ score r (-1) ps < score r 0 ps ∧
      score r 1 ps < score r 0 ps) ↔
    (2*r-1 ≤ L ∧ 4*r-2 ≤ T) ∨ (2*r ≤ L ∧ 2*r ≤ T) := by
  constructor
  · rintro ⟨ps, leg, left, right⟩
    apply Classical.byContradiction
    intro fail
    have bound : ∀ p ∈ ps, fits r p.2 := by
      intro p hp
      have hb := leg p hp
      obtain ⟨hcnt, hlen⟩ := lengthBounds (2*r-1) p.2
      constructor
      · intro w hw
        have h := hlen w hw
        have u := hb.2 w hw
        omega
      · by_cases hl : L < 2*r-1
        · have h := noCritical (2*r-1) p.2 (fun w hw => Nat.lt_of_le_of_lt (hb.2 w hw) hl)
          omega
        · by_cases hk : 2 ≤ critical (2*r-1) p.2
          · have h := Nat.mul_le_mul_left (2*r-1) hk
            omega
          · omega
    have h := scorePair r hr 1 ps bound
    omega
  · have h := revealed r hr
    rintro (short | long)
    · refine ⟨shortList r, ?_, ?_⟩
      · simp [legal, shortList, cost, yesLength]
        omega
      · rw [(scores r (-1)).1, (scores r 1).1, (scores r 0).1]
        omega
    · refine ⟨longList r, ?_, ?_⟩
      · simp [legal, longList, cost, yesLength]
        omega
      · rw [(scores r (-1)).2, (scores r 1).2, (scores r 0).2]
        omega

end Jacobi
