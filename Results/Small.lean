import Std

namespace BatchC.Small

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1000

def scale : Nat := 100000000

def steps (a : Nat) : Nat → Nat
  | 0 => scale
  | k+1 => let x := steps a k; (x+a/x)/2

def root (n i : Nat) : Nat :=
  let a := scale^2*(n+1)/(n+1-i)
  min (steps a 6) (steps a 7)

def rootOK (n i : Nat) : Bool :=
  let y := root n i
  decide (y*y*(n+1-i) ≤ scale^2*(n+1)) &&
  decide (scale^2*(n+1) < (y+1)*(y+1)*(n+1-i))

def allRoots (n : Nat) : Nat → Bool
  | 0 => true
  | k+1 => rootOK n k && allRoots n k

def choose (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => choose n k * (n-k) / (k+1)

def factorial : Nat → Nat
  | 0 => 1
  | k+1 => (k+1) * factorial k

def allChoose (n : Nat) : Nat → Bool
  | 0 => true
  | k+1 => (choose n k * factorial k * factorial (n-k) == factorial n) && allChoose n k

theorem chooseBounds (n k : Nat) (h : allChoose n k = true) :
    ∀ i : Nat, i < k → choose n i * factorial i * factorial (n-i) = factorial n := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    rw [allChoose, Bool.and_eq_true, beq_iff_eq] at h
    intro i hi
    by_cases he : i = k
    · subst i; exact h.1
    · exact ih h.2 i (by omega)

def weighted (n q : Nat) : Nat → Nat
  | 0 => 0
  | i+1 =>
    choose n i * root n i * (q-i) + weighted n q i

def homog (u n : Nat) : Nat → Nat
  | 0 => 0
  | t+1 =>
    let k := min (t+1) (n-t)
    let e := weighted n (n-t) k
    let o := weighted n (t+1) k
    ((u+1)*e + u*o) * (u+1)^(2*(n-t-1)) * u^(2*t) + homog u n t

def left (u n : Nat) := (homog u n n)^2
def right (u n : Nat) := scale^2*n^2*((u+1)^2 + u^2)^(2*n-1)
def base : Nat := 2^768

def higher : Nat → Nat → Nat → Bool
  | 0, a,b => a == 0 && b == 0
  | d+1,a,b => decide (b%base < a%base) && higher d (a/base) (b/base)

def check (n : Nat) : Bool :=
  let a := left base n
  let b := right base n
  allRoots n (n/2+1) && allChoose n (n/2+1) && decide (left 1 n < base) && decide (right 1 n < base) &&
    (a%base == b%base) && higher (4*n-2) (a/base) (b/base)
def eval : List Nat → Nat → Nat
  | [], _ => 0
  | a::as', x => a + x * eval as' x

def coeff : List Nat → Nat → Nat
  | [], _ => 0
  | a::_, 0 => a
  | _::as', k+1 => coeff as' k

def digit (v k : Nat) := (v / base^k)%base

theorem digitCoeff (as' : List Nat) (h : eval as' 1 < base) (k : Nat) :
    digit (eval as' base) k = coeff as' k := by
  induction as' generalizing k with
  | nil => simp [digit, eval, coeff]
  | cons a cs ih =>
    simp only [eval,Nat.one_mul] at h
    cases k with
    | zero =>
      simp only [digit,Nat.pow_zero,Nat.div_one,eval,coeff,Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    | succ k =>
      have hpos : 0 < base := by omega
      have hdiv : a/base = 0 := Nat.div_eq_of_lt (by omega)
      unfold digit
      rw [Nat.pow_succ',← Nat.div_div_eq_div_mul,eval,Nat.add_mul_div_left _ _ hpos,
        hdiv, Nat.zero_add, coeff]
      exact ih (by omega) k

def poly (p : Nat → Nat) : Prop := ∃ cs, ∀ x, eval cs x = p x

theorem constP (a : Nat) : poly (fun _ => a) := by
  exact ⟨[a], by simp [eval]⟩

theorem varP : poly (fun x => x) := by
  exact ⟨[0,1], by simp [eval]⟩

def add : List Nat → List Nat → List Nat
  | [], b => b
  | a::as', [] => a::as'
  | a::as', b::bs => (a+b)::add as' bs

theorem evalAdd (a b : List Nat) (x : Nat) : eval (add a b) x = eval a x + eval b x := by
  induction a generalizing b with
  | nil => simp [add,eval]
  | cons c cs ih =>
    cases b with
    | nil => simp [add,eval]
    | cons d ds =>
      simp only [add,eval,ih,Nat.mul_add]
      omega

theorem addP {p q : Nat → Nat} (hp : poly p) (hq : poly q) :
    poly (fun x => p x + q x) := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  exact ⟨add a b, fun x => by rw [evalAdd, ha, hb]⟩

theorem evalScale (a : Nat) (b : List Nat) (x : Nat) :
    eval (b.map (a * ·)) x = a * eval b x := by
  induction b with
  | nil => simp [eval]
  | cons d ds ih =>
    simp only [List.map_cons,eval,ih,Nat.mul_add,Nat.mul_left_comm x a]

theorem mulP {p q : Nat → Nat} (hp : poly p) (hq : poly q) :
    poly (fun x => p x * q x) := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hq
  simp only [← ha, ← hb]
  clear ha hb
  induction a with
  | nil => simpa only [eval,Nat.zero_mul] using constP 0
  | cons c cs ih =>
    obtain ⟨l,hl⟩ := ih
    refine ⟨add (b.map (c * ·)) (0::l),fun x => ?_⟩
    simp only [evalAdd,evalScale,eval,hl,Nat.add_mul,Nat.mul_assoc,Nat.zero_add]

theorem powP {p : Nat → Nat} (hp : poly p) (k : Nat) : poly (fun x => p x ^ k) := by
  induction k with
  | zero => simpa using constP 1
  | succ k ih => simpa only [Nat.pow_succ] using mulP ih hp

theorem homogP (n t : Nat) : poly (fun u => homog u n t) := by
  induction t with
  | zero => exact constP 0
  | succ t ih =>
    have D := addP varP (constP 1)
    exact addP (mulP (mulP (addP (mulP D (constP _)) (mulP varP (constP _)))
      (powP D _)) (powP varP _)) ih

theorem leftP (n : Nat) : poly (fun u => left u n) := powP (homogP n n) 2

theorem rightP (n : Nat) : poly (fun u => right u n) :=
  mulP (constP (scale^2*n^2)) (powP (addP (powP (addP varP (constP 1)) 2)
    (powP varP 2)) (2*n-1))

theorem allRootBounds (n k : Nat) (h : allRoots n k = true) :
    ∀ i : Nat, i < k →
    root n i * root n i * (n+1-i) ≤ scale^2*(n+1) ∧
    scale^2*(n+1) < (root n i+1)*(root n i+1)*(n+1-i) := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    rw [allRoots, Bool.and_eq_true] at h
    intro i hi
    by_cases he : i=k
    · subst i
      simpa only [rootOK, Bool.and_eq_true, decide_eq_true_eq] using h.1
    · exact ih h.2 i (by omega)

theorem highDigits (d a b : Nat) (h : higher d a b = true) :
    ∀ i : Nat, i < d → digit b i < digit a i := by
  induction d generalizing a b with
  | zero => intro i hi; omega
  | succ d ih =>
    rw [higher, Bool.and_eq_true, decide_eq_true_eq] at h
    intro i hi
    cases i with
    | zero => simpa only [digit,Nat.pow_zero,Nat.div_one] using h.1
    | succ i =>
      have g := ih _ _ h.2 i (by omega)
      simpa only [digit,Nat.pow_succ',Nat.div_div_eq_div_mul] using g

theorem highZero (d a b : Nat) (h : higher d a b = true) :
    ∀ i : Nat, d ≤ i → digit a i = 0 ∧ digit b i = 0 := by
  induction d generalizing a b with
  | zero =>
    simp only [higher, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1,h.2,digit]
  | succ d ih =>
    rw [higher, Bool.and_eq_true] at h
    intro i hi
    cases i with
    | zero => omega
    | succ i =>
      have g := ih _ _ h.2 i (by omega)
      simpa only [digit,Nat.pow_succ',Nat.div_div_eq_div_mul] using g

theorem certificate (n : Nat) (h : check n = true) :
    (∀ i : Nat, i ≤ n/2 →
       root n i * root n i * (n+1-i) ≤ scale^2*(n+1) ∧
       scale^2*(n+1) < (root n i+1)*(root n i+1)*(n+1-i)) ∧
    (∀ i : Nat, i ≤ n/2 → choose n i * factorial i * factorial (n-i) = factorial n) ∧
    ∃ a b : List Nat,
      (∀ x, eval a x = left x n) ∧ (∀ x, eval b x = right x n) ∧
      coeff a 0 = coeff b 0 ∧
      (∀ j : Nat, 1 ≤ j → j ≤ 4*n-2 → coeff b j < coeff a j) ∧
      ∀ j : Nat, 4*n-2 < j → coeff a j = 0 ∧ coeff b j = 0 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hr,hc⟩,hl⟩,hu⟩,he⟩,hd⟩ := h
  obtain ⟨a,ha⟩ := leftP n
  obtain ⟨b,hb⟩ := rightP n
  change ∀ x, eval a x = left x n at ha
  change ∀ x, eval b x = right x n at hb
  rw [← ha 1] at hl
  rw [← hb 1] at hu
  refine ⟨fun i hi => allRootBounds _ _ hr i (by omega),
    fun i hi => chooseBounds _ _ hc i (by omega),a,b,ha,hb,?_,?_,?_⟩
  · rw [← digitCoeff a hl,← digitCoeff b hu,ha,hb]
    simpa only [digit,Nat.pow_zero,Nat.div_one] using he
  · intro j hj hk
    cases j with
    | zero => omega
    | succ i =>
      rw [← digitCoeff a hl,← digitCoeff b hu,ha,hb]
      have g := highDigits _ _ _ hd i (by omega)
      simpa only [digit,Nat.pow_succ',Nat.div_div_eq_div_mul] using g
  · intro j hj
    cases j with
    | zero => omega
    | succ i =>
      rw [← digitCoeff a hl,← digitCoeff b hu,ha,hb]
      have g := highZero _ _ _ hd i (by omega)
      simpa only [digit,Nat.pow_succ',Nat.div_div_eq_div_mul] using g

theorem n02 : check 2 = true := by decide

theorem n03 : check 3 = true := by decide

theorem n04 : check 4 = true := by decide

theorem n05 : check 5 = true := by decide

theorem n06 : check 6 = true := by decide

theorem n07 : check 7 = true := by decide

theorem n08 : check 8 = true := by decide

theorem n09 : check 9 = true := by decide

theorem n10 : check 10 = true := by decide

theorem n11 : check 11 = true := by decide

theorem n12 : check 12 = true := by decide

theorem n13 : check 13 = true := by decide

theorem n14 : check 14 = true := by decide

theorem n15 : check 15 = true := by decide

theorem n16 : check 16 = true := by decide

theorem n17 : check 17 = true := by decide

theorem n18 : check 18 = true := by decide

theorem n19 : check 19 = true := by decide

theorem n20 : check 20 = true := by decide

theorem n21 : check 21 = true := by decide

theorem n22 : check 22 = true := by decide

theorem n23 : check 23 = true := by decide

theorem n24 : check 24 = true := by decide

theorem n25 : check 25 = true := by decide

theorem n26 : check 26 = true := by decide

theorem n27 : check 27 = true := by decide

theorem n28 : check 28 = true := by decide

theorem n29 : check 29 = true := by decide

theorem n30 : check 30 = true := by decide

theorem n31 : check 31 = true := by decide

theorem n32 : check 32 = true := by decide

theorem n33 : check 33 = true := by decide

theorem n34 : check 34 = true := by decide

theorem n35 : check 35 = true := by decide

theorem n36 : check 36 = true := by decide

theorem n37 : check 37 = true := by decide

theorem n38 : check 38 = true := by decide

theorem n39 : check 39 = true := by decide

theorem n40 : check 40 = true := by decide

theorem n41 : check 41 = true := by decide

theorem n42 : check 42 = true := by decide

theorem n43 : check 43 = true := by decide

theorem n44 : check 44 = true := by decide

theorem n45 : check 45 = true := by decide

theorem n46 : check 46 = true := by decide

theorem n47 : check 47 = true := by decide

theorem n48 : check 48 = true := by decide

theorem n49 : check 49 = true := by decide

theorem n50 : check 50 = true := by decide

theorem n51 : check 51 = true := by decide

theorem n52 : check 52 = true := by decide

theorem n53 : check 53 = true := by decide

theorem n54 : check 54 = true := by decide

theorem n55 : check 55 = true := by decide

theorem n56 : check 56 = true := by decide

theorem n57 : check 57 = true := by decide

theorem n58 : check 58 = true := by decide

theorem n59 : check 59 = true := by decide

theorem n60 : check 60 = true := by decide

theorem n61 : check 61 = true := by decide

theorem n62 : check 62 = true := by decide

theorem n63 : check 63 = true := by decide

theorem n64 : check 64 = true := by decide

theorem n65 : check 65 = true := by decide

theorem n66 : check 66 = true := by decide

theorem n67 : check 67 = true := by decide

theorem n68 : check 68 = true := by decide

theorem n69 : check 69 = true := by decide

theorem n70 : check 70 = true := by decide

theorem n71 : check 71 = true := by decide

theorem n72 : check 72 = true := by decide

theorem n73 : check 73 = true := by decide

theorem n74 : check 74 = true := by decide

theorem n75 : check 75 = true := by decide

theorem n76 : check 76 = true := by decide

theorem n77 : check 77 = true := by decide

theorem n78 : check 78 = true := by decide

theorem n79 : check 79 = true := by decide

theorem n80 : check 80 = true := by decide

theorem n81 : check 81 = true := by decide

theorem n82 : check 82 = true := by decide

theorem n83 : check 83 = true := by decide

theorem n84 : check 84 = true := by decide

theorem n85 : check 85 = true := by decide

theorem n86 : check 86 = true := by decide

theorem n87 : check 87 = true := by decide

theorem n88 : check 88 = true := by decide

theorem n89 : check 89 = true := by decide

theorem n90 : check 90 = true := by decide

theorem n91 : check 91 = true := by decide

theorem n92 : check 92 = true := by decide

theorem n93 : check 93 = true := by decide

theorem n94 : check 94 = true := by decide

theorem n95 : check 95 = true := by decide

theorem n96 : check 96 = true := by decide

theorem n97 : check 97 = true := by decide

theorem n98 : check 98 = true := by decide

theorem n99 : check 99 = true := by decide

theorem smallSizes (n : Nat) (lo : 2 ≤ n) (hi : n < 100) :
    (∀ i : Nat, i ≤ n/2 →
       root n i * root n i * (n+1-i) ≤ scale^2*(n+1) ∧
       scale^2*(n+1) < (root n i+1)*(root n i+1)*(n+1-i)) ∧
    (∀ i : Nat, i ≤ n/2 → choose n i * factorial i * factorial (n-i) = factorial n) ∧
    ∃ a b : List Nat,
      (∀ x, eval a x = left x n) ∧ (∀ x, eval b x = right x n) ∧
      coeff a 0 = coeff b 0 ∧
      (∀ j : Nat, 1 ≤ j → j ≤ 4*n-2 → coeff b j < coeff a j) ∧
      ∀ j : Nat, 4*n-2 < j → coeff a j = 0 ∧ coeff b j = 0 := by
  apply certificate
  match n with
  | 0 => omega
  | 1 => omega
  | 2 => exact n02
  | 3 => exact n03
  | 4 => exact n04
  | 5 => exact n05
  | 6 => exact n06
  | 7 => exact n07
  | 8 => exact n08
  | 9 => exact n09
  | 10 => exact n10
  | 11 => exact n11
  | 12 => exact n12
  | 13 => exact n13
  | 14 => exact n14
  | 15 => exact n15
  | 16 => exact n16
  | 17 => exact n17
  | 18 => exact n18
  | 19 => exact n19
  | 20 => exact n20
  | 21 => exact n21
  | 22 => exact n22
  | 23 => exact n23
  | 24 => exact n24
  | 25 => exact n25
  | 26 => exact n26
  | 27 => exact n27
  | 28 => exact n28
  | 29 => exact n29
  | 30 => exact n30
  | 31 => exact n31
  | 32 => exact n32
  | 33 => exact n33
  | 34 => exact n34
  | 35 => exact n35
  | 36 => exact n36
  | 37 => exact n37
  | 38 => exact n38
  | 39 => exact n39
  | 40 => exact n40
  | 41 => exact n41
  | 42 => exact n42
  | 43 => exact n43
  | 44 => exact n44
  | 45 => exact n45
  | 46 => exact n46
  | 47 => exact n47
  | 48 => exact n48
  | 49 => exact n49
  | 50 => exact n50
  | 51 => exact n51
  | 52 => exact n52
  | 53 => exact n53
  | 54 => exact n54
  | 55 => exact n55
  | 56 => exact n56
  | 57 => exact n57
  | 58 => exact n58
  | 59 => exact n59
  | 60 => exact n60
  | 61 => exact n61
  | 62 => exact n62
  | 63 => exact n63
  | 64 => exact n64
  | 65 => exact n65
  | 66 => exact n66
  | 67 => exact n67
  | 68 => exact n68
  | 69 => exact n69
  | 70 => exact n70
  | 71 => exact n71
  | 72 => exact n72
  | 73 => exact n73
  | 74 => exact n74
  | 75 => exact n75
  | 76 => exact n76
  | 77 => exact n77
  | 78 => exact n78
  | 79 => exact n79
  | 80 => exact n80
  | 81 => exact n81
  | 82 => exact n82
  | 83 => exact n83
  | 84 => exact n84
  | 85 => exact n85
  | 86 => exact n86
  | 87 => exact n87
  | 88 => exact n88
  | 89 => exact n89
  | 90 => exact n90
  | 91 => exact n91
  | 92 => exact n92
  | 93 => exact n93
  | 94 => exact n94
  | 95 => exact n95
  | 96 => exact n96
  | 97 => exact n97
  | 98 => exact n98
  | 99 => exact n99
  | _ + 100 => omega

end BatchC.Small
