import Std
namespace Tails

def choose : Nat → Nat → Nat
  | _,0 => 1
  | 0,_+1 => 0
  | a+1,b+1 => choose a b + choose a (b+1)

def fall (s : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => fall s k * (s-k)

theorem adjacent (s k : Nat) :
    (k+1) * choose (s+1) (k+1) = (s+1) * choose s k := by
  induction s generalizing k with
  | zero => cases k <;> simp [choose]
  | succ s ih =>
    have a : k * choose (s+1) k = (s+1) * choose s (k-1) ∨ k=0 := by
      cases k with
      | zero => exact Or.inr rfl
      | succ k => exact Or.inl (ih k)
    have b := ih k
    rw [choose, Nat.mul_add, Nat.add_mul k 1, Nat.one_mul,b]
    cases k with
    | zero => simp [choose]; omega
    | succ k =>
      rcases a with a|a
      · rw [Nat.succ_sub_one] at a
        rw [a, Nat.add_right_comm, ← Nat.mul_add, ← show choose (s+1) (k+1) = choose s k + choose s (k+1) from rfl]
        rw [Nat.add_mul (s+1) 1,Nat.one_mul]
      · omega

theorem memoryTail (s l k : Nat) (hl : k ≤ l) (hs : l ≤ s) :
    fall s k * choose (s-k) (l-k) = choose s l * fall l k := by
  induction k with
  | zero => simp [fall]
  | succ k ih =>
    have z := adjacent (s-(k+1)) (l-(k+1))
    rw [show s-(k+1)+1=s-k by omega,show l-(k+1)+1=l-k by omega] at z
    rw [fall,fall,Nat.mul_assoc,← z,Nat.mul_left_comm (fall s k),
      ih (by omega),Nat.mul_comm (l-k), Nat.mul_assoc]

abbrev Pair := Int × Int
def total (s : List Pair) (f : Pair → Int) := (s.map f).sum
def xx (a : Pair) := a.1*a.1
def yy (a : Pair) := a.2*a.2
def xy (a : Pair) := a.1*a.2
def cross (a b : Pair) := a.1*b.2+a.2*b.1

theorem intensityRow (a : Pair) (s : List Pair) :
    total s (fun b => cross a b * cross a b) =
    xx a * total s yy + yy a * total s xx +
    xy a * total s xy + xy a * total s xy := by
  induction s with
  | nil => simp [total]
  | cons b s ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    rw [ih]
    simp only [cross,xx,yy,xy,Int.mul_add,Int.add_mul]
    ac_rfl

theorem intensityFrob (s t : List Pair) :
    total s (fun a => total t (fun b => cross a b * cross a b)) =
    total s xx * total t yy + total s yy * total t xx +
    total s xy * total t xy + total s xy * total t xy := by
  induction s with
  | nil => simp [total]
  | cons a s ih =>
    have h := intensityRow a t
    simp only [total,List.map_cons,List.sum_cons] at *
    rw [h,ih]
    simp only [Int.add_mul]
    ac_rfl

theorem nonnegativeSquare (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using this

theorem totalWeighted (s : List Pair) (a : Int) (f : Pair → Int) :
    total s (fun p => a*f p) = a*total s f := by
  induction s with
  | nil => simp [total]
  | cons p s ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    rw [ih,Int.mul_add]

theorem totalMonotone (s : List Pair) (f g : Pair → Int) (h : ∀ p, f p ≤ g p) :
    total s f ≤ total s g := by
  induction s with
  | nil => exact Int.le_refl _
  | cons p s ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    exact Int.add_le_add (h p) ih

theorem pairCS (p q : Pair) : (4*xy p)*xy q ≤ cross p q * cross p q := by
  have h := nonnegativeSquare (p.1*q.2 - p.2*q.1)
  have r : xy p * xy q = (p.1*q.2)*(p.2*q.1) := by unfold xy; ac_rfl
  rw [Int.mul_assoc,r]
  unfold cross
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul, Int.mul_comm (p.2*q.1) (p.1*q.2)] at *
  omega

theorem finiteCS (s : List Pair) : total s xy * total s xy ≤ total s xx * total s yy := by
  have row (p : Pair) : (4*total s xy)*xy p ≤
      total s (fun q => cross p q * cross p q) := by
    rw [show (4*total s xy)*xy p = (4*xy p)*total s xy by ac_rfl, ← totalWeighted]
    exact totalMonotone _ _ _ (pairCS p)
  have inc := totalMonotone s _ _ row
  rw [totalWeighted,intensityFrob, Int.mul_comm (total s yy) (total s xx),Int.mul_assoc 4] at inc
  omega

theorem tailEnergy (s : List Pair) (M T u g E : Int)
    (mass : total s xx + T = M) (hg : 0 ≤ g)
    (poincare : g * (M * total s yy - total s xy * total s xy) ≤ u * E) :
    g * (T * total s yy) ≤ u * E := by
  apply Int.le_trans _ poincare
  apply Int.mul_le_mul_of_nonneg_left _ hg
  rw [← mass, Int.add_mul]
  have := finiteCS s
  omega

end Tails
