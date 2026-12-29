import Std

namespace Halves

def side (k i : Nat) := decide (i < k)

structure Agree (n k : Nat) (f g : Nat → Nat) : Prop where
  bf : ∀ i, i < n → f i < n
  bg : ∀ i, i < n → g i < n
  fg : ∀ i, i < n → f (g i) = i
  gf : ∀ i, i < n → g (f i) = i
  ord : ∀ i j, i < n → j < n → side k i = side k j → (f i < f j ↔ g i < g j)

theorem swap {n k : Nat} {f g : Nat → Nat} (h : Agree n k f g) : Agree n k g f := by sorry

theorem onto (n : Nat) (P : Nat → Prop) (u : Nat → Nat)
    (closed : ∀ i, i < n → P i → u i < n ∧ P (u i))
    (inj : ∀ i j, i < n → j < n → P i → P j → u i = u j → i = j)
    (a : Nat) (ha : a < n) (hp : P a) : ∃ i, i < n ∧ P i ∧ u i = a := by sorry

theorem stays {n k : Nat} {f g : Nat → Nat} (h : Agree n k f g)
    (i : Nat) (hi : i < n) (e : side k (f i) = side k i) : side k (g i) = side k i := by sorry

theorem sameSide {n k : Nat} {f g : Nat → Nat} (h : Agree n k f g)
    (i : Nat) (hi : i < n) : side k (f i) = side k (g i) := by sorry

theorem noLess {n k : Nat} {f g : Nat → Nat} (h : Agree n k f g)
    (i : Nat) (hi : i < n) : ¬ f i < g i := by sorry

theorem fixedLabel {n k : Nat} {f g : Nat → Nat} (h : Agree n k f g)
    (i : Nat) (hi : i < n) : f i = g i := by sorry

def pairs (lo : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | m+1 => pairs lo m ++ (List.range m).map fun j => (lo+j,lo+m)

theorem pairsSize (lo m : Nat) : 2 * (pairs lo m).length = m*(m-1) := by sorry

theorem pairsCover (lo m i j : Nat) (hi : lo ≤ i) (lt : i < j) (hj : j < lo + m) :
    (i,j) ∈ pairs lo m := by sorry

def design (n k : Nat) := pairs 0 k ++ pairs k (n-k)

theorem designSize (n k : Nat) : (design n k).length = k*(k-1)/2 + (n-k)*(n-k-1)/2 := by sorry

theorem designSeparates (n k : Nat) (f g : Nat → Nat)
    (bf : ∀ i, i < n → f i < n) (bg : ∀ i, i < n → g i < n)
    (fg : ∀ i, i < n → f (g i) = i) (gf : ∀ i, i < n → g (f i) = i)
    (queries : ∀ i j, (i,j) ∈ design n k → (f i > f j ↔ g i > g j)) :
    ∀ i, i < n → f i = g i := by sorry

end Halves
