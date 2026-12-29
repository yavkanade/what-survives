import Std
namespace Cutoff

structure SumRule (ι : Type) where
  S : (ι → Int) → Int
  add : ∀ f g, S (fun i => f i + g i) = S f + S g
  sub : ∀ f g, S (fun i => f i - g i) = S f - S g
  scale : ∀ a f, S (fun i => a * f i) = a * S f
  pos : ∀ f, (∀ i, 0 ≤ f i) → 0 ≤ S f

variable {ι κ : Type}

theorem monotone (P : SumRule ι) (f g : ι → Int) (h : ∀ i, f i ≤ g i) :
    P.S f ≤ P.S g := by
  have h' := P.pos (fun i => g i - f i) (by intro i; have := h i; omega)
  rw [P.sub] at h'; omega

def sectors : Nat → Nat
  | 0 => 0
  | n+1 => sectors n + (2*n+1)

theorem fullRings (n : Nat) : sectors n = n*n := by
  induction n with
  | zero => rfl
  | succ n h => rw [sectors,h,Nat.add_mul,Nat.mul_add]; omega

theorem finalRing (n K : Nat) (lo : (n+1)*(n+1) ≤ K) (hi : K < (n+2)*(n+2)) :
    let last := K - n*n
    sectors n + last = K ∧ 2*n+1 ≤ last ∧ last < 4*(n+1) := by
  rw [fullRings]
  simp only [Nat.add_mul,Nat.mul_add] at *
  omega

def kept (d : Int) (x : Int) : Int := if d ≤ 2*x then 1 else 0

theorem cutoff (d x : Int) (h : 0 ≤ x) (l : x ≤ d) :
    (d*d)*kept d x ≤ d*x + 2*(x*(d-x)) := by
  unfold kept
  split
  · next a =>
    have p := Int.mul_nonneg (show 0 ≤ 2*x-d by omega) (show 0 ≤ d-x by omega)
    simp only [Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_one,Int.mul_comm x d] at *
    omega
  · rw [Int.mul_zero]
    have p := Int.mul_nonneg (show 0 ≤ d by omega) h
    have q := Int.mul_nonneg h (show 0 ≤ d-x by omega)
    omega

theorem rank27 (P : SumRule ι) (x : ι → Int) (d : Int)
    (h : ∀ i, 0 ≤ x i) (u : ∀ i, x i ≤ d) :
    (d*d)*P.S (fun i => kept d (x i)) ≤
    d*P.S x + 2*P.S (fun i => x i * (d-x i)) := by
  rw [← P.scale, ← P.scale, ← P.scale, ← P.add]
  exact monotone P _ _ (fun i => cutoff d _ (h i) (u i))

end Cutoff
