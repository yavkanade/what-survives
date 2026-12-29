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
    P.S f ≤ P.S g := by sorry

def sectors : Nat → Nat
  | 0 => 0
  | n+1 => sectors n + (2*n+1)

theorem fullRings (n : Nat) : sectors n = n*n := by sorry

theorem finalRing (n K : Nat) (lo : (n+1)*(n+1) ≤ K) (hi : K < (n+2)*(n+2)) :
    let last := K - n*n
    sectors n + last = K ∧ 2*n+1 ≤ last ∧ last < 4*(n+1) := by sorry

def kept (d : Int) (x : Int) : Int := if d ≤ 2*x then 1 else 0

theorem cutoff (d x : Int) (h : 0 ≤ x) (l : x ≤ d) :
    (d*d)*kept d x ≤ d*x + 2*(x*(d-x)) := by sorry

theorem rank27 (P : SumRule ι) (x : ι → Int) (d : Int)
    (h : ∀ i, 0 ≤ x i) (u : ∀ i, x i ≤ d) :
    (d*d)*P.S (fun i => kept d (x i)) ≤
    d*P.S x + 2*P.S (fun i => x i * (d-x i)) := by sorry

end Cutoff
