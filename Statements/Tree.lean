import Std
namespace Tree

inductive PartialTree where
  | leaf (extra : Nat)
  | split (l r : PartialTree)
def population : PartialTree → Nat
  | .leaf k => k+1
  | .split l r => population l + population r
def leaves : PartialTree → Nat
  | .leaf _ => 1
  | .split l r => leaves l + leaves r
def charged : PartialTree → Nat
  | .leaf _ => 0
  | .split l r => population l + population r + charged l + charged r
def totals : Nat → PartialTree → Nat × Nat
  | d,.leaf k => (1, (k+1)*d)
  | d,.split l r =>
    let a := totals (d+1) l
    let b := totals (d+1) r
    (a.1 + b.1, a.2 + b.2)
theorem leafLaw (T : PartialTree) (d : Nat) :
    totals d T = (leaves T, (population T)*d + charged T) ∧ leaves T ≤ population T := by sorry

def win (N S d p : Int) := max 0 (d*N-p*S)

theorem chordIdentity (N S k C d p : Int) :
    N*(d*k-p*C) + p*(N*C-k*S) = k*(d*N-p*S) := by sorry

theorem extreme (N k e : Int) (hk : 0 ≤ k) (hN : k ≤ N) :
    k*e ≤ N*max 0 e := by sorry

theorem chord (N S k C : Int) (hn : 0 < N) (hs : 0 < S) (hk : 0 ≤ k) (hnk : k ≤ N) :
    k*S ≤ N*C ↔ ∀ d p : Int, 0 < d → 0 < p → d*k-p*C ≤ win N S d p := by sorry

theorem strictChord (N S k C : Int) (hn : 0 < N) (hs : 0 < S) (hk : 0 ≤ k) (hnk : k ≤ N) :
    k*S < N*C ↔ ∀ d p : Int, 0 < d → 0 < p → d*k-p*C < win N S d p := by sorry

end Tree
