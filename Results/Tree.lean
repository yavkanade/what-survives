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
    totals d T = (leaves T, (population T)*d + charged T) ∧ leaves T ≤ population T := by
  induction T generalizing d with
  | leaf k => simp [totals,leaves,population,charged]
  | split l r ih jh =>
    obtain ⟨a,b⟩ := ih (d+1)
    obtain ⟨c,e⟩ := jh (d+1)
    simp only [totals,a,c,leaves,charged,population,Nat.mul_add,Nat.add_mul,Nat.mul_one,
      Prod.mk.injEq]
    exact ⟨⟨True.intro,by omega⟩,by omega⟩

def win (N S d p : Int) := max 0 (d*N-p*S)

theorem chordIdentity (N S k C d p : Int) :
    N*(d*k-p*C) + p*(N*C-k*S) = k*(d*N-p*S) := by
  simp only [Int.mul_sub]
  rw [show N*(d*k)=k*(d*N) by ac_rfl,show p*(N*C)=N*(p*C) by ac_rfl,
    show p*(k*S)=k*(p*S) by ac_rfl]
  omega

theorem extreme (N k e : Int) (hk : 0 ≤ k) (hN : k ≤ N) :
    k*e ≤ N*max 0 e := by
  have m : 0 ≤ max 0 e := by omega
  exact Int.le_trans
    (Int.mul_le_mul_of_nonneg_left (show e ≤ max 0 e by omega) hk)
    (Int.mul_le_mul_of_nonneg_right hN m)

theorem chord (N S k C : Int) (hn : 0 < N) (hs : 0 < S) (hk : 0 ≤ k) (hnk : k ≤ N) :
    k*S ≤ N*C ↔ ∀ d p : Int, 0 < d → 0 < p → d*k-p*C ≤ win N S d p := by
  constructor
  · intro cut d p _ hp
    have h := chordIdentity N S k C d p
    have hi := extreme N k (d*N-p*S) hk hnk
    have h' := Int.mul_nonneg (Int.le_of_lt hp) (show 0 ≤ N*C-k*S by omega)
    unfold win
    apply Int.le_of_mul_le_mul_left _ hn
    omega
  · intro h
    have z := h S N hs hn
    unfold win at z
    rw [Int.mul_comm S N,Int.mul_comm S k] at z
    omega

theorem strictChord (N S k C : Int) (hn : 0 < N) (hs : 0 < S) (hk : 0 ≤ k) (hnk : k ≤ N) :
    k*S < N*C ↔ ∀ d p : Int, 0 < d → 0 < p → d*k-p*C < win N S d p := by
  constructor
  · intro cut d p _ hp
    have h := chordIdentity N S k C d p
    have hi := extreme N k (d*N-p*S) hk hnk
    have h' := Int.mul_pos hp (show 0 < N*C-k*S by omega)
    unfold win
    apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt hn)
    omega
  · intro h
    have z := h S N hs hn
    unfold win at z
    rw [Int.mul_comm S N,Int.mul_comm S k] at z
    omega

end Tree
