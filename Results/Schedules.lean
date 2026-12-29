import Std
namespace Schedules

def tot {X : Type} (xs : List X) (f : X → Int) := (xs.map f).sum
theorem totAdd {X : Type} (xs : List X) (f g : X → Int) :
    tot xs (fun x => f x + g x) = tot xs f + tot xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [tot,List.map_cons,List.sum_cons] at *
    omega

theorem totScale {X : Type} (xs : List X) (k : Int) (f : X → Int) :
    tot xs (fun x => k * f x) = k * tot xs f := by
  induction xs with
  | nil => simp [tot]
  | cons x xs ih =>
    simp only [tot,List.map_cons,List.sum_cons,Int.mul_add] at *
    omega

theorem totNat {X : Type} (xs : List X) (f : X → Int) (hf : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ tot xs f ∧ (tot xs f = 0 ↔ ∀ x ∈ xs, f x = 0) := by
  induction xs with
  | nil => simp [tot]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := ih (fun z hz => hf z (.tail _ hz))
    have hx := hf x (.head _)
    rw [show tot (x::xs) f = f x + tot xs f by simp [tot], List.forall_mem_cons]
    rw [← b]
    omega

theorem square (u : Int) : 0 ≤ u*u ∧ (u*u=0 ↔ u=0) := by
  constructor
  · by_cases hp : 0 ≤ u
    · exact Int.mul_nonneg hp hp
    · have := Int.mul_nonneg (show 0 ≤ -u by omega) (show 0 ≤ -u by omega)
      rwa [Int.neg_mul_neg] at this
  · simp only [Int.mul_eq_zero,or_self]

abbrev Moment := Nat → Int

theorem totSub {X : Type} (xs : List X) (f g : X → Int) :
    tot xs (fun x => f x - g x) = tot xs f - tot xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [tot,List.map_cons,List.sum_cons] at *
    omega

theorem totConst {X : Type} (xs : List X) (n : Int) :
    tot xs (fun _ => n) = (xs.length:Int)*n := by
  induction xs with
  | nil => simp [tot]
  | cons x xs ih =>
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,
      Int.natCast_one,Int.add_mul,Int.one_mul] at *
    omega

theorem shortForced {X : Type} (xs : List X) (f : X → Int) (d r : Int)
    (mean : tot xs f = tot xs (fun _ => r))
    (pair : tot xs (fun x => (d-f x)*(d-f x)) = tot xs (fun _ => (d-r)*(d-r))) :
    ∀ x ∈ xs, f x = r := by
  let z := fun x => (f x-r)*(f x-r)
  have iden : (fun x => (d-f x)*(d-f x)) =
      fun x => (d-r)*(d-r) + (2*r-2*d)*(f x-r) + z x := by
    funext x
    simp only [z,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm r d,
      Int.mul_comm (f x) r, Int.mul_comm (f x) d]
    omega
  rw [iden,totAdd,totAdd,totScale xs (2*r-2*d) (fun x => f x-r),totSub xs f (fun _ => r),mean,Int.sub_self,Int.mul_zero] at pair
  have zeros := (totNat xs z (fun x _ => (square (f x-r)).1)).2.mp (by omega)
  intro x hx
  exact Int.sub_eq_zero.mp ((square (f x-r)).2.mp (zeros x hx))

def word (f : Moment) (i : Nat) : Nat → Int
  | 0 => f i
  | j+1 => word f i j - word f (i+1) j

theorem wordPoint (f r : Moment) (i j : Nat)
    (h : ∀ a, a ≤ i+j → f a = r a) : word f i j = word r i j := by
  induction j generalizing i with
  | zero => exact h i (by omega)
  | succ j ih =>
    rw [word,word,ih i (by intros;apply h;omega),ih (i+1) (by intros;apply h;omega)]

theorem wordMean (xs : List Moment) (r : Moment) (i j : Nat)
    (h : ∀ a, a ≤ i+j → tot xs (fun f => f a) = tot xs (fun _ => r a)) :
    tot xs (fun f => word f i j) = tot xs (fun _ => word r i j) := by
  induction j generalizing i with
  | zero => exact h i (by omega)
  | succ j ih =>
    simp only [word]
    rw [totSub,totSub,ih i (by intros;apply h;omega),ih (i+1) (by intros;apply h;omega)]

abbrev Blocks := List (Nat × Nat)
def calls : Blocks → Nat
  | [] => 0
  | a::l => a.1 + a.2 + calls l
def pathMass (f : Moment) : Blocks → Int
  | [] => 1
  | a::l => word f a.1 a.2 * pathMass f l

theorem pathPoint (f r : Moment) (l : Blocks)
    (h : ∀ a, a ≤ calls l → f a = r a) : pathMass f l = pathMass r l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [pathMass,pathMass,wordPoint f r _ _ (by intros;apply h;rw [calls];omega),
      ih (by intros;apply h;rw [calls];omega)]

theorem totEq {X : Type} (xs : List X) {f g : X → Int}
    (eq : ∀ x ∈ xs, f x = g x) : tot xs f = tot xs g := by
  unfold tot
  rw [List.map_congr_left eq]

theorem matchingPath (xs : List Moment) (r : Moment) (T : Nat)
    (mean : ∀ i, i ≤ T → tot xs (fun f => f i) = tot xs (fun _ => r i))
    (fixed : ∀ i, i ≤ T/2 → ∀ f ∈ xs, f i = r i)
    (l : Blocks) (limit : calls l ≤ T) :
    tot xs (fun f => pathMass f l) = tot xs (fun _ => pathMass r l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [calls] at limit
    simp only [pathMass]
    by_cases small : a.1+a.2 ≤ T/2
    · calc
        _ = tot xs (fun f => word r a.1 a.2 * pathMass f l) := by
          apply totEq
          intro f hf
          rw [wordPoint f r _ _ (fun b hb => fixed b (by omega) f hf)]
        _ = _ := by rw [totScale,totScale,ih (by omega)]
    · calc
        _ = tot xs (fun f => pathMass r l * word f a.1 a.2) := by
          apply totEq
          intro f hf
          rw [pathPoint f r l (fun b hb => fixed b (by omega) f hf),Int.mul_comm]
        _ = _ := by
          rw [Int.mul_comm (word r a.1 a.2),totScale,totScale,
            wordMean xs r _ _ (fun b hb => mean b (by omega))]

theorem oneSwitch (xs : List Moment) (r : Moment) (T : Nat)
    (mean : ∀ i, i ≤ T → tot xs (fun f => f i) = tot xs (fun _ => r i))
    (pair : ∀ i, i ≤ T/2 →
      tot xs (fun f => (r 0 - f i)*(r 0 - f i)) =
      tot xs (fun _ => (r 0 - r i)*(r 0 - r i)))
    (l : Blocks) (limit : calls l ≤ T) :
    tot xs (fun f => pathMass f l) = tot xs (fun _ => pathMass r l) :=
  matchingPath xs r T mean
    (fun i hi => shortForced xs (fun f => f i) (r 0) (r i) (mean i (by omega)) (pair i hi))
    l limit

end Schedules
