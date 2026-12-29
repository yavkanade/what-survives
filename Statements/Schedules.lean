import Std
namespace Schedules

def tot {X : Type} (xs : List X) (f : X → Int) := (xs.map f).sum
theorem totAdd {X : Type} (xs : List X) (f g : X → Int) :
    tot xs (fun x => f x + g x) = tot xs f + tot xs g := by sorry

theorem totScale {X : Type} (xs : List X) (k : Int) (f : X → Int) :
    tot xs (fun x => k * f x) = k * tot xs f := by sorry

theorem totNat {X : Type} (xs : List X) (f : X → Int) (hf : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ tot xs f ∧ (tot xs f = 0 ↔ ∀ x ∈ xs, f x = 0) := by sorry

theorem square (u : Int) : 0 ≤ u*u ∧ (u*u=0 ↔ u=0) := by sorry

abbrev Moment := Nat → Int

theorem totSub {X : Type} (xs : List X) (f g : X → Int) :
    tot xs (fun x => f x - g x) = tot xs f - tot xs g := by sorry

theorem totConst {X : Type} (xs : List X) (n : Int) :
    tot xs (fun _ => n) = (xs.length:Int)*n := by sorry

theorem shortForced {X : Type} (xs : List X) (f : X → Int) (d r : Int)
    (mean : tot xs f = tot xs (fun _ => r))
    (pair : tot xs (fun x => (d-f x)*(d-f x)) = tot xs (fun _ => (d-r)*(d-r))) :
    ∀ x ∈ xs, f x = r := by sorry

def word (f : Moment) (i : Nat) : Nat → Int
  | 0 => f i
  | j+1 => word f i j - word f (i+1) j

theorem wordPoint (f r : Moment) (i j : Nat)
    (h : ∀ a, a ≤ i+j → f a = r a) : word f i j = word r i j := by sorry

theorem wordMean (xs : List Moment) (r : Moment) (i j : Nat)
    (h : ∀ a, a ≤ i+j → tot xs (fun f => f a) = tot xs (fun _ => r a)) :
    tot xs (fun f => word f i j) = tot xs (fun _ => word r i j) := by sorry

abbrev Blocks := List (Nat × Nat)
def calls : Blocks → Nat
  | [] => 0
  | a::l => a.1 + a.2 + calls l
def pathMass (f : Moment) : Blocks → Int
  | [] => 1
  | a::l => word f a.1 a.2 * pathMass f l

theorem pathPoint (f r : Moment) (l : Blocks)
    (h : ∀ a, a ≤ calls l → f a = r a) : pathMass f l = pathMass r l := by sorry

theorem totEq {X : Type} (xs : List X) {f g : X → Int}
    (eq : ∀ x ∈ xs, f x = g x) : tot xs f = tot xs g := by sorry

theorem matchingPath (xs : List Moment) (r : Moment) (T : Nat)
    (mean : ∀ i, i ≤ T → tot xs (fun f => f i) = tot xs (fun _ => r i))
    (fixed : ∀ i, i ≤ T/2 → ∀ f ∈ xs, f i = r i)
    (l : Blocks) (limit : calls l ≤ T) :
    tot xs (fun f => pathMass f l) = tot xs (fun _ => pathMass r l) := by sorry

theorem oneSwitch (xs : List Moment) (r : Moment) (T : Nat)
    (mean : ∀ i, i ≤ T → tot xs (fun f => f i) = tot xs (fun _ => r i))
    (pair : ∀ i, i ≤ T/2 →
      tot xs (fun f => (r 0 - f i)*(r 0 - f i)) =
      tot xs (fun _ => (r 0 - r i)*(r 0 - r i)))
    (l : Blocks) (limit : calls l ≤ T) :
    tot xs (fun f => pathMass f l) = tot xs (fun _ => pathMass r l) := by sorry

end Schedules
