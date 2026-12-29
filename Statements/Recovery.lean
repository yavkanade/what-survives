import Std

namespace Recovery

abbrev Family (X : Type) := (X → Prop) → Prop
def inhabitedSet {X : Type} (A : X → Prop) := ∃ x, A x
def insertPt {X : Type} (x : X) (A : X → Prop) := fun z => z = x ∨ A z
def apart {X : Type} (far : X → X → Prop) (A B : X → Prop) :=
  ∃ x, A x ∧ ∀ y, B y → far x y
def gap {X D : Type} (beats : D → X → X → Prop) (A B : X → Prop) :=
  ∃ d x, A x ∧ ∀ y, B y → beats d x y

variable {X D : Type}
structure Admissible (C : Family X) (far : X → X → Prop) : Prop where
  nonempty : ∀ A, C A → inhabitedSet A
  farSet : ∀ x, inhabitedSet (far x) → C (far x)
  insert : ∀ A x, C A → C (insertPt x A)

def allPairs (C : Family X) (far : X → X → Prop) (beats : D → X → X → Prop) :=
  ∀ A B, C A → C B → (apart far A B ∨ apart far B A) →
    gap beats A B ∨ gap beats B A

def onePoint (far : X → X → Prop) (beats : D → X → X → Prop) :=
  ∀ x, inhabitedSet (far x) → ∃ d, ∀ y, far x y → beats d x y

theorem threshold {C : Family X} {far : X → X → Prop} {beats : D → X → X → Prop}
    (ok : Admissible C far) (ir : ∀ d x, ¬ beats d x x) :
    allPairs C far beats ↔ onePoint far beats := by sorry

theorem lowerCuts {C : Family X} {far : X → X → Prop}
    (ok : Admissible C far) {E : Type} (beats : E → D → X → X → Prop)
    (ir : ∀ e d x, ¬ beats e d x x) (U : E → Prop) :
    (∀ e, U e → allPairs C far (beats e)) ↔
    (∀ e, U e → onePoint far (beats e)) := by sorry

structure LocalModel (C : Family X) (N : X → (X → Prop) → Prop)
    (far : Nat → X → X → Prop) (beats : Nat → D → X → X → Prop) : Prop where
  sets : ∀ n, Admissible C (far n)
  ir : ∀ m d x, ¬ beats m d x x
  weaker : ∀ {m k}, m ≤ k → ∀ d x y, beats m d x y → beats k d x y
  inter : ∀ x A B, N x A → N x B → N x (fun z => A z ∧ B z)
  compact : ∀ U : X → X → Prop, (∀ x, N x (U x)) →
    ∃ s : List X, ∀ z, ∃ x ∈ s, U x z

  farLocal : ∀ n x, N x (fun z => ∀ y, far n z y → far (n+1) x y)
  scoreLocal : ∀ m d x, N x (fun z => ∀ y, beats m d x y → beats (m+1) d z y)

def exactRecovery (C : Family X) (far : Nat → X → X → Prop)
    (beats : Nat → D → X → X → Prop) :=
  ∀ n A B, C A → C B → (apart (far n) A B ∨ apart (far n) B A) →
    ∃ m, gap (beats m) A B ∨ gap (beats m) B A

theorem boundOnList (f : X → Nat) (s : List X) : ∃ b, ∀ x ∈ s, f x ≤ b := by sorry

theorem recovery_iff {C : Family X} {N : X → (X → Prop) → Prop}
    {far : Nat → X → X → Prop} {beats : Nat → D → X → X → Prop}
    (M : LocalModel C N far beats) :
    exactRecovery C far beats ↔ ∀ n, ∃ m, onePoint (far n) (beats m) := by sorry

end Recovery
