module
public import Std
@[expose] public section
namespace TwoGraphs
variable {F : Type} [DecidableEq F] [Lean.Grind.CommRing F]
abbrev Point (F : Type) := F × F
def total {A : Type} (X : List A) (f : A → Nat) := (X.map f).sum
def grid (X : List F) (f : Point F → Nat) :=
  total X (fun a => total X (fun b => f (a,b)))
def space (X : List F) : Prop :=
  X.Nodup ∧ (∀ a, a ∈ X) ∧ 2 ≤ X.length ∧ (1 : F) ≠ 0
def fieldList (X : List F) := space X ∧ ∀ a b : F, a*b = 0 → a = 0 ∨ b = 0
def roots (X : List F) (v : F) := total X (fun x => if x*(x-v) = 0 then 1 else 0)
def optimal (X : List F) (v : F) := ∀ w, roots X w ≤ roots X v
def graph (p : Bool) (s : Point F) (x : F) :=
  s.1*x + s.2 + (if p then x*x else 0)
def through (p : Bool) (i s : Point F) : Bool := decide (i.2 = graph p s i.1)
def row (p : Bool) (i s : Point F) : Nat := if through p i s then 1 else 0
def shift (p : Bool) (u v : F) (s : Point F) : Point F :=
  if p then (s.1 + (u+v), s.2 - u*v) else (s.1 - (u+v), s.2 + u*v)
def ties (p : Bool) (i j : Point F) : Prop :=
  ∀ s : Point F,
    shift (!p) i.1 j.1 (shift p i.1 j.1 s) = s ∧
    shift p i.1 j.1 (shift (!p) i.1 j.1 s) = s ∧
    row p i s = row (!p) i (shift p i.1 j.1 s) ∧
    row p j s = row (!p) j (shift p i.1 j.1 s)
abbrev Kernel (F : Type) := Point F → Point F → Nat
def stochastic (X : List F) (m : Nat) (D : Kernel F) :=
  0 < m ∧ ∀ s, grid X (D s) = m
def output (X : List F) (p : Bool) (D : Kernel F) (i t : Point F) :=
  grid X (fun s => row p i s * D s t)
def event (X : List F) (f : Point F → Nat) (B : Point F → Bool) :=
  grid X (fun t => if B t then f t else 0)
def mix (X : List F) (p : Bool) (v : F) : Kernel F :=
  fun s t => total X (fun u => if shift p u (u+v) s = t then 1 else 0)
def within (X : List F) (p : Bool) (m : Nat) (D : Kernel F) (e : Nat) : Prop :=
  ∀ i B, event X (output X p D i) B ≤ m * event X (row (!p) i) B + e ∧
         m * event X (row (!p) i) B ≤ event X (output X p D i) B + e
def failureEvent (X : List F) (p : Bool) (m : Nat) (D : Kernel F) (e : Nat) : Prop :=
  ∃ i, event X (output X p D i) (through (!p) i) + e ≤
    m * event X (row (!p) i) (through (!p) i)
def experiment (X : List F) (p : Bool) : Prop :=
  (∀ i, grid X (row p i) = X.length) ∧
  (∀ s, grid X (fun i => row p i s) = X.length)
def averageHits (X : List F) (p : Bool) (D : Kernel F) :=
  grid X (fun i => event X (output X p D i) (through (!p) i))
def axis101 := List.finRange 101
def axis6 := List.finRange 6
def points (X : List F) := X.flatMap fun x => X.map fun y => (x,y)
def pairCount {A : Type} : List A → Nat
  | [] => 0
  | _ :: xs => xs.length + pairCount xs
variable {R : Type} [Lean.Grind.CommRing R]
def wsum {A : Type} (X : List A) (f : A → R) := (X.map f).sum
def plane (X : List F) (f : Point F → R) :=
  wsum X (fun x => wsum X (fun y => f (x,y)))
def hitWeight (X : List F) (p : Bool) (K : Point F → Point F → R) (i : Point F) :=
  plane X (fun s => plane X (fun t =>
    if through p i s && through (!p) i t then K s t else 0))
section Sums
omit [DecidableEq F] [Lean.Grind.CommRing F]
variable {A B : Type}
theorem constSum (X : List A) (n : Nat) : total X (fun _ => n) = X.length*n := by sorry

theorem splitSum (X : List A) (f g : A → Nat) :
    total X (fun x => f x + g x) = total X f + total X g := by sorry

theorem factor (X : List A) (n : Nat) (f : A → Nat) :
    total X (fun x => n * f x) = n * total X f := by sorry

theorem swap (X : List A) (Y : List B) (f : A → B → Nat) :
    total X (fun x => total Y (f x)) = total Y (fun y => total X (fun x => f x y)) := by sorry

theorem sumMono (X : List A) (f g : A → Nat) (h : ∀ x, f x ≤ g x) :
    total X f ≤ total X g := by sorry

theorem singleton [DecidableEq A] (X : List A) (hn : X.Nodup) (a : A) (ha : a ∈ X) :
    total X (fun x => if x = a then 1 else 0) = 1 := by sorry

theorem sumFilter (X : List A) (f : A → Bool) :
    total X (fun x => if f x then 1 else 0) = (X.filter f).length := by sorry

theorem gridAdd (X : List F) (f g : Point F → Nat) :
    grid X (fun i => f i + g i) = grid X f + grid X g := by sorry

theorem gridFactor (X : List F) (n : Nat) (f : Point F → Nat) :
    grid X (fun i => n * f i) = n * grid X f := by sorry

theorem gridConst (X : List F) (n : Nat) :
    grid X (fun _ => n) = X.length * X.length * n := by sorry

theorem gridMono (X : List F) (f g : Point F → Nat) (h : ∀ i, f i ≤ g i) :
    grid X f ≤ grid X g := by sorry

theorem gridSwap (X : List F) (Y : List B) (f : Point F → B → Nat) :
    grid X (fun i => total Y (f i)) = total Y (fun b => grid X (fun i => f i b)) := by sorry

theorem exchange (X : List F) (f : Point F → Point F → Nat) :
    grid X (fun i => grid X (f i)) = grid X (fun j => grid X (fun i => f i j)) := by sorry

end Sums
theorem dot (X : List F) (h : space X) (t : Point F) :
    grid X (fun s => if s = t then 1 else 0) = 1 := by sorry

theorem normalized (X : List F) (h : space X) (p : Bool) : experiment X p := by sorry

omit [DecidableEq F] in
theorem undo (p : Bool) (u v : F) (s : Point F) :
    shift (!p) u v (shift p u v s) = s := by sorry

theorem matchAt (p : Bool) (i s : Point F) (u v : F)
    (hit : i.1 = u ∨ i.1 = v) :
    row p i s = row (!p) i (shift p u v s) := by sorry

theorem pairTies (p : Bool) (i j : Point F) : ties p i j := by sorry

theorem reflectSum (X : List F) (h : space X) (a : F) (f : F → Nat) :
    total X (fun u => f (a-u)) = total X f := by sorry

theorem rootCount (X : List F) (h : space X) (v : F) (hv : optimal X v) (s t : Point F) :
    total X (fun x => if graph false s x = graph true t x then 1 else 0) ≤ roots X v := by sorry

theorem fits (X : List F) (v : F) : roots X v ≤ X.length := by sorry

theorem intersection (X : List F) (h : space X) (v : F) (hv : optimal X v) (s t : Point F) :
    grid X (fun i => row false i s * row true i t) ≤ roots X v := by sorry

theorem overlapBound (X : List F) (h : space X) (v : F) (hv : optimal X v) (p : Bool) (s t : Point F) :
    grid X (fun i => row p i s * row (!p) i t) ≤ roots X v := by sorry

theorem rearrange (X : List F) (p : Bool) (D : Kernel F) :
    averageHits X p D = grid X (fun s => grid X (fun t =>
      D s t * grid X (fun i => row p i s * row (!p) i t))) := by sorry

theorem aggregate (X : List F) (h : space X) (v : F) (hv : optimal X v) (p : Bool) (m : Nat)
    (D : Kernel F) (hd : stochastic X m D) :
    averageHits X p D ≤ X.length * X.length * (roots X v * m) := by sorry

omit [DecidableEq F] in
theorem oneSmall (X : List F) (h : space X) (f : Point F → Nat) (n : Nat)
    (low : grid X f ≤ X.length * X.length * n) : ∃ i, f i ≤ n := by sorry

theorem targetMass (X : List F) (h : space X) (p : Bool) (i : Point F) :
    event X (row p i) (through p i) = X.length := by sorry

theorem lower (X : List F) (h : space X) (v : F) (hv : optimal X v) (p : Bool) (m : Nat)
    (D : Kernel F) (hd : stochastic X m D) :
    failureEvent X p m D ((X.length - roots X v) * m) := by sorry

theorem mixer (X : List F) (h : space X) (v : F) (p : Bool) :
    stochastic X X.length (mix X p v) := by sorry

theorem preimage (X : List F) (h : space X) (v : F) (p : Bool) (i t : Point F) (u : F) :
    grid X (fun s => row p i s * (if shift p u (u+v) s = t then 1 else 0)) =
    row p i (shift (!p) u (u+v) t) := by sorry

theorem mixedOutput (X : List F) (h : space X) (v : F) (p : Bool) (i t : Point F) :
    output X p (mix X p v) i t =
    total X (fun u => row p i (shift (!p) u (u+v) t)) := by sorry

theorem retainedExact (X : List F) (h : space X) (v : F) (p : Bool) (i t : Point F)
    (ht : through (!p) i t) :
    output X p (mix X p v) i t = roots X v := by sorry

theorem retained (X : List F) (h : space X) (v : F) (p : Bool) (i t : Point F) :
    roots X v * row (!p) i t ≤ output X p (mix X p v) i t := by sorry

theorem outMass (X : List F) (h : space X) (p : Bool) (m : Nat)
    (D : Kernel F) (hd : stochastic X m D) (i : Point F) :
    grid X (output X p D i) = m * X.length := by sorry

section Events
omit [DecidableEq F] [Lean.Grind.CommRing F]
theorem complement (X : List F) (f : Point F → Nat) (B : Point F → Bool) :
    event X f B + event X f (fun t => !(B t)) = grid X f := by sorry

theorem eventDom (X : List F) (r : Nat) (f g : Point F → Nat) (B : Point F → Bool)
    (h : ∀ t, r * g t ≤ f t) : r * event X g B ≤ event X f B := by sorry

theorem losses (X : List F) (r : Nat) (f g : Point F → Nat) (B : Point F → Bool)
    (hq : r ≤ X.length) (hg : grid X g = X.length) (hf : grid X f = X.length * X.length)
    (h : ∀ t, r * g t ≤ f t) :
    event X f B ≤ X.length * event X g B + (X.length - r)*X.length ∧
    X.length * event X g B ≤ event X f B + (X.length - r)*X.length := by sorry

end Events
theorem upper (X : List F) (h : space X) (v : F) (p : Bool) :
    within X p X.length (mix X p v) ((X.length - roots X v) * X.length) := by sorry

theorem existsOptimal (X : List F) (h : space X) : ∃ v, optimal X v := by sorry

theorem ringGap (X : List F) (h : space X) (v : F) (hv : optimal X v) (p : Bool) :
    experiment X p ∧ experiment X (!p) ∧ (∀ i j : Point F, ties p i j) ∧
    stochastic X X.length (mix X p v) ∧
    (∀ i t, through (!p) i t → output X p (mix X p v) i t = roots X v) ∧
    within X p X.length (mix X p v) ((X.length - roots X v) * X.length) ∧
    ∀ m D, stochastic X m D →
      averageHits X p D ≤ X.length * X.length * (roots X v * m) ∧
      failureEvent X p m D ((X.length - roots X v) * m) := by sorry

theorem fieldRoots (X : List F) (h : fieldList X) : roots X 1 = 2 ∧ optimal X 1 := by sorry

theorem fieldGap (X : List F) (h : fieldList X) (p : Bool) :
    roots X 1 = 2 ∧ optimal X 1 ∧
    experiment X p ∧ experiment X (!p) ∧ (∀ i j : Point F, ties p i j) ∧
    stochastic X X.length (mix X p 1) ∧
    within X p X.length (mix X p 1) ((X.length - 2) * X.length) ∧
    ∀ m D, stochastic X m D →
      averageHits X p D ≤ X.length * X.length * (2*m) ∧
      failureEvent X p m D ((X.length - 2) * m) := by sorry

set_option maxRecDepth 2048 in
theorem inverse101 : ∀ x : Fin 101, x ≠ 0 → (x^99)*x = 1 := by sorry

theorem list101 : fieldList axis101 := by sorry

omit [DecidableEq F] in
theorem enumeration (X : List F) (h : space X) :
    (points X).Nodup ∧ (∀ i : Point F, i ∈ points X) ∧ (points X).length = X.length * X.length := by sorry

omit [DecidableEq F] [Lean.Grind.CommRing F] in
theorem doubleCount {A : Type} (ys : List A) :
    2 * pairCount ys + ys.length = ys.length * ys.length := by sorry

theorem example101 (p : Bool) :
    (points axis101).Nodup ∧ (∀ i : Point (Fin 101), i ∈ points axis101) ∧
    (points axis101).length = 10201 ∧ pairCount (points axis101) = 52025100 ∧
    experiment axis101 p ∧ experiment axis101 (!p) ∧
    (∀ i j : Point (Fin 101), ties p i j) ∧
    stochastic axis101 101 (mix axis101 p 1) ∧
    within axis101 p 101 (mix axis101 p 1) (99 * 101) ∧
    ∀ m D, stochastic axis101 m D →
      averageHits axis101 p D ≤ 10201 * (2*m) ∧
      failureEvent axis101 p m D (99 * m) := by sorry

theorem example6 (p : Bool) :
    roots axis6 1 = 4 ∧ optimal axis6 1 ∧
    experiment axis6 p ∧ experiment axis6 (!p) ∧
    (∀ i j : Point (Fin 6), ties p i j) ∧
    stochastic axis6 6 (mix axis6 p 1) ∧
    within axis6 p 6 (mix axis6 p 1) (2 * 6) ∧
    ∀ m D, stochastic axis6 m D →
      averageHits axis6 p D ≤ 36 * (4*m) ∧
      failureEvent axis6 p m D (2 * m) := by sorry

section Weighted
omit [DecidableEq F] [Lean.Grind.CommRing F]
variable {A B : Type}
theorem wzero (X : List A) : wsum X (fun _ => (0 : R)) = 0 := by sorry

theorem wadd (X : List A) (f g : A → R) :
    wsum X (fun x => f x + g x) = wsum X f + wsum X g := by sorry

theorem wswap (X : List A) (Y : List B) (f : A → B → R) :
    wsum X (fun x => wsum Y (f x)) = wsum Y (fun y => wsum X (fun x => f x y)) := by sorry

theorem planeSwap (X : List F) (Y : List B) (f : Point F → B → R) :
    plane X (fun i => wsum Y (f i)) = wsum Y (fun b => plane X (fun i => f i b)) := by sorry

theorem planeExchange (X : List F) (f : Point F → Point F → R) :
    plane X (fun i => plane X (f i)) = plane X (fun j => plane X (fun i => f i j)) := by sorry

theorem wcopies (X : List A) (f : A → Nat) (w : R) :
    wsum X (fun i => f i • w) = total X f • w := by sorry

theorem planeCopies (X : List F) (f : Point F → Nat) (w : R) :
    plane X (fun i => f i • w) = grid X f • w := by sorry

theorem wscale (X : List A) (n : Nat) (f : A → R) :
    wsum X (fun x => n • f x) = n • wsum X f := by sorry

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
omit [Std.LawfulOrderLT R] in
theorem wmono (X : List A) (f g : A → R) (h : ∀ x, f x ≤ g x) :
    wsum X f ≤ wsum X g := by sorry

theorem wstrict (X : List A) (ne : 0 < X.length) (f g : A → R) (h : ∀ x, f x < g x) :
    wsum X f < wsum X g := by sorry

omit [Std.LawfulOrderLT R] in
theorem planeMono (X : List F) (f g : Point F → R) (h : ∀ i, f i ≤ g i) :
    plane X f ≤ plane X g := by sorry

theorem planeStrict (X : List F) (ne : 0 < X.length) (f g : Point F → R) (h : ∀ i, f i < g i) :
    plane X f < plane X g := by sorry

omit [Std.LawfulOrderLT R] in
theorem scaleMono (n m : Nat) (w : R) (hn : n ≤ m) (hw : 0 ≤ w) :
    n • w ≤ m • w := by sorry

end Weighted
theorem groupWeights (X : List F) (p : Bool) (K : Point F → Point F → R) :
    plane X (hitWeight X p K) = plane X (fun s => plane X (fun t =>
      grid X (fun i => row p i s * row (!p) i t) • K s t)) := by sorry

theorem arbitraryWeights [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R]
    [Lean.Grind.OrderedRing R] (X : List F) (h : space X) (v : F) (hv : optimal X v) (p : Bool)
    (K : Point F → Point F → R) (nonneg : ∀ s t, 0 ≤ K s t) (unit : ∀ s, plane X (K s) = 1) :
    plane X (hitWeight X p K) ≤ plane X (fun _ => roots X v • (1 : R)) ∧
    ∃ i, hitWeight X p K i ≤ roots X v • (1 : R) := by sorry

end TwoGraphs
