import Std

namespace Balance
variable {I J S T X : Type}

def total (xs : List X) (f : X → Nat) : Nat := (xs.map f).sum

theorem add (xs : List X) (f g : X → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by sorry

theorem mul (a : Nat) (xs : List X) (f : X → Nat) :
    total xs (fun x => a * f x) = a * total xs f := by sorry

theorem congr (xs : List X) {f g : X → Nat} (h : ∀ x ∈ xs, f x = g x) :
    total xs f = total xs g := by sorry

theorem mono (xs : List X) {f g : X → Nat} (h : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g := by sorry

theorem point (xs : List X) (x : X) (hx : x ∈ xs) (f : X → Nat) :
    f x ≤ total xs f := by sorry

theorem zeros (xs : List X) : total xs (fun _ => 0) = 0 := by sorry

theorem swap (xs : List X) (ys : List J) (f : X → J → Nat) :
    total xs (fun x => total ys (f x)) =
    total ys (fun j => total xs (fun x => f x j)) := by sorry

theorem saturated (xs : List X) (f g : X → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) (eq : total xs f = total xs g) :
    ∀ x ∈ xs, f x = g x := by sorry

structure Design (I S T J : Type) where
  src : List S
  tgt : List T
  masks : List J
  n : Nat
  m : Nat
  d : Nat
  b : Nat
  npos : 0 < n
  mpos : 0 < m
  bpos : 0 < b
  proper : b < d
  p : I → S → Nat
  q : I → T → Nat
  K : J → S → T → Nat
  hit : I → J → Bool
  legal : S → J → Bool
  possible : T → J → Bool
  pn : ∀ i, total src (p i) = n
  qn : ∀ i, total tgt (q i) = n
  kn : ∀ j ∈ masks, ∀ s ∈ src, total tgt (K j s) = m
  converts : ∀ j ∈ masks, ∀ i, hit i j = true → ∀ t ∈ tgt,
    total src (fun s => p i s * K j s t) = q i t * m
  srcCover : ∀ s ∈ src, ∀ j ∈ masks, legal s j = true →
    ∀ i, hit i j = true → 0 < p i s
  tgtCover : ∀ t ∈ tgt, ∀ j ∈ masks,
    (∀ i, hit i j = true → 0 < q i t) → possible t j = true
  regular : ∀ s ∈ src, total masks (fun j => if legal s j then 1 else 0) = d
  balanced : ∀ i s, s ∈ src → 0 < p i s →
    total masks (fun j => if legal s j && hit i j then 1 else 0) = b
  bounded : ∀ i t, t ∈ tgt →
    total masks (fun j => if possible t j && hit i j then 1 else 0) ≤ b

namespace Design

variable (M : Design I S T J)

def restricted (accept : J → Bool) (s : S) (t : T) :=
  total M.masks (fun j => if accept j then M.K j s t else 0)

def converter (s : S) := M.restricted (M.legal s) s
def retained (i : I) (s : S) := M.restricted (fun j => M.legal s j && M.hit i j) s

theorem rMass (accept : J → Bool) (s : S) (hs : s ∈ M.src) :
    total M.tgt (M.restricted accept s) =
      M.m * total M.masks (fun j => if accept j then 1 else 0) := by sorry

theorem stochastic (s : S) (hs : s ∈ M.src) :
    total M.tgt (M.converter s) = M.m * M.d := by sorry

theorem forces (s : S) (hs : s ∈ M.src) (j : J) (hj : j ∈ M.masks)
    (t : T) (ht : t ∈ M.tgt) (ok : M.legal s j = true) (hk : 0 < M.K j s t) :
    M.possible t j = true := by sorry

def joint (i : I) (t : T) := total M.src (fun s => M.p i s * M.retained i s t)
def output (i : I) (t : T) := total M.src (fun s => M.p i s * M.converter s t)

theorem rowMass (i : I) (F : S → T → Nat) (c : Nat)
    (h : ∀ s ∈ M.src, 0 < M.p i s → total M.tgt (F s) = c) :
    total M.tgt (fun t => total M.src (fun s => M.p i s * F s t)) = c*M.n := by sorry

theorem jointMass (i : I) :
    total M.tgt (M.joint i) = (M.m * M.b)*M.n := by sorry

theorem outputMass (i : I) :
    total M.tgt (M.output i) = (M.m * M.d)*M.n := by sorry

theorem jointBound (i : I) (t : T) (ht : t ∈ M.tgt) :
    M.joint i t ≤ (M.m*M.b) * M.q i t := by sorry

theorem jointExact (i : I) (t : T) (ht : t ∈ M.tgt) :
    M.joint i t = (M.m * M.b) * M.q i t := by sorry

theorem dominates (i : I) (t : T) (ht : t ∈ M.tgt) :
    (M.m*M.b) * M.q i t ≤ M.output i t := by sorry

theorem decompose :
    (∀ s ∈ M.src, total M.tgt (M.converter s) = M.m * M.d) ∧
    ∃ res : I → T → Nat, ∀ i,
      (∀ t ∈ M.tgt, M.output i t = (M.m * M.b) * M.q i t + res i t) ∧
      total M.tgt (res i) = M.m * (M.d - M.b) * M.n := by sorry

end Design
end Balance

namespace Balance
namespace Design
variable {I S T J : Type} (M : Design I S T J)

def event (f : T → Nat) (B : T → Bool) :=
  total M.tgt (fun t => if B t then f t else 0)

theorem totalVariation (i : I) (B : T → Bool) :
    M.event (M.output i) B ≤ (M.m*M.d) * M.event (M.q i) B + M.m*(M.d-M.b)*M.n ∧
    (M.m*M.d) * M.event (M.q i) B ≤ M.event (M.output i) B + M.m*(M.d-M.b)*M.n := by sorry

end Design
end Balance

namespace Subsets
variable {I : Type}

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)

theorem positive {n k : Nat} (le : k ≤ n) : 0 < choose n k := by sorry

theorem mono {n m : Nat} (le : n ≤ m) (k : Nat) : choose n k ≤ choose m k := by sorry

theorem ratio (r k : Nat) :
    (r+1) * choose r k = (k+1) * choose (r+1) (k+1) := by sorry

def masks : List I → Nat → List (List I)
  | _, 0 => [[]]
  | [], _+1 => []
  | x::xs, k+1 => (masks xs k).map (x :: ·) ++ masks xs (k+1)

theorem shape (U : List I) (k : Nat) (hu : U.Nodup)
    (j : List I) (hj : j ∈ masks U k) :
    j.Nodup ∧ j.length = k ∧ ∀ i ∈ j, i ∈ U := by sorry

theorem append (x y : List Nat) : (x ++ y).sum = x.sum + y.sum := by sorry

theorem count (U : List I) (k : Nat) (P : I → Bool) :
    ((masks U k).map (fun j => if j.all P then 1 else 0)).sum =
      choose (U.filter P).length k := by sorry

variable [DecidableEq I]

def hit (i : I) (j : List I) := decide (i ∈ j)
def legal (p : I → Nat) (j : List I) := j.all (fun i => decide (0 < p i))
def support (U : List I) (p : I → Nat) := (U.filter (fun i => decide (0 < p i))).length

theorem legal_iff (j : List I) (p : I → Nat) :
    legal p j = true ↔ ∀ i, hit i j = true → 0 < p i := by sorry

theorem dropOne (i : I) (xs : List I) (hd : xs.Nodup) (hi : i ∈ xs) :
    (xs.filter (fun x => decide (x ≠ i))).length + 1 = xs.length := by sorry

theorem partition (i : I) (L : List (List I)) (P : I → Bool) :
    (L.map (fun j => if j.all P && hit i j then 1 else 0)).sum +
    (L.map (fun j => if j.all (fun x => P x && decide (x ≠ i)) then 1 else 0)).sum =
    (L.map (fun j => if j.all P then 1 else 0)).sum := by sorry

theorem balanced {U : List I} (hu : U.Nodup) {i : I} (hi : i ∈ U)
    {p : I → Nat} (hp : 0 < p i) {r : Nat} (hs : support U p = r+1) (k : Nat) :
    ((masks U (k+1)).map (fun j => if legal p j && hit i j then 1 else 0)).sum = choose r k := by sorry

theorem bounded {U : List I} (hu : U.Nodup) {i : I} (hi : i ∈ U)
    {p : I → Nat} {r : Nat} (hs : support U p ≤ r+1) (k : Nat) :
    ((masks U (k+1)).map (fun j => if legal p j && hit i j then 1 else 0)).sum ≤ choose r k := by sorry

end Subsets

namespace Subsets
open Balance
variable {I S T : Type} [DecidableEq I]

def mass (tgt : List T) (f : T → Nat) (B : T → Bool) :=
  total tgt (fun t => if B t then f t else 0)

def applyKernel (src : List S) (p : I → S → Nat) (D : S → T → Nat) (i : I) (t : T) :=
  total src (fun s => p i s * D s t)

theorem globalConverter
    (U : List I) (hu : U.Nodup) (full : ∀ i, i ∈ U)
    (src : List S) (tgt : List T)
    (p : I → S → Nat) (q : I → T → Nat)
    {r k n m : Nat} (hk : 0 < k) (hkr : k < r)
    (hn : 0 < n) (hm : 0 < m)
    (pn : ∀ i, total src (p i) = n) (qn : ∀ i, total tgt (q i) = n)
    (ps : ∀ s ∈ src, support U (fun i => p i s) = r)
    (qs : ∀ t ∈ tgt, support U (fun i => q i t) ≤ r)
    (localExact : ∀ j : List I, j.Nodup → j.length = k →
      ∃ D : S → T → Nat,
        (∀ s ∈ src, total tgt (D s) = m) ∧
        (∀ i ∈ j, ∀ t ∈ tgt, applyKernel src p D i t = q i t * m)) :
    ∃ (b d : Nat) (D : S → T → Nat) (R : I → T → Nat),
      0 < b ∧ b < d ∧ r*b = k*d ∧
      (∀ s ∈ src, total tgt (D s) = m*d) ∧
      (∀ i, (∀ t ∈ tgt, applyKernel src p D i t = m*b*q i t + R i t) ∧
        total tgt (R i) = m*(d-b)*n) ∧
      (∀ i B, mass tgt (applyKernel src p D i) B ≤ (m*d)*mass tgt (q i) B + m*(d-b)*n ∧
        (m*d)*mass tgt (q i) B ≤ mass tgt (applyKernel src p D i) B + m*(d-b)*n) := by sorry

end Subsets
