import Std

namespace Rectangle

structure Perm (n : Nat) where
  f : Nat → Nat
  g : Nat → Nat
  fg : ∀ i, f (g i) = i
  gf : ∀ i, g (f i) = i
  fix : ∀ i, n ≤ i → f i = i

theorem below {n : Nat} (p : Perm n) (i : Nat) (h : i < n) : p.f i < n := by sorry

theorem invBelow {n : Nat} (p : Perm n) (i : Nat) (h : i < n) : p.g i < n := by sorry

def fact : Nat → Nat
  | 0 => 1
  | k+1 => (k+1) * fact k

def sw (n a i : Nat) := if i = n then a else if i = a then n else i

theorem invol (n a i : Nat) : sw n a (sw n a i) = i := by sorry

def extend {n : Nat} (p : Perm n) (a : Nat) (h : a ≤ n) : Perm (n+1) where
  f i := sw n a (p.f i)
  g i := p.g (sw n a i)
  fg i := by rw [p.fg, invol]
  gf i := by rw [invol, p.gf]
  fix i hi := by
    rw [p.fix i (by omega)]
    unfold sw
    repeat' first | omega | split

def unrank : (n : Nat) → Nat → Perm n
  | 0, _ => ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  | n+1, i => extend (unrank n (i / (n+1))) (i % (n+1))
              (Nat.le_of_lt_succ (Nat.mod_lt _ (by omega)))

theorem unrankAt (n i : Nat) : (unrank (n+1) i).f n = i % (n+1) := by sorry

theorem unrankInj (n i j : Nat) (hi : i < fact n) (hj : j < fact n)
    (h : ∀ a, a < n → (unrank n i).f a = (unrank n j).f a) : i = j := by sorry

def block {m : Nat} (p q : Perm m) (i : Nat) :=
  if i < m then m + p.f i else if i < 2*m then q.g (i-m) else i

theorem inverse {m : Nat} (p q : Perm m) (i : Nat) : block p q (block q p i) = i := by sorry

def embed {m n : Nat} (h : 2*m ≤ n) (p q : Perm m) : Perm n where
  f := block p q
  g := block q p
  fg := inverse p q
  gf := inverse q p
  fix i hi := by simp [block, show ¬i < m by omega, show ¬i < 2*m by omega]

def answer (i j : Nat) (f : Nat → Nat) := decide (f i > f j)

theorem splitQuery {m : Nat} (p q : Perm m) (i j : Nat) :
    ((answer i j (block p q) = answer i j (block p p)) ∧
     (answer i j (block q p) = answer i j (block q q))) ∨
    ((answer i j (block p q) = answer i j (block q q)) ∧
     (answer i j (block q p) = answer i j (block p p))) := by sorry

inductive Tree where
  | leaf
  | ask (i j : Nat) (next : Bool → Tree)

abbrev Transcript := List (Nat × Nat × Bool)

def transcript (f : Nat → Nat) : Tree → Transcript
  | .leaf => []
  | .ask i j next =>
      let b := answer i j f
      (i,j,b) :: transcript f (next b)

def num : Transcript → Nat
  | [] => 0
  | (_,_,b)::xs => (if b then 1 else 0) + 2 * num xs

theorem capacity (xs : Transcript) (d : Nat) (h : xs.length ≤ d) : num xs < 2^d := by sorry

theorem rectangle {m : Nat} (p q : Perm m) (T : Tree)
    (h : num (transcript (block p p) T) = num (transcript (block q q) T)) :
    transcript (block p q) T = transcript (block q p) T := by sorry

def separates (n : Nat) (T : Tree) :=
  ∀ p : Perm n, transcript p.f T = transcript p.g T → p.f = p.g

theorem diagonalInj {m n : Nat} (hm : 2*m ≤ n) (T : Tree) (hs : separates n T)
    (i j : Nat) (hi : i < fact m) (hj : j < fact m)
    (h : num (transcript (block (unrank m i) (unrank m i)) T) =
         num (transcript (block (unrank m j) (unrank m j)) T)) : i = j := by sorry

theorem pigeonhole (a b : Nat) (f : Nat → Nat)
    (bound : ∀ i, i < a → f i < b)
    (inj : ∀ i j, i < a → j < a → f i = f j → i = j) : a ≤ b := by sorry

theorem adaptiveLower (n d : Nat) (T : Tree) (hs : separates n T)
    (hd : ∀ p : Perm n, (transcript p.f T).length ≤ d) : fact (n / 2) ≤ 2^d := by sorry

end Rectangle
