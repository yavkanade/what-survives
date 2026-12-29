import Std

namespace Rectangle

structure Perm (n : Nat) where
  f : Nat → Nat
  g : Nat → Nat
  fg : ∀ i, f (g i) = i
  gf : ∀ i, g (f i) = i
  fix : ∀ i, n ≤ i → f i = i

theorem below {n : Nat} (p : Perm n) (i : Nat) (h : i < n) : p.f i < n := by
  by_cases e : n ≤ p.f i
  · have H := congrArg p.g (p.fix _ e)
    rw [p.gf,p.gf] at H
    omega
  · omega

theorem invBelow {n : Nat} (p : Perm n) (i : Nat) (h : i < n) : p.g i < n := by
  by_cases e : n ≤ p.g i
  · have H := p.fix _ e
    rw [p.fg] at H
    omega
  · omega

def fact : Nat → Nat
  | 0 => 1
  | k+1 => (k+1) * fact k

def sw (n a i : Nat) := if i = n then a else if i = a then n else i

theorem invol (n a i : Nat) : sw n a (sw n a i) = i := by
  unfold sw
  repeat' first | omega | split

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

theorem unrankAt (n i : Nat) : (unrank (n+1) i).f n = i % (n+1) := by
  simp [unrank,extend,Perm.fix _ n (Nat.le_refl n),sw]

theorem unrankInj (n i j : Nat) (hi : i < fact n) (hj : j < fact n)
    (h : ∀ a, a < n → (unrank n i).f a = (unrank n j).f a) : i = j := by
  induction n generalizing i j with
  | zero => simp [fact] at hi hj; omega
  | succ n ih =>
    have hm := h n (by omega)
    rw [unrankAt,unrankAt] at hm
    rw [fact] at hi hj
    have hd := ih _ _ (Nat.div_lt_of_lt_mul hi) (Nat.div_lt_of_lt_mul hj) (by
      intro a ha
      have H := h a (by omega)
      simp only [unrank,extend,hm] at H
      have HH := congrArg (sw n (j % (n+1))) H
      rw [invol,invol] at HH
      exact HH)
    have H := Nat.mod_add_div i (n+1)
    rw [hm, hd, Nat.mod_add_div] at H
    exact H.symm

def block {m : Nat} (p q : Perm m) (i : Nat) :=
  if i < m then m + p.f i else if i < 2*m then q.g (i-m) else i

theorem inverse {m : Nat} (p q : Perm m) (i : Nat) : block p q (block q p i) = i := by
  by_cases h : i < m
  · have e := below q i h
    unfold block
    rw [if_pos h, if_neg (by omega), if_pos (by omega),
        Nat.add_sub_cancel_left, q.gf]
  · by_cases h' : i < 2*m
    · have e := invBelow p (i-m) (by omega)
      unfold block
      rw [if_neg h, if_pos h', if_pos e, p.fg]
      omega
    · simp [block, h, h']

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
     (answer i j (block q p) = answer i j (block p p))) := by
  by_cases hi : i < m
  · by_cases hj : j < m
    · left; simp [answer,block,hi,hj]
    · by_cases hk : j < 2*m
      · have a := invBelow p (j-m) (by omega)
        have b := invBelow q (j-m) (by omega)
        left
        simp only [answer, block, if_pos hi, if_neg hj, if_pos hk]
        simp only [decide_eq_decide]
        omega
      · left; simp [answer,block,hi,hj,hk]
  · by_cases hj : j < m
    · by_cases hk : i < 2*m
      · have a := invBelow p (i-m) (by omega)
        have b := invBelow q (i-m) (by omega)
        left
        simp only [answer, block, if_neg hi, if_pos hj, if_pos hk]
        simp only [decide_eq_decide]
        omega
      · left; simp [answer,block,hi,hj,hk]
    · right; simp [answer,block,hi,hj]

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

theorem capacity (xs : Transcript) (d : Nat) (h : xs.length ≤ d) : num xs < 2^d := by
  induction xs generalizing d with
  | nil => exact Nat.pow_pos (by decide)
  | cons x xs ih =>
    simp only [List.length_cons] at h
    cases d with
    | zero => omega
    | succ d =>
      have e := ih d (by omega)
      rcases x with ⟨i,j,b⟩
      rw [Nat.pow_succ, num]
      split <;> omega

theorem rectangle {m : Nat} (p q : Perm m) (T : Tree)
    (h : num (transcript (block p p) T) = num (transcript (block q q) T)) :
    transcript (block p q) T = transcript (block q p) T := by
  induction T with
  | leaf => rfl
  | ask i j next ih =>
    simp only [transcript, num] at h
    have hb : answer i j (block p p) = answer i j (block q q) := by
      cases a : answer i j (block p p) <;> cases b : answer i j (block q q) <;>
        simp [a,b] at h ⊢ <;> omega
    rw [← hb] at h
    have hs := ih (answer i j (block p p)) (by omega)
    simp only [transcript]
    rcases splitQuery p q i j with ⟨a,b⟩ | ⟨a,b⟩
    · rw [a, b, ← hb, hs]
    · rw [a, b, ← hb, hs]

def separates (n : Nat) (T : Tree) :=
  ∀ p : Perm n, transcript p.f T = transcript p.g T → p.f = p.g

theorem diagonalInj {m n : Nat} (hm : 2*m ≤ n) (T : Tree) (hs : separates n T)
    (i j : Nat) (hi : i < fact m) (hj : j < fact m)
    (h : num (transcript (block (unrank m i) (unrank m i)) T) =
         num (transcript (block (unrank m j) (unrank m j)) T)) : i = j := by
  have hx := hs (embed hm (unrank m i) (unrank m j)) (rectangle _ _ T h)
  apply unrankInj m i j hi hj
  intro a ha
  have he := congrFun hx a
  simpa [embed,block,ha] using he

theorem pigeonhole (a b : Nat) (f : Nat → Nat)
    (bound : ∀ i, i < a → f i < b)
    (inj : ∀ i j, i < a → j < a → f i = f j → i = j) : a ≤ b := by
  induction a generalizing b f with
  | zero => omega
  | succ a ih =>
    have hl := bound a (by omega)
    have H : a ≤ b-1 := by
      apply ih (b-1) (fun i => if f i < f a then f i else f i - 1)
      · intro i hi
        have h := bound i (by omega)
        have h1 : f i ≠ f a := fun h => (show i ≠ a by omega) (inj i a (by omega) (by omega) h)
        split <;> omega
      · intro i j hi hj he
        have h1 : f i ≠ f a := fun h => (show i ≠ a by omega) (inj i a (by omega) (by omega) h)
        have h2 : f j ≠ f a := fun h => (show j ≠ a by omega) (inj j a (by omega) (by omega) h)
        apply inj i j (by omega) (by omega)
        split at he <;> split at he <;> omega
    omega

theorem adaptiveLower (n d : Nat) (T : Tree) (hs : separates n T)
    (hd : ∀ p : Perm n, (transcript p.f T).length ≤ d) : fact (n / 2) ≤ 2^d := by
  have hm : 2*(n / 2) ≤ n := by omega
  apply pigeonhole _ _ (fun i => num (transcript (block (unrank (n/2) i) (unrank (n/2) i)) T))
  · intro i _
    exact capacity _ _ (hd (embed hm (unrank (n/2) i) (unrank (n/2) i)))
  · exact diagonalInj hm T hs

end Rectangle
