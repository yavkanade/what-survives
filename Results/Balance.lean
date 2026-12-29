import Std

namespace Balance
variable {I J S T X : Type}

def total (xs : List X) (f : X → Nat) : Nat := (xs.map f).sum

theorem add (xs : List X) (f g : X → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total,List.map_cons,List.sum_cons] at *; omega

theorem mul (a : Nat) (xs : List X) (f : X → Nat) :
    total xs (fun x => a * f x) = a * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total,List.map_cons,List.sum_cons,Nat.mul_add] at *
    rw [ih]

theorem congr (xs : List X) {f g : X → Nat} (h : ∀ x ∈ xs, f x = g x) :
    total xs f = total xs g := by
  unfold total
  rw [List.map_congr_left h]

theorem mono (xs : List X) {f g : X → Nat} (h : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [total,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem point (xs : List X) (x : X) (hx : x ∈ xs) (f : X → Nat) :
    f x ≤ total xs f := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    rcases List.mem_cons.mp hx with rfl | h
    · omega
    · have := ih h; omega

theorem zeros (xs : List X) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => change 0 + total xs (fun _ => 0) = 0; omega

theorem swap (xs : List X) (ys : List J) (f : X → J → Nat) :
    total xs (fun x => total ys (f x)) =
    total ys (fun j => total xs (fun x => f x j)) := by
  induction xs with
  | nil => exact (zeros ys).symm
  | cons x xs ih =>
    change total ys (f x) + total xs (fun x => total ys (f x)) =
      total ys (fun j => f x j + total xs (fun u => f u j))
    rw [ih,add]

theorem saturated (xs : List X) (f g : X → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) (eq : total xs f = total xs g) :
    ∀ x ∈ xs, f x = g x := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have h' : ∀ x ∈ ys, f x ≤ g x := fun x hx => h x (by simp [hx])
    have le := mono ys h'
    have head := h y (by simp)
    change f y + total ys f = g y + total ys g at eq
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · exact ih h' (by omega) _ hmem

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
      M.m * total M.masks (fun j => if accept j then 1 else 0) := by
  unfold restricted
  rw [swap M.tgt M.masks (fun t j => if accept j then M.K j s t else 0), ← mul]
  apply congr
  intro j hj
  cases h : accept j with
  | true => simp [M.kn j hj s hs]
  | false => simp [zeros]

theorem stochastic (s : S) (hs : s ∈ M.src) :
    total M.tgt (M.converter s) = M.m * M.d := by
  rw [converter, rMass M _ s hs, M.regular s hs]

theorem forces (s : S) (hs : s ∈ M.src) (j : J) (hj : j ∈ M.masks)
    (t : T) (ht : t ∈ M.tgt) (ok : M.legal s j = true) (hk : 0 < M.K j s t) :
    M.possible t j = true := by
  apply M.tgtCover t ht j hj
  intro i hi
  have h := point M.src s hs (fun v => M.p i v * M.K j v t)
  rw [M.converts j hj i hi t ht] at h
  have pos := Nat.lt_of_lt_of_le (Nat.mul_pos (M.srcCover s hs j hj ok i hi) hk) h
  exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at pos

def joint (i : I) (t : T) := total M.src (fun s => M.p i s * M.retained i s t)
def output (i : I) (t : T) := total M.src (fun s => M.p i s * M.converter s t)

theorem rowMass (i : I) (F : S → T → Nat) (c : Nat)
    (h : ∀ s ∈ M.src, 0 < M.p i s → total M.tgt (F s) = c) :
    total M.tgt (fun t => total M.src (fun s => M.p i s * F s t)) = c*M.n := by
  rw [swap M.tgt M.src (fun t s => M.p i s * F s t), ← M.pn i, ← mul]
  apply congr
  intro s hs
  rw [mul (M.p i s) M.tgt (F s)]
  by_cases h0 : M.p i s = 0
  · simp [h0]
  · rw [h s hs (Nat.pos_of_ne_zero h0), Nat.mul_comm]

theorem jointMass (i : I) :
    total M.tgt (M.joint i) = (M.m * M.b)*M.n := by
  apply M.rowMass i (M.retained i)
  intro s hs hp
  rw [retained, rMass M _ s hs, M.balanced i s hs hp]

theorem outputMass (i : I) :
    total M.tgt (M.output i) = (M.m * M.d)*M.n := by
  exact M.rowMass i M.converter _ fun s hs _ => M.stochastic s hs

theorem jointBound (i : I) (t : T) (ht : t ∈ M.tgt) :
    M.joint i t ≤ (M.m*M.b) * M.q i t := by
  let f (j : J) (s : S) :=
    M.p i s * (if M.legal s j && M.hit i j then M.K j s t else 0)
  have rearrange : M.joint i t = total M.masks (fun j => total M.src (f j)) := by
    rw [swap M.masks M.src f]
    apply congr
    intro s _
    exact (mul (M.p i s) M.masks
      (fun j => if M.legal s j && M.hit i j then M.K j s t else 0)).symm
  let valid (j : J) : Nat := if M.possible t j && M.hit i j then 1 else 0
  have col : ∀ j ∈ M.masks, total M.src (f j) ≤ M.q i t*M.m * valid j := by
    intro j hj
    by_cases ha : (M.possible t j && M.hit i j) = true
    · have hc := M.converts j hj i (Bool.and_eq_true _ _ |>.mp ha).2 t ht
      simp only [valid,ha,if_true,Nat.mul_one]
      rw [← hc]
      apply mono
      intro s _
      unfold f
      split <;> simp
    · have h0 : total M.src (f j) = 0 := by
        rw [← zeros M.src]
        apply congr
        intro s hs
        unfold f
        split
        · next h =>
          have hh := (Bool.and_eq_true _ _).mp h
          have hz : M.K j s t = 0 := by
            apply Classical.byContradiction
            intro hk
            exact ha ((Bool.and_eq_true _ _).mpr
              ⟨M.forces s hs j hj t ht hh.1 (Nat.pos_of_ne_zero hk),hh.2⟩)
          simp [hz]
        · simp
      rw [h0]
      exact Nat.zero_le _
  rw [rearrange]
  apply Nat.le_trans (mono _ col)
  rw [mul (M.q i t*M.m) M.masks valid]
  have eq : M.m * M.b * M.q i t = M.q i t * M.m * M.b := by ac_rfl
  rw [eq]
  exact Nat.mul_le_mul_left _ (M.bounded i t ht)

theorem jointExact (i : I) (t : T) (ht : t ∈ M.tgt) :
    M.joint i t = (M.m * M.b) * M.q i t := by
  apply saturated M.tgt (M.joint i) (fun v => (M.m*M.b)*M.q i v)
     (M.jointBound i) _ t ht
  rw [M.jointMass,mul (M.m*M.b) M.tgt (M.q i),M.qn]

theorem dominates (i : I) (t : T) (ht : t ∈ M.tgt) :
    (M.m*M.b) * M.q i t ≤ M.output i t := by
  rw [← M.jointExact i t ht]
  apply mono
  intro s _
  apply Nat.mul_le_mul_left
  apply mono
  intro j _
  cases h : M.legal s j <;> cases h' : M.hit i j <;> simp [h,h']

theorem decompose :
    (∀ s ∈ M.src, total M.tgt (M.converter s) = M.m * M.d) ∧
    ∃ res : I → T → Nat, ∀ i,
      (∀ t ∈ M.tgt, M.output i t = (M.m * M.b) * M.q i t + res i t) ∧
      total M.tgt (res i) = M.m * (M.d - M.b) * M.n := by
  refine ⟨M.stochastic, fun i t => M.output i t - (M.m*M.b)*M.q i t, ?_⟩
  intro i
  have heq : ∀ t ∈ M.tgt, M.output i t = M.m*M.b*M.q i t +
      (M.output i t - M.m*M.b*M.q i t) :=
    fun t ht => (Nat.add_sub_of_le (M.dominates i t ht)).symm
  refine ⟨heq, ?_⟩
  have row := congr M.tgt heq
  rw [M.outputMass, add, mul (M.m*M.b) M.tgt (M.q i), M.qn] at row
  rw [Nat.mul_sub, Nat.sub_mul]
  rw [row, Nat.add_sub_cancel_left]
end Design
end Balance

namespace Balance
namespace Design
variable {I S T J : Type} (M : Design I S T J)

def event (f : T → Nat) (B : T → Bool) :=
  total M.tgt (fun t => if B t then f t else 0)

theorem totalVariation (i : I) (B : T → Bool) :
    M.event (M.output i) B ≤ (M.m*M.d) * M.event (M.q i) B + M.m*(M.d-M.b)*M.n ∧
    (M.m*M.d) * M.event (M.q i) B ≤ M.event (M.output i) B + M.m*(M.d-M.b)*M.n := by
  obtain ⟨r,h⟩ := M.decompose.2
  have summation : M.event (M.output i) B =
      (M.m*M.b)*M.event (M.q i) B + M.event (r i) B := by
    unfold event
    rw [← mul,← add]
    apply congr
    intro t ht
    cases hB : B t <;> simp [hB,(h i).1 t ht]
  have upper (f : T → Nat) : M.event f B ≤ total M.tgt f := by
    apply mono
    intro t _
    split <;> simp
  have res := upper (r i)
  rw [(h i).2] at res
  have q := upper (M.q i)
  rw [M.qn] at q
  have q' := Nat.mul_le_mul_left (M.m*(M.d-M.b)) q
  have norm : M.m*M.d = M.m*M.b + M.m*(M.d-M.b) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt M.proper)]
  rw [summation,norm,Nat.add_mul]
  omega
end Design
end Balance

namespace Subsets
variable {I : Type}

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)

theorem positive {n k : Nat} (le : k ≤ n) : 0 < choose n k := by
  induction n generalizing k with
  | zero => have h : k = 0 := by omega
            rw [h, choose]; omega
  | succ n ih =>
    cases k with
    | zero => rw [choose]; omega
    | succ k => rw [choose]; have := ih (k:=k) (by omega); omega

theorem mono {n m : Nat} (le : n ≤ m) (k : Nat) : choose n k ≤ choose m k := by
  induction le with
  | refl => exact Nat.le_refl _
  | step h ih =>
    apply Nat.le_trans ih
    cases k with
    | zero => simp [choose]
    | succ k => rw [choose]; omega

theorem ratio (r k : Nat) :
    (r+1) * choose r k = (k+1) * choose (r+1) (k+1) := by
  induction r generalizing k with
  | zero => cases k <;> simp [choose]
  | succ r ih =>
    cases k with
    | zero =>
      have h := ih 0
      simp only [choose, Nat.one_mul, Nat.mul_one] at h ⊢
      omega
    | succ k =>
      rw [show choose (r+2) (k+1+1) = choose (r+1) (k+1) + choose (r+1) (k+1+1) from by rw [choose], choose, Nat.succ_mul, Nat.mul_add,
         ih k, ih (k+1)]
      simp only [show choose (r+1) (k+1) = choose r k + choose r (k+1) from by rw [choose], Nat.succ_mul, Nat.mul_add]
      omega

def masks : List I → Nat → List (List I)
  | _, 0 => [[]]
  | [], _+1 => []
  | x::xs, k+1 => (masks xs k).map (x :: ·) ++ masks xs (k+1)

theorem shape (U : List I) (k : Nat) (hu : U.Nodup)
    (j : List I) (hj : j ∈ masks U k) :
    j.Nodup ∧ j.length = k ∧ ∀ i ∈ j, i ∈ U := by
  induction U generalizing j k with
  | nil =>
    cases k with
    | zero => simp [masks] at hj; simp [hj]
    | succ k => simp [masks] at hj
  | cons x xs ih =>
    cases k with
    | zero => simp [masks] at hj; simp [hj]
    | succ k =>
      obtain ⟨hx,hxs⟩ := List.nodup_cons.mp hu
      rw [masks, List.mem_append, List.mem_map] at hj
      rcases hj with ⟨l,hl,rfl⟩ | hj
      · obtain ⟨hd,hc,hs⟩ := ih k hxs l hl
        refine ⟨List.nodup_cons.mpr ⟨fun he => hx (hs x he),hd⟩,by simp [hc],?_⟩
        intro i hi
        exact List.mem_cons.mpr ((List.mem_cons.mp hi).imp_right (hs i))
      · obtain ⟨hd,hc,hs⟩ := ih _ hxs j hj
        exact ⟨hd,hc,fun i hi => List.mem_cons_of_mem _ (hs i hi)⟩

theorem append (x y : List Nat) : (x ++ y).sum = x.sum + y.sum := by
  induction x with
  | nil => simp
  | cons a x ih => simp [ih,Nat.add_assoc]

theorem count (U : List I) (k : Nat) (P : I → Bool) :
    ((masks U k).map (fun j => if j.all P then 1 else 0)).sum =
      choose (U.filter P).length k := by
  induction U generalizing k with
  | nil => cases k <;> simp [masks, choose]
  | cons x xs ih =>
    cases k with
    | zero => simp [masks, choose]
    | succ k =>
      rw [masks, List.map_append, append, List.map_map, ih (k+1)]
      cases h : P x with
      | true =>
        simp only [List.filter_cons, h, ↓reduceIte, List.length_cons, Function.comp_def,
          List.all_cons, Bool.true_and]
        rw [ih, choose]
      | false =>
        have z (l : List (List I)) : (l.map (fun _ => 0 : List I → Nat)).sum = 0 := by
          induction l <;> simp_all only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
            Nat.zero_add]
        simp [List.filter_cons, h, Function.comp_def,z]

variable [DecidableEq I]

def hit (i : I) (j : List I) := decide (i ∈ j)
def legal (p : I → Nat) (j : List I) := j.all (fun i => decide (0 < p i))
def support (U : List I) (p : I → Nat) := (U.filter (fun i => decide (0 < p i))).length

theorem legal_iff (j : List I) (p : I → Nat) :
    legal p j = true ↔ ∀ i, hit i j = true → 0 < p i := by
  simp [legal, hit, List.all_eq_true]

theorem dropOne (i : I) (xs : List I) (hd : xs.Nodup) (hi : i ∈ xs) :
    (xs.filter (fun x => decide (x ≠ i))).length + 1 = xs.length := by
  induction xs with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.nodup_cons.mp hd
    by_cases h : x = i
    · subst x
      have e : xs.filter (fun x => decide (x ≠ i)) = xs :=
        List.filter_eq_self.mpr (fun x h => decide_eq_true fun he => hx (he ▸ h))
      rw [List.filter_cons,if_neg (by simp),e,List.length_cons]
    · have h' := ih hxs ((List.mem_cons.mp hi).resolve_left (Ne.symm h))
      rw [List.filter_cons, if_pos (decide_eq_true h), List.length_cons, List.length_cons,h']

theorem partition (i : I) (L : List (List I)) (P : I → Bool) :
    (L.map (fun j => if j.all P && hit i j then 1 else 0)).sum +
    (L.map (fun j => if j.all (fun x => P x && decide (x ≠ i)) then 1 else 0)).sum =
    (L.map (fun j => if j.all P then 1 else 0)).sum := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    have e : j.all (fun x => P x && decide (x ≠ i)) = true ↔
        j.all P = true ∧ i ∉ j := by
      simp only [List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq]
      constructor
      · exact fun h => ⟨fun x hx => (h x hx).1,fun hi => (h i hi).2 rfl⟩
      · exact fun h x hx => ⟨h.1 x hx,fun he => h.2 (he ▸ hx)⟩
    simp only [List.map_cons,List.sum_cons]
    simp only [e]
    simp [hit] at ih
    by_cases hi : i ∈ j <;> cases hp : j.all P <;> simp [hi,hit] <;> omega

theorem balanced {U : List I} (hu : U.Nodup) {i : I} (hi : i ∈ U)
    {p : I → Nat} (hp : 0 < p i) {r : Nat} (hs : support U p = r+1) (k : Nat) :
    ((masks U (k+1)).map (fun j => if legal p j && hit i j then 1 else 0)).sum = choose r k := by
  let P := fun x => decide (0 < p x)
  have h := partition i (masks U (k+1)) P
  have hd := dropOne i (U.filter P) (hu.filter _) (List.mem_filter.mpr ⟨hi,decide_eq_true hp⟩)
  change (U.filter P).length = r + 1 at hs
  rw [hs,Nat.succ.injEq] at hd
  rw [List.filter_filter] at hd
  rw [show (fun x => decide (x ≠ i) && P x) = (fun x => P x && decide (x ≠ i)) from funext fun _ => Bool.and_comm _ _] at hd
  rw [count, count, hs, hd, choose] at h
  exact Nat.add_right_cancel h

theorem bounded {U : List I} (hu : U.Nodup) {i : I} (hi : i ∈ U)
    {p : I → Nat} {r : Nat} (hs : support U p ≤ r+1) (k : Nat) :
    ((masks U (k+1)).map (fun j => if legal p j && hit i j then 1 else 0)).sum ≤ choose r k := by
  by_cases hp : 0 < p i
  · have hpos : 0 < support U p := by
      unfold support
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hi, decide_eq_true hp⟩)
    rw [balanced hu hi hp (r := support U p - 1) (by omega) k]
    exact mono (by omega) k
  · have z (L : List (List I)) :
        (L.map (fun j => if legal p j && hit i j then 1 else 0)).sum = 0 := by
      induction L with
      | nil => rfl
      | cons j L ih =>
        have h : ¬ (legal p j && hit i j) = true :=
          fun e => hp ((legal_iff j p).mp (Bool.and_eq_true_iff.mp e).1 i (Bool.and_eq_true_iff.mp e).2)
        rw [List.map_cons,List.sum_cons,if_neg h,ih]
    rw [z]
    exact Nat.zero_le _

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
        (m*d)*mass tgt (q i) B ≤ mass tgt (applyKernel src p D i) B + m*(d-b)*n) := by
  classical
  cases k with
  | zero => omega
  | succ k =>
    cases r with
    | zero => omega
    | succ r =>
      have good (j : List I) (hj : j ∈ masks U (k+1)) :=
        localExact j (shape U _ hu j hj).1 (shape U _ hu j hj).2.1
      let K (j : List I) := if hj : j ∈ masks U (k+1) then (good j hj).choose else fun _ _ => 0
      have ks (j : List I) (hj : j ∈ masks U (k+1)) :
          (∀ s ∈ src, total tgt (K j s) = m) ∧
          (∀ i ∈ j, ∀ t ∈ tgt, applyKernel src p (K j) i t = q i t * m) := by
        unfold K
        rw [dif_pos hj]
        exact (good j hj).choose_spec
      have bpos : 0 < choose r k := positive (by omega)
      have proper : choose r k < choose (r+1) (k+1) := by
        rw [choose]
        have h : 0 < choose r (k+1) := positive (by omega)
        omega
      let M : Design I S T (List I) := {
        src := src, tgt := tgt, masks := masks U (k+1)
        n := n, m := m, d := choose (r+1) (k+1), b := choose r k
        npos := hn, mpos := hm, bpos := bpos, proper := proper
        p := p, q := q, K := K, hit := hit
        legal := fun s => legal (fun i => p i s)
        possible := fun t => legal (fun i => q i t)
        pn := pn, qn := qn
        kn := fun j hj => (ks j hj).1
        converts := fun j hj i hi => (ks j hj).2 i (of_decide_eq_true hi)
        srcCover := fun _ _ j _ => (legal_iff j _).mp
        tgtCover := fun _ _ j _ => (legal_iff j _).mpr
        regular := by
          intro s hs
          exact (count U (k+1) (fun i => decide (0 < p i s))).trans
            (congrArg (fun z => choose z (k+1)) (ps s hs))
        balanced := fun i s hs hi => balanced hu (full i) hi (ps s hs) k
        bounded := fun i t ht => bounded hu (full i) (qs t ht) k
      }
      obtain ⟨sto,R,res⟩ := M.decompose
      exact ⟨_,_,M.converter,R,bpos,proper,ratio r k,sto,res,M.totalVariation⟩

end Subsets
