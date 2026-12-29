import Std

namespace BatchE

def strip (x _y : Fin 3) : Bool := x == 0
def corner (x y : Fin 3) : Bool :=
  (x == 0 && y != 2) || (x == 1 && y == 0)

set_option maxRecDepth 4000 in
theorem qutritPeriods : ∀ a b : Fin 3,
    ((∀ x y : Fin 3, strip (x+a) (y+b) = strip x y) ↔ a = 0) ∧
    ((∀ x y : Fin 3, corner (x+a) (y+b) = corner x y) ↔ a = 0 ∧ b = 0) := by
  decide

abbrev Label := Fin 3 × Fin 3

def move (x t : Label) : Label := (x.1 + t.1, x.2 + t.2)
def mark (x : Label) : Nat := if corner x.1 x.2 then 1 else 0

def shift : List Label → List Label → List Label
  | x::w, t::ts => move x t :: shift w ts
  | _, _ => []

def hits : List Label → Nat
  | [] => 0
  | x::w => mark x + hits w

set_option maxRecDepth 4000 in
theorem localMoves : ∀ t : Label,
    (∃ z : Label, mark z = 0 ∧ mark (move z t) = 0) ∧
    (t ≠ (0, 0) → ∃ y : Label, mark y = 1 ∧ mark (move y t) = 0) := by
  let dropHit (t : Label) : Label := if mark t = 1 then t else (0,0)
  have table : ∀ a b : Fin 3,
      (mark (2,2-b) = 0 ∧ mark (move (2,2-b) (a,b)) = 0) ∧
      ((a,b) ≠ (0,0) → mark (dropHit (a,b)) = 1 ∧
        mark (move (dropHit (a,b)) (a,b)) = 0) := by
    unfold dropHit
    decide
  rintro ⟨a,b⟩
  exact ⟨⟨(2,2-b), (table a b).1⟩, fun ne => ⟨dropHit (a,b), (table a b).2 ne⟩⟩

theorem fill (ts : List Label) (k : Nat) (hk : k ≤ ts.length) :
    ∃ w : List Label, w.length = ts.length ∧ hits w = k ∧ hits (shift w ts) ≤ k := by
  induction ts generalizing k with
  | nil =>
    have : k = 0 := by simp at hk; omega
    subst k
    exact ⟨[], rfl, rfl, Nat.le_refl 0⟩
  | cons t ts ih =>
    simp only [List.length_cons] at hk
    cases k with
    | zero =>
      obtain ⟨x, hx, hxt⟩ := (localMoves t).1
      obtain ⟨w, len, hit, tail⟩ := ih 0 (Nat.zero_le _)
      exact ⟨x :: w, by simp [len], by simp [hits, hx, hit],
        by simp only [shift, hits, hxt]; omega⟩
    | succ k =>
      obtain ⟨w, len, hit, tail⟩ := ih k (by omega)
      have hone : mark (0, 0) = 1 := rfl
      have bound : mark (move (0,0) t) ≤ 1 := by unfold mark; split <;> omega
      exact ⟨(0,0) :: w, by simp [len], by simp only [hits, hone, hit]; omega,
        by simp only [shift, hits]; omega⟩

theorem noBlockPeriod (ts : List Label) (k : Nat) (pos : 0 < k) (cap : k ≤ ts.length)
    (nz : ∃ t ∈ ts, t ≠ (0,0)) :
    ∃ w : List Label, w.length = ts.length ∧ k ≤ hits w ∧ hits (shift w ts) < k := by
  induction ts generalizing k with
  | nil => simp at nz
  | cons t ts ih =>
    simp only [List.length_cons] at cap
    by_cases ht : t = (0,0)
    · subst t
      have tailnz : ∃ t ∈ ts, t ≠ (0,0) := by
        obtain ⟨u, hu, ne⟩ := nz
        exact ⟨u, (List.mem_cons.mp hu).resolve_left ne, ne⟩
      by_cases low : k = 1
      · have nonempty : 0 < ts.length := by
          obtain ⟨u, hu, _⟩ := tailnz
          exact List.length_pos_of_mem hu
        obtain ⟨w, len, hit, tail⟩ := ih k pos (by omega) tailnz
        have miss : mark (2,2) = 0 := rfl
        have still : mark (move (2,2) (0,0)) = 0 := rfl
        exact ⟨(2,2) :: w, by simp [len], by simp only [hits, miss]; omega,
          by simp only [shift, hits, still]; omega⟩
      · obtain ⟨w, len, hit, tail⟩ := ih (k-1) (by omega) (by omega) tailnz
        have one : mark (0,0) = 1 := rfl
        have still : mark (move (0,0) (0,0)) = 1 := rfl
        exact ⟨(0,0) :: w, by simp [len], by simp only [hits, one]; omega,
          by simp only [shift, hits, still]; omega⟩
    · obtain ⟨x, hx, moved⟩ := (localMoves t).2 ht
      obtain ⟨w, len, hit, tail⟩ := fill ts (k-1) (by omega)
      exact ⟨x :: w, by simp [len], by simp only [hits, hx]; omega,
        by simp only [shift, hits, moved]; omega⟩

def positiveSum : Nat → Nat
  | 0 => 0
  | 1 => 1
  | k+2 => positiveSum k + (k+2)

theorem segmentSum (b : Nat) :
    positiveSum b = (b+1)*(b+1)/4 := by
  have pair (n : Nat) :
      positiveSum n = (n+1)*(n+1)/4 ∧
      positiveSum (n+1) = (n+2)*(n+2)/4 := by
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      change positiveSum k + (k+2) = (k+3)*(k+3)/4
      rw [ih.1]
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
      omega
  exact (pair b).1

theorem cycleLeaf (n : Nat) (takeEdge : Nat → Bool)
    (i j : Nat) (hi : i ≤ n) (hj : j ≤ n) (mixed : takeEdge i ≠ takeEdge j) :
    ∃ k, k < n ∧ takeEdge k ≠ takeEdge (k+1) := by
  have scan (t : Nat) : takeEdge t = takeEdge 0 ∨
      ∃ k, k < t ∧ takeEdge k ≠ takeEdge (k+1) := by
    induction t with
    | zero => exact Or.inl rfl
    | succ k ih =>
      by_cases he : takeEdge k = takeEdge (k+1)
      · rcases ih with old | ⟨s, lt, diff⟩
        · exact Or.inl (he.symm.trans old)
        · exact Or.inr ⟨s, by omega, diff⟩
      · exact Or.inr ⟨k, Nat.lt_succ_self k, he⟩
  rcases scan i with ei | ⟨s, lt, diff⟩
  · rcases scan j with ej | ⟨s, lt, diff⟩
    · exact False.elim (mixed (ei.trans ej.symm))
    · exact ⟨s, by omega, diff⟩
  · exact ⟨s, by omega, diff⟩

def paths (a b : Int) : Nat → Int × Int
  | 0 => (1,0)
  | m+1 =>
    let p := paths a b m
    (p.1*a + p.2*b, p.1*b + p.2*a)

theorem signCycle (D h : Int) (n : Nat) :
    2 * (paths (D+h) (D-h) n).1 = (2*D)^n + (2*h)^n := by
  have eig (a b : Int) (m : Nat) :
      (paths a b m).1 + (paths a b m).2 = (a+b)^m ∧
      (paths a b m).1 - (paths a b m).2 = (a-b)^m := by
    induction m with
    | zero => simp [paths]
    | succ m ih =>
      rw [Int.pow_succ, Int.pow_succ (a-b), ← ih.1, ← ih.2]
      simp only [paths, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
      omega
  have e := eig (D+h) (D-h) n
  rw [show D+h+(D-h) = 2*D by omega, show D+h-(D-h) = 2*h by omega] at e
  omega

theorem pairedExpansion (x y u v D : Int) :
    (D+x*u)*(D+y*v) + (D+x*v)*(D+y*u) =
    2*(D*D) + D*((x+y)*(u+v)) + 2*((x*y)*(u*v)) := by
  have h (a b : Int) : (x*a)*(y*b) = (x*y)*(a*b) := by
    rw [Int.mul_assoc x a, ← Int.mul_assoc a y, Int.mul_comm a y,
        Int.mul_assoc y a, ← Int.mul_assoc x y]
  simp only [Int.mul_add, Int.add_mul]
  rw [h u v, h v u, Int.mul_comm v u,
      Int.mul_comm (x*u) D, Int.mul_comm (x*v) D]
  omega

def pascal : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | n+1, 0 => pascal n 0
  | n+1, k+1 => pascal n (k+1) + pascal n k

abbrev Values := List (Int × Int)
def total (law : Values) (f : Int × Int → Int) := (law.map f).sum

theorem oneStep (law : Values) (a b c d : Int) :
    total law (fun z => (a+z.1*b)*(c+z.2*d)) =
      (law.length:Int)*(a*c) + total law Prod.fst * (b*c) +
      total law Prod.snd * (a*d) + total law (fun z => z.1*z.2) * (b*d) := by
  induction law with
  | nil => simp [total]
  | cons v l ih =>
    unfold total at *
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
      Int.natCast_one, ih]
    simp only [Int.mul_add, Int.add_mul, Int.one_mul, Int.mul_one,
      Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, Int.add_comm, Int.add_left_comm, Int.add_assoc]

def wordsSum (law : Values) : Nat → (Values → Int) → Int
  | 0, g => g []
  | n+1, g => wordsSum law n (fun rest => total law (fun z => g (z::rest)))

theorem totalsLinear (law : Values) (a b : Int) (f g : Int × Int → Int) :
    total law (fun z => a*f z + b*g z) = a*total law f + b*total law g := by
  induction law with
  | nil => simp [total]
  | cons v l ih =>
    unfold total at *
    simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]
    omega

theorem wordsLinear (law : Values) (a b : Int) (n : Nat) (f g : Values → Int) :
    wordsSum law n (fun w => a*f w+b*g w) =
      a * wordsSum law n f + b * wordsSum law n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ m ih =>
    simp only [wordsSum, totalsLinear]
    exact ih _ _

def elemSym (x : Int × Int → Int) : Values → Nat → Int
  | _, 0 => 1
  | [], _+1 => 0
  | z::zs, k+1 => elemSym x zs (k+1) + x z * elemSym x zs k

def moment (law : Values) (n k l : Nat) : Int :=
  wordsSum law n (fun w => elemSym Prod.fst w k * elemSym Prod.snd w l)

def prevSym (x : Int × Int → Int) (w : Values) : Nat → Int
  | 0 => 0
  | k+1 => elemSym x w k

theorem prepend (x : Int × Int → Int) (z : Int × Int) (w : Values) (k : Nat) :
    elemSym x (z::w) k = elemSym x w k + x z * prevSym x w k := by
  cases k <;> simp [elemSym,prevSym]

theorem sumZero (law : Values) (n : Nat) : wordsSum law n (fun _ => 0) = 0 := by
  have z : total law (fun _ => 0) = 0 := by
    induction law with
    | nil => rfl
    | cons v l ih =>
      unfold total at *
      simp [ih]
  induction n with
  | zero => rfl
  | succ n ih => simp only [wordsSum, z, ih]

theorem centeredStep (law : Values) (hX : total law Prod.fst = 0)
    (hY : total law Prod.snd = 0) (n k l : Nat) :
    moment law (n+1) k l = (law.length : Int) * moment law n k l +
      total law (fun z => z.1*z.2) *
        (match k,l with
        | i+1,j+1 => moment law n i j
        | _,_ => 0) := by
  unfold moment
  simp only [wordsSum, prepend, oneStep, hX, hY, Int.zero_mul, Int.add_zero]
  rw [wordsLinear]
  cases k <;> cases l <;> simp [prevSym,sumZero]

theorem offDiagonal (law : Values) (hX : total law Prod.fst = 0)
    (hY : total law Prod.snd = 0) (n k l : Nat) (ne : k ≠ l) :
    moment law n k l = 0 := by
  induction n generalizing k l with
  | zero =>
    cases k <;> cases l <;> simp_all [moment, wordsSum, elemSym]
  | succ n ih =>
    rw [centeredStep law hX hY, ih k l ne]
    cases k <;> cases l <;> simp only [Int.mul_zero, Int.zero_add]
    exact congrArg (fun u => total law (fun z => z.1*z.2)*u)
      (ih _ _ (by omega)) |>.trans (Int.mul_zero _)

theorem diagonal (law : Values) (hX : total law Prod.fst = 0)
    (hY : total law Prod.snd = 0) (n k : Nat) :
    (law.length : Int)^k * moment law n k k =
      (pascal n k : Int) * total law (fun z => z.1*z.2)^k * (law.length : Int)^n := by
  induction n generalizing k with
  | zero => cases k <;> simp [moment,wordsSum,elemSym,pascal]
  | succ n ih =>
    rw [centeredStep law hX hY]
    cases k with
    | zero =>
      have q := ih 0
      simp at q
      simp [pascal, q, Int.pow_succ]
      ac_rfl
    | succ k =>
      let L : Int := law.length
      let S := total law (fun z => z.1*z.2)
      change L^(k+1) * (L * moment law n (k+1) (k+1) + S * moment law n k k) =
        (pascal (n+1) (k+1) : Int) * S^(k+1) * L^(n+1)
      rw [Int.mul_add]
      have u : L^(k+1)*(L * moment law n (k+1) (k+1)) =
          L*(L^(k+1)*moment law n (k+1) (k+1)) := by ac_rfl
      have v : L^(k+1)*(S*moment law n k k) = L*S*(L^k*moment law n k k) := by
        rw [Int.pow_succ]
        ac_rfl
      rw [u, v, ih (k+1), ih k]
      unfold L S
      simp only [pascal, Int.natCast_add, Int.pow_succ, Int.add_mul, Int.mul_add]
      ac_rfl

theorem uniformSix (r a : Nat) :
    (∃ b c d e f g : Nat,
      6*a + b = 420*r ∧
      5*b + 2*c = 420*r ∧
      4*c + 3*d = 420*r ∧
      3*d + 4*e = 420*r ∧
      2*e + 5*f = 420*r ∧
      f + 6*g = 420*r ∧
      a+b+c+d+e+f+g = 420*r) ↔
    56*r ≤ a ∧ a ≤ 63*r := by
  constructor
  · rintro ⟨b, c, d, e, f, g, h⟩
    omega
  · intro bounds
    refine ⟨420*r-6*a, 15*a-840*r, 1260*r-20*a,
            15*a-840*r, 420*r-6*a, a, ?_⟩
    omega

def countMass : Nat → (Nat → Nat) → Nat → Nat
  | 0, p, 0 => p 0
  | 0, _, _+1 => 0
  | n+1, p, 0 => countMass n p 0
  | n+1, p, k+1 =>
      countMass n p (k+1) + countMass n (fun i => p (i+1)) k

theorem countMassFormula (n : Nat) (p : Nat → Nat) (k : Nat) :
    countMass n p k = pascal n k * p k := by
  induction n generalizing p k with
  | zero => cases k <;> simp [countMass, pascal]
  | succ m ih => cases k <;> simp [countMass, pascal, ih, Nat.add_mul]

def prefixes (p : Nat → Nat) (k : Nat) : Nat := p k + p (k+1)
def observed (p : Nat → Nat) (r : Nat) : Prop :=
  ∀ k, k < 6 → countMass 5 (prefixes p) k = 70*r

theorem observedIff (p : Nat → Nat) (r : Nat) : observed p r ↔
    p 0+p 1 = 70*r ∧ p 1+p 2 = 14*r ∧ p 2+p 3 = 7*r ∧
    p 3+p 4 = 7*r ∧ p 4+p 5 = 14*r ∧ p 5+p 6 = 70*r := by
  have hP : pascal 5 0 = 1 ∧ pascal 5 1 = 5 ∧ pascal 5 2 = 10 ∧
      pascal 5 3 = 10 ∧ pascal 5 4 = 5 ∧ pascal 5 5 = 1 := by decide
  obtain ⟨p0,p1,p2,p3,p4,p5⟩ := hP
  unfold observed
  simp only [countMassFormula, prefixes]
  constructor
  · intro h
    have a := h 0 (by decide)
    have b := h 1 (by decide)
    have c := h 2 (by decide)
    have d := h 3 (by decide)
    have e := h 4 (by decide)
    have f := h 5 (by decide)
    simp only [p0,p1,p2,p3,p4,p5,Nat.reduceAdd] at a b c d e f
    omega
  · intro h k hk
    have choices : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [p0,p1,p2,p3,p4,p5,Nat.reduceAdd] <;> omega

theorem forecastSix (r u : Nat) :
    (∃ p : Nat → Nat, observed p r ∧ p 1 = u) ↔ 7*r ≤ u ∧ u ≤ 14*r := by
  constructor
  · rintro ⟨p, h, e⟩
    have bounds := (observedIff p r).mp h
    omega
  · intro h
    let p : Nat → Nat
      | 0 => 70*r-u
      | 1 => u
      | 2 => 14*r-u
      | 3 => u-7*r
      | 4 => 14*r-u
      | 5 => u
      | 6 => 70*r-u
      | _ => 0
    refine ⟨p, (observedIff p r).mpr ?_, rfl⟩
    simp only [p]
    omega

end BatchE
