import Std

namespace NewA

theorem curtailed (k y n r : Nat) (h : y+n+r = 2*k+1) :
    (∀ a, a ≤ r → (k < y+a ↔ k < y)) ↔ k < y ∨ k < n := by
  constructor
  · intro hall
    have := hall r (by omega)
    omega
  · intros; omega

theorem outgoing (k n : Nat) (old : Bool) :
    (∃ new : Bool, decide (k < n + old.toNat) ≠ decide (k < n + new.toNat)) ↔
    n = k := by
  cases old <;> simp [Bool.exists_bool] <;> omega

def replacement {I : Type} (k : Nat) (D : I → Prop)
    (seen add : I → Nat) (out inc : I → Bool) : Prop :=
  ∀ i, D i ↔ seen i + add i + (inc i).toNat ≤ k + (out i).toNat

theorem prefixCriterion {I R : Type} (k r : Nat) (hr : 0 < r)
    (D : I → Prop) (seen : I → Nat) (resolved : ∀ i, k < seen i)
    (votes : R → I → Bool) (inc : I → Bool) :
    (∃ a : R, ∃ extra : I → Nat, (∀ i, extra i ≤ r) ∧
       replacement k D seen extra (votes a) inc) ↔
    (∃ a : R, ∀ i, D i → seen i=k+1 ∧ votes a i = true ∧ inc i = false) := by
  classical
  constructor
  · rintro ⟨a,extra,_,H⟩
    refine ⟨a,fun i hi => ?_⟩
    have g := (H i).mp hi
    have := resolved i
    cases he : votes a i <;> cases hf : inc i <;> simp [he,hf] at g ⊢ <;> omega
  · rintro ⟨a,h⟩
    refine ⟨a,fun i => if D i then 0 else r,fun i => by dsimp only; split <;> omega,?_⟩
    intro i
    by_cases hi : D i
    · obtain ⟨c,d,e⟩ := h i hi
      simp [hi,c,d,e]
    · have := resolved i
      cases he : votes a i <;> simp [hi,he] <;> omega

def charge {I : Type} (w y : I → Int) (L : List I) :=
  (L.map fun i => w i * y i).sum
def up {I : Type} (w : I → Int) (L : List I) :=
  (L.map fun i => max 0 (w i)).sum
def down {I : Type} (w : I → Int) (L : List I) :=
  (L.map fun i => min 0 (w i)).sum
def posGrade {I : Type} (w : I → Int) (i : I) : Int := if 0 < w i then 1 else 0
def negGrade {I : Type} (w : I → Int) (i : I) : Int := if w i < 0 then 1 else 0

theorem interval {I : Type} (w y : I → Int) (L : List I) (q : Int)
    (bounds : ∀ i, 0 ≤ y i ∧ y i ≤ q) :
    down w L * q ≤ charge w y L ∧ charge w y L ≤ up w L * q := by
  induction L with
  | nil => simp [down,up,charge]
  | cons i L ih =>
    simp only [charge,down,up,List.map_cons,List.sum_cons,Int.add_mul] at ih ⊢
    obtain ⟨a,b⟩ := bounds i
    by_cases h : 0 ≤ w i
    · have := Int.mul_nonneg h a
      have := Int.mul_le_mul_of_nonneg_left b h
      rw [Int.max_eq_right h,Int.min_eq_left h,Int.zero_mul]
      omega
    · have g : w i ≤ 0 := by omega
      have := Int.mul_nonpos_of_nonpos_of_nonneg g a
      have := Int.mul_le_mul_of_nonpos_left g b
      rw [Int.max_eq_left g,Int.min_eq_right g,Int.zero_mul]
      omega

theorem binaryEnds {I : Type} (w : I → Int) (L : List I) :
    charge w (posGrade w) L = up w L ∧ charge w (negGrade w) L = down w L := by
  induction L with
  | nil => simp [charge,up,down]
  | cons i L ih =>
    simp only [charge,up,down,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih.1,ih.2]
    unfold posGrade negGrade
    by_cases hx : 0 < w i <;> by_cases hy : w i < 0 <;> simp [hx,hy] <;> omega

def leads (d margin : Int) (first : Bool) := margin < d ∨ (first = true ∧ margin = d)
theorem winner {I : Type} (w : I → Int) (L : List I) (margin : Int)
    (first : Bool) (initial : ¬ leads 0 margin first) :
    (∃ B : I → Bool, (∃ i ∈ L, B i = true) ∧
      leads (charge w (fun i => (B i).toNat) L) margin first) ↔
    leads (up w L) margin first := by
  constructor
  · rintro ⟨B,_,h⟩
    have H := (interval w (fun i => (B i).toNat) L 1
      (fun i => by cases B i <;> decide)).2
    rw [Int.mul_one] at H
    unfold leads at *
    cases first <;> simp_all <;> omega
  · intro h
    refine ⟨fun i => decide (0 < w i),?_,?_⟩
    · by_cases hx : ∃ i ∈ L, decide (0 < w i) = true
      · exact hx
      · have z : up w L = 0 := by
          clear h
          induction L with
          | nil => rfl
          | cons i L ih =>
            simp at hx
            simp only [up,List.map_cons,List.sum_cons] at ih ⊢
            rw [Int.max_eq_left hx.1,ih (by simpa using hx.2),Int.zero_add]
        rw [z] at h
        exact False.elim (initial h)
    · have he : (fun i => ((decide (0 < w i)).toNat : Int)) = posGrade w := by
        funext i; by_cases h' : 0 < w i <;> simp [posGrade,h']
      rw [he,(binaryEnds w L).1]
      exact h

def grade {I : Type} (w : I → Int) (q t : Int) (i : I) :=
  posGrade w i * t + negGrade w i * (q-t)

theorem gradeSharp {I : Type} (w : I → Int) (L : List I) (q t : Int)
    (ht : 0 ≤ t) (hq : t ≤ q) :
    (∀ i, 0 ≤ grade w q t i ∧ grade w q t i ≤ q) ∧
    charge w (grade w q t) L = up w L * t + down w L * (q-t) := by
  constructor
  · intro i
    unfold grade posGrade negGrade
    split <;> split <;> simp <;> omega
  · obtain ⟨g,h⟩ := binaryEnds w L
    rw [← g,← h]
    clear g h
    induction L with
    | nil => simp [charge]
    | cons i L ih =>
      simp only [charge,List.map_cons,List.sum_cons,Int.add_mul] at ih ⊢
      rw [ih]
      unfold grade
      simp only [Int.mul_add, Int.mul_assoc]
      omega

theorem auditWidth {I : Type} (w : I → Int) (i : I) (L : List I) :
    (up w (i::L) - down w (i::L)) - (up w L - down w L) =
      if 0 < w i then w i else -(w i) := by
  simp only [up,down,List.map_cons,List.sum_cons]
  split <;> omega

theorem protectedFallback {I : Type} (valid : I → Prop) (key old new : I)
    (good : valid key) (keep : valid old → new = old) (correct : old=key) :
    new=key := (keep (correct ▸ good)).trans correct

def atom (n m i : Nat) := (i^m - (i-1)^m)*n^(n-m)
def cluster (n m : Nat) (L : List Nat) := (L.map (atom n m)).sum
def shift (F : Nat → List Nat) (a b : Nat) :=
  (List.zipWith (fun i j => (i-j)+(j-i)) (F a) (F b)).sum
def gridEdges : List Nat → List (Nat × Nat)
  | [] => []
  | [_] => []
  | i::j::L => (i,j)::gridEdges (j::L)
def uniqueShift (F : Nat → List Nat) (G : List Nat) (a b : Nat) :=
  (gridEdges G).contains (a,b) &&
  (gridEdges G).all (fun ij => ij == (a,b) || decide (shift F a b < shift F ij.1 ij.2))
def strictWinner (L : List Nat) (i : Nat) :=
  let w := L[i]?.getD 0
  (L.eraseIdx i).all (fun h => decide (h < w))
def grid8 := [1,2,3,4,6,8]
def before8 (m : Nat) :=
  [cluster 8 m [1,5,8],cluster 8 m [2,3,4,7],atom 8 m 6]
def after8 (m : Nat) :=
  [cluster 8 m [1,6,8],cluster 8 m [2,3,4,7],atom 8 m 5]

theorem reversal :
    uniqueShift before8 grid8 3 4 = true ∧ uniqueShift after8 grid8 1 2 = true ∧
    strictWinner (before8 3) 0 = true ∧ strictWinner (before8 4) 0 = true ∧
    strictWinner (after8 1) 1 = true ∧ strictWinner (after8 2) 1 = true ∧
    strictWinner (after8 4) 0 = true := by decide

def grid128 := [1,2,3,4,5,7,9,12,17,22,30,40,54,72,96,128]
def five (m : Nat) := [atom 128 m 128,cluster 128 m [125,126],
  cluster 128 m [117,120,122,127],
  cluster 128 m [111,112,113,114,115,116,118,119,121,123,124],
  110^m * 128^(128-m)]

theorem sumTail (L : List Nat) (x : Nat) : (L ++ [x]).sum = L.sum + x := by
  induction L with
  | nil => simp
  | cons i L ih => simp [ih,Nat.add_assoc]

theorem initialBlock (n m r : Nat) (hm : 0 < m) :
    cluster n m ((List.range r).map Nat.succ) = r^m * n^(n-m) := by
  induction r with
  | zero => simp [cluster,Nat.zero_pow hm]
  | succ r ih =>
    rw [List.range_succ,List.map_append]
    simp only [cluster,List.map_append,sumTail,List.map_singleton] at ih ⊢
    rw [ih]
    simp only [atom,Nat.succ_sub_one,Nat.add_sub_cancel,← Nat.add_mul]
    rw [Nat.add_sub_of_le (Nat.pow_le_pow_left (Nat.le_succ r) m)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem fiveWitness :
    uniqueShift five grid128 40 54 = true ∧
    strictWinner (five 40) 0 = true ∧ strictWinner (five 54) 0 = true := by decide

def floorRow (a : Int × Int × Int) := min a.1 (min a.2.1 a.2.2)
def rowDot (a z : Int × Int × Int) := a.1*z.1+a.2.1*z.2.1+a.2.2*z.2.2

theorem farkasRows {I : Type} (a z : I → Int × Int × Int) (q : Int)
    (mass : ∀ i, (z i).1+(z i).2.1+(z i).2.2=q)
    (nonneg : ∀ i, 0 ≤ (z i).1 ∧ 0 ≤ (z i).2.1 ∧ 0 ≤ (z i).2.2)
    (L : List I) :
    (L.map (fun i => floorRow (a i))).sum*q ≤
    (L.map (fun i => rowDot (a i) (z i))).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons,Int.add_mul]
    apply Int.add_le_add _ ih
    rw [← mass i,Int.mul_add,Int.mul_add]
    obtain ⟨x,y,z'⟩ := nonneg i
    unfold rowDot floorRow
    apply Int.add_le_add
    · apply Int.add_le_add
      · exact Int.mul_le_mul_of_nonneg_right (by omega) x
      · exact Int.mul_le_mul_of_nonneg_right (by omega) y
    · exact Int.mul_le_mul_of_nonneg_right (by omega) z'

def inLens (a b n x v : Int) :=
  0 ≤ x ∧ x ≤ n ∧ -(a*(x*(n-x))) ≤ v ∧ v ≤ b*(x*(n-x))

theorem lensIncreasing (a b n x s v : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (sa : a ≤ s) (sb : b ≤ s) (h : inLens a b n x v) :
    0 ≤ s*(n*x)+v ∧ s*(n*x)+v ≤ s*(n*n) := by
  obtain ⟨hx,hxn,lo,hi⟩ := h
  have h1 := Int.mul_le_mul_of_nonneg_left (show n-x ≤ n by omega) hx
  rw [Int.mul_comm x n] at h1
  have h2 := Int.mul_le_mul_of_nonneg_right hxn (show 0 ≤ n-x by omega)
  have h3 := Int.mul_nonneg hx (show 0 ≤ n-x by omega)
  have h4 := Int.mul_le_mul_of_nonneg_left h1 ha
  have h5 := Int.mul_le_mul_of_nonneg_left h2 hb
  have h6 := Int.mul_le_mul_of_nonneg_right sa (show 0 ≤ n*x by omega)
  have h7 := Int.mul_le_mul_of_nonneg_right sb (show 0 ≤ n*(n-x) by omega)
  rw [Int.mul_sub n, Int.mul_sub s] at h7
  rw [Int.mul_sub n] at h5
  omega

theorem lensDecreasing (a b n x s v : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (sa : a ≤ -s) (sb : b ≤ -s) (h : inLens a b n x v) :
    s*(n*n) ≤ s*(n*x)+v ∧ s*(n*x)+v ≤ 0 := by
  have hyp : inLens b a n x (-v) := by unfold inLens at *; omega
  have := lensIncreasing b a n x (-s) (-v) hb ha sb sa hyp
  simp only [Int.neg_mul] at this
  omega

theorem lensCorners (a b n : Int) (hn : 0 ≤ n) :
    inLens a b n 0 0 ∧ inLens a b n n 0 := by simp [inLens,hn]

theorem lensFlat (a b n x v : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : inLens a b n x v) :
    -(a*(n*n)) ≤ 4*v ∧ 4*v ≤ b*(n*n) := by
  obtain ⟨_,_,lo,hi⟩ := h
  have sq : 0 ≤ (n-2*x)*(n-2*x) := by
    by_cases k : 0 ≤ n-2*x
    · exact Int.mul_nonneg k k
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have gap : 4*(x*(n-x)) ≤ n*n := by
    simp only [Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_left_comm n 2,
      Int.mul_left_comm x 2,Int.mul_comm n x] at sq ⊢
    omega
  have h1 := Int.mul_le_mul_of_nonneg_left gap ha
  have h2 := Int.mul_le_mul_of_nonneg_left gap hb
  rw [Int.mul_left_comm a 4] at h1
  rw [Int.mul_left_comm b 4] at h2
  omega

theorem lensMidpoint (a b m : Int) (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    inLens a b (m+m) m (-(a*(m*m))) ∧ inLens a b (m+m) m (b*(m*m)) ∧
    4*(b*(m*m) - (-(a*(m*m)))) = (a+b)*((m+m)*(m+m)) := by
  have h1 := Int.mul_nonneg ha (Int.mul_nonneg hm hm)
  have h2 := Int.mul_nonneg hb (Int.mul_nonneg hm hm)
  simp only [inLens, Int.add_sub_cancel,Int.add_mul,Int.mul_add]
  omega

structure SectorLaw (m D x y : Nat) (p d : Nat → Nat) : Prop where
  dim : 0 < D
  outside : 0 < y
  pascal : ∀ i, i < m → p (i+1)*((i+1)*y) = p i*((m-i)*x)
  ratio : ∀ i, i < m → d (i+1)*(i+1) = d i*(D+i)
  dpos : ∀ i, i ≤ m → 0 < d i

theorem sectorLower {m D x y : Nat} {p d : Nat → Nat} (w : SectorLaw m D x y p d)
    (a b : Nat) (ha : a ≤ m) (h : b ≤ a) (threshold : a*(x+y) ≤ (m+1)*x) :
    p b ≤ p a := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step i h ih =>
    have le : i*(x+y) ≤ (m+1)*x :=
      Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ i)) threshold
    apply Nat.le_trans (ih (by omega) le)
    have gap : (i+1)*y ≤ (m-i)*x := by
      rw [Nat.mul_add,Nat.add_mul m 1,Nat.one_mul,Nat.add_mul i 1,
        Nat.one_mul] at threshold
      rw [Nat.sub_mul]
      change i.succ*y ≤ _
      rw [Nat.succ_mul i y] at threshold ⊢
      omega
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos (Nat.succ_pos i) w.outside)
    rw [w.pascal i (by omega)]
    exact Nat.mul_le_mul_left _ gap

theorem sectorUpper {m D x y : Nat} {p d : Nat → Nat} (w : SectorLaw m D x y p d)
    (a b : Nat) (hb : b ≤ m) (h : a ≤ b) (threshold : m*x ≤ D*y) :
    p b * d a ≤ p a * d b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step i h ih =>
    have hi : i < m := by omega
    have r : (m-i)*x ≤ (D+i)*y := Nat.le_trans
      (Nat.mul_le_mul_right x (Nat.sub_le m i))
      (Nat.le_trans threshold (Nat.mul_le_mul_right y (Nat.le_add_right _ _)))
    have left : p (i+1) * d a * ((i+1)*y) = p i*d a*((m-i)*x) := by
      rw [Nat.mul_right_comm, w.pascal i hi,Nat.mul_right_comm]
    have right : p a * d (i+1) * ((i+1)*y) = p a*d i*((D+i)*y) := by
      rw [Nat.mul_assoc,← Nat.mul_assoc (d _),w.ratio i hi]
      simp only [Nat.mul_assoc]
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos (Nat.succ_pos i) w.outside)
    rw [left,right]
    exact Nat.mul_le_mul (ih (by omega)) r

theorem sectorCap {m D x y : Nat} {p d : Nat → Nat} (w : SectorLaw m D x y p d)
    (a b : Nat) (ha : a ≤ m) (hb : b ≤ m) (lo : a*(x+y) ≤ (m+1)*x) (hi : m*x ≤ D*y) :
    p b * min (d b) (d a) ≤ p a * d b := by
  rcases Nat.le_total b a with h|h
  · exact Nat.mul_le_mul (sectorLower w a b ha h lo) (Nat.min_le_left _ _)
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.min_le_right _ _)) (sectorUpper w a b hb h hi)

def enlarge {I : Type} [DecidableEq I] (S E : List I) :=
  S ++ E.filter (fun i => decide (i ∉ S))

theorem enlarged {I : Type} [DecidableEq I] (S E : List I) (i : I) :
    i ∈ enlarge S E ↔ i ∈ S ∨ i ∈ E := by
  simp [enlarge]
  by_cases h : i ∈ S <;> simp [h]

theorem enlargeSize {I : Type} [DecidableEq I] (S E : List I)
    (meet : ∃ i ∈ E, i ∈ S) : (enlarge S E).length + 1 ≤ S.length + E.length := by
  unfold enlarge
  rw [List.length_append,Nat.add_assoc]
  apply Nat.add_le_add_left
  induction E with
  | nil => simp at meet
  | cons j E ih =>
    by_cases h : j ∈ S
    · have bound := List.length_filter_le (fun i => decide (i ∉ S)) E
      simp [h]
      simpa using bound
    · obtain ⟨i,mem,hs⟩ := meet
      have b := ih ⟨i,(List.mem_cons.mp mem).resolve_left (fun e => h (e ▸ hs)),hs⟩
      simp [h]
      simpa using b

def visits {I : Type} [DecidableEq I] (S : List I) : List (List I) → List I
  | [] => S
  | E::L => visits (enlarge S E) L

def valid {I : Type} [DecidableEq I] (k : Nat) (S : List I) : List (List I) → Prop
  | [] => True
  | E::L => E.length ≤ k ∧ (∃ i ∈ E, i ∈ S) ∧ valid k (enlarge S E) L

theorem supportGrowth {I : Type} [DecidableEq I] (k : Nat) (S : List I)
    (L : List (List I)) (h : valid k S L) :
    (visits S L).length ≤ S.length + L.length*(k-1) := by
  induction L generalizing S with
  | nil => simp [visits]
  | cons E L ih =>
    obtain ⟨hk,hm,h⟩ := h
    have g := enlargeSize S E hm
    have i := ih _ h
    rw [visits,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem locality {I : Type} [DecidableEq I] (k m : Nat) (S : List I)
    (L : List (List I)) (h : valid k S L) (hk : 2 ≤ k)
    (initial : S.length ≤ m) (seen : m < (visits S L).length) :
    (m-S.length)/(k-1)+1 ≤ L.length := by
  have := supportGrowth k S L h
  have bound : ¬ L.length ≤ (m-S.length)/(k-1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  omega

theorem deviation (d a b : Int) (ha : 0 < a) (hb : 0 ≤ b)
    (h : 0 ≤ d*(a-b*d)) : 0 ≤ d := by
  by_cases pos : 0 ≤ d
  · exact pos
  have hbd := Int.mul_nonpos_of_nonneg_of_nonpos hb (show d ≤ 0 by omega)
  have z := Int.mul_lt_mul_of_pos_right (show d < 0 by omega)
    (show 0 < a-b*d by omega)
  rw [Int.zero_mul] at z
  omega

theorem certificate (d : List Int) (a c : Int) (ha : 0 < a) (hc : 0 < c)
    (positive : ∀ x ∈ d, 0 ≤ x)
    (e : (c+d.sum)*(c+d.sum)*a ≤ c*c*a) : ∀ x ∈ d, x = 0 := by
  have nonneg (l : List Int) (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.sum := by
    induction l with
    | nil => simp
    | cons y ys ih =>
      have := h y (by simp)
      have := ih (fun x hx => h x (by simp [hx]))
      rw [List.sum_cons]
      omega
  have z : d.sum = 0 := by
    have nn := nonneg _ positive
    have sq := Int.le_of_mul_le_mul_right e ha
    by_cases pos : 0 < d.sum
    · have h1 := Int.mul_lt_mul_of_pos_right (show c < c+d.sum by omega) hc
      have h2 := Int.mul_lt_mul_of_pos_left (show c < c+d.sum by omega)
        (show 0 < c+d.sum by omega)
      omega
    · omega
  clear e
  induction d with
  | nil => simp
  | cons y ys ih =>
    have hp := positive y (by simp)
    have py := fun x hx => positive x (List.mem_cons_of_mem y hx)
    have := nonneg ys py
    rw [List.sum_cons] at z
    intro x hx
    rcases List.mem_cons.mp hx with eq | rest
    · omega
    · exact ih py (by omega) x rest

def scan (r s : Nat) : List Bool → Nat × Nat
  | [] => (s,0)
  | b::L =>
    if s = r then (s,(L.length+1)*(2*r))
    else
      let next := scan r (s+b.toNat) L
      (next.1, 2*s+1+next.2)

def unitCost (r t : Nat) := if t = r then 2*r else 2*t+1

theorem scanBudget (r s : Nat) (h : s ≤ r) (L : List Bool) :
    let t := (scan r s L).1
    s ≤ t ∧ t ≤ r ∧ t ≤ s+L.length ∧
      (scan r s L).2 + s*s ≤ t*t + (s+L.length-t)*unitCost r t := by
  induction L generalizing s with
  | nil => simp [scan,h]
  | cons b L ih =>
    by_cases cap : s = r
    · subst s
      simp [scan,unitCost,Nat.add_sub_cancel_left,Nat.add_comm]
    cases b with
    | true =>
      have H := ih (s+1) (by omega)
      simp only [scan, if_neg cap, Bool.toNat_true, List.length_cons]
      dsimp only at H
      rw [show s+(L.length+1)=s+1+L.length by omega]
      rw [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at H
      omega
    | false =>
      have H := ih s h
      simp only [scan, if_neg cap, Bool.toNat_false,Nat.add_zero,List.length_cons]
      dsimp only at H
      have u : 2*s+1 ≤ unitCost r (scan r s L).1 := by
        unfold unitCost; split <;> omega
      rw [show s+(L.length+1)-(scan r s L).1 = s+L.length-(scan r s L).1 + 1 by omega,
        Nat.add_mul, Nat.one_mul]
      omega

theorem scanCap (d r t : Nat) (ht : t ≤ r) (hr : r ≤ d) :
    t*t + (d-t)*unitCost r t + r*r ≤ 2*(d*r) := by
  let q := r-t
  let g := d-r
  have hd : d = t+q+g := by unfold q g; omega
  have hq : r = t+q := by unfold q; omega
  unfold unitCost
  split
  · subst t
    rw [show d = r+g by unfold g; omega, Nat.add_sub_cancel_left]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_left_comm g 2]
    omega
  · have qpos : 1 ≤ q := by omega
    have h1 : q ≤ q*q := by simpa using Nat.mul_le_mul_left q qpos
    have h2 : g ≤ g*q := by simpa using Nat.mul_le_mul_left g qpos
    rw [hd,hq,show t+q+g-t = q+g by omega]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_left_comm g 2,Nat.mul_left_comm q 2,
      Nat.mul_one,Nat.mul_comm q t]
    omega

theorem adaptiveCount (r : Nat) (L : List Bool) (hr : r ≤ L.length) :
    (scan r 0 L).2 ≤ 2*(L.length*r)-r*r := by
  have hg := scanBudget r 0 (Nat.zero_le _) L
  simp only [Nat.zero_add, Nat.zero_mul,Nat.add_zero] at hg
  have := scanCap _ _ _ hg.2.1 hr
  omega

theorem extraProbe :
  (scan 3 0 [true,true,true,false,false,false,false,false]).2 = 39 ∧
  4096/8 - 3 = (509:Nat) ∧
  (8+1)^2 * 3 + 509 = (47:Nat)*16 ∧ 47 > (3:Nat)*4 := by decide

def cost (X Y : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => cost X Y n + (X n-Y n)*(X n-Y n)

def bump (X : Nat → Int) (i : Nat) (a : Int) (j : Nat) :=
  X j + (if i = j then a else 0)

def cross (X Y : Nat → Int) (a b : Int) (n i j : Nat) :=
  cost (bump X i a) (bump Y j b) n - cost (bump X i a) Y n -
    cost X (bump Y j b) n + cost X Y n

theorem localCross (x y a b : Int) :
    (x+a-(y+b))*(x+a-(y+b)) - (x+a-y)*(x+a-y) -
      (x-(y+b))*(x-(y+b)) + (x-y)*(x-y) = -2*(a*b) := by
  simp only [Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add,Int.mul_comm b a]
  omega

theorem rankCross (X Y : Nat → Int) (a b : Int) (n i j : Nat) :
    cross X Y a b n i j = if i = j ∧ i < n then -2*(a*b) else 0 := by
  induction n with
  | zero => simp [cost,cross]
  | succ n ih =>
    have step : cross X Y a b (n+1) i j =
        cross X Y a b n i j + (if i=n ∧ j=n then -2*(a*b) else 0) := by
      have loc := localCross (X n) (Y n)
        (if i=n then a else 0) (if j=n then b else 0)
      have eq : (-2:Int)*((if i=n then a else 0)*(if j=n then b else 0)) =
                 if i=n ∧ j=n then -2*(a*b) else 0 := by
        by_cases hi : i=n <;> by_cases hj : j=n <;> simp [hi,hj]
      rw [eq] at loc
      unfold cross
      rw [cost,cost,cost,cost]
      unfold bump
      omega
    rw [step,ih]
    split <;> split <;> split <;> omega

def matched : List (Nat × Nat) → Int
  | [] => 0
  | ij::L => (if ij.1 = ij.2 then 1 else 0) + matched L

theorem rankMatches (X Y : Nat → Int) (a b : Int) (n : Nat)
    (pairs : List (Nat × Nat)) (inside : ∀ ij ∈ pairs, ij.1 < n ∧ ij.2 < n) :
    (pairs.map (fun ij => cross X Y a b n ij.1 ij.2)).sum =
      -2*(a*b)*matched pairs := by
  induction pairs with
  | nil => simp [matched]
  | cons ij L ih =>
    rw [List.map_cons,List.sum_cons,rankCross,matched,Int.mul_add,ih (by
      intro p hp; exact inside p (List.mem_cons_of_mem _ hp))]
    simp only [(inside ij (.head _)).1, and_true]
    split <;> simp

def lost (p stride L : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => lost p stride L n + (if L ≤ p+n*stride then 1 else 0)

theorem lostFormula (p stride n : Nat) (hs : 0 < stride) (m : Nat)
    (hm : m ≤ n) :
    lost p stride (n*stride) m = (m+p/stride)-n - (p/stride-n) := by
  induction m with
  | zero => simp [lost]
  | succ m ih =>
    have e : n*stride ≤ p+m*stride ↔ n ≤ m+p/stride := by
      rw [show n ≤ m+p/stride ↔ n-m ≤ p/stride by omega, Nat.le_div_iff_mul_le hs,
        Nat.sub_mul]
      omega
    rw [lost,ih (by omega)]
    simp only [e]
    split <;> omega

def pop : Nat → Nat → Nat
  | 0, _ => 0
  | d+1, p => p%2 + pop d (p/2)

def sumLoss (L p : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => sumLoss L p j + lost p (2^(j+1)) L (L / (2^(j+1)))

def floorTotal (p : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => floorTotal p j + p / 2^(j+1)

theorem dyadicFloorSum (L p d : Nat) (hp : p < L) (hm : ∃ u, L = u*2^d) :
    sumLoss L p d = floorTotal p d := by
  induction d with
  | zero => simp [sumLoss,floorTotal]
  | succ d ih =>
    obtain ⟨u,hu⟩ := hm
    have hs : 0 < 2^(d+1) := Nat.pow_pos (by decide)
    have hprev : ∃ v, L = v * 2^d := by
      refine ⟨u*2,?_⟩
      rw [hu,Nat.pow_succ,Nat.mul_right_comm u 2,Nat.mul_assoc]
    rw [sumLoss,ih hprev,floorTotal]
    rw [hu,Nat.mul_div_cancel _ hs,lostFormula _ _ _ hs _ (Nat.le_refl _)]
    have := Nat.zero_le (p/2^(d+1))
    have lt := (Nat.div_lt_iff_lt_mul hs).mpr (hu ▸ hp : p < u*2^(d+1))
    omega

theorem shiftFloor (p d : Nat) :
    floorTotal p (d+1) = p/2 + floorTotal (p/2) d := by
  induction d with
  | zero => simp [floorTotal]
  | succ d ih =>
    rw [floorTotal,ih,floorTotal,Nat.div_div_eq_div_mul,
      Nat.pow_succ 2 (d+1),Nat.mul_comm 2,Nat.add_assoc]

theorem binarySum (d p : Nat) (hp : p < 2^d) :
    floorTotal p d + pop d p = p := by
  induction d generalizing p with
  | zero => simp [floorTotal,pop]; simp at hp; omega
  | succ d ih =>
    rw [Nat.pow_succ] at hp
    have h := ih (p/2) ((Nat.div_lt_iff_lt_mul (by decide)).mpr hp)
    rw [shiftFloor,pop]
    omega

theorem lostColumns (d p : Nat) (hp : p < 2^d) :
    2^d - sumLoss (2^d) p d = 2^d - p + pop d p := by
  have x := dyadicFloorSum _ _ d hp ⟨1,by simp⟩
  have y := binarySum d p hp
  omega

def P (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => P f n + f n

def dot (w f : Nat → Int) (n : Nat) := P (fun i => w i * f i) n
def abel (w f : Nat → Int) (n : Nat) :=
  P (fun i => (w i - w (i+1)) * P f (i+1)) n

theorem summationByParts (w f : Nat → Int) (n : Nat) :
    dot w f n = abel w f n + w n * P f n := by
  unfold dot abel
  induction n with
  | zero => simp [P]
  | succ n ih =>
    have sub (a : Nat → Int) : P a (n+1) = P a n + a n := rfl
    rw [sub,sub _,ih,sub f]
    simp only [Int.sub_mul,Int.mul_add]
    omega

theorem positiveTotal (f : Nat → Int) (n : Nat) (hf : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ P f n ∧ (P f n = 0 → ∀ i, i < n → f i = 0) := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    obtain ⟨a,b⟩ := ih fun i h => hf i (by omega)
    have := hf n (by omega)
    rw [P]
    refine ⟨by omega,?_⟩
    intro eq i hi
    by_cases h : i=n
    · subst i; omega
    · exact b (by omega) i (by omega)

theorem strictPrefix (w f : Nat → Int) (n : Nat)
    (hw : ∀ i, i < n → w (i+1) < w i)
    (endWeight : w n = 0) (hp : ∀ i, i < n → 0 ≤ P f (i+1)) :
    0 ≤ dot w f n ∧ (dot w f n = 0 → ∀ i, i < n → f i = 0) := by
  rw [summationByParts,endWeight,Int.zero_mul,Int.add_zero]
  have delta (i : Nat) (hi : i < n) : 0 < w i - w (i+1) := by
    have := hw i hi; omega
  obtain ⟨a,b⟩ := positiveTotal (fun i => (w i-w (i+1))*P f (i+1)) n
    (fun i hi => Int.mul_nonneg (Int.le_of_lt (delta i hi)) (hp i hi))
  refine ⟨a,?_⟩
  intro eq i hi
  have exactTotal (j : Nat) (hj : j < n) : P f (j+1) = 0 := by
    have h := b eq j hj
    exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (delta j hj)) (h.trans (Int.mul_zero _).symm)
  have e := exactTotal i hi
  rw [P] at e
  cases i with
  | zero => simpa [P] using e
  | succ i => rw [exactTotal i (by omega), Int.zero_add] at e; exact e

theorem spectralComparison (w f : Nat → Int) (n : Nat) (lam other mass : Int)
    (hw : ∀ i, i < n → w (i+1) < w i)
    (endWeight : w n = 0) (hp : ∀ i, i < n → 0 ≤ P f (i+1))
    (leftEigen : dot w f n = (lam-other)*mass) (hm : 0 < mass) :
    other ≤ lam ∧ (lam = other → ∀ i, i < n → f i = 0) := by
  obtain ⟨a,b⟩ := strictPrefix w f n hw endWeight hp
  constructor
  · rw [leftEigen] at a
    have : 0 ≤ lam - other := Int.le_of_mul_le_mul_right (by rw [Int.zero_mul]; exact a) hm
    omega
  · intro eq
    apply b
    rw [leftEigen,eq,Int.sub_self,Int.zero_mul]

theorem recoverRectangle (n : Nat) (loss : Nat → Nat → Int) (w : Nat → Int)
    (nonnegative : ∀ i j, i < n → j < n → 0 ≤ loss i j)
    (strict : ∀ j, j < n → w (j+1) < w j)
    (equality : ∀ i, i < n →
      P (fun j => (w j-w (j+1))*loss i j) n = 0) :
    ∀ i j, i < n → j < n → loss i j = 0 := by
  intro i j hi hj
  have weight (k : Nat) (hk : k < n) : 0 < w k - w (k+1) := by
    have := strict k hk; omega
  have h := (positiveTotal (fun k => (w k-w (k+1))*loss i k) n
    (fun k hk => Int.mul_nonneg (Int.le_of_lt (weight k hk)) (nonnegative i k hi hk))).2
    (equality i hi) j hj
  exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (weight j hj)) (h.trans (Int.mul_zero _).symm)

def mann (s p : Int) := s - p*(p+1)

theorem flipRank (s r p q : Int) :
    mann (s+r) (p+1) - mann s p = r - 2*(p+1) ∧
    (p+1)*(q-1) - p*q = q-p-1 ∧
    mann (s-r) (p-1) - mann s p = 2*p-r ∧
    (p-1)*(q+1) - p*q = p-q-1 := by
  simp only [mann,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_one,Int.one_mul]
  omega

def aucChange (p q a v w : Int) := q*(v-a)+p*(a-w)

theorem aucUpper (p q d a v w : Int)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a) (had : a ≤ d)
    (hv : v ≤ d) (hw : 0 ≤ w) : aucChange p q a v w ≤ max p q * d := by
  have l : q*(v-a) ≤ max p q * (d-a) := Int.le_trans
    (Int.mul_le_mul_of_nonneg_left (by omega) hq)
    (Int.mul_le_mul_of_nonneg_right (by omega) (by omega))
  have r : p*(a-w) ≤ max p q * a := Int.le_trans
    (Int.mul_le_mul_of_nonneg_left (by omega) hp)
    (Int.mul_le_mul_of_nonneg_right (by omega) ha)
  rw [Int.mul_sub (max p q)] at l
  unfold aucChange
  omega

theorem aucBounds (p q d a v w : Int)
    (hp : 0 < p) (hq : 0 < q) (ha : 0 ≤ a) (had : a ≤ d)
    (hv : 0 ≤ v) (hvd : v ≤ d) (hw : 0 ≤ w) (hwd : w ≤ d) :
    -(max p q * d) ≤ aucChange p q a v w ∧
     aucChange p q a v w ≤ max p q * d := by
  have h := aucUpper p q d (d-a) (d-v) (d-w) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  refine ⟨?_, aucUpper p q d a v w (by omega) (by omega) ha had hvd hw⟩
  simp only [aucChange,Int.mul_sub] at h ⊢
  omega

theorem aucTight (p q d : Int) (hd : 0 ≤ d) :
    ∃ a : Int, 0 ≤ a ∧ a ≤ d ∧ aucChange p q a d 0 = max p q * d ∧
      aucChange p q (d-a) 0 d = -(max p q * d) := by
  rcases Int.le_total p q with h|h
  · refine ⟨0,Int.le_refl _,hd,?_⟩
    simp [aucChange,Int.mul_neg,Int.max_eq_right h]
  · refine ⟨d,hd,Int.le_refl _,?_⟩
    simp [aucChange,Int.mul_neg,Int.max_eq_left h]

abbrev CutRow := Nat × Nat × Nat × Nat × Nat
abbrev DualLeaf := (Nat × Nat × Nat) × List CutRow
def ranks := (List.range 127).map Nat.succ
def wcut (a b rank j : Nat) (cut : CutRow) : Nat :=
  let (mu,S,m,n,T) := cut
  mu * (atom 128 (if (S / 2^j)%2 = 1 then a else b) rank +
    atom 128 (if (T / 2^j)%2 = 1 then n else m) rank)

def offset (b : Nat) (cut : CutRow) : Nat :=
  let (mu,_,m,_,_) := cut
  mu * (127^b*128^(128-b)+127^m*128^(128-m))

def fastMin (a b e : Nat) (leaf : DualLeaf) (r : Nat) : Nat :=
  let z := atom 128 e r
  let add (j mu : Nat) := mu*z + (leaf.2.map (wcut a b r j)).sum
  min (add 0 leaf.1.1) (min (add 1 leaf.1.2.1) (add 2 leaf.1.2.2))

def test (a b e : Nat) (leaf : DualLeaf) : Bool :=
  decide ((leaf.1.1+leaf.1.2.1+leaf.1.2.2)*atom 128 e 128 + (leaf.2.map (offset b)).sum <
    (ranks.map (fastMin a b e leaf)).sum)
def dual30_40 : List DualLeaf := [
  ((0, 55664931773, 55664931773), [(274585667078, 7, 17, 22, 1), (614084469376, 7, 4, 5, 1)]),
  ((0, 0, 32834933473), [(42561896337, 5, 7, 9, 1), (344165277037, 7, 7, 9, 1), (60238643315, 5, 17, 22, 1), (520199249838, 7, 4, 5, 2)]),
  ((0, 18717882213, 63484734487), [(140157328960, 5, 17, 22, 1), (68405086981, 7, 17, 22, 1), (79307193332, 6, 4, 5, 3), (629927774027, 7, 4, 5, 3)]),
  ((0, 0, 0), [(42110656154, 3, 7, 9, 1), (42110656154, 5, 7, 9, 1), (333661881352, 7, 7, 9, 1), (582116806340, 7, 4, 5, 6)]),
  ((0, 0, 0), [(1000000000000, 7, 4, 5, 7)]),
  ((0, 7130816064, 44232080312), [(455171506053, 7, 7, 9, 1), (148325082445, 2, 17, 22, 2), (94430888274, 6, 17, 22, 2), (250709626851, 7, 17, 22, 2)]),
  ((0, 0, 83330774716), [(255386851668, 3, 17, 22, 3), (661282373616, 7, 17, 22, 3)]),
  ((13014442466, 0, 0), [(406874037268, 7, 7, 9, 1), (248103863208, 6, 17, 22, 6), (332007657059, 7, 17, 22, 6)]),
  ((0, 0, 0), [(1000000000000, 7, 17, 22, 7)]),
  ((0, 0, 88074512581), [(177991135588, 5, 7, 9, 3), (177991135588, 6, 7, 9, 3), (555943216243, 7, 7, 9, 3)]),
  ((0, 0, 0), [(1000000000000, 7, 7, 9, 7)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem leaves30_40 : dual30_40.length = 11 ∧
    dual30_40.all (fun u => test 30 40 40 u) = true := by decide

def dual40_40 : List DualLeaf := [
  ((0, 71935774550, 71935774550), [(581410921043, 7, 7, 9, 1), (274717529857, 7, 17, 22, 1)]),
  ((0, 0, 42408421819), [(82074390762, 3, 7, 9, 1), (430134297524, 7, 7, 9, 1), (154051046691, 6, 17, 22, 2), (291331843204, 7, 17, 22, 2)]),
  ((0, 0, 98454675804), [(81160967581, 3, 17, 22, 3), (820384356615, 7, 17, 22, 3)]),
  ((15301543553, 0, 0), [(454465774650, 7, 7, 9, 1), (133262034899, 6, 17, 22, 6), (396970646898, 7, 17, 22, 6)]),
  ((0, 0, 0), [(1000000000000, 7, 17, 22, 7)]),
  ((0, 0, 79759963417), [(129342357504, 5, 7, 9, 3), (129342357504, 6, 7, 9, 3), (661555321574, 7, 7, 9, 3)]),
  ((0, 0, 0), [(1000000000000, 7, 7, 9, 7)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem leaves40_40 : dual40_40.length = 7 ∧
    dual40_40.all (fun u => test 40 54 40 u) = true := by decide

def dual40_54 : List DualLeaf := [
  ((0, 0, 0), [(685852122503, 7, 4, 5, 1), (314147877497, 7, 17, 22, 1)]),
  ((0, 0, 48505809785), [(442075145309, 7, 9, 12, 1), (45369053174, 2, 17, 22, 2), (105723908465, 6, 17, 22, 2), (358326083266, 7, 17, 22, 2)]),
  ((0, 0, 93501792060), [(25121413626, 3, 17, 22, 3), (881376794314, 7, 17, 22, 3)]),
  ((0, 0, 0), [(480215331454, 7, 9, 12, 1), (129070711916, 6, 17, 22, 6), (390713956629, 7, 17, 22, 6)]),
  ((0, 0, 0), [(1000000000000, 7, 17, 22, 7)]),
  ((0, 0, 29569695961), [(99618437319, 5, 9, 12, 1), (266403756276, 7, 9, 12, 1), (604408110443, 7, 4, 5, 2)]),
  ((0, 0, 50536355345), [(1824306016, 5, 9, 12, 1), (160369631705, 5, 4, 5, 3), (161053533046, 6, 4, 5, 3), (626216173888, 7, 4, 5, 3)]),
  ((0, 0, 0), [(50003670826, 3, 9, 12, 1), (50003670826, 5, 9, 12, 1), (236358530135, 7, 9, 12, 1), (663634128212, 7, 4, 5, 6)]),
  ((0, 0, 0), [(1000000000000, 7, 4, 5, 7)]),
  ((0, 0, 83494588380), [(16192221059, 5, 9, 12, 3), (748384220844, 7, 9, 12, 3), (151928969716, 5, 22, 30, 1)]),
  ((0, 0, 99031557577), [(639853197604, 7, 9, 12, 3), (261115244819, 7, 22, 30, 3)]),
  ((0, 0, 4043037507), [(520898517665, 7, 9, 12, 3), (231351040497, 5, 22, 30, 4), (231351040497, 6, 22, 30, 4), (12356363833, 7, 22, 30, 4)]),
  ((0, 0, 60078082026), [(217174873041, 5, 9, 12, 3), (526488889986, 7, 9, 12, 3), (196258154948, 7, 22, 30, 5)]),
  ((0, 0, 0), [(1000000000000, 7, 22, 30, 7)]),
  ((0, 0, 0), [(1000000000000, 7, 9, 12, 7)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem leaves40_54 : dual40_54.length = 15 ∧
    dual40_54.all (fun u => test 40 54 54 u) = true := by decide

def rivLoss (a b mask rank j : Nat) : Int :=
  if (mask / 2^j)%2 = 1 then
    (atom 128 a rank : Int) - (atom 128 b rank : Int)
  else 0

theorem cutTranslation (a b r j mu S m n T : Nat) :
    (wcut a b r j (mu,S,m,n,T) : Int) =
      mu*(rivLoss a b S r j - rivLoss m n T r j + atom 128 b r + atom 128 m r) := by
  simp only [wcut,Int.natCast_mul,Int.natCast_add,rivLoss]
  congr 1
  split <;> split <;> omega

theorem offsetTotal (b mu S m n T : Nat) (hb : 0 < b) (hm : 0 < m) :
    offset b (mu,S,m,n,T) =
    mu*(cluster 128 b ranks + cluster 128 m ranks) := by
  unfold ranks
  rw [initialBlock 128 b 127 hb,initialBlock 128 m 127 hm]
  rfl

def dualCost (e b : Nat) (leaf : DualLeaf) :=
  (leaf.1.1+leaf.1.2.1+leaf.1.2.2)*atom 128 e 128 + (leaf.2.map (offset b)).sum

def rowCosts (a b e : Nat) (leaf : DualLeaf) (r : Nat) : Nat × Nat × Nat :=
  let z := atom 128 e r
  let add (j mu : Nat) := mu*z + (leaf.2.map (wcut a b r j)).sum
  (add 0 leaf.1.1, add 1 leaf.1.2.1, add 2 leaf.1.2.2)

def pay (c z : Nat × Nat × Nat) :=
  c.1*z.1 + c.2.1*z.2.1 + c.2.2*z.2.2

theorem strictCost (a b e : Nat) (leaf : DualLeaf) (h : test a b e leaf = true)
    (z : Nat → Nat × Nat × Nat) (q : Nat) (hq : 0 < q)
    (fill : ∀ i, (z i).1 + (z i).2.1 + (z i).2.2 = q) :
    dualCost e b leaf*q < (ranks.map (fun i => pay (rowCosts a b e leaf i) (z i))).sum := by
  have gap : dualCost e b leaf < (ranks.map (fastMin a b e leaf)).sum := of_decide_eq_true h
  apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right gap hq)
  generalize ranks = L
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    apply Nat.add_le_add _ ih
    rw [← fill i,Nat.mul_add,Nat.mul_add]
    let c := rowCosts a b e leaf i
    change min c.1 (min c.2.1 c.2.2) * _ + _ + _ ≤ pay c _
    have hmin : fastMin a b e leaf i = min c.1 (min c.2.1 c.2.2) := rfl
    rw [hmin]
    unfold pay
    apply Nat.add_le_add
    · apply Nat.add_le_add
      · exact Nat.mul_le_mul_right _ (by omega)
      · exact Nat.mul_le_mul_right _ (by omega)
    · exact Nat.mul_le_mul_right _ (by omega)
end NewA
