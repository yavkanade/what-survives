namespace QuantumMatrices

structure GInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GInt

def zero : GInt := ⟨0, 0⟩
def one  : GInt := ⟨1, 0⟩
def I    : GInt := ⟨0, 1⟩

def add (a b : GInt) : GInt := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : GInt) : GInt := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : GInt) : GInt := ⟨-a.re, -a.im⟩
def mul (a b : GInt) : GInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : GInt) : GInt := ⟨a.re, -a.im⟩
def scale (k : Int) (a : GInt) : GInt := ⟨k * a.re, k * a.im⟩

instance : Add GInt := ⟨add⟩
instance : Sub GInt := ⟨sub⟩
instance : Neg GInt := ⟨neg⟩
instance : Mul GInt := ⟨mul⟩
instance : OfNat GInt n := ⟨⟨Int.ofNat n, 0⟩⟩

end GInt

abbrev Mat (n : Nat) := Fin n → Fin n → GInt

namespace Mat

def zero {n : Nat} : Mat n := fun _ _ => GInt.zero
def id {n : Nat} : Mat n := fun i j => if i = j then GInt.one else GInt.zero
def add {n : Nat} (A B : Mat n) : Mat n := fun i j => A i j + B i j
def sub {n : Nat} (A B : Mat n) : Mat n := fun i j => A i j - B i j
def scale {n : Nat} (k : Int) (A : Mat n) : Mat n := fun i j => GInt.scale k (A i j)
def scaleG {n : Nat} (z : GInt) (A : Mat n) : Mat n := fun i j => z * A i j
def dagger {n : Nat} (A : Mat n) : Mat n := fun i j => GInt.conj (A j i)

def sumFinGo {n : Nat} (f : Fin n → GInt) : Nat → GInt → GInt
  | 0, acc => acc
  | k + 1, acc =>
    if h : k < n then sumFinGo f k (acc + f ⟨k, h⟩) else sumFinGo f k acc

def sumFin {n : Nat} (f : Fin n → GInt) : GInt :=
  sumFinGo f n GInt.zero

def mul {n : Nat} (A B : Mat n) : Mat n :=
  fun i j => sumFin (fun k => A i k * B k j)

def trace {n : Nat} (A : Mat n) : GInt :=
  sumFin (fun i => A i i)

def kron {m n : Nat} (A : Mat m) (B : Mat n) : Mat (m * n) :=
  fun i j =>
    have hn : 0 < n := Nat.pos_of_ne_zero (by
      intro h; subst h; exact absurd i.isLt (by simp))
    have hi : i.val < n * m := Nat.mul_comm m n ▸ i.isLt
    have hj : j.val < n * m := Nat.mul_comm m n ▸ j.isLt
    A ⟨i.val / n, Nat.div_lt_of_lt_mul hi⟩ ⟨j.val / n, Nat.div_lt_of_lt_mul hj⟩ *
    B ⟨i.val % n, Nat.mod_lt _ hn⟩ ⟨j.val % n, Nat.mod_lt _ hn⟩

def allFinGo {n : Nat} (p : Fin n → Bool) : Nat → Bool
  | 0 => true
  | k + 1 =>
    if h : k < n then p ⟨k, h⟩ && allFinGo p k else allFinGo p k

theorem allFinGo_sound {n : Nat} (p : Fin n → Bool) (k : Nat) (hk : k ≤ n)
    (h : allFinGo p k = true) : ∀ (i : Nat), i < k → ∀ (hin : i < n), p ⟨i, hin⟩ = true := by
  induction k with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ k' ih =>
    have hk'n : k' < n := hk
    simp only [allFinGo, hk'n, ↓reduceDIte, Bool.and_eq_true] at h
    intro i hi hin
    cases Nat.lt_succ_iff_lt_or_eq.mp hi with
    | inl hlt => exact ih (Nat.le_of_lt hk) h.2 i hlt hin
    | inr heq => subst heq; exact h.1

def matEq {n : Nat} (A B : Mat n) : Bool :=
  allFinGo (fun i : Fin n => allFinGo (fun j : Fin n => decide (A i j = B i j)) n) n

theorem matEq_sound {n : Nat} (A B : Mat n) (h : matEq A B = true) :
    ∀ i j : Fin n, A i j = B i j := by
  intro i j
  have hrow := allFinGo_sound _ n (Nat.le_refl n) h i.val i.isLt i.isLt
  have hent := allFinGo_sound _ n (Nat.le_refl n) hrow j.val j.isLt j.isLt
  exact of_decide_eq_true hent

end Mat

def I2 : Mat 2 := Mat.id
def sX : Mat 2 := fun i j => if i ≠ j then GInt.one else GInt.zero
def sY : Mat 2 := fun i j =>
  if i.val = 0 ∧ j.val = 1 then GInt.neg GInt.I
  else if i.val = 1 ∧ j.val = 0 then GInt.I
  else GInt.zero
def sZ : Mat 2 := fun i j =>
  if i.val = 0 ∧ j.val = 0 then GInt.one
  else if i.val = 1 ∧ j.val = 1 then GInt.neg GInt.one
  else GInt.zero

def kron3 (A B C : Mat 2) : Mat 8 :=
  Mat.kron (Mat.kron A B) C

def chiralityS : Mat 8 :=
  let t1 := kron3 sX sY sZ
  let t2 := kron3 sY sZ sX
  let t3 := kron3 sZ sX sY
  let t4 := kron3 sX sZ sY
  let t5 := kron3 sY sX sZ
  let t6 := kron3 sZ sY sX
  Mat.sub (Mat.add (Mat.add t1 t2) t3) (Mat.add (Mat.add t4 t5) t6)

def partialTranspose3 (qubit : Fin 3) (A : Mat 8) : Mat 8 :=
  fun i j =>
    let b1i := (i.val / 4) % 2; let b2i := (i.val / 2) % 2; let b3i := i.val % 2
    let b1j := (j.val / 4) % 2; let b2j := (j.val / 2) % 2; let b3j := j.val % 2
    let (r, c) := match qubit.val with
      | 0 => (b1j * 4 + b2i * 2 + b3i, b1i * 4 + b2j * 2 + b3j)
      | 1 => (b1i * 4 + b2j * 2 + b3i, b1j * 4 + b2i * 2 + b3j)
      | _ => (b1i * 4 + b2i * 2 + b3j, b1j * 4 + b2j * 2 + b3i)
    A ⟨r % 8, Nat.mod_lt _ (by decide)⟩ ⟨c % 8, Nat.mod_lt _ (by decide)⟩

theorem chiralityS_hermitian : ∀ i j, Mat.dagger chiralityS i j = chiralityS i j :=
  Mat.matEq_sound _ _ (by decide)

theorem chiralityS_cubic :
    ∀ i j, Mat.mul (Mat.mul chiralityS chiralityS) chiralityS i j = Mat.scale 12 chiralityS i j :=
  Mat.matEq_sound _ _ (by decide)

theorem chiralityS_trace_sq :
    Mat.trace (Mat.mul chiralityS chiralityS) = ⟨48, 0⟩ := by
  decide

theorem chiralityS_pt_hermitian (q : Fin 3) :
    ∀ i j, Mat.dagger (partialTranspose3 q chiralityS) i j = partialTranspose3 q chiralityS i j := by
  have h0 : ∀ i j, Mat.dagger (partialTranspose3 0 chiralityS) i j = partialTranspose3 0 chiralityS i j :=
    Mat.matEq_sound _ _ (by decide)
  have h1 : ∀ i j, Mat.dagger (partialTranspose3 1 chiralityS) i j = partialTranspose3 1 chiralityS i j :=
    Mat.matEq_sound _ _ (by decide)
  have h2 : ∀ i j, Mat.dagger (partialTranspose3 2 chiralityS) i j = partialTranspose3 2 chiralityS i j :=
    Mat.matEq_sound _ _ (by decide)
  rcases q with ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2

theorem chiralityS_pt_cubic (q : Fin 3) :
    ∀ i j,
      let P := partialTranspose3 q chiralityS
      Mat.mul (Mat.mul P P) P i j = Mat.scale 12 P i j := by
  have h0 : ∀ i j,
      let P := partialTranspose3 0 chiralityS
      Mat.mul (Mat.mul P P) P i j = Mat.scale 12 P i j :=
    Mat.matEq_sound _ _ (by decide)
  have h1 : ∀ i j,
      let P := partialTranspose3 1 chiralityS
      Mat.mul (Mat.mul P P) P i j = Mat.scale 12 P i j :=
    Mat.matEq_sound _ _ (by decide)
  have h2 : ∀ i j,
      let P := partialTranspose3 2 chiralityS
      Mat.mul (Mat.mul P P) P i j = Mat.scale 12 P i j :=
    Mat.matEq_sound _ _ (by decide)
  rcases q with ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2

theorem chiralityS_product_readout :
    Mat.trace (Mat.mul (kron3 sZ sX sY) chiralityS) = ⟨8, 0⟩ := by
  decide

def condK (x y z : Int) : Mat 4 :=
  let kx := Mat.sub (Mat.kron sY sZ) (Mat.kron sZ sY)
  let ky := Mat.sub (Mat.kron sZ sX) (Mat.kron sX sZ)
  let kz := Mat.sub (Mat.kron sX sY) (Mat.kron sY sX)
  Mat.add (Mat.add (Mat.scale x kx) (Mat.scale y ky)) (Mat.scale z kz)

def Kx : Mat 4 := Mat.sub (Mat.kron sY sZ) (Mat.kron sZ sY)
def Ky : Mat 4 := Mat.sub (Mat.kron sZ sX) (Mat.kron sX sZ)
def Kz : Mat 4 := Mat.sub (Mat.kron sX sY) (Mat.kron sY sX)

theorem condK_monomial_xxx : ∀ i j, Mat.mul (Mat.mul Kx Kx) Kx i j = Mat.scale 4 Kx i j := Mat.matEq_sound _ _ (by decide)
theorem condK_monomial_yyy : ∀ i j, Mat.mul (Mat.mul Ky Ky) Ky i j = Mat.scale 4 Ky i j := Mat.matEq_sound _ _ (by decide)
theorem condK_monomial_zzz : ∀ i j, Mat.mul (Mat.mul Kz Kz) Kz i j = Mat.scale 4 Kz i j := Mat.matEq_sound _ _ (by decide)

def sym21 (A B : Mat 4) : Mat 4 :=
  Mat.add (Mat.add (Mat.mul (Mat.mul A A) B) (Mat.mul (Mat.mul A B) A)) (Mat.mul (Mat.mul B A) A)

theorem condK_monomial_xxy : ∀ i j, sym21 Kx Ky i j = Mat.scale 4 Ky i j := Mat.matEq_sound _ _ (by decide)
theorem condK_monomial_xxz : ∀ i j, sym21 Kx Kz i j = Mat.scale 4 Kz i j := Mat.matEq_sound _ _ (by decide)
theorem condK_monomial_yyx : ∀ i j, sym21 Ky Kx i j = Mat.scale 4 Kx i j := Mat.matEq_sound _ _ (by decide)
theorem condK_monomial_yyz : ∀ i j, sym21 Ky Kz i j = Mat.scale 4 Kz i j := Mat.matEq_sound _ _ (by decide)
theorem condK_monomial_zzx : ∀ i j, sym21 Kz Kx i j = Mat.scale 4 Kx i j := Mat.matEq_sound _ _ (by decide)
theorem condK_monomial_zzy : ∀ i j, sym21 Kz Ky i j = Mat.scale 4 Ky i j := Mat.matEq_sound _ _ (by decide)

def sym111 (A B C : Mat 4) : Mat 4 :=
  Mat.add
    (Mat.add (Mat.add (Mat.mul (Mat.mul A B) C) (Mat.mul (Mat.mul A C) B))
             (Mat.add (Mat.mul (Mat.mul B A) C) (Mat.mul (Mat.mul B C) A)))
    (Mat.add (Mat.mul (Mat.mul C A) B) (Mat.mul (Mat.mul C B) A))

theorem condK_monomial_xyz : ∀ i j, sym111 Kx Ky Kz i j = Mat.zero i j := Mat.matEq_sound _ _ (by decide)

def starA    : Mat 8 := kron3 sX I2 sZ
def starB    : Mat 8 := kron3 sZ sZ I2
def starG    : Mat 8 := kron3 sY sZ sZ
def starZ123 : Mat 8 := kron3 sZ sZ sZ
def starX1   : Mat 8 := kron3 sX I2 I2

theorem starA_sq : ∀ i j, Mat.mul starA starA i j = Mat.id i j := Mat.matEq_sound _ _ (by decide)
theorem starB_sq : ∀ i j, Mat.mul starB starB i j = Mat.id i j := Mat.matEq_sound _ _ (by decide)
theorem starG_sq : ∀ i j, Mat.mul starG starG i j = Mat.id i j := Mat.matEq_sound _ _ (by decide)

theorem starA_B_anticomm :
    ∀ i j, Mat.add (Mat.mul starA starB) (Mat.mul starB starA) i j = Mat.zero i j :=
  Mat.matEq_sound _ _ (by decide)

theorem starG_A_anticomm :
    ∀ i j, Mat.add (Mat.mul starG starA) (Mat.mul starA starG) i j = Mat.zero i j :=
  Mat.matEq_sound _ _ (by decide)

theorem starG_B_anticomm :
    ∀ i j, Mat.add (Mat.mul starG starB) (Mat.mul starB starG) i j = Mat.zero i j :=
  Mat.matEq_sound _ _ (by decide)

theorem starG_A_commutator :
    ∀ i j,
      Mat.scaleG GInt.I (Mat.sub (Mat.mul starG starA) (Mat.mul starA starG)) i j =
      Mat.scale 2 starB i j :=
  Mat.matEq_sound _ _ (by decide)

theorem star_n3_inner_conj_AA :
    ∀ i j, Mat.mul (Mat.mul starA starZ123) starA i j = Mat.scale (-1) starZ123 i j :=
  Mat.matEq_sound _ _ (by decide)

theorem star_n3_inner_conj_GG :
    ∀ i j, Mat.mul (Mat.mul starG starZ123) starG i j = Mat.scale (-1) starZ123 i j :=
  Mat.matEq_sound _ _ (by decide)

theorem star_n3_inner_conj_AG :
    ∀ i j, Mat.add (Mat.mul (Mat.mul starA starZ123) starG)
                   (Mat.mul (Mat.mul starG starZ123) starA) i j = Mat.zero i j :=
  Mat.matEq_sound _ _ (by decide)

theorem star_n3_outer_conj_exact_reveal :
    let R  := Mat.add Mat.id (Mat.scaleG GInt.I starG)
    let Rd := Mat.sub Mat.id (Mat.scaleG GInt.I starG)
    ∀ i j, Mat.mul (Mat.mul R (Mat.scale (-1) starZ123)) Rd i j = Mat.scale 2 starX1 i j :=
  Mat.matEq_sound _ _ (by decide)

theorem star_n4_cone_frequency_lock :
    (4 : Int) + 4 * 3 = 4 * 4 ∧ (∀ i j, Mat.mul (Mat.mul sX sZ) sX i j = Mat.scale (-1) sZ i j) :=
  ⟨by decide, Mat.matEq_sound _ _ (by decide)⟩

theorem two_qubit_bell_width_pos_det (s1 s2 s3 : Int) (h12 : s2 ≤ s1) (h23 : s3 ≤ s2) (h3 : 0 ≤ s3) :
    let e1 := s1 + s2 - s3
    let e2 := s1 - s2 + s3
    let e3 := -s1 + s2 + s3
    let e4 := -s1 - s2 - s3
    (e2 ≤ e1 ∧ e3 ≤ e1 ∧ e4 ≤ e1) ∧ (e4 ≤ e1 ∧ e4 ≤ e2 ∧ e4 ≤ e3) ∧ (e1 - e4 = 2 * (s1 + s2)) := by
  omega

theorem two_qubit_bell_width_neg_det (s1 s2 s3 : Int) (h12 : s2 ≤ s1) (h23 : -s3 ≤ s2) (h3 : s3 ≤ 0) :
    let e1 := s1 + s2 - s3
    let e2 := s1 - s2 + s3
    let e3 := -s1 + s2 + s3
    let e4 := -s1 - s2 - s3
    (e2 ≤ e1 ∧ e3 ≤ e1 ∧ e4 ≤ e1) ∧ (e4 ≤ e1 ∧ e4 ≤ e2 ∧ e4 ≤ e3) ∧ (e1 - e4 = 2 * (s1 + s2)) := by
  omega

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have eq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← eq]
    exact Int.mul_nonneg h' h'

theorem star_pi_over_8_core_identity (a b t : Int) :
    (a * a + t * t * (b * b)) * (t * t * (a * a) + b * b)
      - t * t * ((a * a + b * b) * (a * a + b * b))
    = (t * t - 1) * (t * t - 1) * (a * a) * (b * b) := by
  grind

theorem star_pi_over_8_core_nonneg (a b t : Int) :
    t * t * ((a * a + b * b) * (a * a + b * b)) ≤
    (a * a + t * t * (b * b)) * (t * t * (a * a) + b * b) := by
  have h1 := star_pi_over_8_core_identity a b t
  have h2 : 0 ≤ (t * t - 1) * (t * t - 1) * (a * a) * (b * b) :=
    Int.mul_nonneg (Int.mul_nonneg (sq_nonneg (t * t - 1)) (sq_nonneg a)) (sq_nonneg b)
  omega

theorem fourier_sin_telescoping_step (k : Nat) :
    (2 * k + 1) * (2 * k + 3) + 1 = 4 * (k + 1) * (k + 1) ∧ (2 * k + 3) - (2 * k + 1) = 2 := by
  grind

def listSum : List Int → Int
  | [] => 0
  | x :: xs => x + listSum xs

theorem listSum_map_const_mul (k : Int) (xs : List Int) :
    listSum (xs.map (fun x => k * x)) = k * listSum xs := by
  induction xs with
  | nil => simp [listSum]
  | cons a tl ih => simp [listSum, ih, Int.mul_add]

theorem listSum_add_map {α : Type} (xs : List α) (f g : α → Int) :
    listSum (xs.map (fun x => f x + g x)) = listSum (xs.map f) + listSum (xs.map g) := by
  induction xs with
  | nil => simp [listSum]
  | cons a tl ih => simp [listSum, ih]; omega

theorem double_sum_prod_eq_sq (xs : List Int) :
    listSum (xs.map (fun a => listSum (xs.map (fun b => a * b)))) = listSum xs * listSum xs := by
  have h1 : ∀ ys : List Int,
      listSum (ys.map (fun a => listSum (xs.map (fun b => a * b)))) = listSum ys * listSum xs := by
    intro ys
    induction ys with
    | nil => simp [listSum]
    | cons a tl ih =>
      simp only [List.map_cons, listSum]
      rw [listSum_map_const_mul, ih, Int.add_mul]
  exact h1 xs

theorem fourier_cos_kernel_nonneg (pts : List (Int × Int × Int)) :
    0 ≤ listSum (pts.map (fun x =>
          listSum (pts.map (fun y =>
            (x.1 * x.2.1) * (y.1 * y.2.1) + (x.1 * x.2.2) * (y.1 * y.2.2))))) := by
  let cs := pts.map (fun x => x.1 * x.2.1)
  let ss := pts.map (fun x => x.1 * x.2.2)
  have hinner : ∀ x : Int × Int × Int,
      listSum (pts.map (fun y => (x.1 * x.2.1) * (y.1 * y.2.1) + (x.1 * x.2.2) * (y.1 * y.2.2))) =
      listSum (cs.map (fun b => (x.1 * x.2.1) * b)) + listSum (ss.map (fun b => (x.1 * x.2.2) * b)) := by
    intro x
    rw [listSum_add_map]
    simp [cs, ss, List.map_map, Function.comp_def]
  simp only [hinner]
  rw [listSum_add_map]
  have hc : listSum (pts.map (fun x => listSum (cs.map (fun b => (x.1 * x.2.1) * b)))) =
            listSum cs * listSum cs := by
    have := double_sum_prod_eq_sq cs
    simpa [cs, List.map_map, Function.comp_def] using this
  have hs : listSum (pts.map (fun x => listSum (ss.map (fun b => (x.1 * x.2.2) * b)))) =
            listSum ss * listSum ss := by
    have := double_sum_prod_eq_sq ss
    simpa [ss, List.map_map, Function.comp_def] using this
  rw [hc, hs]
  exact Int.add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem cauchy_binet_amgm (s1 s2 L2 : Int) :
    4 * (s1 * (s2 + L2)) ≤ (s1 + s2 + L2) * (s1 + s2 + L2) := by
  have hsq : 0 ≤ (s1 - (s2 + L2)) * (s1 - (s2 + L2)) := sq_nonneg _
  grind

theorem L1_block_step_horizontal (S c a0 a1 b2 d : Int)
    (hS : 0 ≤ S) (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1)
    (hind : b2 ≤ S * a0) (hcs : d * d ≤ b2 * a1) :
    b2 + 2 * c * d + c * c * a1 ≤ (S + c * c) * (a0 + a1) := by
  have hba : b2 * a1 ≤ (S * a0) * a1 := Int.mul_le_mul_of_nonneg_right hind ha1
  have hda : d * d ≤ (S * a0) * a1 := Int.le_trans hcs hba
  have hmul : (c * c) * (d * d) ≤ (c * c) * ((S * a0) * a1) :=
    Int.mul_le_mul_of_nonneg_left hda (sq_nonneg c)
  have hprod : (c * d) * (c * d) ≤ (S * a1) * (c * c * a0) := by
    have e1 : (c * d) * (c * d) = (c * c) * (d * d) := by grind
    have e2 : (S * a1) * (c * c * a0) = (c * c) * ((S * a0) * a1) := by grind
    omega
  have ham : 2 * (c * d) ≤ S * a1 + c * c * a0 := by
    have hX : 0 ≤ S * a1 := Int.mul_nonneg hS ha1
    have hY : 0 ≤ c * c * a0 := Int.mul_nonneg (sq_nonneg c) ha0
    have hsq : 0 ≤ (S * a1 - c * c * a0) * (S * a1 - c * c * a0) := sq_nonneg _
    have h4 : 4 * ((c * d) * (c * d)) ≤ (S * a1 + c * c * a0) * (S * a1 + c * c * a0) := by grind
    by_cases hgt : S * a1 + c * c * a0 < 2 * (c * d)
    · have hpos : 0 ≤ S * a1 + c * c * a0 := by omega
      have h1 : (S * a1 + c * c * a0) * (S * a1 + c * c * a0) ≤ (S * a1 + c * c * a0) * (2 * (c * d)) :=
        Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hgt) hpos
      have h2 : (S * a1 + c * c * a0) * (2 * (c * d)) < (2 * (c * d)) * (2 * (c * d)) :=
        Int.mul_lt_mul_of_pos_right hgt (by omega)
      have hsq_lt := Int.lt_of_le_of_lt h1 h2
      have h4eq : (2 * (c * d)) * (2 * (c * d)) = 4 * ((c * d) * (c * d)) := by grind
      omega
    · omega
  grind

theorem L1_block_step_vertical (S c a b2 : Int) (hind : b2 ≤ S * a) :
    c * c * a + b2 ≤ (S + c * c) * a := by
  grind

def boolVal (b : Bool) : Nat := if b then 1 else 0

def suffixSumGo {n : Nat} (x : Fin n → Bool) (k : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    if h : i < n then
      (if k ≤ i then boolVal (x ⟨i, h⟩) else 0) + suffixSumGo x k i
    else suffixSumGo x k i

def suffixSum {n : Nat} (x : Fin n → Bool) (k : Nat) : Nat :=
  suffixSumGo x k n

def flipBit {n : Nat} (x : Fin n → Bool) (t : Fin n) : Fin n → Bool :=
  fun j => if j = t then true else x j

theorem suffixSum_flipBit {n : Nat} (x : Fin n → Bool) (t : Fin n) (hx : x t = false) (k : Nat) :
    suffixSum (flipBit x t) k = suffixSum x k + (if k ≤ t.val then 1 else 0) := by
  unfold suffixSum
  suffices ∀ m, m ≤ n →
      suffixSumGo (flipBit x t) k m =
      suffixSumGo x k m + (if t.val < m ∧ k ≤ t.val then 1 else 0) by
    simpa [t.isLt] using this n (Nat.le_refl n)
  intro m hm
  induction m with
  | zero => simp [suffixSumGo]
  | succ m' ih =>
    have hm'n : m' < n := hm
    simp only [suffixSumGo, hm'n, ↓reduceDIte]
    rw [ih (Nat.le_of_lt hm)]
    by_cases hmt : m' = t.val
    · have hfin : (⟨m', hm'n⟩ : Fin n) = t := Fin.ext hmt
      simp only [flipBit, hfin, ↓reduceIte, hx, boolVal]
      by_cases hkt : k ≤ t.val
      · have h1 : k ≤ m' := by omega
        have h2 : ¬ t.val < m' := by omega
        have h3 : t.val < m' + 1 := by omega
        simp [h1, hkt, h2, h3]; omega
      · have h1 : ¬ k ≤ m' := by omega
        simp [h1, hkt]
    · have hfin : (⟨m', hm'n⟩ : Fin n) ≠ t := fun h => hmt (congrArg Fin.val h)
      simp only [flipBit, hfin, ↓reduceIte]
      have hlt_iff : (t.val < m' + 1) ↔ (t.val < m') := by omega
      simp only [hlt_iff]
      omega

end QuantumMatrices
