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
    (h : allFinGo p k = true) : ∀ (i : Nat), i < k → ∀ (hin : i < n), p ⟨i, hin⟩ = true := by sorry

def matEq {n : Nat} (A B : Mat n) : Bool :=
  allFinGo (fun i : Fin n => allFinGo (fun j : Fin n => decide (A i j = B i j)) n) n

theorem matEq_sound {n : Nat} (A B : Mat n) (h : matEq A B = true) :
    ∀ i j : Fin n, A i j = B i j := by sorry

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

theorem chiralityS_hermitian : ∀ i j, Mat.dagger chiralityS i j = chiralityS i j := by sorry

theorem chiralityS_cubic :
    ∀ i j, Mat.mul (Mat.mul chiralityS chiralityS) chiralityS i j = Mat.scale 12 chiralityS i j := by sorry

theorem chiralityS_trace_sq :
    Mat.trace (Mat.mul chiralityS chiralityS) = ⟨48, 0⟩ := by sorry

theorem chiralityS_pt_hermitian (q : Fin 3) :
    ∀ i j, Mat.dagger (partialTranspose3 q chiralityS) i j = partialTranspose3 q chiralityS i j := by sorry

theorem chiralityS_pt_cubic (q : Fin 3) :
    ∀ i j,
      let P := partialTranspose3 q chiralityS
      Mat.mul (Mat.mul P P) P i j = Mat.scale 12 P i j := by sorry

theorem chiralityS_product_readout :
    Mat.trace (Mat.mul (kron3 sZ sX sY) chiralityS) = ⟨8, 0⟩ := by sorry

def condK (x y z : Int) : Mat 4 :=
  let kx := Mat.sub (Mat.kron sY sZ) (Mat.kron sZ sY)
  let ky := Mat.sub (Mat.kron sZ sX) (Mat.kron sX sZ)
  let kz := Mat.sub (Mat.kron sX sY) (Mat.kron sY sX)
  Mat.add (Mat.add (Mat.scale x kx) (Mat.scale y ky)) (Mat.scale z kz)

def Kx : Mat 4 := Mat.sub (Mat.kron sY sZ) (Mat.kron sZ sY)
def Ky : Mat 4 := Mat.sub (Mat.kron sZ sX) (Mat.kron sX sZ)
def Kz : Mat 4 := Mat.sub (Mat.kron sX sY) (Mat.kron sY sX)

theorem condK_monomial_xxx : ∀ i j, Mat.mul (Mat.mul Kx Kx) Kx i j = Mat.scale 4 Kx i j := by sorry

theorem condK_monomial_yyy : ∀ i j, Mat.mul (Mat.mul Ky Ky) Ky i j = Mat.scale 4 Ky i j := by sorry

theorem condK_monomial_zzz : ∀ i j, Mat.mul (Mat.mul Kz Kz) Kz i j = Mat.scale 4 Kz i j := by sorry

def sym21 (A B : Mat 4) : Mat 4 :=
  Mat.add (Mat.add (Mat.mul (Mat.mul A A) B) (Mat.mul (Mat.mul A B) A)) (Mat.mul (Mat.mul B A) A)

theorem condK_monomial_xxy : ∀ i j, sym21 Kx Ky i j = Mat.scale 4 Ky i j := by sorry

theorem condK_monomial_xxz : ∀ i j, sym21 Kx Kz i j = Mat.scale 4 Kz i j := by sorry

theorem condK_monomial_yyx : ∀ i j, sym21 Ky Kx i j = Mat.scale 4 Kx i j := by sorry

theorem condK_monomial_yyz : ∀ i j, sym21 Ky Kz i j = Mat.scale 4 Kz i j := by sorry

theorem condK_monomial_zzx : ∀ i j, sym21 Kz Kx i j = Mat.scale 4 Kx i j := by sorry

theorem condK_monomial_zzy : ∀ i j, sym21 Kz Ky i j = Mat.scale 4 Ky i j := by sorry

def sym111 (A B C : Mat 4) : Mat 4 :=
  Mat.add
    (Mat.add (Mat.add (Mat.mul (Mat.mul A B) C) (Mat.mul (Mat.mul A C) B))
             (Mat.add (Mat.mul (Mat.mul B A) C) (Mat.mul (Mat.mul B C) A)))
    (Mat.add (Mat.mul (Mat.mul C A) B) (Mat.mul (Mat.mul C B) A))

theorem condK_monomial_xyz : ∀ i j, sym111 Kx Ky Kz i j = Mat.zero i j := by sorry

def starA    : Mat 8 := kron3 sX I2 sZ
def starB    : Mat 8 := kron3 sZ sZ I2
def starG    : Mat 8 := kron3 sY sZ sZ
def starZ123 : Mat 8 := kron3 sZ sZ sZ
def starX1   : Mat 8 := kron3 sX I2 I2

theorem starA_sq : ∀ i j, Mat.mul starA starA i j = Mat.id i j := by sorry

theorem starB_sq : ∀ i j, Mat.mul starB starB i j = Mat.id i j := by sorry

theorem starG_sq : ∀ i j, Mat.mul starG starG i j = Mat.id i j := by sorry

theorem starA_B_anticomm :
    ∀ i j, Mat.add (Mat.mul starA starB) (Mat.mul starB starA) i j = Mat.zero i j := by sorry

theorem starG_A_anticomm :
    ∀ i j, Mat.add (Mat.mul starG starA) (Mat.mul starA starG) i j = Mat.zero i j := by sorry

theorem starG_B_anticomm :
    ∀ i j, Mat.add (Mat.mul starG starB) (Mat.mul starB starG) i j = Mat.zero i j := by sorry

theorem starG_A_commutator :
    ∀ i j,
      Mat.scaleG GInt.I (Mat.sub (Mat.mul starG starA) (Mat.mul starA starG)) i j =
      Mat.scale 2 starB i j := by sorry

theorem star_n3_inner_conj_AA :
    ∀ i j, Mat.mul (Mat.mul starA starZ123) starA i j = Mat.scale (-1) starZ123 i j := by sorry

theorem star_n3_inner_conj_GG :
    ∀ i j, Mat.mul (Mat.mul starG starZ123) starG i j = Mat.scale (-1) starZ123 i j := by sorry

theorem star_n3_inner_conj_AG :
    ∀ i j, Mat.add (Mat.mul (Mat.mul starA starZ123) starG)
                   (Mat.mul (Mat.mul starG starZ123) starA) i j = Mat.zero i j := by sorry

theorem star_n3_outer_conj_exact_reveal :
    let R  := Mat.add Mat.id (Mat.scaleG GInt.I starG)
    let Rd := Mat.sub Mat.id (Mat.scaleG GInt.I starG)
    ∀ i j, Mat.mul (Mat.mul R (Mat.scale (-1) starZ123)) Rd i j = Mat.scale 2 starX1 i j := by sorry

theorem star_n4_cone_frequency_lock :
    (4 : Int) + 4 * 3 = 4 * 4 ∧ (∀ i j, Mat.mul (Mat.mul sX sZ) sX i j = Mat.scale (-1) sZ i j) := by sorry

theorem two_qubit_bell_width_pos_det (s1 s2 s3 : Int) (h12 : s2 ≤ s1) (h23 : s3 ≤ s2) (h3 : 0 ≤ s3) :
    let e1 := s1 + s2 - s3
    let e2 := s1 - s2 + s3
    let e3 := -s1 + s2 + s3
    let e4 := -s1 - s2 - s3
    (e2 ≤ e1 ∧ e3 ≤ e1 ∧ e4 ≤ e1) ∧ (e4 ≤ e1 ∧ e4 ≤ e2 ∧ e4 ≤ e3) ∧ (e1 - e4 = 2 * (s1 + s2)) := by sorry

theorem two_qubit_bell_width_neg_det (s1 s2 s3 : Int) (h12 : s2 ≤ s1) (h23 : -s3 ≤ s2) (h3 : s3 ≤ 0) :
    let e1 := s1 + s2 - s3
    let e2 := s1 - s2 + s3
    let e3 := -s1 + s2 + s3
    let e4 := -s1 - s2 - s3
    (e2 ≤ e1 ∧ e3 ≤ e1 ∧ e4 ≤ e1) ∧ (e4 ≤ e1 ∧ e4 ≤ e2 ∧ e4 ≤ e3) ∧ (e1 - e4 = 2 * (s1 + s2)) := by sorry

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by sorry

theorem star_pi_over_8_core_identity (a b t : Int) :
    (a * a + t * t * (b * b)) * (t * t * (a * a) + b * b)
      - t * t * ((a * a + b * b) * (a * a + b * b))
    = (t * t - 1) * (t * t - 1) * (a * a) * (b * b) := by sorry

theorem star_pi_over_8_core_nonneg (a b t : Int) :
    t * t * ((a * a + b * b) * (a * a + b * b)) ≤
    (a * a + t * t * (b * b)) * (t * t * (a * a) + b * b) := by sorry

theorem fourier_sin_telescoping_step (k : Nat) :
    (2 * k + 1) * (2 * k + 3) + 1 = 4 * (k + 1) * (k + 1) ∧ (2 * k + 3) - (2 * k + 1) = 2 := by sorry

def listSum : List Int → Int
  | [] => 0
  | x :: xs => x + listSum xs

theorem listSum_map_const_mul (k : Int) (xs : List Int) :
    listSum (xs.map (fun x => k * x)) = k * listSum xs := by sorry

theorem listSum_add_map {α : Type} (xs : List α) (f g : α → Int) :
    listSum (xs.map (fun x => f x + g x)) = listSum (xs.map f) + listSum (xs.map g) := by sorry

theorem double_sum_prod_eq_sq (xs : List Int) :
    listSum (xs.map (fun a => listSum (xs.map (fun b => a * b)))) = listSum xs * listSum xs := by sorry

theorem fourier_cos_kernel_nonneg (pts : List (Int × Int × Int)) :
    0 ≤ listSum (pts.map (fun x =>
          listSum (pts.map (fun y =>
            (x.1 * x.2.1) * (y.1 * y.2.1) + (x.1 * x.2.2) * (y.1 * y.2.2))))) := by sorry

theorem cauchy_binet_amgm (s1 s2 L2 : Int) :
    4 * (s1 * (s2 + L2)) ≤ (s1 + s2 + L2) * (s1 + s2 + L2) := by sorry

theorem L1_block_step_horizontal (S c a0 a1 b2 d : Int)
    (hS : 0 ≤ S) (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1)
    (hind : b2 ≤ S * a0) (hcs : d * d ≤ b2 * a1) :
    b2 + 2 * c * d + c * c * a1 ≤ (S + c * c) * (a0 + a1) := by sorry

theorem L1_block_step_vertical (S c a b2 : Int) (hind : b2 ≤ S * a) :
    c * c * a + b2 ≤ (S + c * c) * a := by sorry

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
    suffixSum (flipBit x t) k = suffixSum x k + (if k ≤ t.val then 1 else 0) := by sorry

end QuantumMatrices
