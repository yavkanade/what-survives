import Std

namespace Envelope

def out (s p a b d e f : Int) :=
  4*s*a + 6*(s-p)*b + 12*p*d + 6*s*e + 4*s*f

def left (s p n u : Int) := 2*s*n + 12*p*u
def right (s p n u : Int) := (12*s-12*p)*n + (36*p-16*s)*u

structure Row (n u t a b c d e f : Int) : Prop where
  nonneg : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ f
  mass : n = a+b+c+d+e+f
  target : 0 ≤ t ∧ t ≤ n
  yes : t-u ≤ d+e+f ∧ d+e+f ≤ t+u
  others : n-t-(u+u) ≤ b+(c+c)+e+(f+f) ∧ b+(c+c)+e+(f+f) ≤ n-t+(u+u)

variable {n u t a b c d e f : Int}
theorem table (w : Row n u t a b c d e f) (s p : Int)
    (_hs : 0 < s) (lo : 2*s ≤ 3*p) :
    let x := d+e+f
    let y := b+(c+c)+e+(f+f)
    4*s*n + (12*p-4*s)*x - (12*p-6*s)*y ≤ out s p a b d e f ∧
    out s p a b d e f ≤ 4*s*n + (12*p-4*s)*x - 2*s*y := by
  obtain ⟨_,hb,hc,_,he,hf⟩ := w.nonneg
  have h1 := Int.mul_le_mul_of_nonneg_right lo hb
  have h2 := Int.mul_le_mul_of_nonneg_right lo hc
  have h3 := Int.mul_le_mul_of_nonneg_right lo hf
  have h4 := Int.mul_le_mul_of_nonneg_right lo he
  dsimp only [out]
  rw [w.mass]
  simp only [Int.sub_mul,Int.mul_add,Int.mul_assoc] at *
  omega

theorem bound (w : Row n u t a b c d e f) (s p : Int)
    (hs : 0 < s) (lo : 2*s ≤ 3*p) (hi : 12*p ≤ 11*s) :
    out s p a b d e f - 12*s*t ≤ left s p n u ∧
    12*s*t - out s p a b d e f ≤ right s p n u := by
  have z := table w s p hs lo
  have h1 := Int.mul_le_mul_of_nonneg_left w.yes.1 (show 0 ≤ 12*p-4*s by omega)
  have h2 := Int.mul_le_mul_of_nonneg_left w.yes.2 (show 0 ≤ 12*p-4*s by omega)
  have h3 := Int.mul_le_mul_of_nonneg_left w.others.1 (show 0 ≤ 2*s by omega)
  have h4 := Int.mul_le_mul_of_nonneg_left w.others.2 (show 0 ≤ 12*p-6*s by omega)
  have h5 := Int.mul_le_mul_of_nonneg_right (show 12*p ≤ 14*s by omega) w.target.1
  have h6 := Int.mul_le_mul_of_nonneg_left w.target.2 (show 0 ≤ 22*s-24*p by omega)
  simp only [left,right,Int.mul_sub,Int.sub_mul,Int.mul_add,Int.mul_assoc] at *
  omega

def fits (v t ε : Int) := v-t ≤ ε ∧ t-v ≤ ε

theorem crossing (n u : Int) :
    right (6*n-12*u) (5*n-8*u) n u = left (6*n-12*u) (5*n-8*u) n u := by
  simp only [right,left,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm u n]
  omega

theorem firstRange (w : Row n u t a b c d e f)
    (hn : 0 < n) (hu : 0 ≤ u) (hi : 6*u ≤ n) :
    let s := 6*n-12*u
    let p := 5*n-8*u
    0 < s ∧ fits (out s p a b d e f) (12*s*t) (left s p n u) := by
  have h := bound w (6*n-12*u) (5*n-8*u) (by omega) (by omega) (by omega)
  rw [crossing] at h
  exact ⟨by omega,h⟩

theorem secondRange (w : Row n u t a b c d e f)
    (h : n ≤ 6*u) :
    fits (out 12 11 a b d e f) (144*t) (12*(n+17*u)) := by
  have z := bound w 12 11 (by decide) (by decide) (by decide)
  unfold left right at z
  unfold fits
  omega

theorem thirdRange (w : Row n u t a b c d e f) :
    fits (out 3 2 a b d e f) (36*t) (12*(n+2*u)) := by
  have z := bound w 3 2 (by decide) (by decide) (by decide)
  have := w.target
  unfold left right at z
  unfold fits
  omega

theorem uniform (ht : 0 ≤ t) (ht' : t ≤ n) : fits n (3*t) (2*n) := by
  unfold fits
  omega

theorem lowRows (s j b : Int) (hu : 0 ≤ u) (hi : 6*u ≤ n) (hb : b ≤ s) :
    left s j n u ≤ 2*s*n + 12*j*u + 6*(s-b)*(n-2*u) ∧
    right s j n u ≤ 12*s*n - (4*s*u + 12*j*(n-3*u) + 12*b*u) := by
  have h := Int.mul_nonneg (show 0 ≤ s-b by omega) (show 0 ≤ n-2*u by omega)
  have h' := Int.mul_le_mul_of_nonneg_right hb hu
  simp only [left,right,Int.mul_sub,Int.sub_mul,Int.mul_assoc,
    Int.mul_left_comm s 2,Int.mul_left_comm b 2,Int.mul_left_comm j 3] at *
  omega

theorem minimax (s p j b : Int) (hu : 0 ≤ u) (hi : 6*u ≤ n) (hb : b ≤ s)
    (eq : right s p n u = left s p n u) :
    left s p n u ≤ 2*s*n + 12*j*u + 6*(s-b)*(n-2*u) ∨
    left s p n u ≤ 12*s*n - (4*s*u + 12*j*(n-3*u) + 12*b*u) := by
  obtain ⟨x,y⟩ := lowRows s j b hu hi hb
  by_cases cmp : p ≤ j
  · left
    apply Int.le_trans _ x
    have := Int.mul_le_mul_of_nonneg_right cmp hu
    simp only [left,Int.mul_assoc]
    omega
  · right
    apply Int.le_trans _ y
    rw [← eq]
    have := Int.mul_le_mul_of_nonneg_right (show j ≤ p by omega)
      (show 0 ≤ n-3*u by omega)
    simp only [right, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
      Int.mul_left_comm j 3,Int.mul_left_comm p 3] at *
    omega

theorem middleRow (s b : Int) (hn : 0 ≤ n) (hu : 0 ≤ u) (hb : b ≤ s) :
    s*(n+17*u) ≤ 6*s*(n+3*u) - (2*s*(n-u) + 3*b*(n+u)) := by
  have := Int.mul_le_mul_of_nonneg_right hb (show 0 ≤ n+u by omega)
  simp only [Int.mul_sub, Int.mul_add, Int.mul_assoc, Int.mul_left_comm s 17,
    Int.mul_left_comm s 3] at *
  omega

theorem highRow (s b : Int) (hi : 2*u ≤ n) (hb : b ≤ s) :
    4*s*(n+2*u) ≤ 12*s*n - (2*s*(n-u) + 6*(s-b)*(3*u-n) + 6*b*(n-u)) := by
  have := Int.mul_le_mul_of_nonneg_right hb (show 0 ≤ n-2*u by omega)
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm s 2,
    Int.mul_left_comm s 3, Int.mul_left_comm b 3, Int.mul_left_comm b 2] at *
  omega

theorem noInfo (x y z : Int) (h : x+y+z = n) :
    2*n ≤ 3*(n-x) ∨ 2*n ≤ 3*(n-y) ∨ 2*n ≤ 3*(n-z) := by omega

end Envelope
