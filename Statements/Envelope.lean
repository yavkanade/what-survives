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
    out s p a b d e f ≤ 4*s*n + (12*p-4*s)*x - 2*s*y := by sorry

theorem bound (w : Row n u t a b c d e f) (s p : Int)
    (hs : 0 < s) (lo : 2*s ≤ 3*p) (hi : 12*p ≤ 11*s) :
    out s p a b d e f - 12*s*t ≤ left s p n u ∧
    12*s*t - out s p a b d e f ≤ right s p n u := by sorry

def fits (v t ε : Int) := v-t ≤ ε ∧ t-v ≤ ε

theorem crossing (n u : Int) :
    right (6*n-12*u) (5*n-8*u) n u = left (6*n-12*u) (5*n-8*u) n u := by sorry

theorem firstRange (w : Row n u t a b c d e f)
    (hn : 0 < n) (hu : 0 ≤ u) (hi : 6*u ≤ n) :
    let s := 6*n-12*u
    let p := 5*n-8*u
    0 < s ∧ fits (out s p a b d e f) (12*s*t) (left s p n u) := by sorry

theorem secondRange (w : Row n u t a b c d e f)
    (h : n ≤ 6*u) :
    fits (out 12 11 a b d e f) (144*t) (12*(n+17*u)) := by sorry

theorem thirdRange (w : Row n u t a b c d e f) :
    fits (out 3 2 a b d e f) (36*t) (12*(n+2*u)) := by sorry

theorem uniform (ht : 0 ≤ t) (ht' : t ≤ n) : fits n (3*t) (2*n) := by sorry

theorem lowRows (s j b : Int) (hu : 0 ≤ u) (hi : 6*u ≤ n) (hb : b ≤ s) :
    left s j n u ≤ 2*s*n + 12*j*u + 6*(s-b)*(n-2*u) ∧
    right s j n u ≤ 12*s*n - (4*s*u + 12*j*(n-3*u) + 12*b*u) := by sorry

theorem minimax (s p j b : Int) (hu : 0 ≤ u) (hi : 6*u ≤ n) (hb : b ≤ s)
    (eq : right s p n u = left s p n u) :
    left s p n u ≤ 2*s*n + 12*j*u + 6*(s-b)*(n-2*u) ∨
    left s p n u ≤ 12*s*n - (4*s*u + 12*j*(n-3*u) + 12*b*u) := by sorry

theorem middleRow (s b : Int) (hn : 0 ≤ n) (hu : 0 ≤ u) (hb : b ≤ s) :
    s*(n+17*u) ≤ 6*s*(n+3*u) - (2*s*(n-u) + 3*b*(n+u)) := by sorry

theorem highRow (s b : Int) (hi : 2*u ≤ n) (hb : b ≤ s) :
    4*s*(n+2*u) ≤ 12*s*n - (2*s*(n-u) + 6*(s-b)*(3*u-n) + 6*b*(n-u)) := by sorry

theorem noInfo (x y z : Int) (h : x+y+z = n) :
    2*n ≤ 3*(n-x) ∨ 2*n ≤ 3*(n-y) ∨ 2*n ≤ 3*(n-z) := by sorry

end Envelope
