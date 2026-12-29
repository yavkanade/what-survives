import Std

namespace Decks

class Scale (R : Type) [Add R] [LE R] where
  u : Nat → R
  sum : ∀ a b, u a + u b = u (a+b)
  order : ∀ {a b}, a ≤ b → u a ≤ u b
  lo : ∀ x : R, u 0 ≤ x
  zadd : ∀ x, u 0 + x = x
  refl : ∀ x : R, x ≤ x
  tr : ∀ {x y z : R}, x ≤ y → y ≤ z → x ≤ z
  plus : ∀ {a b c d : R}, a ≤ b → c ≤ d → a+c ≤ b+d
  half : ∀ {x y : R}, x+x ≤ y+y → x ≤ y
  third : ∀ {x y : R}, x+x+x ≤ y+y+y → x ≤ y
  assoc : ∀ a b c : R, a+b+c = a+(b+c)
  comm : ∀ a b : R, a+b = b+a

variable {R : Type} [Add R] [LE R] [Scale R]
open Scale

local instance : Std.Associative (α := R) (· + ·) := ⟨Scale.assoc⟩
local instance : Std.Commutative (α := R) (· + ·) := ⟨Scale.comm⟩

abbrev TwoWay (x y e : R) := x ≤ y + e ∧ y ≤ x + e
abbrev V3 (T : Type) := T × T × T
abbrev V4 (T : Type) := T × T × T × T
def s3 [Add T] (p : V3 T) := p.1 + p.2.1 + p.2.2
def s4 [Add T] (p : V4 T) := p.1 + p.2.1 + p.2.2.1 + p.2.2.2

def ev3 (p : V3 R) (a b c : Bool) : R :=
  (if a then p.1 else u 0) + (if b then p.2.1 else u 0) + (if c then p.2.2 else u 0)
def ev4 (p : V4 R) (a b c f : Bool) : R :=
  (if a then p.1 else u 0) + (if b then p.2.1 else u 0) +
  (if c then p.2.2.1 else u 0) + (if f then p.2.2.2 else u 0)

def target (a b : Bool) : R := (if a then u 12 else u 0) + (if b then u 12 else u 0)

def Forward (x y z w : V3 R) (e : R) : Prop :=
  (s3 x = u 12 ∧ s3 y = u 12 ∧ s3 z = u 12 ∧ s3 w = u 12) ∧
  ∀ a b c : Bool,
    TwoWay (ev3 x a b c + ev3 w a b c) (target b c) e ∧
    TwoWay (ev3 y a b c + ev3 w a b c) (target a c) e ∧
    TwoWay (ev3 z a b c + ev3 w a b c) (target a b) e

def Backward (x y z : V4 R) (e : R) : Prop :=
  (s4 x = u 12 ∧ s4 y = u 12 ∧ s4 z = u 12) ∧
  ∀ a b c f : Bool,
    TwoWay (ev4 y a b c f + ev4 z a b c f) (target a f) e ∧
    TwoWay (ev4 x a b c f + ev4 z a b c f) (target b f) e ∧
    TwoWay (ev4 x a b c f + ev4 y a b c f) (target c f) e

theorem forward_lower {x y z w : V3 R} {e : R} (h : Forward x y z w e) :
    u 4 ≤ e := by sorry

theorem backward_lower {x y z : V4 R} {e : R} (h : Backward x y z e) :
    u 6 ≤ e := by sorry

theorem forward_attains :
    Forward (R := R) (u 0,u 6,u 6) (u 6,u 0,u 6) (u 6,u 6,u 0)
        (u 4,u 4,u 4) (u 4) := by sorry

theorem backward_attains :
    Backward (R := R) (u 0,u 3,u 3,u 6) (u 3,u 0,u 3,u 6) (u 3,u 3,u 0,u 6) (u 6) := by sorry

def IsMinimum (p : R → Prop) (c : R) : Prop := p c ∧ ∀ e, p e → c ≤ e

theorem directed_errors :
    IsMinimum (fun e : R => ∃ x y z w, Forward x y z w e) (u 4) ∧
    IsMinimum (fun e : R => ∃ x y z, Backward x y z e) (u 6) := by sorry

def grid (n : Nat) : Scale Nat where
  u i := i*n
  sum _ _ := (Nat.add_mul ..).symm
  order h := Nat.mul_le_mul_right n h
  lo x := by simp
  zadd x := by simp
  refl := Nat.le_refl
  tr := Nat.le_trans
  plus := Nat.add_le_add
  half := by intros; omega
  third := by intros; omega
  assoc := Nat.add_assoc
  comm := Nat.add_comm

theorem every_grid (n : Nat) (hn : 0 < n) :
    letI := grid n
    IsMinimum (fun e : Nat => ∃ x y z w, Forward x y z w e) (4*n) ∧
    IsMinimum (fun e : Nat => ∃ x y z, Backward x y z e) (6*n) ∧
    4*n < 6*n := by sorry

end Decks
