import Std

namespace BatchC

def coeffAdd : List Int → List Int → List Int
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x+y) :: coeffAdd xs ys

def conv : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, ys => coeffAdd (ys.map (fun y => x*y)) (0 :: conv xs ys)

def lin : List Int := [1,1]
def mon : List Int := [0,1]

def homH : List Int :=
  coeffAdd
    (conv [2] (conv lin (conv lin lin)))
    (coeffAdd (conv mon (conv lin lin))
      (coeffAdd (conv (conv mon mon) lin)
                (conv [2] (conv mon (conv mon mon)))))

def homQ : List Int := coeffAdd (conv lin lin) (conv mon mon)

theorem p11small :
    coeffAdd (conv homH homH)
      (conv [-4] (conv homQ (conv homQ homQ))) = [0,4,13,22,21,12,4] := by
  decide

def timesCoeff (a : Int) (p : List Int) := p.map (fun x => a*x)

def onePlusPow : Nat → List Int
  | 0 => [1]
  | n+1 => conv lin (onePlusPow n)

def homogenize : List Int → List Int
  | [] => []
  | a :: tail =>
    coeffAdd (timesCoeff a (onePlusPow tail.length)) (0 :: homogenize tail)

def certRows (a b c d : List Int) : List (List Int) :=
  [homogenize (coeffAdd a (coeffAdd (timesCoeff 100 b)
    (coeffAdd (timesCoeff 10000 c) (timesCoeff 1000000 d)))),
   homogenize (coeffAdd b (coeffAdd (timesCoeff 200 c) (timesCoeff 30000 d))),
   homogenize (coeffAdd c (timesCoeff 300 d)), homogenize d]

def inspectRow (m : Int) (r : List Int) : Bool :=
  r.contains m && r.all (fun i => i == 0 || decide (m ≤ i))

def inspect (m0 m1 m2 m3 : Int) (zeros : Nat) : List (List Int) → Bool
  | [a,b,c,d] =>
    inspectRow m0 a && inspectRow m1 b && inspectRow m2 c && inspectRow m3 d &&
    (a.count 0 + b.count 0 + c.count 0 + d.count 0 == zeros) &&
    decide (0 < a.headD 0) && (a.getLast? == some m0)
  | _ => false

def firstRows := certRows
  [64,0,-32,0,0,0] [200,-24,-64,32,-52,-52]
  [184,-72,-56,40,-44,-44] [33,-63,6,38,-7,-7]

def secondRows := certRows
  [400,0,200,0,-200,0,0,0,0] [1200,-1022,-422,578,378,125,125,-125,-125]
  [1200,-1844,-1244,-1169,-969,-1275,-1275,0,0]
  [400,-572,-372,503,703,-275,-275,0,0]

def thirdRows := certRows
  [16,0,8,0,-8,0,0,0,0] [48,-36,-4,80,64,-71,-71,5,5]
  [48,-64,-24,27,19,-1,-1,0,0] [16,-18,-2,2,2,0,0,0,0]

theorem p11first : inspect 84032 1640 8 8 2 firstRows = true := by decide

theorem p11second : inspect 46311600 2045512 27024 112 0 secondRows = true := by decide

theorem p11third : inspect 42016 820 4 8 1 thirdRows = true := by decide

theorem p12middle :
    coeffAdd (conv [-5,1] [-3,1]) [-6] =
      coeffAdd (conv [-4,1] [-4,1]) [-7] := by
  decide

def fullDet : List Int :=
  coeffAdd (conv [-10,1] (coeffAdd (conv [-6,1] [-6,1]) [-18]))
    (coeffAdd (conv [4] (coeffAdd (conv [-6] [-6,1]) [-9]))
              (conv [-1] (coeffAdd [36] (conv [3] [-6,1]))))

theorem p12full :
    fullDet = conv [-15,1] (conv [-6,1] [-1,1]) := by
  decide

def pascal : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => pascal n k + pascal n (k+1)

def mass (e : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => mass e n + pascal (e+n+1) (n+1)

theorem p12hockey (e l : Nat) : mass e l = pascal (e+l+1) l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [mass, ih]
    rfl

theorem p13shift (a b s t : Nat) (h : a+b = s+t)
    (ha : a ≤ s) (hs : s ≤ t) : a*b ≤ s*t := by
  let k := s-a
  have e : s = a+k := by omega
  have f : b = t+k := by omega
  have g : a*k ≤ k*t := by
    rw [Nat.mul_comm k t]
    exact Nat.mul_le_mul_right k (Nat.le_trans ha hs)
  rw [f, e, Nat.mul_add, Nat.add_mul]
  omega

theorem p13max (d r : Nat) :
    let s := min r (d/2)
    s ≤ r ∧ s+(d-s) = d ∧
      ∀ a b : Nat, a+b = d → a ≤ r → a*b ≤ s*(d-s) := by
  intro s
  refine ⟨?_, ?_, ?_⟩
  · omega
  · omega
  · intro a b h hr
    by_cases hle : a ≤ b
    · apply p13shift <;> omega
    · rw [Nat.mul_comm a b]
      apply p13shift <;> omega

def pairs : List Nat → Nat
  | [] => 0
  | x :: xs => x*xs.sum + pairs xs

theorem p13count (xs : List Nat) :
    2*pairs xs + (xs.map (fun x => x*x)).sum = xs.sum*xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [pairs, List.map_cons, List.sum_cons]
    rw [Nat.mul_add 2, Nat.add_mul, Nat.mul_add x, Nat.mul_add xs.sum,
        Nat.mul_comm xs.sum x]
    omega

theorem p13improve (a b : Nat) (h : b < a) : (a+1)*b < a*(b+1) := by
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
  omega

def sqsum (xs : List Nat) := (xs.map (fun x => x*x)).sum
def slope (q : Nat) := 2*q+1

theorem tangent (x q : Nat) : slope q*x ≤ x*x + q*(q+1) := by
  unfold slope
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  by_cases hx : x ≤ q
  · have h := Nat.mul_le_mul_left (q-x) (show x ≤ q+1 by omega)
    have hq := Nat.mul_le_mul_right (q+1) hx
    rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_add x, Nat.mul_one x, Nat.mul_comm x q] at h
    rw [Nat.mul_add x, Nat.mul_one x, Nat.mul_comm x q] at hq
    omega
  · have h := Nat.mul_le_mul_left (x-q) (show q+1 ≤ x by omega)
    have hq := Nat.mul_le_mul_right x (show q ≤ x by omega)
    rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_add x, Nat.mul_one x, Nat.mul_comm x q] at h
    omega

theorem tangentEq (q x : Nat) (hx : x=q ∨ x=q+1) : slope q*x = x*x + q*(q+1) := by
  unfold slope
  rcases hx with h | h <;> rw [h] <;>
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc] <;> omega

theorem tangentSum (xs : List Nat) (q : Nat) :
    slope q * xs.sum ≤ sqsum xs + xs.length * (q*(q+1)) := by
  induction xs with
  | nil => simp [sqsum]
  | cons x xs ih =>
    have hx := tangent x q
    unfold sqsum at *
    rw [List.sum_cons, Nat.mul_add, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem balancedSum (xs : List Nat) (q : Nat) (h : ∀ x ∈ xs, x=q ∨ x=q+1) :
    slope q * xs.sum = sqsum xs + xs.length * (q*(q+1)) := by
  induction xs with
  | nil => simp [sqsum]
  | cons x xs ih =>
    have hx := tangentEq q x (h x (by simp))
    have hi := ih (fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))
    unfold sqsum at *
    rw [List.sum_cons, Nat.mul_add, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem terminal (t u q : Nat) (h : t=q ∨ t=q+1 ∨ (q<t ∧ t ≤ u)) :
    t*t + slope q*u ≤ u*u + slope q*t := by
  rcases h with h | h | h
  · have he := tangentEq q t (Or.inl h)
    have hu := tangent u q
    omega
  · have he := tangentEq q t (Or.inr h)
    have hu := tangent u q
    omega
  · have he := Nat.mul_le_mul_right (u-t) (show slope q ≤ u+t from by unfold slope; omega)
    have hu := Nat.mul_le_mul h.2 h.2
    rw [Nat.mul_sub, Nat.mul_sub, Nat.add_mul, Nat.add_mul, Nat.mul_comm t u] at he
    omega

theorem p13balanced (xs ys : List Nat) (q t u floor : Nat)
    (balanced : ∀ x ∈ xs, x=q ∨ x=q+1)
    (last : t=q ∨ t=q+1 ∨ (q<t ∧ t=floor))
    (admissible : floor ≤ t) (rival : floor ≤ u)
    (size : xs.length = ys.length)
    (total : t+xs.sum = u+ys.sum) :
    floor ≤ t ∧ pairs (u::ys) ≤ pairs (t::xs) := by
  refine ⟨admissible, ?_⟩
  have tx := balancedSum xs q balanced
  have ty := tangentSum ys q
  have tt := terminal t u q (by omega)
  have wt := congrArg (fun n => slope q * n) total
  change slope q * (t+xs.sum) = slope q * (u+ys.sum) at wt
  rw [Nat.mul_add, Nat.mul_add] at wt
  rw [size] at tx
  unfold sqsum at tx ty
  have cx := p13count (t::xs)
  have cy := p13count (u::ys)
  simp only [List.sum_cons, List.map_cons] at cx cy
  rw [total] at cx
  omega

theorem distribute (q n r : Nat) (hr : r ≤ n) :
    ∃ xs : List Nat, xs.length = n ∧ xs.sum = n*q+r ∧
      ∀ x ∈ xs, x=q ∨ x=q+1 := by
  induction n generalizing r with
  | zero =>
    have : r=0 := by omega
    subst r
    exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨xs, hl, ht, hb⟩ := ih (r-1) (by omega)
    let y := if r=0 then q else q+1
    refine ⟨y :: xs, by simp [hl], ?_, ?_⟩
    · rw [List.sum_cons, ht, Nat.succ_mul]
      unfold y
      split <;> omega
    · intro x hx
      rcases List.mem_cons.mp hx with he | he
      · rw [he]
        unfold y
        split <;> omega
      · exact hb x he

theorem p13exist (d n floor : Nat) (hn : 0 < n) (hf : floor ≤ d) :
    ∃ (q t : Nat) (xs : List Nat),
      xs.length = n ∧ t + xs.sum = d ∧ floor ≤ t ∧
      (∀ x ∈ xs, x=q ∨ x=q+1) ∧ (t=q ∨ t=q+1 ∨ (q<t ∧ t=floor)) ∧
      ∀ (u : Nat) (ys : List Nat), floor ≤ u → ys.length = n →
        u + ys.sum = d → pairs (u::ys) ≤ pairs (t::xs) := by
  suffices build : ∃ (q t r : Nat), floor ≤ t ∧ r ≤ n ∧
      d = t + (n*q + r) ∧ (t=q ∨ t=q+1 ∨ (q<t ∧ t=floor)) by
    obtain ⟨q,t,r,hf',hr,hd,hh⟩ := build
    obtain ⟨xs,hl,ht,hb⟩ := distribute q n r hr
    refine ⟨q,t,xs,hl,by omega,hf',hb,hh,?_⟩
    intro u ys hu hy hd'
    exact (p13balanced xs ys q t u floor hb hh hf' hu (by omega) (by omega)).2
  by_cases hc : floor ≤ d/(n+1)
  · refine ⟨d/(n+1),d/(n+1),d%(n+1),hc,?_,?_,Or.inl rfl⟩
    · have := Nat.mod_lt d (show 0 < n+1 by omega)
      omega
    · have h := Nat.mod_add_div d (n+1)
      rw [Nat.succ_mul] at h
      omega
  · refine ⟨(d-floor)/n,floor,(d-floor)%n,by omega,?_,?_,?_⟩
    · have := Nat.mod_lt (d-floor) hn
      omega
    · have := Nat.mod_add_div (d-floor) n
      omega
    · have h := (Nat.div_lt_iff_lt_mul (show 0 < n+1 by omega)).mp
        (show d/(n+1) < floor by omega)
      rw [Nat.mul_succ] at h
      exact Or.inr (Or.inr ⟨(Nat.div_lt_iff_lt_mul hn).mpr (by omega),rfl⟩)

theorem p14twoMeans (n d : Nat) (hd : 0 < d)
    (h : 4*n ≤ d ∨ 49*n ≤ 15*(4*d-n)) :
    0 < 16*d ∧ 16*n ≤ 15*d ∧ 9*(15*15) < 8*(16*16) := by
  omega

def falling (l : Nat) : Nat → Nat
  | 0 => 1
  | s+1 => falling l s * (l-s)

def rising (m : Nat) : Nat → Nat
  | 0 => 1
  | s+1 => rising m s * (m+s)

theorem p14branch (l m s : Nat) (h : l ≤ m) :
    falling l (s+1) * (m+2) ≤ rising (m+2) (s+1) * l := by
  induction s with
  | zero => simp [falling, rising, Nat.mul_comm]
  | succ s ih =>
    rw [falling, rising, Nat.mul_right_comm (falling l (s+1)),
        Nat.mul_right_comm (rising (m+2) (s+1))]
    exact Nat.mul_le_mul ih (by omega)

def ratioTriple (a b c : Nat) : Prop :=
  (a = 2*b ∧ b = 3*c ∧ a = 6*c) ∨ (a = 3*b ∧ b = 2*c ∧ a = 6*c)

def squares (a b c : Nat) := a*a + b*b + c*c

theorem p15reflection :
    ratioTriple 6 3 1 ∧ ratioTriple 6 2 1 ∧
    squares 6 3 1 * 50 = 23 * (10*10) ∧
    squares 6 2 1 = 41 ∧
    (81 + squares 6 2 1)*100 = (100 + squares 6 3 1)*81 + 2*187 := by
  unfold ratioTriple
  decide

def leftSum (xs : List (Nat × Nat)) := (xs.map Prod.fst).sum
def rightSum (xs : List (Nat × Nat)) := (xs.map Prod.snd).sum

def cross : List (Nat × Nat) → Nat
  | [] => 0
  | (a,b) :: xs => a*rightSum xs + leftSum xs*b + cross xs

theorem p15powers (w : Nat) (xs : List (Nat × Nat))
    (h : ∀ p ∈ xs, p.1*p.2 = w) :
    leftSum xs * rightSum xs = xs.length*w + cross xs := by
  induction xs with
  | nil => simp [leftSum, rightSum, cross]
  | cons p xs ih =>
    obtain ⟨a,b⟩ := p
    have ab : a*b = w := h (a,b) (by simp)
    have recEq := ih (fun q hq => h q (List.mem_cons.mpr (Or.inr hq)))
    have l : leftSum ((a,b)::xs) = a+leftSum xs := by simp [leftSum]
    have r : rightSum ((a,b)::xs) = b+rightSum xs := by simp [rightSum]
    rw [l, r, Nat.add_mul, Nat.mul_add, Nat.mul_add, ab, recEq, cross,
        List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem p15overlap {K : Type} (mul : K → K → K) (d m : Nat)
    (cover : d ≤ 2*m) (a b ar br : Nat → K)
    (front : ∀ i, i ≤ m → a i = b i)
    (back : ∀ i, i ≤ m → ar i = br i)
    (xa : ∀ i, i ≤ m → a (d-i) = mul (a d) (ar i))
    (xb : ∀ i, i ≤ m → b (d-i) = mul (b d) (br i))
    (cancel : ∀ x y, mul x (ar m) = mul y (ar m) → x = y) :
    ∀ j, j ≤ d → a j = b j := by
  have scale : a d = b d := by
    apply cancel
    calc
      mul (a d) (ar m) = a (d-m) := (xa m (by omega)).symm
      _ = b (d-m) := front (d-m) (by omega)
      _ = mul (b d) (br m) := xb m (by omega)
      _ = mul (b d) (ar m) := by rw [back m (by omega)]
  intro j hj
  by_cases small : j ≤ m
  · exact front j small
  · have hi : d-j ≤ m := by omega
    have hj' : d - (d-j) = j := by omega
    have ha := xa (d-j) hi
    have hb := xb (d-j) hi
    rw [hj', scale, back (d-j) hi] at ha
    rw [hj'] at hb
    exact ha.trans hb.symm

end BatchC
