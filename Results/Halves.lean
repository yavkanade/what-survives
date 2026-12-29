import Std

namespace Halves

def side (k i : Nat) := decide (i < k)

structure Agree (n k : Nat) (f g : Nat → Nat) : Prop where
  bf : ∀ i, i < n → f i < n
  bg : ∀ i, i < n → g i < n
  fg : ∀ i, i < n → f (g i) = i
  gf : ∀ i, i < n → g (f i) = i
  ord : ∀ i j, i < n → j < n → side k i = side k j → (f i < f j ↔ g i < g j)

theorem swap {n k : Nat} {f g : Nat → Nat} (h : Agree n k f g) : Agree n k g f :=
  ⟨h.bg,h.bf,h.gf,h.fg,fun i j hi hj e => (h.ord i j hi hj e).symm⟩

theorem onto (n : Nat) (P : Nat → Prop) (u : Nat → Nat)
    (closed : ∀ i, i < n → P i → u i < n ∧ P (u i))
    (inj : ∀ i j, i < n → j < n → P i → P j → u i = u j → i = j)
    (a : Nat) (ha : a < n) (hp : P a) : ∃ i, i < n ∧ P i ∧ u i = a := by
  induction n generalizing u a with
  | zero => omega
  | succ n ih =>
    by_cases e : P n
    · obtain ⟨bn,pn⟩ := closed n (by omega) e
      let v := fun i => if u i = n then u n else u i
      have cl : ∀ i, i < n → P i → v i < n ∧ P (v i) := by
        intro i hi pi
        obtain ⟨bi,qi⟩ := closed i (by omega) pi
        have ne : u i ≠ u n := fun h => (show i ≠ n by omega)
          (inj i n (by omega) (by omega) pi e h)
        unfold v
        split <;> constructor <;> first | assumption | omega
      have iv : ∀ i j, i < n → j < n → P i → P j → v i = v j → i = j := by
        intro i j hi hj pi pj hv
        have ni : u i ≠ u n := fun h => (show i ≠ n by omega)
          (inj i n (by omega) (by omega) pi e h)
        have nj : u j ≠ u n := fun h => (show j ≠ n by omega)
          (inj j n (by omega) (by omega) pj e h)
        apply inj i j (by omega) (by omega) pi pj
        unfold v at hv
        split at hv <;> split at hv <;> omega
      by_cases ht : u n = a
      · exact ⟨n,by omega,e,ht⟩
      by_cases an : a = n
      · obtain ⟨i,hi,pi,vi⟩ := ih v cl iv (u n) (by omega) pn
        refine ⟨i, by omega, pi, ?_⟩
        unfold v at vi
        split at vi
        · omega
        · have := inj i n (by omega) (by omega) pi e vi
          omega
      · obtain ⟨i,hi,pi,vi⟩ := ih v cl iv a (by omega) hp
        refine ⟨i, by omega, pi, ?_⟩
        unfold v at vi
        split at vi <;> omega
    · have cl : ∀ i, i < n → P i → u i < n ∧ P (u i) := by
        intro i hi pi
        obtain ⟨bi,qi⟩ := closed i (by omega) pi
        have ne : u i ≠ n := by intro h; exact e (h ▸ qi)
        exact ⟨by omega,qi⟩
      have an : a ≠ n := by intro h; exact e (h ▸ hp)
      obtain ⟨i,hi,pi,vi⟩ := ih u cl
        (fun i j hi hj => inj i j (by omega) (by omega)) a (by omega) hp
      exact ⟨i,by omega,pi,vi⟩

theorem stays {n k : Nat} {f g : Nat → Nat} (h : Agree n k f g)
    (i : Nat) (hi : i < n) (e : side k (f i) = side k i) : side k (g i) = side k i := by
  by_cases good : side k (g i) = side k i
  · exact good
  let P := fun a => side k a = side k i ∧ side k (f a) = side k i
  have cl : ∀ a, a < n → P a → f a < n ∧ P (f a) := by
    intro a ha pa
    refine ⟨h.bf a ha, pa.2, ?_⟩
    have ij := h.ord i (f a) hi (h.bf a ha) pa.2.symm
    have ji := h.ord (f a) i (h.bf a ha) hi pa.2
    rw [h.gf a ha] at ij ji
    unfold P at pa
    simp only [side,decide_eq_decide] at e good pa ⊢
    omega
  have inj : ∀ a b, a < n → b < n → P a → P b → f a = f b → a = b := by
    intro a b ha hb _ _ ef
    have eh := congrArg g ef
    rwa [h.gf a ha,h.gf b hb] at eh
  obtain ⟨a,ha,pa,ea⟩ := onto n P f cl inj i hi ⟨rfl,e⟩
  have gh := congrArg g ea
  rw [h.gf a ha] at gh
  rw [← gh]
  exact pa.1

theorem sameSide {n k : Nat} {f g : Nat → Nat} (h : Agree n k f g)
    (i : Nat) (hi : i < n) : side k (f i) = side k (g i) := by
  have a := stays h i hi
  have b := stays (swap h) i hi
  cases e : side k i <;> cases x : side k (f i) <;> cases y : side k (g i) <;>
    simp_all

theorem noLess {n k : Nat} {f g : Nat → Nat} (h : Agree n k f g)
    (i : Nat) (hi : i < n) : ¬ f i < g i := by
  suffices H : ∀ b i, i < n → f i < b → ¬ f i < g i from H n i hi (h.bf i hi)
  intro b
  induction b with
  | zero => intro j _ hj; omega
  | succ b ih =>
    intro j hj fj lt
    have y := h.bf _ (h.bf j hj)
    have sy := sameSide h (f j) (h.bf j hj)
    rw [h.gf j hj] at sy
    have c := h.ord (f (f j)) j y hj sy
    rw [h.gf _ (h.bf j hj)] at c
    have step := c.mpr lt
    apply ih _ y (by omega)
    rw [h.gf _ (h.bf j hj)]
    exact step

theorem fixedLabel {n k : Nat} {f g : Nat → Nat} (h : Agree n k f g)
    (i : Nat) (hi : i < n) : f i = g i := by
  have a := noLess h i hi
  have b := noLess (swap h) i hi
  omega

def pairs (lo : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | m+1 => pairs lo m ++ (List.range m).map fun j => (lo+j,lo+m)

theorem pairsSize (lo m : Nat) : 2 * (pairs lo m).length = m*(m-1) := by
  induction m with
  | zero => simp [pairs]
  | succ m ih =>
    simp only [pairs, List.length_append, List.length_map, List.length_range,
      Nat.mul_add, Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
    cases m with
    | zero => simp [pairs]
    | succ m =>
      rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul] at ih
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      rw [Nat.mul_add m m 1, Nat.mul_one]
      omega

theorem pairsCover (lo m i j : Nat) (hi : lo ≤ i) (lt : i < j) (hj : j < lo + m) :
    (i,j) ∈ pairs lo m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [pairs,List.mem_append]
    by_cases a : j < lo+m
    · exact .inl (ih a)
    · right
      exact List.mem_map.mpr ⟨i-lo,List.mem_range.mpr (by omega),Prod.ext
        (show lo+(i-lo) = i by omega) (show lo+m = j by omega)⟩

def design (n k : Nat) := pairs 0 k ++ pairs k (n-k)

theorem designSize (n k : Nat) : (design n k).length = k*(k-1)/2 + (n-k)*(n-k-1)/2 := by
  rw [design,List.length_append, ← pairsSize 0 k, ← pairsSize k (n-k)]
  omega

theorem designSeparates (n k : Nat) (f g : Nat → Nat)
    (bf : ∀ i, i < n → f i < n) (bg : ∀ i, i < n → g i < n)
    (fg : ∀ i, i < n → f (g i) = i) (gf : ∀ i, i < n → g (f i) = i)
    (queries : ∀ i j, (i,j) ∈ design n k → (f i > f j ↔ g i > g j)) :
    ∀ i, i < n → f i = g i := by
  apply fixedLabel (k := k)
  refine ⟨bf,bg,fg,gf,?_⟩
  have cover (i j : Nat) (hj : j < n) (lt : i < j) (eq : side k i = side k j) :
      f i > f j ↔ g i > g j := by
    apply queries
    simp only [side,decide_eq_decide] at eq
    rw [design,List.mem_append]
    by_cases a : j < k
    · exact .inl (pairsCover _ _ _ _ (by omega) lt (by omega))
    · exact .inr (pairsCover _ _ _ _ (by omega) lt (by omega))
  intro i j hi hj e
  by_cases lt : i < j
  · have q := cover i j hj lt e
    have ne : f i ≠ f j := by
      intro x
      have y := congrArg g x
      rw [gf _ hi, gf _ hj] at y
      omega
    have ng : g i ≠ g j := by
      intro x
      have y := congrArg f x
      rw [fg _ hi, fg _ hj] at y
      omega
    omega
  · by_cases eq : i = j
    · simp [eq]
    · exact cover j i hi (by omega) e.symm

end Halves
