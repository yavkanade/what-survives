import Std

namespace Recovery

abbrev Family (X : Type) := (X → Prop) → Prop
def inhabitedSet {X : Type} (A : X → Prop) := ∃ x, A x
def insertPt {X : Type} (x : X) (A : X → Prop) := fun z => z = x ∨ A z
def apart {X : Type} (far : X → X → Prop) (A B : X → Prop) :=
  ∃ x, A x ∧ ∀ y, B y → far x y
def gap {X D : Type} (beats : D → X → X → Prop) (A B : X → Prop) :=
  ∃ d x, A x ∧ ∀ y, B y → beats d x y

variable {X D : Type}
structure Admissible (C : Family X) (far : X → X → Prop) : Prop where
  nonempty : ∀ A, C A → inhabitedSet A
  farSet : ∀ x, inhabitedSet (far x) → C (far x)
  insert : ∀ A x, C A → C (insertPt x A)

def allPairs (C : Family X) (far : X → X → Prop) (beats : D → X → X → Prop) :=
  ∀ A B, C A → C B → (apart far A B ∨ apart far B A) →
    gap beats A B ∨ gap beats B A

def onePoint (far : X → X → Prop) (beats : D → X → X → Prop) :=
  ∀ x, inhabitedSet (far x) → ∃ d, ∀ y, far x y → beats d x y

theorem threshold {C : Family X} {far : X → X → Prop} {beats : D → X → X → Prop}
    (ok : Admissible C far) (ir : ∀ d x, ¬ beats d x x) :
    allPairs C far beats ↔ onePoint far beats := by
  constructor
  · intro h x ne
    have b := ok.farSet x ne
    have a := ok.insert _ x b
    rcases h _ _ a b (.inl ⟨x, Or.inl rfl, fun _ hy => hy⟩) with r | r
    · obtain ⟨d,z,hz,win⟩ := r
      rcases hz with hzx | hf
      · subst z; exact ⟨d,win⟩
      · exact (ir d z (win z hf)).elim
    · obtain ⟨d,z,hz,win⟩ := r
      exact (ir d z (win z (.inr hz))).elim
  · intro h
    have direct : ∀ A B, C B → apart far A B → gap beats A B := by
      intro A B hb sep
      obtain ⟨x,hx,f⟩ := sep
      obtain ⟨u,hu⟩ := ok.nonempty B hb
      obtain ⟨d,w⟩ := h x ⟨u,f u hu⟩
      exact ⟨d,x,hx,fun y hy => w y (f y hy)⟩
    intro A B ha hb sep
    exact sep.imp (direct A B hb) (direct B A ha)

theorem lowerCuts {C : Family X} {far : X → X → Prop}
    (ok : Admissible C far) {E : Type} (beats : E → D → X → X → Prop)
    (ir : ∀ e d x, ¬ beats e d x x) (U : E → Prop) :
    (∀ e, U e → allPairs C far (beats e)) ↔
    (∀ e, U e → onePoint far (beats e)) := by
  constructor
  · exact fun h e he => (threshold ok (ir e)).mp (h e he)
  · exact fun h e he => (threshold ok (ir e)).mpr (h e he)

structure LocalModel (C : Family X) (N : X → (X → Prop) → Prop)
    (far : Nat → X → X → Prop) (beats : Nat → D → X → X → Prop) : Prop where
  sets : ∀ n, Admissible C (far n)
  ir : ∀ m d x, ¬ beats m d x x
  weaker : ∀ {m k}, m ≤ k → ∀ d x y, beats m d x y → beats k d x y
  inter : ∀ x A B, N x A → N x B → N x (fun z => A z ∧ B z)
  compact : ∀ U : X → X → Prop, (∀ x, N x (U x)) →
    ∃ s : List X, ∀ z, ∃ x ∈ s, U x z

  farLocal : ∀ n x, N x (fun z => ∀ y, far n z y → far (n+1) x y)
  scoreLocal : ∀ m d x, N x (fun z => ∀ y, beats m d x y → beats (m+1) d z y)

def exactRecovery (C : Family X) (far : Nat → X → X → Prop)
    (beats : Nat → D → X → X → Prop) :=
  ∀ n A B, C A → C B → (apart (far n) A B ∨ apart (far n) B A) →
    ∃ m, gap (beats m) A B ∨ gap (beats m) B A

theorem boundOnList (f : X → Nat) (s : List X) : ∃ b, ∀ x ∈ s, f x ≤ b := by
  induction s with
  | nil => exact ⟨0, by simp⟩
  | cons y s ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨max (f y) b, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with h | h
    · subst x; exact Nat.le_max_left _ _
    · exact Nat.le_trans (hb x h) (Nat.le_max_right _ _)

theorem recovery_iff {C : Family X} {N : X → (X → Prop) → Prop}
    {far : Nat → X → X → Prop} {beats : Nat → D → X → X → Prop}
    (M : LocalModel C N far beats) :
    exactRecovery C far beats ↔ ∀ n, ∃ m, onePoint (far n) (beats m) := by
  classical
  constructor
  · intro h n
    let good := fun (m : Nat) (x : X) =>
      inhabitedSet (far n x) → ∃ d, ∀ y, far n x y → beats m d x y
    have localGood : ∀ x, ∃ m U, N x U ∧ ∀ z, U z → good m z := by
      intro x
      by_cases ne : inhabitedSet (far (n+1) x)
      · have hb := (M.sets (n+1)).farSet x ne
        have ha := (M.sets (n+1)).insert _ x hb
        obtain ⟨m,r⟩ := h (n+1) _ _ ha hb (.inl ⟨x,.inl rfl,fun _ hy => hy⟩)
        have win : ∃ d, ∀ y, far (n+1) x y → beats m d x y := by
          rcases r with ⟨d,z,hz,w⟩ | ⟨d,z,hz,w⟩
          · rcases hz with eq | hf
            · subst z; exact ⟨d,w⟩
            · exact (M.ir m d z (w z hf)).elim
          · exact (M.ir m d z (w z (.inr hz))).elim
        obtain ⟨d,wd⟩ := win
        refine ⟨m+1,_, M.inter x _ _ (M.farLocal n x) (M.scoreLocal m d x), ?_⟩
        intro z hz _
        exact ⟨d,fun y hy => hz.2 y (wd y (hz.1 y hy))⟩
      · refine ⟨0,_,M.farLocal n x,?_⟩
        rintro z hz ⟨y,hy⟩
        exact (ne ⟨y,hz y hy⟩).elim
    let f (x : X) := (localGood x).choose
    have u (x : X) : ∃ U, N x U ∧ ∀ z, U z → good (f x) z := (localGood x).choose_spec
    let U (x : X) := (u x).choose
    obtain ⟨s,cover⟩ := M.compact U fun x => (u x).choose_spec.1
    obtain ⟨b,bnd⟩ := boundOnList f s
    refine ⟨b,?_⟩
    intro z ne
    obtain ⟨x,hx,hz⟩ := cover z
    obtain ⟨d,win⟩ := (u x).choose_spec.2 z hz ne
    exact ⟨d,fun y hy => M.weaker (bnd x hx) d z y (win y hy)⟩
  · intro h n A B ha hb apartAB
    obtain ⟨m,test⟩ := h n
    exact ⟨m,(threshold (M.sets n) (M.ir m)).mpr test A B ha hb apartAB⟩

end Recovery
