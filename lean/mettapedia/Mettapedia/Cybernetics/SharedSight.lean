module

public import Mettapedia.Cybernetics.Guarantees

/-!
# What a group can guarantee with what it sees

`Forces` lets an act depend on the state.  That is fair to people who see it.  If something is hidden from them, a
guarantee of that kind is worth nothing: for each state there may be a right act, and yet nobody knows which one it is
(`Examples.right_acts_are_not_enough`).

Here a state shows something to all members of the group together (`shared`), and something else to each of them alone
(`own`).  What a member does may depend on everything that the group has seen together so far, and on what this member sees now
(`Plan`).  So whoever sees more than the others can act on it, and what is done, if the others can see it, tells them
something.

Such a group has to reckon with every state that fits what it has seen.  `Assures` treats this whole set as one state,
and a plan for each member as one act.  Then

* **a group can guarantee a goal exactly if it can force it in this arena of sets**
  (`assures_iff_exists_plan`), if the goal is something that the group sees when it is there;
* this is an arena like any other (`assures_iff_forces`), so the same search, and the same evidence for yes and for no, serve
  for people who do not see everything.

What a member has seen alone *before* is not in this (`Examples.memory_counts`).  Such a memory has to be a part of the state, or, if
the group is one person, everything that this person sees can be counted as seen together (`DimArena.openTo`).

That sets of possible states turn a game with hidden states into one without goes back to J. Reif (*The complexity of
two-player games of incomplete information*, 1984); that plans for private sight are the acts of the group goes back to A. Nayyar,
A. Mahajan and D. Teneketzis (*Decentralized stochastic control with partial history sharing*, 2013).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Cybernetics.Guarantees

open Set

universe u

/-- An arena in which people do not see the state itself, but what it shows to all of the group together, and what it shows to
each of them.  The same acts are open to them in every state, since otherwise they would see from this which one it is. -/
structure DimArena (I State : Type u) where
  Act : I → Type u
  some : ∀ i, Nonempty (Act i)
  next : State → (∀ i, Act i) → State
  Shared : Type u
  shared : State → Shared
  Own : I → Type u
  own : ∀ i, State → Own i

namespace DimArena

variable {I State : Type u} (D : DimArena I State) (C : Set I) (T : Set State)

/-- What each member does: a function of all that the group has seen together, the oldest first, and of what this member sees
now. -/
abbrev Plan := List D.Shared → ∀ i, D.Own i → D.Act i

/-- If the members of the group follow the plan, `T` is reached within `n` rounds, whatever the others do.  The list says
what the group has seen before. -/
def Brings (σ : D.Plan) : ℕ → List D.Shared → State → Prop
  | 0, _, s => s ∈ T
  | n + 1, h, s => s ∈ T ∨ ∀ b : ∀ i, D.Act i, (∀ i ∈ C, b i = σ (h ++ [D.shared s]) i (D.own i s)) →
      Brings σ n (h ++ [D.shared s]) (D.next s b)

/-- The states that are possible next, if one of `B` was the present one, the members have acted in this way, and `o` is
seen. -/
def possible (B : Set State) (act : ∀ i, D.Own i → D.Act i) (o : D.Shared) : Set State :=
  {t | D.shared t = o ∧ ∃ s ∈ B, ∃ b : ∀ i, D.Act i, (∀ i ∈ C, b i = act i (D.own i s)) ∧ D.next s b = t}

/-- **What a group can bring about for certain** if all it knows is that the state is in `B`. -/
inductive Assures : Set State → Prop
  | here {B : Set State} : B ⊆ T → Assures B
  | step {B : Set State} (act : ∀ i, D.Own i → D.Act i) :
      (∀ o, (D.possible C B act o).Nonempty → Assures (D.possible C B act o)) → Assures B

variable {D C T}

theorem Brings.mono {σ : D.Plan} {n : ℕ} : ∀ {h : List D.Shared} {s : State}, D.Brings C T σ n h s → D.Brings C T σ (n + 1) h s := by
  induction n with
  | zero => exact fun here => .inl here
  | succ n ih =>
    rintro h s (here | goes)
    · exact .inl here
    · exact .inr fun b follows => ih (goes b follows)

theorem Brings.mono_le {σ : D.Plan} {m n : ℕ} (le : m ≤ n) {h : List D.Shared} {s : State} (brings : D.Brings C T σ m h s) : D.Brings C T σ n h s := by
  induction n, le using Nat.le_induction with
  | base => exact brings
  | succ n _ ih => exact ih.mono

/-- What has been seen before the beginning can be put into the plan. -/
theorem brings_cons {σ : D.Plan} {o : D.Shared} {n : ℕ} : ∀ {h : List D.Shared} {s : State},
    D.Brings C T σ n (o :: h) s ↔ D.Brings C T (fun l => σ (o :: l)) n h s := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    intro h s
    simp only [Brings, List.cons_append]
    exact or_congr Iff.rfl (forall_congr' fun b => imp_congr Iff.rfl ih)

/-- A plan is only asked about what can be seen from here on. -/
theorem brings_congr {n : ℕ} : ∀ {σ σ' : D.Plan} {h : List D.Shared} {s : State},
    (∀ rest, σ (h ++ D.shared s :: rest) = σ' (h ++ D.shared s :: rest)) → (D.Brings C T σ n h s ↔ D.Brings C T σ' n h s) := by
  induction n with
  | zero => exact fun _ => Iff.rfl
  | succ n ih =>
    intro σ σ' h s agree
    simp only [Brings, agree []]
    refine or_congr Iff.rfl (forall_congr' fun b => imp_congr Iff.rfl (ih fun rest => ?_))
    simpa only [List.append_assoc, List.singleton_append] using agree (D.shared (D.next s b) :: rest)

theorem possible_alike {B : Set State} {act : ∀ i, D.Own i → D.Act i} {o : D.Shared} :
    ∀ s ∈ D.possible C B act o, ∀ t ∈ D.possible C B act o, D.shared s = D.shared t := fun _ hs _ ht => hs.1.trans ht.1.symm

/-- **A group can guarantee a goal exactly if it can force it in the arena of sets of possible states.**  The goal has to be
one that the group sees when it is reached, and all states of `B` look alike to the group at the beginning. -/
theorem assures_iff_exists_plan [Finite State] (visible : ∀ s t, D.shared s = D.shared t → (s ∈ T ↔ t ∈ T)) {B : Set State}
    (alike : ∀ s ∈ B, ∀ t ∈ B, D.shared s = D.shared t) :
    D.Assures C T B ↔ ∃ (σ : D.Plan) (n : ℕ), ∀ s ∈ B, D.Brings C T σ n [] s := by
  classical
  constructor
  · intro assures
    induction assures with
    | @here B inside => exact ⟨fun _ i _ => (D.some i).some, 0, fun s hs => inside hs⟩
    | @step B act _ ih =>
      have plans (o : D.Shared) : ∃ (σ : D.Plan) (n : ℕ), ∀ s ∈ D.possible C B act o, D.Brings C T σ n [] s := by
        by_cases some : (D.possible C B act o).Nonempty
        · exact ih o some possible_alike
        · exact ⟨fun _ i _ => (D.some i).some, 0, fun s hs => absurd ⟨s, hs⟩ some⟩
      choose σ n right using plans
      have := Fintype.ofFinite State
      let whole : D.Plan := fun h => match h with
        | _ :: o :: rest => σ o (o :: rest)
        | _ => act
      refine ⟨whole, Finset.univ.sup (fun t => n (D.shared t)) + 1, fun s hs => .inr fun b follows => ?_⟩
      have there : D.next s b ∈ D.possible C B act (D.shared (D.next s b)) := ⟨rfl, s, hs, b, follows, rfl⟩
      have goes := (right _ _ there).mono_le (Finset.le_sup (f := fun t => n (D.shared t)) (Finset.mem_univ (D.next s b)))
      -- the first thing that is seen now says which plan is followed from here on
      rw [List.nil_append, brings_cons]
      exact (brings_congr (σ := fun l => whole (D.shared s :: l)) (σ' := σ (D.shared (D.next s b))) (h := []) fun _ => rfl).mpr goes
  · rintro ⟨σ, n, right⟩
    suffices ∀ (n : ℕ) (h : List D.Shared) (B : Set State), (∀ s ∈ B, ∀ t ∈ B, D.shared s = D.shared t) → (∀ s ∈ B, D.Brings C T σ n h s) →
      D.Assures C T B from this n [] B alike right
    intro n
    induction n with
    | zero => exact fun _ _ _ right => .here right
    | succ n ih =>
      intro h B alike right
      by_cases inside : B ⊆ T
      · exact .here inside
      obtain ⟨s₀, hs₀, out⟩ := not_subset.mp inside
      have none (s : State) (hs : s ∈ B) : s ∉ T := fun hT => out ((visible s s₀ (alike s hs s₀ hs₀)).mp hT)
      refine .step (σ (h ++ [D.shared s₀])) fun o _ => ih (h ++ [D.shared s₀]) _ possible_alike ?_
      rintro t ⟨-, s, hs, b, follows, rfl⟩
      have goes := (right s hs).resolve_left (none s hs)
      rw [alike s hs s₀ hs₀] at goes
      exact goes b follows

/-! ## An arena like any other -/

open Classical in
variable (D C) in
/-- The arena of sets.  Each member has its plans as acts.  All the others are one person here, who also decides which of the
possible states was the real one. -/
noncomputable def together : Arena (Option I) {B : Set State // B.Nonempty} where
  Act p B := match p with
    | .some i => D.Own i → D.Act i
    | none => {s : State // s ∈ B.1} × (∀ i, D.Act i)
  some p B := match p with
    | .some i => ⟨fun _ => (D.some i).some⟩
    | none => ⟨⟨B.2.some, B.2.some_mem⟩, fun i => (D.some i).some⟩
  next B a :=
    let s : State := (a none).1.1
    let t := D.next s fun i => if i ∈ C then a (.some i) (D.own i s) else (a none).2 i
    ⟨D.possible C B.1 (fun i => a (.some i)) (D.shared t),
      ⟨t, rfl, s, (a none).1.2, _, fun i member => by simp [member], rfl⟩⟩

/-- What can come out in the arena of sets is what can be seen next. -/
theorem outcomes_together {B : {B : Set State // B.Nonempty}} {a : ∀ p, (D.together C).Act p B} {B' : {B : Set State // B.Nonempty}} :
    B' ∈ (D.together C).outcomes (.some '' C) B a ↔ ∃ o, B'.1 = D.possible C B.1 (fun i => a (.some i)) o := by
  classical
  have same {act act' : ∀ i, D.Own i → D.Act i} (agree : ∀ i ∈ C, act i = act' i) (o : D.Shared) : D.possible C B.1 act o = D.possible C B.1 act' o := by
    ext t
    exact and_congr_right fun _ => exists_congr fun s => and_congr_right fun _ => exists_congr fun b =>
      and_congr_left fun _ => forall₂_congr fun i member => by rw [agree i member]
  constructor
  · rintro ⟨b, follows, rfl⟩
    exact ⟨_, same (fun i member => follows (.some i) ⟨i, member, rfl⟩) _⟩
  · rintro ⟨o, is⟩
    obtain ⟨t, seen, s, hs, b, follows, rfl⟩ : (D.possible C B.1 (fun i => a (.some i)) o).Nonempty := is ▸ B'.2
    refine ⟨fun p => match p with
      | .some i => a (.some i)
      | none => (⟨s, hs⟩, b), ?_, Subtype.ext ?_⟩
    · rintro _ ⟨i, -, rfl⟩
      rfl
    · rw [is]
      change D.possible C B.1 _ (D.shared (D.next s fun i => if i ∈ C then a (.some i) (D.own i s) else b i)) = _
      have : (fun i => if i ∈ C then a (.some i) (D.own i s) else b i) = b := funext fun i => by
        by_cases member : i ∈ C
        · simp [member, follows i member]
        · simp [member]
      rw [this, seen]

/-- **So the same search, and the same evidence, serve for people who do not see everything.** -/
theorem assures_iff_forces {B : Set State} (some : B.Nonempty) :
    D.Assures C T B ↔ (D.together C).Forces (.some '' C) {B | B.1 ⊆ T} ⟨B, some⟩ := by
  constructor
  · intro assures
    induction assures with
    | here inside => exact .here inside
    | @step B act _ ih =>
      refine .step (fun p => match p with
        | .some i => act i
        | none => ⟨⟨some.some, some.some_mem⟩, fun i => (D.some i).some⟩) fun B' out => ?_
      obtain ⟨o, is⟩ := outcomes_together.mp out
      obtain ⟨B', some'⟩ := B'
      obtain rfl : B' = D.possible C B act o := is
      exact ih o some' some'
  · intro forces
    generalize same : (⟨B, some⟩ : {B : Set State // B.Nonempty}) = B' at forces
    induction forces generalizing B with
    | here inside =>
      subst same
      exact .here inside
    | @step B' a _ ih =>
      subst same
      exact .step (fun i => a (.some i)) fun o some' => ih ⟨_, some'⟩ (outcomes_together.mpr ⟨o, rfl⟩) some' rfl

/-! ## One person who remembers -/

variable (D) in
/-- What one person sees alone counts as seen together.  If the group is this person, a plan may use everything that the person
has ever seen. -/
def openTo (i : I) : DimArena I State where
  Act := D.Act
  some := D.some
  next := D.next
  Shared := D.Shared × D.Own i
  shared s := (D.shared s, D.own i s)
  Own := D.Own
  own := D.own

end DimArena

/-! ## Two doors -/

namespace Examples

open DimArena

/-- One of two doors is the right one.  Somebody may open one of them, once, and then sees whether it was right.  Before
that a state shows `hint door`. -/
def twoDoors (hint : Bool → Bool) : DimArena Unit (Bool × Option Bool) where
  Act _ := Bool
  some _ := ⟨true⟩
  next s a := (s.1, some (s.2.getD (a ())))
  Shared := Option Bool
  shared s := s.2.map (· == s.1)
  Own _ := Bool
  own _ s := hint s.1

/-- The right door has been opened. -/
def out : Set (Bool × Option Bool) := {s | s.2 = some s.1}

theorem out_visible (hint : Bool → Bool) (s t : Bool × Option Bool) (same : (twoDoors hint).shared s = (twoDoors hint).shared t) : s ∈ out ↔ t ∈ out := by
  rcases s with ⟨_ | _, _ | _ | _⟩ <;> rcases t with ⟨_ | _, _ | _ | _⟩ <;> simp_all [out, twoDoors]

/-- **Who sees which door it is, can get out for certain.** -/
theorem who_sees_gets_out : (twoDoors id).Assures univ out {s | s.2 = none} := by
  refine .step (fun _ own => own) fun o _ => .here ?_
  rintro t ⟨-, ⟨d, tried⟩, before, b, follows, rfl⟩
  obtain rfl : tried = none := before
  have := follows () trivial
  simp only [twoDoors, id] at this
  simp [out, twoDoors, this]

/-- **For each door there is a right act, and yet nobody who does not see which one it is can be sure to get out.** -/
theorem right_acts_are_not_enough : (∀ d : Bool, (twoDoors fun _ => true).Assures univ out {(d, none)}) ∧
    ¬ (twoDoors fun _ => true).Assures univ out {s | s.2 = none} := by
  constructor
  · refine fun d => .step (fun _ _ => d) fun o _ => .here ?_
    rintro t ⟨-, s, rfl, b, follows, rfl⟩
    have := follows () trivial
    simp [out, twoDoors, this]
  · -- a door that was wrong stays wrong
    have stuck : ∀ B, (twoDoors fun _ => true).Assures univ out B → ∀ d : Bool, (d, some (!d)) ∉ B := by
      intro B assures
      induction assures with
      | here inside => exact fun d wrong => by simpa [out] using inside wrong
      | @step B act _ ih =>
        intro d wrong
        have there : (d, some (!d)) ∈ (twoDoors fun _ => true).possible univ B act (some false) :=
          ⟨by simp [twoDoors], _, wrong, fun i => act i true, fun i _ => rfl, rfl⟩
        exact ih (some false) ⟨_, there⟩ d there
    intro assures
    cases assures with
    | here inside => simpa [out] using inside (show ((true, none) : Bool × Option Bool) ∈ {s | s.2 = none} from rfl)
    | step act next =>
      have there : (!act () true, some (act () true)) ∈ (twoDoors fun _ => true).possible univ {s | s.2 = none} act (some false) :=
        ⟨by cases act () true <;> rfl, (!act () true, none), rfl, fun i => act i true, fun i _ => rfl, rfl⟩
      have := stuck _ (next _ ⟨_, there⟩) (!act () true)
      generalize act () true = a at this there
      cases a <;> exact this there

/-! ## The light goes out -/

/-- One of two doors is the right one.  Somebody sees which one it is, alone, and then the light goes out.  After that one
door can be opened, once. -/
def darkHouse : DimArena Unit (Bool × Option (Option Bool)) where
  Act _ := Bool
  some _ := ⟨true⟩
  next s a := (s.1, some (s.2.elim none fun tried => some (tried.getD (a ()))))
  Shared := Option (Option Bool)
  shared s := s.2.map fun tried => tried.map (· == s.1)
  Own _ := Option Bool
  own _ s := if s.2 = none then some s.1 else none

/-- The right door has been opened. -/
def outside : Set (Bool × Option (Option Bool)) := {s | s.2 = some (some s.1)}

/-- A door that was wrong stays wrong. -/
theorem wrong_stays {σ : darkHouse.Plan} (d : Bool) (n : ℕ) : ∀ h, ¬ darkHouse.Brings univ outside σ n h (d, some (some !d)) := by
  induction n with
  | zero => exact fun h here => by simp [Brings, outside] at here
  | succ n ih =>
    rintro h (here | goes)
    · simp [outside] at here
    · exact ih _ (goes (fun i => σ _ i _) fun _ _ => rfl)

/-- **What somebody has seen alone, before, does not count by itself.**  Whoever remembers which door it was gets out for certain.
A plan that uses what all have seen, and what one sees now, does not do it.  So such a memory has to be a part of the state, or
the person's own sight has to be counted as seen together (`DimArena.openTo`). -/
theorem memory_counts : (∃ (σ : (darkHouse.openTo ()).Plan) (n : ℕ), ∀ d : Bool, (darkHouse.openTo ()).Brings univ outside σ n [] (d, none)) ∧
    ¬ ∃ (σ : darkHouse.Plan) (n : ℕ), ∀ d : Bool, darkHouse.Brings univ outside σ n [] (d, none) := by
  constructor
  · -- open the door that was seen first
    refine ⟨fun h _ _ => (h.head?.bind Prod.snd).getD true, 2, fun d => .inr fun b _ => .inr fun b' follows => ?_⟩
    have own : b' () = d := (follows () trivial).trans rfl
    simp [Brings, outside, openTo, darkHouse, own]
  · rintro ⟨σ, n, right⟩
    -- in the dark both cases look the same, and one of them is wrong
    let a : Bool := σ [none, some none] () none
    have first := right !a
    match n, first with
    | 0, here => simp [Brings, outside] at here
    | 1, .inl here => simp [outside] at here
    | 1, .inr goes => simpa [Brings, outside, darkHouse] using goes (fun i => σ _ i _) fun _ _ => rfl
    | n + 2, .inl here => simp [outside] at here
    | n + 2, .inr goes =>
      rcases goes (fun i => σ _ i _) fun _ _ => rfl with here | goes
      · simp [outside, darkHouse] at here
      · have := goes (fun _ => a) fun _ _ => rfl
        exact wrong_stays (!a) n _ (by simpa [darkHouse] using this)

end Examples

end Mettapedia.Cybernetics.Guarantees
