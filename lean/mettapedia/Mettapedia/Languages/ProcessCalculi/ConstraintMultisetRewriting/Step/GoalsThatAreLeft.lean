module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.PartsOfLanguages

/-!
# A goal that is replaced by what is left of it

`PartsOfLanguages` replaces a goal by its answer, when somebody has found out what the answer is. But
somebody who works on a goal may also stop on the way, and hand over what he has: a store, and some goals
that are left to be done. Then these goals take the place of the goal.

This is right if the search itself comes by there: after some steps of its own the goal has come to a
branch with these goals. What the goal has left waiting on the way must come to nothing whenever its turn
comes; if there is anything, one branch that fails stands for all of it, as after an answer.

The goals that are handed over need not be written as those to which the search has come. It is enough
that no goal can tell the two stores apart, and that the goals are related, one by one: in the one store
a variable was made that the other has under another name.

## What is proved

* **`goals_among_others`**: in the search of any larger language a goal may be replaced by what is left of
  it. The search shows the same in the same order and number and has the same end, whatever the other goals
  do and whatever they ask.
* **`GoalLanguage.goals_on_a_stack`**: the same on a stack. The branch that fails takes the place of the
  goal, and what is left of the goal goes on above it.

Residual goals can refer to the scope of the replaced goal. They run below its node so that a cut can
still discard alternatives made there. A suspended continuation cannot capture an unrelated scope.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

open Mettapedia.Machines.CreditSimulation

/-! ## Over the tree -/

section Parts

variable {G₀ G : Type → Type} [Scoped G₀] [Scoped G] {σ ω₀ ω ω' ε : Type} {L : GoalLanguage G σ ω ε}
  {asks : GoalQuestions G} {r : Reading G₀ G} {f : ω₀ → ω} {found : List ω} {u : List ℕ} {n : ℕ}
  {I : Type*} [Preorder I] {A : ω → ω → Prop} {Stores : I → σ → σ → Prop}
  {Goals : I → ∀ S : Type, G S → G S → Prop} {look : ω → ω'}
  {parts : {found' // found <+: found'} → GoalLanguage G₀ σ ω₀ ε}

/-- What goals see of the scopes that they name does not depend on where below the node `u` their branch
goes on, nor on how the goals and the store are written, if they are related. -/
theorem view_goals (rel : L.Related A Stores Goals L) {K K' : List (G (List ℕ))} {τ τ' : σ}
    (scopes : ∀ s, (∃ a ∈ K, Mentions a s) → u <+: s → s = u)
    (alike : ∃ i, Stores i τ' τ ∧ List.Forall₂ (Goals i (List ℕ)) K' K) {v v' : List ℕ}
    {below below' : List (List ℕ)} (inside : u <+: v) (inside' : u <+: v')
    (marks : ∀ s, (∃ a ∈ K, Mentions a s) →
      below.map (addresses.covers s) = below'.map (addresses.covers s)) :
    Agenda.Related Stores Goals Cover
      (rename (addresses.cover v below) (⟨K', τ'⟩ : Agenda G σ (List ℕ)))
      (rename (addresses.cover v' below') (⟨K, τ⟩ : Agenda G σ (List ℕ))) := by
  obtain ⟨i, stores, goals⟩ := alike
  refine ⟨i, stores, ?_⟩
  have equal : K.map (rename (addresses.cover v' below')) =
      K.map (rename (addresses.cover v below)) := List.map_congr_left fun a member =>
    rename_congr fun s named => by
      simp only [Naming.cover, covers_below inside (scopes s ⟨a, member, named⟩),
        covers_below inside' (scopes s ⟨a, member, named⟩), marks s ⟨a, member, named⟩]
  simp only [rename_agenda, equal]
  exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
    (goals.imp fun _ _ same => rel.renamed _ same))

/-- **What is left of a goal, and a branch that fails if something waits besides.** The goal was at the
node `u`. What is left of it goes on below this node, as the body of a clause does that a goal has
entered; so its cuts may commit to `u`. -/
def leftBelow {B : Type → Type} {α : Type} (u : List ℕ) (waits : Bool) (goes fails : B (List ℕ)) :
    Waiting B α :=
  (u ++ [0], .inr goes) :: cond waits [(u ++ [1], .inr fails)] []

/-- **A goal among others may be replaced by what is left of it**, with one branch that fails beside it if
the goal has left something waiting.

By `n` steps of its own the goal `a` comes to a branch with the goals `J` in the store `τ₁`. What it leaves
waiting is `left`, and nothing comes of it whenever its turn comes, whatever has been shown by then
(`nothing`). `waits` says whether `left` is anything at all. `K` are the goals after `a`, `rest` waits
besides, and `fails` is a branch that fails at once and asks nothing. Then the search may go on with the
goals `J'` in a store `τ'`, and with `K` after them, if these cannot be told from `J` and `K` in `τ₁`
(`alike`). The goals that are left name no scope but `u`, the one of the goal that they replace
(`one_scope`). At least `n` steps are saved, and nobody can tell the difference: not from what is shown, not
from the end, and not by asking whether anything waits. -/
theorem goals_among_others (natural : L.Natural) (rel : L.Related A Stores Goals L)
    (questions : asks.Related Stores Goals) (agree : ∀ o o', A o o' → look o = look o')
    (same : ∀ o, A o o) (part : ∀ later, (parts later).Part L asks r f later) {a : G₀ (List ℕ)}
    {τ τ₁ τ' : σ} {w : List ℕ} {J : List (G₀ (List ℕ))} {left : Waiting (Agenda G₀ σ) ω₀}
    (steps : InnerSteps (parts ⟨found, List.prefix_rfl⟩) u [] n [(u, .inr ⟨[a], τ⟩)]
      ((w, .inr ⟨J, τ₁⟩) :: left)) (beside : Beside u w left)
    (nothing : Whenever parts u left []) {waits : Bool} (mark : waits = true ↔ left ≠ [])
    {J' K : List (G (List ℕ))} {rest : Waiting (Agenda G σ) ω}
    (apart : Apart ((u, .inr ⟨r.read a :: K, τ⟩) :: rest))
    (alike : ∃ i, Stores i τ' τ₁ ∧
      List.Forall₂ (Goals i (List ℕ)) (J' ++ K) (J.map r.read ++ K))
    (one_scope : ∀ a ∈ J' ++ J.map r.read, ∀ s, Mentions a s → s = u)
    (others : ∀ v b, (v, .inr b) ∈ rest → Agenda.Related Stores Goals (List ℕ) b b)
    {fails : Agenda G σ (List ℕ)}
    (failed : ∀ found', found <+: found' → L.rules found' (List ℕ) fails = .split [])
    (quiet : (asks.agenda σ).ask (List ℕ) fails = none)
    (names : ∀ s, Mentions fails s → ∃ a ∈ K, Mentions a s)
    (orderly : Agenda.Related Stores Goals (List ℕ) fails fails) (raised : Option ε) :
    ((askingTree (asks.agenda σ) L.rules).watch (shownAs look)).Saves n
      ⟨found, (u, .inr ⟨r.read a :: K, τ⟩) :: rest, raised⟩
      ⟨found, leftBelow u waits ⟨J' ++ K, τ'⟩ fails ++ rest, raised⟩ := by
  obtain ⟨outside, above, restApart⟩ := apart_cons.mp apart
  -- the scopes that occur: the one of the goal, and those that `K` names
  have scopes : ∀ s, (s = u ∨ ∃ a ∈ K, Mentions a s) → u <+: s → s = u := by
    rintro s (rfl | ⟨a, member, named⟩) inside
    · rfl
    · exact above _ rfl s ⟨a, List.mem_cons_of_mem _ member, named⟩ inside
  have old : ∀ s, (∃ a ∈ J.map r.read ++ K, Mentions a s) → s = u ∨ ∃ a ∈ K, Mentions a s := by
    rintro s ⟨a, member, named⟩
    rcases List.mem_append.mp member with member | member
    · exact .inl (one_scope a (List.mem_append_right _ member) s named)
    · exact .inr ⟨a, member, named⟩
  have new : ∀ s, (∃ a ∈ J' ++ K, Mentions a s) → s = u ∨ ∃ a ∈ K, Mentions a s := by
    rintro s ⟨a, member, named⟩
    rcases List.mem_append.mp member with member | member
    · exact .inl (one_scope a (List.mem_append_left _ member) s named)
    · exact .inr ⟨a, member, named⟩
  -- a branch that names no other scopes may go on anywhere below `u`
  have goes_below : ∀ {v : List ℕ} {goals : List (G (List ℕ))}, u <+: v →
      (∀ s, (∃ a ∈ goals, Mentions a s) → s = u ∨ ∃ a ∈ K, Mentions a s) →
        ∀ s, (∃ a ∈ goals, Mentions a s) → v <+: s → s = v := by
    intro v goals below named s mentioned inside
    obtain rfl := scopes s (named s mentioned) (below.trans inside)
    exact below.eq_of_length (le_antisymm below.length_le inside.length_le)
  -- the goal comes to them
  have ran := steps.asked (part ⟨found, List.prefix_rfl⟩) K outside raised
  have first : (askingTree (asks.agenda σ) L.rules).Saves n
      ⟨found, (u, .inr ⟨r.read a :: K, τ⟩) :: rest, raised⟩
      ⟨found, [(w, .inr ⟨J.map r.read ++ K, τ₁⟩)] ++
        ((left.map (readIn σ r f)).map (continuedBy K) ++ rest), raised⟩ := .of_run ran rfl
  -- they see the same of all that waits below `u`
  have covers : ∀ {v : List ℕ}, u <+: v → ∀ s, (s = u ∨ ∃ a ∈ K, Mentions a s) →
      addresses.covers s v = addresses.covers s u := fun below s named =>
    covers_below below (scopes s named)
  cases waits with
  | false =>
      obtain rfl : left = [] := by
        by_contra some_
        exact absurd (mark.mpr some_) nofun
      refine (first.watch _).trans (.of_goesOnFor ?_)
      refine rel.rules.asked_goesOnFor questions.agenda agree natural.rules natural.rules
        (apart_cons.mpr ⟨fun e member inside =>
          outside e member ((List.prefix_append u [0]).trans inside), ?_, restApart⟩)
        (apart_cons.mpr ⟨fun e member inside =>
          outside e member (beside.above.trans inside), ?_, restApart⟩)
        ⟨List.forall₂_same.mpr fun o _ => same o, .cons (.inr (view_goals rel
          (fun s named => scopes s (old s named)) alike (List.prefix_append u [0]) beside.above
            fun _ _ => rfl)) (view_others rel same others), rfl⟩
      · rintro _ ⟨rfl⟩
        exact goes_below (List.prefix_append u [0]) new
      · rintro _ ⟨rfl⟩
        exact goes_below beside.above old
  | true =>
      have some_ : left ≠ [] := mark.mp rfl
      obtain ⟨⟨v, x⟩, more, rfl⟩ := List.exists_cons_of_ne_nil some_
      have insideV : u <+: v := beside.inside _ (List.mem_cons_self ..)
      have apartV := beside.apart _ (List.mem_cons_self ..)
      -- one branch for all that has been left waiting
      have replaced := one_for_all (asks := asks.agenda σ) natural.rules (v := v) (b := fails)
        (old := (((v, x) :: more).map (readIn σ r f)).map (continuedBy K)) (rest := rest)
        (found₀ := found) (raised := raised) (top := [(w, .inr ⟨J.map r.read ++ K, τ₁⟩)]) (by simp)
        (fun found' rest' later fewer => ?_) (fun found' rest' later fewer => ?_) ?_
      · -- which may wait beside them, wherever they are written
        have moved : GoesOnFor ((askingTree (asks.agenda σ) L.rules).watch (shownAs look))
            ((askingTree (asks.agenda σ) L.rules).watch (shownAs look)) 1 0
            ⟨found, (u ++ [0], .inr ⟨J' ++ K, τ'⟩) :: (u ++ [1], .inr fails) :: rest, raised⟩
            ⟨found, (w, .inr ⟨J.map r.read ++ K, τ₁⟩) :: (v, .inr fails) :: rest, raised⟩ := by
          refine rel.rules.asked_goesOnFor questions.agenda agree natural.rules natural.rules ?_ ?_
            ⟨List.forall₂_same.mpr fun o _ => same o, .cons (.inr ?_)
              (.cons (.inr ?_) (view_others rel same others)), rfl⟩
          · -- the two new nodes are apart
            refine apart_cons.mpr ⟨fun e member => ?_, ?_, apart_cons.mpr
              ⟨fun e member inside => outside e member ((List.prefix_append ..).trans inside), ?_,
                restApart⟩⟩
            · rcases List.mem_cons.mp member with rfl | member
              · exact (children_separate u (by decide)).1
              · exact fun inside => outside e member ((List.prefix_append ..).trans inside)
            · rintro _ ⟨rfl⟩
              exact goes_below (List.prefix_append u [0]) new
            · rintro _ ⟨rfl⟩ s named inside
              obtain rfl := scopes s (.inr (names s named)) ((List.prefix_append ..).trans inside)
              have := inside.length_le
              simp at this
          · -- and so are the nodes where the goal has come to
            refine apart_cons.mpr ⟨fun e member => ?_, ?_, apart_cons.mpr
              ⟨fun e member inside => outside e member (insideV.trans inside), ?_, restApart⟩⟩
            · rcases List.mem_cons.mp member with rfl | member
              · exact apartV.1
              · exact fun inside => outside e member (beside.above.trans inside)
            · rintro _ ⟨rfl⟩
              exact goes_below beside.above old
            · rintro _ ⟨rfl⟩ s named inside
              obtain rfl := scopes s (.inr (names s named)) (insideV.trans inside)
              exact insideV.eq_of_length (le_antisymm insideV.length_le inside.length_le)
          · refine view_goals rel (fun s named => scopes s (old s named)) alike
              (List.prefix_append ..) beside.above fun s named => ?_
            simp only [List.map_cons, covers (List.prefix_append u [1]) s (old s named),
              covers insideV s (old s named)]
          · have equal : rename (addresses.cover v (rest.map Prod.fst)) fails =
                rename (addresses.cover (u ++ [1]) (rest.map Prod.fst)) fails :=
              rename_congr fun s named => by
                simp only [Naming.cover, covers insideV s (.inr (names s named)),
                  covers (List.prefix_append u [1]) s (.inr (names s named))]
            rw [equal]
            exact rel.rules.renamed _ orderly
        exact ((first.trans (.of_goesOnFor replaced)).watch _).trans (.of_goesOnFor moved)
      · obtain ⟨m, dies⟩ := nothing ⟨found', later⟩
        exact ⟨m, dies.asked (part ⟨found', later⟩) K
          (fun e member => outside e (fewer.subset member)) raised⟩
      · rw [asking_move quiet]
        simp only [progressMachine, step, failed found' later]
        rfl
      · intro e member
        obtain rfl := List.mem_singleton.mp member
        have inside : ∀ e' ∈ (((v, x) :: more).map (readIn σ r f)).map (continuedBy K) ++
            [(v, .inr fails)], u <+: e'.1 ∧ ¬ w <+: e'.1 := by
          intro e' member
          rcases List.mem_append.mp member with member | member
          · obtain ⟨e₁, there₁, rfl⟩ := List.mem_map.mp member
            obtain ⟨e₂, there₂, rfl⟩ := List.mem_map.mp there₁
            exact ⟨beside.inside e₂ there₂, (beside.apart e₂ there₂).1⟩
          · obtain rfl := List.mem_singleton.mp member
            exact ⟨insideV, apartV.1⟩
        refine ⟨fun e' member => (inside e' member).2, ?_⟩
        rintro _ ⟨rfl⟩ s named
        exact covers_all_or_none (scopes s (old s named)) fun e' member => (inside e' member).1

end Parts

/-! ## On a stack -/

section Stacks

variable {G : Type → Type} [Scoped G] {σ ω ω' ε : Type} {L : GoalLanguage G σ ω ε}
  {asks : GoalQuestions G} {uses : ∀ S : Type, G S → List (Use S)}

/-- What comes in the place of a goal, as a move: the goals `J` in the store `τ'`, whose cuts commit to
all branches that are made here; and beside them a branch that begins with the goal `f`, if something was
left waiting. -/
def goingOn (f : ∀ S : Type, G S) (J : ∀ S : Type, S → List (G S)) (waits : Bool) (τ' : σ) :
    Rules (Agenda G σ) ω ε := fun S b =>
  match b.goals with
  | [] => .split []
  | _ :: K => .split (.inr ⟨J (Option S) none ++ K.map (rename some), τ'⟩ ::
      cond waits [.inr ⟨f (Option S) :: K.map (rename some), b.store⟩] [])

variable {f : ∀ S : Type, G S} {J : ∀ S : Type, S → List (G S)}
  (closed : ∀ {S T : Type} (g : S → T), rename g (f S) = f T)
  (one_scope : ∀ {S T : Type} (g : S → T) (s : S), (J S s).map (rename g) = J T (g s))

include closed one_scope

theorem goingOn_natural (waits : Bool) (τ' : σ) :
    (goingOn (ω := ω) (ε := ε) f J waits τ').Natural := by
  rintro S T g ⟨_ | ⟨a, K⟩, τ⟩
  · rfl
  · cases waits with
    | false =>
        simp only [goingOn, rename_agenda, List.map_cons, Bool.cond_false, Move.rename,
          List.map_nil, renameItem_inr, map_some_rename, List.map_append, one_scope, Option.map_none]
    | true =>
        simp only [goingOn, rename_agenda, List.map_cons, Bool.cond_true, Move.rename,
          List.map_nil, renameItem_inr, closed, map_some_rename, List.map_append, one_scope,
          Option.map_none]

/-- `fits`: what the goals that are left may commit to is one scope, over and over again, as with the goals
of a clause. -/
theorem goingOn_nesting (nests : L.Nests uses) (free : ∀ S, uses S (f S) = [])
    (fits : ∀ {j : ℕ} {s : Height} {rest : List (Use Height)}, Nested j (.cut s :: rest) →
      Nested j ((J Height s).flatMap (uses Height) ++ rest)) (waits : Bool) (τ' : σ) :
    Nesting (goingOn (ω := ω) (ε := ε) f J waits τ')
      fun j b => Nested j (b.goals.flatMap (uses Height)) where
  below := (nests.rules_nesting []).below
  move := by
    rintro j ⟨_ | ⟨a, K⟩, τ⟩ nested
    · intro b member
      simp at member
    · have later : Nested j (K.flatMap (uses Height)) := by
        rw [List.flatMap_cons] at nested
        exact nested.later
      intro b member after
      rcases List.mem_cons.mp member with same | member
      · obtain rfl := Sum.inr.inj same
        change Nested (j + after) (((J (Option Height) none ++ K.map (rename some)).map
          (rename (heights.inSplit j))).flatMap (uses Height))
        rw [List.map_append, one_scope, inSplit_some, List.flatMap_append]
        exact fits ⟨j, Nat.le_add_right .., rfl, later⟩
      · cases waits with
        | false => exact (List.not_mem_nil member).elim
        | true =>
            obtain rfl := Sum.inr.inj (List.mem_singleton.mp member)
            change Nested (j + after) ((rename (heights.inSplit j) (f (Option Height)) ::
              (K.map (rename some)).map (rename (heights.inSplit j))).flatMap (uses Height))
            rw [inSplit_some, closed, List.flatMap_cons, free, List.nil_append]
            exact later.mono (Nat.le_add_right ..)

/-- This move, wherever the goal is. -/
theorem step_goingOn {T S : Type} (N : Naming T S) (waits : Bool) (τ τ' : σ) (t : T) (a : G S)
    (K : List (G S)) (rest : List (T × (ω ⊕ Agenda G σ S))) (found : List ω) (raised : Option ε) :
    step N (fun _ => goingOn f J waits τ') ⟨found, (t, .inr ⟨a :: K, τ⟩) :: rest, raised⟩ =
      ⟨found, (N.child t 0 (cond waits 1 0), .inr ⟨J S (N.whole t) ++ K, τ'⟩) ::
        (cond waits [(N.child t 1 0, .inr ⟨f S :: K, τ⟩)] [] ++ rest), raised⟩ := by
  have back : ∀ l : List (G S), (l.map (rename some)).map (rename (N.inSplit t)) = l := fun l => by
    rw [map_rename_rename]
    exact map_rename_id l
  have first : rename (N.inSplit t)
      (⟨J (Option S) none ++ K.map (rename some), τ'⟩ : Agenda G σ (Option S)) =
        ⟨J S (N.whole t) ++ K, τ'⟩ := by
    rw [rename_agenda, List.map_append, back, one_scope]
    rfl
  cases waits with
  | false =>
      exact congrArg (fun b => (⟨found, (N.child t 0 0, .inr b) :: rest, raised⟩ :
        Progress T ω (Agenda G σ S) ε)) first
  | true =>
      have second : rename (N.inSplit t)
          (⟨f (Option S) :: K.map (rename some), τ⟩ : Agenda G σ (Option S)) = ⟨f S :: K, τ⟩ := by
        rw [rename_agenda, List.map_cons, back, closed]
      exact congrArg₂ (fun b b' => (⟨found, (N.child t 0 1, .inr b) :: (N.child t 1 0, .inr b') ::
        rest, raised⟩ : Progress T ω (Agenda G σ S) ε)) first second

/-- **What is left of a goal, in its place, looks the same over the tree and on a stack**, if the goal
did. -/
theorem goals_look (nests : L.Nests uses) (free : ∀ S, uses S (f S) = [])
    (fits : ∀ {j : ℕ} {s : Height} {rest : List (Use Height)}, Nested j (.cut s :: rest) →
      Nested j ((J Height s).flatMap (uses Height) ++ rest)) (waits : Bool) {τ : σ} (τ' : σ)
    {found : List ω} {raised : Option ε} {u : List ℕ} {a : G (List ℕ)} {K : List (G (List ℕ))}
    {rest : Waiting (Agenda G σ) ω} {j : ℕ} {a' : G Height} {K' : List (G Height)}
    {rest' : List (ℕ × (ω ⊕ Agenda G σ Height))} (apart : Apart ((u, .inr ⟨a :: K, τ⟩) :: rest))
    (stacked : Stacked (fun j b => Nested j (b.goals.flatMap (uses Height)))
      ((j, .inr ⟨a' :: K', τ⟩) :: rest'))
    (looks : addresses.view ⟨found, (u, .inr ⟨a :: K, τ⟩) :: rest, raised⟩ =
      heights.view ⟨found, (j, .inr ⟨a' :: K', τ⟩) :: rest', raised⟩) :
    Apart (leftBelow u waits ⟨J _ u ++ K, τ'⟩ ⟨f _ :: K, τ⟩ ++ rest) ∧
      Stacked (fun j b => Nested j (b.goals.flatMap (uses Height)))
        (answerOn j waits ⟨J _ (.upFrom j) ++ K', τ'⟩ ⟨f _ :: K', τ⟩ ++ rest') ∧
        addresses.view ⟨found, leftBelow u waits ⟨J _ u ++ K, τ'⟩ ⟨f _ :: K, τ⟩ ++ rest, raised⟩ =
          heights.view ⟨found,
            answerOn j waits ⟨J _ (.upFrom j) ++ K', τ'⟩ ⟨f _ :: K', τ⟩ ++ rest', raised⟩ := by
  have all := step_looks (other := fun _ => goingOn f J waits τ')
    (fun _ => goingOn_natural closed one_scope waits τ')
    (fun _ => goingOn_nesting closed one_scope nests free fits waits τ')
    (x := ⟨found, (u, .inr ⟨a :: K, τ⟩) :: rest, raised⟩)
    (y := ⟨found, (j, .inr ⟨a' :: K', τ⟩) :: rest', raised⟩) apart stacked looks
  rw [step_goingOn closed one_scope addresses waits τ τ' u a K rest found raised,
    step_goingOn closed one_scope heights waits τ τ' j a' K' rest' found raised] at all
  cases waits with
  | false => exact all
  | true => exact all

/-- **On a stack, too, what is left of a goal may come in its place.** A state of the search over the tree
and a state of the search on a stack look the same (`looks`), and the same goal comes next. If over the
tree `n` steps are saved by the goals `J` in the store `τ'`, and the branch that fails beside them if
`waits`, then so it is on the stack, where that branch takes the place of the goal and the goals go on
above it. Their cuts commit to all that is there from the place of the goal upwards. -/
theorem GoalLanguage.goals_on_a_stack (natural : L.Natural) (nests : L.Nests uses)
    (questions : asks.Nests uses) (free : ∀ S, uses S (f S) = [])
    (fits : ∀ {j : ℕ} {s : Height} {rest : List (Use Height)}, Nested j (.cut s :: rest) →
      Nested j ((J Height s).flatMap (uses Height) ++ rest)) (look : ω → ω') {n : ℕ} {waits : Bool}
    {τ τ' : σ} {found : List ω} {raised : Option ε} {u : List ℕ} {a : G (List ℕ)}
    {K : List (G (List ℕ))} {rest : Waiting (Agenda G σ) ω} {j : ℕ} {a' : G Height}
    {K' : List (G Height)} {rest' : List (ℕ × (ω ⊕ Agenda G σ Height))}
    (apart : Apart ((u, .inr ⟨a :: K, τ⟩) :: rest))
    (stacked : Stacked (fun j b => Nested j (b.goals.flatMap (uses Height)))
      ((j, .inr ⟨a' :: K', τ⟩) :: rest'))
    (looks : addresses.view ⟨found, (u, .inr ⟨a :: K, τ⟩) :: rest, raised⟩ =
      heights.view ⟨found, (j, .inr ⟨a' :: K', τ⟩) :: rest', raised⟩)
    (saves : ((askingTree (asks.agenda σ) L.rules).watch (shownAs look)).Saves n
      ⟨found, (u, .inr ⟨a :: K, τ⟩) :: rest, raised⟩
      ⟨found, leftBelow u waits ⟨J _ u ++ K, τ'⟩ ⟨f _ :: K, τ⟩ ++ rest, raised⟩) :
    ((askingMachine heights (asks.agenda σ) L.rules).watch (shownAs look)).Saves n
      ⟨found, (j, .inr ⟨a' :: K', τ⟩) :: rest', raised⟩
      ⟨found, answerOn j waits ⟨J _ (.upFrom j) ++ K', τ'⟩ ⟨f _ :: K', τ⟩ ++ rest', raised⟩ :=
  let ⟨apart', stacked', looks'⟩ :=
    goals_look closed one_scope nests free fits waits τ' apart stacked looks
  saves_on_heights natural.rules nests.rules_nesting
    (fun nested asked => questions.agenda nested asked) look apart apart' stacked stacked' looks
      looks' saves

end Stacks

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

#print axioms view_goals
#print axioms goals_among_others
#print axioms goals_look
#print axioms GoalLanguage.goals_on_a_stack

end Axioms
