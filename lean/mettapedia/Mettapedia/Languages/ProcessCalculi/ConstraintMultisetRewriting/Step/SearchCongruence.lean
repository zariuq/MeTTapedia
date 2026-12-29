module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.BranchSimulation

/-!
# Branches that wait may be replaced

While the first branches of a depth-first search run, others wait. If those that wait can be
replaced by others that would do the same when their turn comes, the search may replace them now.

## The conditions

There are two, and the controls show that neither can be left out.

* **The branches above see what is replaced as one** (`SeesAsOne`): each scope that they mention
  covers all of it, or nothing of it. So a commitment takes all of it away, on both sides, or
  leaves it as it is.
* **What is replaced must do the same at every later moment**, not only now. When its turn comes,
  the branches above may have shown answers and may have had effects that last, so the rules may
  have changed (`List α → Rules`, the rules after what has been shown).

## What is proved

* `replace_waiting`: under these conditions the search with the new branches goes on for the search
  with the old ones (`GoesOnFor`): the same answers in the same order and number, the same end with
  the same error, and in no more time.
* `same_view`: only what the branches do counts, not where in the tree they are. So a branch that has
  come down to a node may go on from a node above it, where nothing else waits (`go_on_above`).

Nothing is assumed of the replaced branches but that they go on for the old ones when they come
first. They may be more or fewer. With none at all, branches that would end without an answer are
forgotten.

## What is not covered

A branch that waits and would commit to a scope reaching beyond the replaced branches cannot make
that move early. If a branch above took it away first, its commitment would never have happened.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

open Mettapedia.Machines.CreditSimulation

section Replacing

variable {B : Type → Type} [Scoped B] {α ε : Type}

/-- The branches of a search that wait, each at its node of the search tree. -/
abbrev Waiting (B : Type → Type) (α : Type) := List (List ℕ × (α ⊕ B (List ℕ)))

/-- The search over the tree, as a machine. -/
abbrev treeMachine (rules : List α → Rules B α ε) :
    Machine (Progress (List ℕ) α (B (List ℕ)) ε) (List α × Option ε) :=
  progressMachine addresses rules

/-- **The branches `top` see the branches `block` as one**: none of them waits at a node above one
of these, and every scope that one of them mentions covers all of these or none. -/
def SeesAsOne (block top : Waiting B α) : Prop :=
  ∀ e ∈ top, (∀ e' ∈ block, ¬ e.1 <+: e'.1) ∧ ∀ b, e.2 = .inr b → ∀ s, Mentions b s →
    (∀ e' ∈ block, s <+: e'.1) ∨ ∀ e' ∈ block, ¬ s <+: e'.1

theorem SeesAsOne.mono {block block' top : Waiting B α} (one : SeesAsOne block top)
    (fewer : block' ⊆ block) : SeesAsOne block' top := fun e member =>
  ⟨fun e' inside => (one e member).1 e' (fewer inside), fun b shape s mentioned =>
    ((one e member).2 b shape s mentioned).imp (fun all e' inside => all e' (fewer inside))
      fun none e' inside => none e' (fewer inside)⟩

omit [Scoped B] in
private theorem below_apart {block : Waiting B α} {w : List ℕ} (apart : ∀ e' ∈ block, ¬ w <+: e'.1)
    (v : List ℕ) : ∀ e' ∈ block, ¬ w ++ v <+: e'.1 := fun e' member inside =>
  apart e' member ((List.prefix_append w v).trans inside)

/-- **One step of the first branch, whatever waits below.** Either the branches `part` of the block
stay, whichever they are, or they are all gone. -/
theorem step_above {rules : List α → Rules B α ε} (natural : ∀ found, (rules found).Natural)
    {block top : Waiting B α} {e : List ℕ × (α ⊕ B (List ℕ))} (one : SeesAsOne block (e :: top))
    (rest : Waiting B α) (found : List α) (raised : Option ε) :
    ∃ found' top' rest' raised', found <+: found' ∧ rest'.Sublist rest ∧
      ((SeesAsOne block top' ∧ raised' = raised ∧ ∀ part ⊆ block,
          step addresses rules ⟨found, e :: (top ++ (part ++ rest)), raised⟩ =
            ⟨found', top' ++ (part ++ rest'), raised'⟩) ∨
        ∀ part ⊆ block, step addresses rules ⟨found, e :: (top ++ (part ++ rest)), raised⟩ =
          ⟨found', top' ++ rest', raised'⟩) := by
  have others : SeesAsOne block top := fun e member => one e (List.mem_cons_of_mem _ member)
  obtain ⟨apart, covers⟩ := one e (List.mem_cons_self ..)
  obtain ⟨w, a | b⟩ := e
  · exact ⟨found ++ [a], top, rest, raised, List.prefix_append _ _, List.Sublist.refl _,
      .inl ⟨others, rfl, fun _ _ => rfl⟩⟩
  · replace covers := covers b rfl
    dsimp only at apart
    cases move : rules found (List ℕ) b with
    | answer a =>
        exact ⟨found ++ [a], top, rest, raised, List.prefix_append _ _, List.Sublist.refl _,
          .inl ⟨others, rfl, fun _ _ => by simp only [step, move, Naming.act]⟩⟩
    | raise error =>
        exact ⟨found, [], [], some error, List.prefix_rfl, List.nil_sublist _,
          .inr fun _ _ => by simp only [step, move, Naming.act, List.append_nil]⟩
    | next b' =>
        refine ⟨found, (w, .inr b') :: top, rest, raised, List.prefix_rfl, List.Sublist.refl _,
          .inl ⟨fun e member => ?_, rfl, fun _ _ => by
            simp only [step, move, Naming.act, List.cons_append]⟩⟩
        rcases List.mem_cons.mp member with rfl | member
        · refine ⟨apart, ?_⟩
          rintro _ ⟨rfl⟩ s mentioned
          exact covers s ((natural found).mentions_next move mentioned)
        · exact others e member
    | split xs =>
        refine ⟨found, addresses.place w 0 xs ++ top, rest, raised, List.prefix_rfl,
          List.Sublist.refl _, .inl ⟨fun e member => ?_, rfl, fun _ _ => by
            simp only [step, move, Naming.act, List.append_assoc]⟩⟩
        rcases List.mem_append.mp member with member | member
        · obtain ⟨j, later, x, inside, -, -, rfl⟩ := mem_place member
          refine ⟨below_apart apart [j], fun b' shape s mentioned => ?_⟩
          cases x with
          | inl a => simp at shape
          | inr b₁ =>
              simp only [renameItem_inr, Sum.inr.injEq] at shape
              subst shape
              obtain ⟨o, named, rfl⟩ := Scoped.mentions_rename mentioned
              cases o with
              | none => exact .inr apart
              | some s => exact covers s ((natural found).mentions_split move inside named)
        · exact others e member
    | fork b₁ b₂ =>
        refine ⟨found, (w ++ [0], .inr (rename (addresses.inFork w) b₁)) :: (w ++ [1], .inr b₂) ::
          top, rest, raised, List.prefix_rfl, List.Sublist.refl _,
          .inl ⟨fun e member => ?_, rfl, fun _ _ => by
            simp only [step, move, Naming.act, List.cons_append]; rfl⟩⟩
        rcases List.mem_cons.mp member with rfl | member
        · refine ⟨below_apart apart [0], ?_⟩
          rintro _ ⟨rfl⟩ s mentioned
          obtain ⟨o, named, rfl⟩ := Scoped.mentions_rename mentioned
          cases o with
          | outer s => exact covers s ((natural found).mentions_fork_first move named)
          | whole => exact .inr apart
          | first => exact .inr (below_apart apart [0])
          | second => exact .inr (below_apart apart [1])
        · rcases List.mem_cons.mp member with rfl | member
          · refine ⟨below_apart apart [1], ?_⟩
            rintro _ ⟨rfl⟩ s mentioned
            exact covers s ((natural found).mentions_fork_second move mentioned)
          · exact others e member
    | commit s b' =>
        obtain ⟨named, kept⟩ := (natural found).mentions_commit move
        have fewer : SeesAsOne block
            ((w, .inr b') :: top.filter fun e => !addresses.covers s e.1) := by
          intro e member
          rcases List.mem_cons.mp member with rfl | member
          · refine ⟨apart, ?_⟩
            rintro _ ⟨rfl⟩ s' mentioned
            exact covers s' (kept s' mentioned)
          · exact others e (List.mem_filter.mp member).1
        rcases covers s named with all | none
        · refine ⟨found, (w, .inr b') :: top.filter fun e => !addresses.covers s e.1,
            rest.filter fun e => !addresses.covers s e.1, raised, List.prefix_rfl,
            List.filter_sublist, .inr fun part inside => ?_⟩
          have gone : part.filter (fun e => !addresses.covers s e.1) = [] := by
            refine List.filter_eq_nil_iff.mpr fun e member => ?_
            simp [addresses, all e (inside member)]
          simp only [step, move, Naming.act, List.filter_append, gone, List.nil_append,
            List.cons_append]
          rfl
        · refine ⟨found, (w, .inr b') :: top.filter fun e => !addresses.covers s e.1,
            rest.filter fun e => !addresses.covers s e.1, raised, List.prefix_rfl,
            List.filter_sublist, .inl ⟨fewer, rfl, fun part inside => ?_⟩⟩
          have stays : part.filter (fun e => !addresses.covers s e.1) = part := by
            refine List.filter_eq_self.mpr fun e member => ?_
            simp [addresses, none e (inside member)]
          simp only [step, move, Naming.act, List.filter_append, stays, List.cons_append]
          rfl

/-- **Branches that wait may be replaced by others** that go on for them at every later moment, over
whatever is left of `rest`, if the branches above see what is replaced as one. -/
theorem replace_waiting {rules : List α → Rules B α ε} (natural : ∀ found, (rules found).Natural)
    {old new rest : Waiting B α} {found₀ : List α} {raised : Option ε} {k : ℕ}
    (stands : ∀ found rest', found₀ <+: found → rest'.Sublist rest →
      GoesOnFor (treeMachine rules) (treeMachine rules) 1 k ⟨found, new ++ rest', raised⟩
        ⟨found, old ++ rest', raised⟩)
    {top : Waiting B α} (one : SeesAsOne (old ++ new) top) :
    GoesOnFor (treeMachine rules) (treeMachine rules) 1 k ⟨found₀, top ++ (new ++ rest), raised⟩
      ⟨found₀, top ++ (old ++ rest), raised⟩ := by
  refine GoesOnFor.of_steps (R := fun k' x y => k' = k ∧ ∃ found top rest', found₀ <+: found ∧
      rest'.Sublist rest ∧ SeesAsOne (old ++ new) top ∧ x = ⟨found, top ++ (new ++ rest'), raised⟩ ∧
        y = ⟨found, top ++ (old ++ rest'), raised⟩) ?_ ?_ ?_
    ⟨rfl, found₀, top, rest, List.prefix_rfl, List.Sublist.refl _, one, rfl, rfl⟩
  · rintro _ _ _ ⟨-, found, top, rest', -, -, -, rfl, rfl⟩
    rfl
  · rintro _ _ _ x' ⟨rfl, found, top, rest', later, fewer, one, rfl, rfl⟩ moved
    cases top with
    | nil =>
        obtain ⟨m, y', k', ran, goes, paid⟩ := (stands found rest' later fewer).after
          (n := 1) ((Machine.run_one _ _).trans moved)
        exact ⟨m, y', k', ran, .inr goes, by omega⟩
    | cons e top =>
        obtain rfl : step addresses rules ⟨found, e :: (top ++ (new ++ rest')), raised⟩ = x' :=
          Option.some.inj moved
        obtain ⟨found', top', rest'', raised', more, less, ⟨one', rfl, both⟩ | both⟩ :=
          step_above natural one rest' found raised
        · exact ⟨1, _, _, Machine.run_one _ _, .inl ⟨rfl, found', top', rest'', later.trans more,
            less.trans fewer, one', both new (List.subset_append_right _ _),
            both old (List.subset_append_left _ _)⟩, by omega⟩
        · refine ⟨1, _, _, Machine.run_one _ _, .inr ?_, le_rfl⟩
          rw [(both new (List.subset_append_right _ _)).trans
            (both old (List.subset_append_left _ _)).symm]
          exact (GoesOnFor.refl _ _).mono le_rfl (Nat.zero_le _)
  · rintro _ _ _ ⟨rfl, found, top, rest', later, fewer, one, rfl, rfl⟩ stopped
    cases top with
    | nil => exact (stands found rest' later fewer).stop stopped
    | cons e top => simp [progressMachine] at stopped

/-- **Where in the tree the branches are makes no difference.** Two searches whose waiting branches
look the same go on for each other. -/
theorem same_view {rules : List α → Rules B α ε} (natural : ∀ found, (rules found).Natural)
    {x y : Progress (List ℕ) α (B (List ℕ)) ε} (apart : Apart x.pending) (apart' : Apart y.pending)
    (same : addresses.view x = addresses.view y) :
    GoesOnFor (treeMachine rules) (treeMachine rules) 1 0 x y :=
  ((progress_simulates_search addresses_lawful natural (addresses_keep natural)).goesOnFor
    (k := 0) ⟨apart, rfl⟩).trans
      ((search_simulates_progress addresses_lawful natural (addresses_keep natural)).goesOnFor
        (k := 0) ⟨apart', same.symm⟩)

/-! ### Below a node -/

/-- A branch may as well wait anywhere below its node, also with fewer scopes. -/
theorem Apart.below {u w : List ℕ} {b b' : B (List ℕ)} {rest : Waiting B α}
    (apart : Apart ((u, .inr b) :: rest)) (below : u <+: w)
    (fewer : ∀ s, Mentions b' s → Mentions b s) : Apart ((w, .inr b') :: rest) := by
  obtain ⟨first, above, others⟩ := apart_cons.mp apart
  refine apart_cons.mpr ⟨fun e member inside => first e member (below.trans inside), ?_, others⟩
  rintro _ ⟨rfl⟩ s mentioned inside
  obtain rfl := above b rfl s (fewer s mentioned) (below.trans inside)
  exact below.eq_of_length (le_antisymm below.length_le inside.length_le)

/-- A scope that does not end below the node covers all that waits below it, or nothing. -/
theorem covers_below {u w s : List ℕ} (below : u <+: w) (above : u <+: s → s = u) :
    addresses.covers s w = addresses.covers s u := by
  change decide (s <+: w) = decide (s <+: u)
  refine decide_eq_decide.mpr ⟨fun inside => ?_, fun inside => inside.trans below⟩
  rcases List.prefix_or_prefix_of_prefix inside below with le | le
  · exact le
  · obtain rfl := above le
    exact List.prefix_rfl

theorem view_below {u w : List ℕ} {b : B (List ℕ)} {rest : Waiting B α}
    (apart : Apart ((u, .inr b) :: rest)) (below : u <+: w) (found : List α)
    (raised : Option ε) : addresses.view ⟨found, (w, .inr b) :: rest, raised⟩ =
      addresses.view ⟨found, (u, .inr b) :: rest, raised⟩ := by
  have above := (apart_cons.mp apart).2.1 b rfl
  have same : rename (addresses.cover w (rest.map Prod.fst)) b =
      rename (addresses.cover u (rest.map Prod.fst)) b := rename_congr fun s mentioned => by
    simp only [Naming.cover, covers_below below (above s mentioned)]
  simp only [Naming.view, Naming.viewPending, renameItem_inr, same]

/-- **The first branch may be moved up to a node above it**, as long as this node lies above nothing
else that waits, and below no scope that the branch mentions. -/
theorem go_on_above {rules : List α → Rules B α ε} (natural : ∀ found, (rules found).Natural)
    {u w : List ℕ} {b : B (List ℕ)} {rest : Waiting B α} (apart : Apart ((u, .inr b) :: rest))
    (below : u <+: w) (found : List α) (raised : Option ε) :
    GoesOnFor (treeMachine rules) (treeMachine rules) 1 0 ⟨found, (u, .inr b) :: rest, raised⟩
      ⟨found, (w, .inr b) :: rest, raised⟩ :=
  same_view natural apart (apart.below below fun _ mentioned => mentioned)
    (view_below apart below found raised).symm

end Replacing

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

/-! ## Axioms -/

#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment.step_above
#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment.replace_waiting
#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment.same_view
#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment.go_on_above
