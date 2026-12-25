module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.BranchSimulation

/-!
# Rules with a test, branch by branch

A search has many branches open. A faster way to run them may be right for this branch and wrong for
that one, and for one branch it may be right now and wrong a step later. So the choice is made for
each branch, before each of its moves, while the other branches wait in the form that they have.

## The idea

Three things are said once for a way to write branches, a *form*: what a branch written like this
stands for in the search, its scopes included; that this does not depend on the names of scopes; and
how many steps it may still make that change only how it is written, its credit. After that there is
one notion: a move is *right* for a branch (`RightMove`) if the search follows it, whatever the
branch stands for, and it is paid.

*A search in which every branch makes some right move is a simulation of the given search*
(`BranchSimulation.of_right`). It does not matter which one, or who decides, or whether the next
move of the same branch is of the same kind. So a rule with a test (`TestedRule`) needs a proof that
its moves are right where its test holds, and nothing else; and rules go together in any number and
order (`withTested`). To change from one way of running to another in the middle of a search, in
either direction, is a right move like any other.

Three things that look different are the same here:

* *A test.* It is what decides whether the rule says a move.
* *A fact that an analysis found.* It is a part of what a branch of this form stands for: a branch
  for which the fact fails stands for nothing. That every move keeps it is all there is to check
  (`BranchSimulation.with_facts`).
* *Going back to the search.* The search itself is a form in which every branch stands for itself,
  and there its own moves are right (`RightMove.itself`). A branch that stands for one branch of the
  search may at any time move as that one does (`RightMove.leave`), or, when it stands for several,
  open them (`RightMove.opened`).

## What is proved

* `BranchSimulation.of_right`, `withTested_simulates`, `withTested_natural`, `withTested_nesting`:
  right moves make a simulation, for a stack of heights too.
* `RightMove.rewritten`, `RightMove.administrative`, `RightMove.read`: how moves of one form are
  moves of another.
* `BranchSimulation.with_facts`: facts of an analysis need one look at each step.
* `search_simulates_read`: if answers are only read, they may be read when they are found.

## What is not covered

Tests that look at other branches than the one that moves.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

open Mettapedia.Machines.CreditSimulation

/-! ## Right moves -/

section Right

variable {B' B : Type → Type} [Scoped B'] [Scoped B] {α ε : Type}

/-- **A move that is right for a branch.** Whatever the branch stands for, the search follows the
move, which is paid by the credit of the branch and by the steps that the search makes. -/
def RightMove (rules : List α → Rules B α ε) (stands : ∀ S : Type, B' S → List (α ⊕ B S) → Prop)
    (credit : ∀ S : Type, B' S → ℕ) (s : ℕ) (found : List α) (b : B' Cover)
    (move : Move B' α ε Cover) : Prop :=
  ∀ xs, stands Cover b xs → ∃ c, move.Follows stands rules found xs c ∧
    move.credit credit + 1 ≤ credit Cover b + s * c

variable {rules : List α → Rules B α ε} {stands : ∀ S : Type, B' S → List (α ⊕ B S) → Prop}
  {credit : ∀ S : Type, B' S → ℕ} {s s' : ℕ} {found : List α}

/-- **Right moves make a simulation**, whichever right move a branch makes. -/
theorem BranchSimulation.of_right {fast : List α → Rules B' α ε}
    (renamed : ∀ {S T : Type} (f : S → T) {b : B' S} {xs : List (α ⊕ B S)}, stands S b xs →
      stands T (rename f b) (xs.map (renameItem f)))
    (credit_renamed : ∀ {S T : Type} (f : S → T) (b : B' S),
      credit T (rename f b) = credit S b)
    (right : ∀ found b, RightMove rules stands credit s found b (fast found Cover b)) :
    BranchSimulation fast rules stands credit s :=
  ⟨renamed, credit_renamed, fun found b xs here => right found b xs here⟩

theorem BranchSimulation.right {fast : List α → Rules B' α ε}
    (sim : BranchSimulation fast rules stands credit s) (found : List α) (b : B' Cover) :
    RightMove rules stands credit s found b (fast found Cover b) :=
  fun _ here => sim.move found here

omit [Scoped B'] in
theorem RightMove.mono {b : B' Cover} {move : Move B' α ε Cover}
    (right : RightMove rules stands credit s found b move) (more : s ≤ s') :
    RightMove rules stands credit s' found b move := by
  intro xs here
  obtain ⟨c, follows, paid⟩ := right xs here
  have larger := Nat.mul_le_mul_right c more
  exact ⟨c, follows, by omega⟩

omit [Scoped B'] in
/-- A branch may be written differently first, if that brings no credit. -/
theorem RightMove.rewritten {b b' : B' Cover} {move : Move B' α ε Cover}
    (same : ∀ xs, stands Cover b xs → stands Cover b' xs) (less : credit Cover b' ≤ credit Cover b)
    (right : RightMove rules stands credit s found b' move) :
    RightMove rules stands credit s found b move := by
  intro xs here
  obtain ⟨c, follows, paid⟩ := right xs (same xs here)
  exact ⟨c, follows, by omega⟩

omit [Scoped B'] in
/-- To write a branch differently is a right move by itself, if it takes some credit. -/
theorem RightMove.administrative {b b' : B' Cover}
    (same : ∀ xs, stands Cover b xs → stands Cover b' xs)
    (less : credit Cover b' < credit Cover b) :
    RightMove (ε := ε) rules stands credit s found b (.next b') :=
  fun xs here => ⟨0, .rewrite (same xs here), by simp only [Move.credit]; omega⟩

omit [Scoped B'] in
/-- **A branch that stands for several may open them.** -/
theorem RightMove.opened {b : B' Cover} {xs' : List (α ⊕ B' (Option Cover))}
    (same : ∀ xs, stands Cover b xs →
      Blocks (stands (Option Cover)) xs' (xs.map (renameItem some)))
    (less : credits credit xs' < credit Cover b) :
    RightMove (ε := ε) rules stands credit s found b (.split xs') :=
  fun xs here => ⟨0, .unfold (same xs here), by simp only [Move.credit]; omega⟩

omit [Scoped B'] in
/-- The move of the branch of the search that a branch stands for. -/
theorem RightMove.same (natural : (rules found).Natural) {b : B' Cover} {b₀ : B Cover}
    {move : Move B' α ε Cover} (one : ∀ xs, stands Cover b xs → xs = [.inr b₀])
    (matching : move.Matches stands (rules found Cover b₀)) (paid : move.credit credit < s) :
    RightMove rules stands credit s found b move := by
  intro xs here
  obtain rfl := one xs here
  exact ⟨1, .same natural matching, by omega⟩

end Right

/-! ## Rules with a test -/

section Tested

variable {B' B : Type → Type} {α ε : Type}

/-- **A rule with a test.** For the branches that pass its test it says what they do next. -/
abbrev TestedRule (B' : Type → Type) (α ε : Type) :=
  List α → ∀ S : Type, B' S → Option (Move B' α ε S)

/-- The rules are tried one after the other. A branch that passes no test moves by the general
rules. -/
def withTested (tested : List (TestedRule B' α ε)) (general : List α → Rules B' α ε) :
    List α → Rules B' α ε := fun found S b =>
  (tested.findSome? fun rule => rule found S b).getD (general found S b)

/-- What is true of the moves of each rule, and of the general rules, is true of all moves. -/
theorem withTested_all {tested : List (TestedRule B' α ε)} {general : List α → Rules B' α ε}
    {found : List α} {S : Type} {b : B' S} {P : Move B' α ε S → Prop}
    (each : ∀ rule ∈ tested, ∀ move, rule found S b = some move → P move)
    (otherwise : P (general found S b)) : P (withTested tested general found S b) := by
  simp only [withTested]
  cases first : tested.findSome? fun rule => rule found S b with
  | none => exact otherwise
  | some move =>
      obtain ⟨rule, member, applies⟩ := List.exists_of_findSome?_eq_some first
      exact each rule member move applies

variable [Scoped B'] [Scoped B]

/-- **Rules with a test go together as one likes.** Each has to be right by itself, where its test
holds. Then the search in which every branch moves by the first rule that applies to it, and by the
general rules if none does, simulates the given search: from every state whose branches are stood
for, and up to every state. -/
theorem withTested_simulates {tested : List (TestedRule B' α ε)} {general : List α → Rules B' α ε}
    {rules : List α → Rules B α ε} {stands : ∀ S : Type, B' S → List (α ⊕ B S) → Prop}
    {credit : ∀ S : Type, B' S → ℕ} {s : ℕ}
    (renamed : ∀ {S T : Type} (f : S → T) {b : B' S} {xs : List (α ⊕ B S)}, stands S b xs →
      stands T (rename f b) (xs.map (renameItem f)))
    (credit_renamed : ∀ {S T : Type} (f : S → T) (b : B' S),
      credit T (rename f b) = credit S b)
    (each : ∀ rule ∈ tested, ∀ found b move, rule found Cover b = some move →
      RightMove rules stands credit s found b move)
    (otherwise : ∀ found b, RightMove rules stands credit s found b (general found Cover b)) :
    BranchSimulation (withTested tested general) rules stands credit s :=
  .of_right renamed credit_renamed fun found b =>
    withTested_all (P := RightMove rules stands credit s found b)
      (fun rule member move applies => each rule member found b move applies) (otherwise found b)

omit [Scoped B] in
/-- The search with rules uses the names of scopes only as names, if each rule and each test
does. -/
theorem withTested_natural {tested : List (TestedRule B' α ε)} {general : List α → Rules B' α ε}
    {found : List α} (each : ∀ rule ∈ tested, ∀ (S T : Type) (f : S → T) (b : B' S),
      rule found T (rename f b) = (rule found S b).map (Move.rename f))
    (otherwise : (general found).Natural) : (withTested tested general found).Natural := by
  intro S T f b
  have first : (tested.findSome? fun rule => rule found T (rename f b)) =
      (tested.findSome? fun rule => rule found S b).map (Move.rename f) := by
    induction tested with
    | nil => rfl
    | cons rule others ih =>
        have here := each rule (List.mem_cons_self ..) S T f b
        have there := ih fun rule member => each rule (List.mem_cons_of_mem _ member)
        simp only [List.findSome?_cons, here, there]
        cases rule found S b <;> rfl
  simp only [withTested, first, otherwise S T f b]
  cases tested.findSome? fun rule => rule found S b <;> rfl

omit [Scoped B] in
/-- The search with rules can be run on a stack where scopes are heights, if each rule keeps the
scopes of a branch nested. -/
theorem withTested_nesting {tested : List (TestedRule B' α ε)} {general : List α → Rules B' α ε}
    {found : List α} {nested : ℕ → B' Height → Prop}
    (each : ∀ rule ∈ tested, ∀ {j b move}, nested j b → rule found Height b = some move →
      move.Keeps nested j)
    (otherwise : Nesting (general found) nested) :
    Nesting (withTested tested general found) nested where
  below := otherwise.below
  move := by
    intro j b inside
    exact withTested_all (P := fun move => move.Keeps nested j)
      (fun rule member _ applies => each rule member inside applies) (otherwise.move inside)

end Tested

/-! ## Facts that an analysis found -/

section Facts

variable {B' B : Type → Type} {α ε : Type}
  {stands : ∀ S : Type, B' S → List (α ⊕ B S) → Prop} {fact : ∀ {S : Type}, B' S → Prop}

/-- A branch for which the fact fails stands for nothing. -/
def Knowing (stands : ∀ S : Type, B' S → List (α ⊕ B S) → Prop) (fact : ∀ {S : Type}, B' S → Prop)
    (S : Type) (b : B' S) (xs : List (α ⊕ B S)) : Prop := stands S b xs ∧ fact b

theorem Blocks.knowing {S : Type} {xs' : List (α ⊕ B' S)} {xs : List (α ⊕ B S)}
    (blocks : Blocks (stands S) xs' xs) (all : ∀ b, .inr b ∈ xs' → fact b) :
    Blocks (Knowing stands fact S) xs' xs := by
  induction blocks with
  | nil => exact .nil
  | answer _ ih => exact .answer (ih fun b member => all b (List.mem_cons_of_mem _ member))
  | branch here _ ih =>
      exact .branch ⟨here, all _ (List.mem_cons_self ..)⟩
        (ih fun b member => all b (List.mem_cons_of_mem _ member))

theorem Move.Matches.knowing {S : Type} {move : Move B' α ε S} {move' : Move B α ε S}
    (matching : move.Matches stands move') (all : move.All fact) :
    move.Matches (Knowing stands fact) move' := by
  cases matching with
  | answer a => exact .answer a
  | raise e => exact .raise e
  | next here => exact .next ⟨here, all⟩
  | split blocks => exact .split (blocks.knowing all)
  | fork first second => exact .fork ⟨first, all.1⟩ ⟨second, all.2⟩
  | commit here => exact .commit ⟨here, all⟩

variable [Scoped B'] [Scoped B]

omit [Scoped B'] in
theorem Move.Follows.knowing {rules : List α → Rules B α ε} {found : List α}
    {move : Move B' α ε Cover} {xs : List (α ⊕ B Cover)} {c : ℕ}
    (follows : move.Follows stands rules found xs c) (all : move.All fact) :
    move.Follows (Knowing stands fact) rules found xs c := by
  cases follows with
  | rewrite here => exact .rewrite ⟨here, all⟩
  | unfold blocks => exact .unfold (blocks.knowing all)
  | steps matching amounts => exact .steps (matching.knowing all) amounts

/-- **What an analysis claims of the branches needs one look at each step.** If every move keeps the
fact, then moves have to be right only for branches for which it holds. Nothing is asked of the
analysis itself. -/
theorem BranchSimulation.with_facts {fast : List α → Rules B' α ε} {rules : List α → Rules B α ε}
    {credit : ∀ S : Type, B' S → ℕ} {s : ℕ}
    (renamed : ∀ {S T : Type} (f : S → T) {b : B' S} {xs : List (α ⊕ B S)}, stands S b xs →
      stands T (rename f b) (xs.map (renameItem f)))
    (credit_renamed : ∀ {S T : Type} (f : S → T) (b : B' S),
      credit T (rename f b) = credit S b)
    (fact_renamed : ∀ {S T : Type} (f : S → T) (b : B' S), fact b → fact (rename f b))
    (kept : ∀ found (b : B' Cover), fact b → (fast found Cover b).All fact)
    (right : ∀ found b, fact b → RightMove rules stands credit s found b (fast found Cover b)) :
    BranchSimulation fast rules (Knowing stands fact) credit s where
  renamed f _ _ here := ⟨renamed f here.1, fact_renamed f _ here.2⟩
  credit_renamed := credit_renamed
  move found b xs here := by
    obtain ⟨c, follows, paid⟩ := right found b here.2 xs here.1
    exact ⟨c, follows.knowing (kept found b here.2), paid⟩

end Facts

/-! ## Branches that are written differently -/

section Read

variable {B'' B' B : Type → Type} [Scoped B''] [Scoped B'] {α ε : Type}
  {stands : ∀ S : Type, B' S → List (α ⊕ B S) → Prop}
  {stands' : ∀ S : Type, B'' S → List (α ⊕ B S) → Prop} (r : Reading B' B'')

theorem Blocks.read {S : Type}
    (same : ∀ {b : B' S} {xs : List (α ⊕ B S)}, stands S b xs → stands' S (r.read b) xs)
    {xs' : List (α ⊕ B' S)} {xs : List (α ⊕ B S)} (blocks : Blocks (stands S) xs' xs) :
    Blocks (stands' S) (xs'.map (r.item id)) xs := by
  induction blocks with
  | nil => exact .nil
  | answer _ ih => exact .answer ih
  | branch here _ ih => exact .branch (same here) ih

theorem Move.Matches.read
    (same : ∀ {S : Type} {b : B' S} {xs : List (α ⊕ B S)}, stands S b xs → stands' S (r.read b) xs)
    {S : Type} {move : Move B' α ε S} {move' : Move B α ε S}
    (matching : move.Matches stands move') : (move.map r id).Matches stands' move' := by
  cases matching with
  | answer a => exact .answer a
  | raise e => exact .raise e
  | next here => exact .next (same here)
  | split blocks => exact .split (blocks.read r same)
  | fork first second => exact .fork (same first) (same second)
  | commit here => exact .commit (same here)

theorem Move.Follows.read [Scoped B]
    (same : ∀ {S : Type} {b : B' S} {xs : List (α ⊕ B S)}, stands S b xs → stands' S (r.read b) xs)
    {rules : List α → Rules B α ε} {found : List α} {move : Move B' α ε Cover}
    {xs : List (α ⊕ B Cover)} {c : ℕ} (follows : move.Follows stands rules found xs c) :
    (move.map r id).Follows stands' rules found xs c := by
  cases follows with
  | rewrite here => exact .rewrite (same here)
  | unfold blocks => exact .unfold (blocks.read r same)
  | steps matching amounts => exact .steps (matching.read r same) amounts

theorem credit_read {credit : ∀ S : Type, B' S → ℕ} {credit' : ∀ S : Type, B'' S → ℕ}
    (same : ∀ {S : Type} (b : B' S), credit' S (r.read b) = credit S b) {S : Type}
    (move : Move B' α ε S) : (move.map r id).credit credit' = move.credit credit := by
  cases move with
  | answer a => rfl
  | raise e => rfl
  | next b => exact same b
  | commit s b => exact same b
  | fork b₁ b₂ => exact congrArg₂ (· + ·) (same b₁) (same b₂)
  | split xs =>
      simp only [Move.map, Move.credit, credits, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
      cases x with
      | inl a => rfl
      | inr b => exact same b

/-- **A move that is right in one form is right in another** that says the same differently. -/
theorem RightMove.read [Scoped B] {rules : List α → Rules B α ε} {credit : ∀ S : Type, B' S → ℕ}
    {credit' : ∀ S : Type, B'' S → ℕ} {s : ℕ} {found : List α}
    (same : ∀ {S : Type} {b : B' S} {xs : List (α ⊕ B S)}, stands' S (r.read b) xs ↔ stands S b xs)
    (sameCredit : ∀ {S : Type} (b : B' S), credit' S (r.read b) = credit S b) {b : B' Cover}
    {move : Move B' α ε Cover} (right : RightMove rules stands credit s found b move) :
    RightMove rules stands' credit' s found (r.read b) (move.map r id) := by
  intro xs here
  obtain ⟨c, follows, paid⟩ := right xs (same.mp here)
  refine ⟨c, follows.read r fun there => same.mpr there, ?_⟩
  rw [credit_read r sameCredit, sameCredit]
  exact paid

/-- To change the names and to write a move differently commute. -/
theorem Move.map_rename {α' : Type} (f : α → α') {S T : Type} (g : S → T) (move : Move B' α ε S) :
    (move.rename g).map r f = (move.map r f).rename g := by
  cases move with
  | answer a => rfl
  | raise e => rfl
  | next b => exact congrArg Move.next (r.rename_read g b).symm
  | commit s b => exact congrArg (Move.commit (g s)) (r.rename_read g b).symm
  | fork b₁ b₂ =>
      exact congrArg₂ Move.fork (r.rename_read (Inside.map g) b₁).symm (r.rename_read g b₂).symm
  | split xs =>
      simp only [Move.map, Move.rename, List.map_map, Move.split.injEq]
      exact List.map_congr_left fun x _ => (r.rename_item f (Option.map g) x).symm

theorem Move.Keeps.read {nested : ℕ → B' Height → Prop} {nested' : ℕ → B'' Height → Prop}
    (same : ∀ {j : ℕ} {b : B' Height}, nested j b → nested' j (r.read b)) {j : ℕ}
    {move : Move B' α ε Height} (keeps : move.Keeps nested j) :
    (move.map r id).Keeps nested' j := by
  cases move with
  | answer a => exact keeps
  | raise e => exact keeps
  | next b => exact same keeps
  | commit s b => exact same keeps
  | fork b₁ b₂ =>
      refine ⟨?_, same keeps.2⟩
      have first := same keeps.1
      rwa [← r.rename_read] at first
  | split xs =>
      intro b member later
      obtain ⟨x, inside, shape⟩ := List.mem_map.mp member
      cases x with
      | inl a => simp at shape
      | inr b' =>
          rw [← Sum.inr.inj shape, r.rename_read]
          exact same (keeps b' inside later)

end Read

/-- **Reading each answer when it is found, and reading them all at the end, are the same.** Of the
answers found the rules may only know what the reading shows. -/
theorem search_simulates_read {B B' : Type → Type} [Scoped B] [Scoped B'] {α α' ε : Type}
    (r : Reading B B') (f : α → α') {rules : List α → Rules B α ε}
    {rules' : List α' → Rules B' α' ε}
    (same : ∀ found (b : B Cover),
      rules' (found.map f) Cover (r.read b) = (rules found Cover b).map r f) :
    Simulates ((searchMachine rules).watch fun shown => (shown.1.map f, shown.2))
      (searchMachine rules') 1 fun _ v w => v.map r f = w where
  seen := by
    rintro k v _ rfl
    rfl
  next := by
    rintro k ⟨found, waiting, raised⟩ _ v' rfl one
    rcases waiting with _ | ⟨x, rest⟩
    · simp [Machine.watch, searchMachine] at one
    · have moved : viewStep rules ⟨found, x :: rest, raised⟩ = v' := by
        simpa [Machine.watch, searchMachine] using one
      subst moved
      refine ⟨1, _, k, by rw [Machine.run_one]; rfl, ?_, by omega⟩
      cases x with
      | inl a => simp [viewStep, Seen.map]
      | inr b =>
          change (Seen.act found raised rest (rules found Cover b)).map r f =
            Seen.act (found.map f) raised (rest.map (r.item f))
              (rules' (found.map f) Cover (r.read b))
          rw [same, act_map]
  stop := by
    rintro k ⟨found, waiting, raised⟩ _ rfl stopped
    refine ⟨0, _, rfl, ?_, rfl⟩
    rcases waiting with _ | ⟨x, rest⟩
    · rfl
    · simp [Machine.watch, searchMachine] at stopped

/-! ## The search itself is a form -/

section Itself

variable {B : Type → Type} [Scoped B] {α ε : Type}

/-- A branch of the search stands for itself. -/
def Itself (S : Type) (b : B S) (xs : List (α ⊕ B S)) : Prop := xs = [.inr b]

theorem itself_renamed {S T : Type} (f : S → T) {b : B S} {xs : List (α ⊕ B S)}
    (here : Itself S b xs) : Itself T (rename f b) (xs.map (renameItem f)) := by
  rw [show xs = [.inr b] from here]
  rfl

omit [Scoped B] in
theorem matches_itself {S : Type} (move : Move B α ε S) : move.Matches Itself move := by
  have blocks : ∀ {T : Type} (xs : List (α ⊕ B T)), Blocks (Itself T) xs xs := by
    intro T xs
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
        cases x with
        | inl a => exact .answer ih
        | inr b => exact .branch (zs := [.inr b]) rfl ih
  cases move with
  | answer a => exact .answer a
  | raise e => exact .raise e
  | next b => exact .next rfl
  | split xs => exact .split (blocks xs)
  | fork b₁ b₂ => exact .fork rfl rfl
  | commit s b => exact .commit rfl

omit [Scoped B] in
/-- A form without credit pays nothing for its moves. -/
theorem credit_zero {S : Type} (move : Move B α ε S) : move.credit (fun _ _ => 0) = 0 := by
  cases move with
  | split xs =>
      simp only [Move.credit, credits]
      induction xs with
      | nil => rfl
      | cons x xs _ => cases x <;> simp
  | _ => rfl

/-- **The moves of the search are right for its branches**, and need no test. -/
theorem RightMove.itself {rules : List α → Rules B α ε} {found : List α}
    (natural : (rules found).Natural) {s : ℕ} (positive : 0 < s) (b : B Cover) :
    RightMove rules Itself (fun _ _ => 0) s found b (rules found Cover b) :=
  .same natural (fun _ here => here) (matches_itself _) (by rw [credit_zero]; exact positive)

end Itself

/-! ## Two forms side by side -/

/-- A branch in one of two forms. -/
def EitherForm (B₁ B₂ : Type → Type) (S : Type) : Type := B₁ S ⊕ B₂ S

section Either

variable {B₁ B₂ B : Type → Type} [Scoped B₁] [Scoped B₂] {α ε : Type}

instance : Scoped (EitherForm B₁ B₂) where
  rename f := Sum.map (rename f) (rename f)
  Mentions b s := match b with
    | .inl b => Mentions b s
    | .inr b => Mentions b s
  rename_id b :=
    match b with
    | .inl b => congrArg Sum.inl (Scoped.rename_id b)
    | .inr b => congrArg Sum.inr (Scoped.rename_id b)
  rename_rename g f b :=
    match b with
    | .inl b => congrArg Sum.inl (Scoped.rename_rename g f b)
    | .inr b => congrArg Sum.inr (Scoped.rename_rename g f b)
  mentions_rename {_ _ _ b _} mentioned := by
    cases b with
    | inl b => exact Scoped.mentions_rename (b := b) mentioned
    | inr b => exact Scoped.mentions_rename (b := b) mentioned
  restrict b P inside := by
    cases b with
    | inl b =>
        obtain ⟨b', same⟩ := Scoped.restrict b P inside
        exact ⟨.inl b', congrArg Sum.inl same⟩
    | inr b =>
        obtain ⟨b', same⟩ := Scoped.restrict b P inside
        exact ⟨.inr b', congrArg Sum.inr same⟩

/-- A branch in the first form. -/
def firstForm : Reading B₁ (EitherForm B₁ B₂) := ⟨Sum.inl, fun _ _ => rfl⟩

/-- A branch in the second form. -/
def secondForm : Reading B₂ (EitherForm B₁ B₂) := ⟨Sum.inr, fun _ _ => rfl⟩

variable [Scoped B] {rules : List α → Rules B α ε}
  {stands₁ : ∀ S : Type, B₁ S → List (α ⊕ B S) → Prop}
  {stands₂ : ∀ S : Type, B₂ S → List (α ⊕ B S) → Prop} {credit₁ : ∀ S : Type, B₁ S → ℕ}
  {credit₂ : ∀ S : Type, B₂ S → ℕ} {s : ℕ} {found : List α}

theorem either_renamed
    (renamed₁ : ∀ {S T : Type} (f : S → T) {b : B₁ S} {xs : List (α ⊕ B S)}, stands₁ S b xs →
      stands₁ T (rename f b) (xs.map (renameItem f)))
    (renamed₂ : ∀ {S T : Type} (f : S → T) {b : B₂ S} {xs : List (α ⊕ B S)}, stands₂ S b xs →
      stands₂ T (rename f b) (xs.map (renameItem f))) {S T : Type} (f : S → T)
    {b : EitherForm B₁ B₂ S} {xs : List (α ⊕ B S)} (here : Sum.elim (stands₁ S) (stands₂ S) b xs) :
    Sum.elim (stands₁ T) (stands₂ T) (rename (B := EitherForm B₁ B₂) f b)
      (xs.map (renameItem f)) := by
  rcases b with b | b
  · exact renamed₁ f here
  · exact renamed₂ f here

theorem either_credit_renamed
    (renamed₁ : ∀ {S T : Type} (f : S → T) (b : B₁ S), credit₁ T (rename f b) = credit₁ S b)
    (renamed₂ : ∀ {S T : Type} (f : S → T) (b : B₂ S), credit₂ T (rename f b) = credit₂ S b)
    {S T : Type} (f : S → T) (b : EitherForm B₁ B₂ S) :
    Sum.elim (credit₁ T) (credit₂ T) (rename (B := EitherForm B₁ B₂) f b) =
      Sum.elim (credit₁ S) (credit₂ S) b := by
  rcases b with b | b
  · exact renamed₁ f b
  · exact renamed₂ f b

/-- **What is right in a form stays right when another form is added.** Nothing has to be known
about how the two fit together. -/
theorem RightMove.first {b : B₁ Cover} {move : Move B₁ α ε Cover}
    (right : RightMove rules stands₁ credit₁ s found b move) :
    RightMove (B' := EitherForm B₁ B₂) rules (fun S => Sum.elim (stands₁ S) (stands₂ S))
      (fun S => Sum.elim (credit₁ S) (credit₂ S)) s found (.inl b) (move.map firstForm id) :=
  RightMove.read firstForm Iff.rfl (fun _ => rfl) right

theorem RightMove.second {b : B₂ Cover} {move : Move B₂ α ε Cover}
    (right : RightMove rules stands₂ credit₂ s found b move) :
    RightMove (B' := EitherForm B₁ B₂) rules (fun S => Sum.elim (stands₁ S) (stands₂ S))
      (fun S => Sum.elim (credit₁ S) (credit₂ S)) s found (.inr b) (move.map secondForm id) :=
  RightMove.read secondForm Iff.rfl (fun _ => rfl) right

/-- **Going back to the search is always right**: a branch that stands for one branch of the search
may move as that one does, and goes on as a branch of the search. -/
theorem RightMove.leave (natural : (rules found).Natural) (positive : 0 < s) {b : B₁ Cover}
    {b₀ : B Cover} (one : ∀ xs, stands₁ Cover b xs → xs = [.inr b₀]) :
    RightMove (B' := EitherForm B₁ B) rules (fun S => Sum.elim (stands₁ S) (Itself S))
      (fun S => Sum.elim (credit₁ S) fun _ => 0) s found (.inl b)
      ((rules found Cover b₀).map secondForm id) := by
  have there := RightMove.second (stands₁ := stands₁) (credit₁ := credit₁)
    (RightMove.itself natural positive b₀)
  have same : ∀ xs, Sum.elim (stands₁ Cover) (Itself Cover) (.inl b) xs →
      Sum.elim (stands₁ Cover) (Itself Cover) (.inr b₀) xs := fun xs here => one xs here
  exact there.rewritten same (Nat.zero_le _)

end Either

/-! ## Axioms -/

#print axioms BranchSimulation.of_right
#print axioms withTested_simulates
#print axioms withTested_natural
#print axioms withTested_nesting
#print axioms BranchSimulation.with_facts
#print axioms RightMove.read
#print axioms RightMove.itself
#print axioms RightMove.leave
#print axioms search_simulates_read

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment
