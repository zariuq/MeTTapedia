module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamedSpacesReachWrite

/-!
# Knowing where to listen and having authority to publish

Resolve each produce port at the firing's own problem, with all the
equations of this selection. This supports indirect destinations. A
static certificate suffices for literal destinations. The listener may
still read or receive according to the original reach semantics.

Only a holder of publication authority can delegate it. A delivered
occurrence has an origin in an actual firing of the named-space step,
with an ordered chain of grants from the owner preceding that firing.
Preloaded rows remain a separate case. This is a symbolic theorem about
capabilities. Identifying a machine with an actor lies outside it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamedSpaces.Publication

open MeTTaCalculus.OccurrenceCommits (mem_fire)

universe uT uS uN uO uI
variable {T : Type uT} {S : Type uS} {N : Type uN} {O : Type uO} {I : Type uI}
  {A : SubstitutionAction T S} {sts : SpaceTerms A N} [DecidableEq N] [DecidableEq O]
  {ns : NameSwap sts} {space payload : O → T} {r : LocatedRule T}
  {C D : Configuration T O} {sel : Selection O} {K : Set T} {W : Set N}

/-- Speaking requires a right at each output destination even when the
actor already has all the terms of the rule. -/
structure Admits (ns : NameSwap sts) (K : Set T) (W : Set N) (space payload : O → T)
    (r : LocatedRule T) (C : Configuration T O) (sel : Selection O) : Prop where
  read : ReachAdmits ns K space payload r C sel
  rights : ∀ port ∈ r.produce, ∃ n ∈ W,
    ResolvesTo sts (sel.problem (located sts space payload) (r.toRule sts) C) port.1 n

theorem literal (ok : ReachAdmits ns K space payload r C sel)
    (typed : ∀ port ∈ r.produce, ∃ n ∈ W, port.1 = sts.name n) :
    Admits ns K W space payload r C sel := by
  refine ⟨ok, ?_⟩
  intro port member
  obtain ⟨n, allowed, eq⟩ := typed port member
  exact ⟨n, allowed, by rw [eq]; exact resolvesTo_name _ _⟩

theorem listens (none : r.produce = []) :
    Admits ns K W space payload r C sel ↔ ReachAdmits ns K space payload r C sel :=
  ⟨Admits.read, fun h => literal h fun _ hit => (List.not_mem_nil (none ▸ hit)).elim⟩

theorem Admits.made (ok : Admits ns K W space payload r C sel) {o : O} {n : N}
    (made : o ∈ sel.made)
    (atName : ResolvesTo sts (sel.result (located sts space payload) (r.toRule sts) C).equations
      (space o) n) : n ∈ W := by
  obtain ⟨port, hit, eq, _⟩ := made_port ok.read.valid made
  obtain ⟨k, right, resolved⟩ := ok.rights port hit
  rw [eq] at resolved
  exact ResolvesTo.unique ok.read.valid.consistent resolved atName ▸ right

/-- An actor lacking the write right can make no new occurrence there.
Any surviving occurrence was there before, at the same resolved address. -/
theorem read_only_confinement (ok : Admits ns K W space payload r C sel)
    (locatedBefore : WellLocated sts space C) {n : N} (denied : n ∉ W)
    {o : O} (after : o ∈ (sel.result (located sts space payload) (r.toRule sts) C).present)
    (atName : ResolvesTo sts (sel.result (located sts space payload) (r.toRule sts) C).equations
      (space o) n) :
    o ∉ sel.made ∧ o ∈ C.present ∧ ResolvesTo sts C.equations (space o) n := by
  have absent : o ∉ sel.made := fun h => denied (ok.made h atName)
  refine ⟨absent, ?_⟩
  rcases mem_fire.mp after with old | new
  · obtain ⟨m, hm⟩ := locatedBefore o old.1
    have same := ResolvesTo.unique ok.read.valid.consistent
      (ResolvesTo.of_refines ok.read.valid.refines hm) atName
    exact ⟨old.1, same ▸ hm⟩
  · exact (absent (List.mem_toFinset.mp new)).elim

/-- History is chronological. Delegation changes rights, a rule firing
changes the configuration. -/
inductive Event (I : Type uI) (N : Type uN) (O : Type uO)
  | grant (sender receiver : I) (name : N)
  | fire (who : I) (selection : Selection O)

def give (rights : I → Set N) (receiver : I) (n : N) : I → Set N :=
  fun i => {k | k ∈ rights i ∨ i = receiver ∧ k = n}

def initial (owner : N → I) : I → Set N := fun i => {n | i = owner n}

/-- Delegation requires an existing right. The available data terms
can change arbitrarily between firings, including by disclosure. -/
inductive Run (ns : NameSwap sts) (space payload : O → T) (owner : N → I)
    (start : Configuration T O) :
    List (Event I N O) → (I → Set N) → Configuration T O → Prop
  | start : Run ns space payload owner start [] (initial owner) start
  | grant {history rights C sender receiver n} :
      Run ns space payload owner start history rights C → n ∈ rights sender →
      Run ns space payload owner start (history ++ [.grant sender receiver n])
        (give rights receiver n) C
  | fire {history rights C who K r sel} :
      Run ns space payload owner start history rights C →
      Admits ns K (rights who) space payload r C sel →
      Run ns space payload owner start (history ++ [.fire who sel]) rights
        (sel.result (located sts space payload) (r.toRule sts) C)

/-- A chain of grants along a subsequence of the prefix. -/
inductive Chain (owner : N → I) (n : N) : List (Event I N O) → I → Prop
  | owner : Chain owner n [] (owner n)
  | keep {history i e} : Chain owner n history i → Chain owner n (history ++ [e]) i
  | pass {history i j} : Chain owner n history i → Chain owner n (history ++ [.grant i j n]) j

variable {owner : N → I} {start : Configuration T O} {history : List (Event I N O)}
  {rights : I → Set N} {i : I} {n : N}

theorem Run.delegated (run : Run ns space payload owner start history rights C)
    (has : n ∈ rights i) : Chain owner n history i := by
  induction run generalizing i n with
  | start =>
    have eq : i = owner n := has
    subst i
    exact .owner
  | grant _ permission ih =>
    rcases has with previous | ⟨rfl, rfl⟩
    · exact .keep (ih previous)
    · exact .pass (ih permission)
  | fire _ _ ih => exact .keep (ih has)

theorem Run.wellLocated (run : Run ns space payload owner start history rights C)
    (locatedStart : WellLocated sts space start) : WellLocated sts space C := by
  induction run with
  | start => exact locatedStart
  | grant _ _ ih => exact ih
  | @fire _ _ C who K r sel _ ok ih =>
    have step : ReachStep ns K space payload r C
        (sel.result (located sts space payload) (r.toRule sts) C) := ⟨sel, ok.read, rfl⟩
    exact step.wellLocated ih

omit [DecidableEq N] [DecidableEq O] in
theorem Chain.only_owner (path : Chain owner n history i)
    (alone : ∀ j k, Event.grant j k n ∉ history) : i = owner n := by
  induction path with
  | owner => rfl
  | keep _ ih => exact ih (fun j k h => alone j k (List.mem_append_left _ h))
  | pass _ => exact (alone _ _ (List.mem_append_right _ List.mem_cons_self)).elim

/-- The creating firing was already authorized at its own prefix,
and the occurrence has never been removed since. -/
def Origin (owner : N → I) (n : N) (o : O) (history : List (Event I N O)) : Prop :=
  ∃ before after who sel, history = before ++ .fire who sel :: after ∧ o ∈ sel.made ∧
    Chain owner n before who ∧ ∀ i pick, Event.fire i pick ∈ after → o ∉ pick.taken

omit [DecidableEq N] [DecidableEq O] in
theorem Origin.later {o : O} {e : Event I N O} (origin : Origin owner n o history)
    (kept : ∀ i pick, e = .fire i pick → o ∉ pick.taken) :
    Origin owner n o (history ++ [e]) := by
  obtain ⟨before, after, who, sel, rfl, made, grant, survives⟩ := origin
  refine ⟨before, after ++ [e], who, sel, by simp, made, grant, ?_⟩
  intro i pick h
  rcases List.mem_append.mp h with old | here
  · exact survives _ _ old
  · exact kept _ _ (List.mem_singleton.mp here).symm

/-- Attribution at a protected address. An initial row is not
retrospectively authenticated by the later controls. -/
theorem Run.attribution (run : Run ns space payload owner start history rights C)
    (locatedStart : WellLocated sts space start) {o : O} (present : o ∈ C.present)
    (atName : ResolvesTo sts C.equations (space o) n) :
    (o ∈ start.present ∧ ResolvesTo sts start.equations (space o) n) ∨ Origin owner n o history := by
  induction run with
  | start => exact Or.inl ⟨present,atName⟩
  | grant _ _ ih =>
    exact (ih present atName).imp_right fun h => h.later (fun _ _ contradiction => nomatch contradiction)
  | @fire events _ old who K r sel run ok ih =>
    rcases mem_fire.mp present with kept | born
    · obtain ⟨m, hm⟩ := run.wellLocated locatedStart o kept.1
      have eq := ResolvesTo.unique ok.read.valid.consistent
        (ResolvesTo.of_refines ok.read.valid.refines hm) atName
      apply (ih kept.1 (eq ▸ hm)).imp_right
      intro h
      apply h.later
      rintro _ _ equality
      cases equality
      exact fun taken => kept.2 (List.mem_toFinset.mpr taken)
    · have made : o ∈ sel.made := List.mem_toFinset.mp born
      exact Or.inr ⟨events, [], who, sel, rfl, made, run.delegated (ok.made made atName),
        fun _ _ h => (List.not_mem_nil h).elim⟩

theorem Run.only_owner_speaks (run : Run ns space payload owner start history rights C)
    (locatedStart : WellLocated sts space start)
    (empty : ∀ o ∈ start.present, ¬ ResolvesTo sts start.equations (space o) n)
    (alone : ∀ j k, Event.grant j k n ∉ history)
    {o : O} (present : o ∈ C.present) (atName : ResolvesTo sts C.equations (space o) n) :
    ∃ before after sel, history = before ++ .fire (owner n) sel :: after ∧ o ∈ sel.made ∧
      ∀ i pick, Event.fire i pick ∈ after → o ∉ pick.taken := by
  rcases run.attribution locatedStart present atName with old | origin
  · exact (empty o old.1 old.2).elim
  obtain ⟨before, after, who, sel, rfl, made, path, survives⟩ := origin
  have eq := path.only_owner (fun j k h => alone j k (List.mem_append_left _ h))
  subst who
  exact ⟨before, after, sel, rfl, made, survives⟩

#print axioms read_only_confinement
#print axioms Run.delegated
#print axioms Run.attribution
#print axioms Run.only_owner_speaks


namespace Controls

open NamedSpaces.Controls WriteControls

/-- This actor knows the ledger's address and can read its entry. -/
theorem listener_reads :
    Admits names Set.univ (∅ : Set ℕ) paySpace payPayload searchAny payWorld readLedgerSel :=
  (listens rfl).mpr (full_search_reads_ledger.mono (Set.subset_univ _))

/-- The same fully informed actor can publish without directional
rights under the original reach rule. Read-only authority forbids that
publication independently of reach. -/
theorem listener_cannot_publish :
    ReachAdmits names Set.univ paySpace payPayload settle payWorld settleSel ∧
    ¬ Admits names Set.univ (∅ : Set ℕ) paySpace payPayload settle payWorld settleSel := by
  refine ⟨settle_admits.full.mono (Set.subset_univ _), ?_⟩
  intro ok
  exact ok.made (o := 3) (n := 5) (by decide) (resolvesTo_name _ 5)

/-- The owner of space 5 can authorize the owner of space 1 to publish
the receipt. Each right is needed by one of the two produce ports. -/
def owns (n : ℕ) : Bool := n == 5
def forwarded := give (initial owns) false 5

theorem delegated_receipt :
    Run names paySpace payPayload owns payWorld
      [.grant true false 5, .fire false settleSel] forwarded settledWorld := by
  have auth : Admits names Set.univ (forwarded false) paySpace payPayload settle payWorld settleSel := by
    refine literal listener_cannot_publish.1 ?_
    intro p member
    simp only [settle, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact ⟨1, Or.inl rfl, rfl⟩
    · exact ⟨5, Or.inr ⟨rfl, rfl⟩, rfl⟩
  exact Run.fire (Run.grant (sender := true) (receiver := false) (n := 5) Run.start rfl) auth

theorem receipt_origin :
    Origin owns 5 3 [.grant true false 5, .fire false settleSel] := by
  have present : 3 ∈ settledWorld.present := by rw [settledWorld_present]; decide
  exact (delegated_receipt.attribution payWorld_wellLocated present
    (n := 5) (resolvesTo_name _ 5)).resolve_left fun h => (by decide : 3 ∉ payWorld.present) h.1

theorem no_self_grant :
    ¬ Run names paySpace payPayload owns payWorld [.grant false false 5] forwarded payWorld := by
  intro run
  have path : Chain owns 5 [.grant false false 5] false :=
    run.delegated (i := false) (n := 5) (Or.inr ⟨rfl, rfl⟩)
  have impossible : ∀ (events : List (Event Bool ℕ ℕ)) (i : Bool),
      Chain owns 5 events i →
      (∀ j, Event.grant true j 5 ∉ events) → i = true := by
    intro events i h
    induction h with
    | owner => exact fun _ => rfl
    | keep _ ih => exact fun no => ih fun j h => no j (List.mem_append_left _ h)
    | @pass history i j _ ih =>
      intro no
      have eq := ih (fun j h => no j (List.mem_append_left _ h))
      subst i
      exact (no j (List.mem_append_right _ List.mem_cons_self)).elim
  exact Bool.false_ne_true (impossible _ _ path (by simp))

#print axioms listener_reads
#print axioms listener_cannot_publish
#print axioms receipt_origin
#print axioms no_self_grant

end Controls

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamedSpaces.Publication
