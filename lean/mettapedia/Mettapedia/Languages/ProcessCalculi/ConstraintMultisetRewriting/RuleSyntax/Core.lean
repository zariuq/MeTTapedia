module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Universality

/-!
# A one-match step of constraint multiset rewriting, as rule syntax

Over a frame action (`Interface.Frames`) with its extensions, this module defines one step of
constraint multiset rewriting whose admission is computed from syntax. Its choices:

* the store is a bag of occurrences;
* a firing is one match: one rule occurrence, one opening, one selection;
* a firing's guards are asked at every solution of its information, which includes its own tells;
* the program is a fixed bag of rule occurrences beside the store;
* there is one store of knowledge.

Each choice is one option among others studied beside it: bags of matches in `JointFirings`,
rules held by the state in `RuleOccurrences`, knowledge located at worlds in `Worlds`, guards asked
before the tells in `TellDependentGuards`. The metagraph rule language in `RuleSyntax.Metagraph.RuleDomains` reuses this firing on a declared
domain of addresses. Its `roots_exact` proves that selecting whole occurrences retains this step.

## Syntax

* **Extensions** (`Extensions`): how a firing may extend a frame by fresh unknowns. Each extension
  of a frame `a` reaches a frame and comes with the weakening from `a`. At one frame the only
  extension is the identity (`Extensions.identity`); at declaration families it adds names; at
  dependent telescopes it adds helpers.
* **A rule** (`Rule`) has its own frame of schematic unknowns and, at that frame, take patterns,
  read patterns, told equations, checks (equation guards, predicate queries and count aggregates:
  the tree's `Check`), produced atoms, and collect patterns. The body is the tree's `RuleInstance` at the rule's own
  frame.
* **A program** (`Program`) is a bag of rule occurrences: a type of sites and the rule at each site.
  Two sites may hold one rule. A rule occurs in a program when some site holds it (`r ∈ P`); the
  rules that occur are its support (`Program.support`). A set of rules is the bag with one site per
  member (`Program.ofSet`), a list the bag with one site per entry (`Program.ofList`). Bags are
  written `∅`, `{r}`, `insert r P` and `P + Q`.
* **A state** (`State`) is a frame, its knowledge, the present occurrences, and their labels, terms at
  the frame.
* **A firing** of a program at a frame (`Firing`) is a rule with one of its occurrences in the
  program (the site it uses), an extension of the frame, an **opening** of the rule's unknowns into
  the extended frame, a selection of occurrences (taken, read, made), and for each collect pattern the
  set of occurrences it claims to see.

## What is derived

From these alone (`Firing.opened`, `Firing.information`, `Firing.Fresh`, `Firing.Shapes`,
`Firing.Holds`, `Firing.Admits`, `Firing.result`):

* the **opened rule**: the rule's body along the opening;
* the **information**: the knowledge carried along the extension, the equations of each opened take
  and read pattern with the label of its selected occurrence read at the extended frame, and the opened tells;
* **freshness** of the opening: any instantiation of the state's frame and any instantiation of the
  rule's unknowns are realized together, on the terms the state mentions and the terms of the rule.
  At one frame, on first-order terms, an opening that renames the rule's unknown apart from the
  state's is fresh (`Examples.answer_fresh`) and one that captures the state's unknown is not
  (`Examples.capture_not_fresh`); at declaration frames the canonical opening is fresh at every state,
  by the coproduct property (`Contextual.canonical_fresh`);
* the **shapes**: freshness, distinct takes and made identities, one selected occurrence per pattern, one produced atom per
  made identity, one seen set per collect pattern;
* the **guard predicate** at a solution: every opened check holds there, predicate queries and counts read
  through the solution, and each collect pattern sees exactly its claimed occurrences;
* **admission**: the shapes, the enabling of the selection, solvability of the information, and the
  guard predicate at every solution of the information;
* the **result**: the extended frame, the information as knowledge, the fired occurrences, and made
  identities labelled by the opened produced atoms.

`step X O E P` is then an `Interface.Step.Standard` whose admission is this derived predicate
(`admits_iff`); it is supplied by no field. Takes and reads constrain (`take_solved`, `read_solved`),
and the result carries the opened produced atoms (`result_label_made`, `result_label_other`).

## A firing depends on its site only through the site's rule

Admission and result read the rule, never the occurrence. So a firing moves to any occurrence of its
rule in any program (`Firing.relocate`), keeping its admission and its result (`admits_relocate`,
`result_relocate`): to the program `{f.rule}` with one site (`Firing.single`), to either side of a sum
(`Firing.inl`, `Firing.inr`), and to the bag of the support (`Firing.toSupport`). Hence the transition
relation of a program is that of its support (`transition_iff_of_support`, `transition_ofSet_support`), the
union over its rules of their one-site relations (`transition_iff_exists_mem`). How the firings of a
program count per occurrence is `RuleSyntax.AnswerCounts`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax

open Interface (Frames)
open MeTTaCalculus.OccurrenceCommits (Enabled fire)

universe uO uT uH uE uOcc uSite uQ

variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}

/-! ## Syntax -/

/-- **How a firing may extend a frame**: the extensions of each frame, each with the frame it reaches
and the weakening into it. -/
structure Extensions (Hom : Obj → Obj → Type uH) where
  Ext : Obj → Type uE
  target : {a : Obj} → Ext a → Obj
  weaken : {a : Obj} → (x : Ext a) → Hom a (target x)

/-- The extensions that add nothing: a firing moves along the identity. -/
def Extensions.identity (X : Frames Tm Hom) : Extensions.{uO, uH, uE} Hom where
  Ext _ := PUnit
  target {a} _ := a
  weaken {a} _ := X.id a

/-- **A rule**: its own frame of schematic unknowns, and at that frame its take and read patterns,
told equations, checks (guards, predicate queries and count aggregates), produced atoms (the tree's
`RuleInstance`),
and its collect patterns. -/
structure Rule (Tm : Obj → Type uT) where
  locals : Obj
  body : RuleInstance (Tm locals)
  collect : List (Tm locals)

/-- **A program** is a bag of rule occurrences: a type of sites, and the rule at each site. Two sites
may hold one rule; each is its own occurrence, and a firing names the site it uses. -/
structure Program (Tm : Obj → Type uT) where
  /-- The sites: one per rule occurrence. -/
  Site : Type uSite
  /-- The rule at each site. -/
  rule : Site → Rule Tm

namespace Program

/-- A rule **occurs** in a program when some site holds it. -/
instance : Membership (Rule Tm) (Program.{uO, uT, uSite} Tm) :=
  ⟨fun P r => ∃ i, P.rule i = r⟩

/-- **The empty bag**: no site. Its sites live in the universe of the rules, as those of
`Program.ofSet` do, so bags written out are never universe-polymorphic. -/
instance : EmptyCollection (Program.{uO, uT, max uO uT} Tm) :=
  ⟨⟨PEmpty, fun i => nomatch i⟩⟩

/-- **One occurrence**: the bag with one site, holding `r`. -/
instance : Singleton (Rule Tm) (Program.{uO, uT, max uO uT} Tm) :=
  ⟨fun r => ⟨PUnit, fun _ => r⟩⟩

/-- **One more occurrence**: the site `none` holds `r`, the site `some i` the rule at `i`. -/
instance : Insert (Rule Tm) (Program.{uO, uT, uSite} Tm) :=
  ⟨fun r P => ⟨Option P.Site, fun i => i.elim r P.rule⟩⟩

/-- **The sum of bags**: the sites of both. -/
instance : Add (Program.{uO, uT, uSite} Tm) :=
  ⟨fun P Q => ⟨P.Site ⊕ Q.Site, Sum.elim P.rule Q.rule⟩⟩

/-- **Inclusion of supports**: every rule that occurs in `P` occurs in `Q`. As for multisets, this
ignores multiplicities. -/
instance : HasSubset (Program.{uO, uT, uSite} Tm) :=
  ⟨fun P Q => ∀ ⦃r⦄, r ∈ P → r ∈ Q⟩

variable {P Q : Program.{uO, uT, uSite} Tm} {r r' : Rule Tm}

theorem mem_iff : r ∈ P ↔ ∃ i, P.rule i = r :=
  Iff.rfl

@[simp] theorem rule_mem (P : Program.{uO, uT, uSite} Tm) (i : P.Site) : P.rule i ∈ P :=
  ⟨i, rfl⟩

/-- **The occurrences of a rule**: the sites that hold it. A rule occurs in a program exactly when it
has an occurrence (`mem_iff_nonempty`); how many it has is its multiplicity
(`AnswerCounts.multiplicity`). -/
abbrev Occurrences (P : Program.{uO, uT, uSite} Tm) (r : Rule Tm) : Type uSite :=
  {i : P.Site // P.rule i = r}

/-- The occurrence of the rule at a site: the site itself. -/
abbrev occurrence (P : Program.{uO, uT, uSite} Tm) (i : P.Site) : P.Occurrences (P.rule i) :=
  ⟨i, rfl⟩

theorem mem_iff_nonempty : r ∈ P ↔ Nonempty (P.Occurrences r) :=
  ⟨fun ⟨i, same⟩ => ⟨⟨i, same⟩⟩, fun ⟨⟨i, same⟩⟩ => ⟨i, same⟩⟩

/-- **The support**: the set of rules that occur. -/
def support (P : Program.{uO, uT, uSite} Tm) : Set (Rule Tm) :=
  Set.range P.rule

@[simp] theorem mem_support : r ∈ P.support ↔ r ∈ P :=
  Iff.rfl

/-- **A set as a bag**: one site per member, holding it. Its support is the set
(`support_ofSet`), and no rule occurs twice (`ofSet_rule_injective`). -/
def ofSet (R : Set (Rule Tm)) : Program.{uO, uT, max uO uT} Tm :=
  ⟨R, Subtype.val⟩

@[simp] theorem ofSet_rule {R : Set (Rule Tm)} (i : (ofSet R).Site) : (ofSet R).rule i = i.1 :=
  rfl

@[simp] theorem mem_ofSet {R : Set (Rule Tm)} : r ∈ ofSet R ↔ r ∈ R :=
  ⟨fun ⟨i, same⟩ => same ▸ i.2, fun inside => ⟨⟨r, inside⟩, rfl⟩⟩

@[simp] theorem support_ofSet (R : Set (Rule Tm)) : (ofSet R).support = R :=
  Set.ext fun _ => mem_ofSet

theorem ofSet_rule_injective (R : Set (Rule Tm)) : Function.Injective (ofSet R).rule :=
  Subtype.val_injective

/-- The occurrence of a member of a set in the set's bag: its own site. -/
abbrev ofSetOccurrence {R : Set (Rule Tm)} (inside : r ∈ R) : (ofSet R).Occurrences r :=
  ⟨⟨r, inside⟩, rfl⟩

/-- A rule occurs at most once in the bag of a set. -/
instance (R : Set (Rule Tm)) (r : Rule Tm) : Subsingleton ((ofSet R).Occurrences r) :=
  ⟨fun ⟨_, same⟩ ⟨_, same'⟩ => Subtype.ext (Subtype.ext (same.trans same'.symm))⟩

@[simp] theorem notMem_empty : r ∉ (∅ : Program Tm) :=
  fun ⟨i, _⟩ => nomatch i

@[simp] theorem singleton_rule (i : ({r} : Program Tm).Site) : ({r} : Program Tm).rule i = r :=
  rfl

/-- The occurrence of the rule of a one-site program: its site. -/
abbrev singletonOccurrence (r : Rule Tm) : ({r} : Program Tm).Occurrences r :=
  ⟨PUnit.unit, rfl⟩

@[simp] theorem mem_singleton : r' ∈ ({r} : Program Tm) ↔ r' = r :=
  ⟨fun ⟨_, same⟩ => same.symm, fun same => ⟨PUnit.unit, same.symm⟩⟩

@[simp] theorem insert_rule_none : (insert r P).rule none = r :=
  rfl

@[simp] theorem insert_rule_some (i : P.Site) : (insert r P).rule (some i) = P.rule i :=
  rfl

@[simp] theorem mem_insert : r' ∈ insert r P ↔ r' = r ∨ r' ∈ P := by
  constructor
  · rintro ⟨_ | i, same⟩
    · exact .inl same.symm
    · exact .inr ⟨i, same⟩
  · rintro (same | ⟨i, same⟩)
    · exact ⟨none, same.symm⟩
    · exact ⟨some i, same⟩

@[simp] theorem add_rule_inl (i : P.Site) : (P + Q).rule (.inl i) = P.rule i :=
  rfl

@[simp] theorem add_rule_inr (i : Q.Site) : (P + Q).rule (.inr i) = Q.rule i :=
  rfl

@[simp] theorem mem_add : r ∈ P + Q ↔ r ∈ P ∨ r ∈ Q := by
  constructor
  · rintro ⟨i | i, same⟩
    · exact .inl ⟨i, same⟩
    · exact .inr ⟨i, same⟩
  · rintro (⟨i, same⟩ | ⟨i, same⟩)
    · exact ⟨.inl i, same⟩
    · exact ⟨.inr i, same⟩

theorem subset_iff : P ⊆ Q ↔ ∀ ⦃r⦄, r ∈ P → r ∈ Q :=
  Iff.rfl

theorem subset_iff_support : P ⊆ Q ↔ P.support ⊆ Q.support :=
  Iff.rfl

@[simp] theorem support_add : (P + Q).support = P.support ∪ Q.support :=
  Set.ext fun _ => mem_add

@[simp] theorem support_insert : (insert r P).support = insert r P.support :=
  Set.ext fun _ => mem_insert

@[simp] theorem support_singleton : ({r} : Program Tm).support = {r} :=
  Set.ext fun _ => mem_singleton

@[simp] theorem support_empty : (∅ : Program Tm).support = ∅ :=
  Set.ext fun _ => iff_of_false notMem_empty (Set.notMem_empty _)

theorem subset_add_left : P ⊆ P + Q :=
  fun _ inside => mem_add.mpr (.inl inside)

theorem subset_add_right : Q ⊆ P + Q :=
  fun _ inside => mem_add.mpr (.inr inside)

/-- **The bag of a list**: one site per entry, in order; an entry that appears twice occurs twice. -/
def ofList : List (Rule Tm) → Program.{uO, uT, max uO uT} Tm
  | [] => ∅
  | r :: rules => insert r (ofList rules)

@[simp] theorem ofList_nil : ofList ([] : List (Rule Tm)) = ∅ :=
  rfl

@[simp] theorem ofList_cons (rules : List (Rule Tm)) : ofList (r :: rules) = insert r (ofList rules) :=
  rfl

@[simp] theorem mem_ofList {rules : List (Rule Tm)} : r ∈ ofList rules ↔ r ∈ rules := by
  induction rules with
  | nil => exact iff_of_false notMem_empty List.not_mem_nil
  | cons r' rules ih => rw [ofList_cons, mem_insert, ih, List.mem_cons]

@[simp] theorem support_ofList (rules : List (Rule Tm)) : (ofList rules).support = {r | r ∈ rules} :=
  Set.ext fun _ => mem_ofList

/-- A member of a list occurs in the bag of the list. -/
theorem exists_occurrence_ofList {rules : List (Rule Tm)} (inside : r ∈ rules) :
    Nonempty ((ofList rules).Occurrences r) :=
  mem_iff_nonempty.mp (mem_ofList.mpr inside)

end Program

/-- **A state**: a frame, its knowledge, the present occurrences, and their labels at the frame. -/
structure State (Tm : Obj → Type uT) (O : Type uOcc) where
  frame : Obj
  knowledge : EquationStore (Tm frame)
  present : Finset O
  label : O → Tm frame

/-- **A firing of a program at a frame**: a rule, an occurrence of it in the program (the site the
firing uses), an extension of the frame, an opening of the rule's unknowns into the extended frame, a
selection of occurrences, and the set of occurrences each collect pattern claims to see. -/
structure Firing (O : Type uOcc) (E : Extensions.{uO, uH, uE} Hom) (P : Program.{uO, uT, uSite} Tm)
    (a : Obj) where
  rule : Rule Tm
  occurrence : P.Occurrences rule
  ext : E.Ext a
  opening : Hom rule.locals (E.target ext)
  selection : Selection O
  seen : List (Finset O)

/-- **The site a firing uses.** -/
abbrev Firing.site {O : Type uOcc} {E : Extensions.{uO, uH, uE} Hom} {P : Program.{uO, uT, uSite} Tm}
    {a : Obj} (f : Firing O E P a) : P.Site :=
  f.occurrence.1

theorem Firing.rule_site {O : Type uOcc} {E : Extensions.{uO, uH, uE} Hom}
    {P : Program.{uO, uT, uSite} Tm} {a : Obj} (f : Firing O E P a) : P.rule f.site = f.rule :=
  f.occurrence.2

/-- The rule a firing fires occurs in its program. -/
theorem Firing.member {O : Type uOcc} {E : Extensions.{uO, uH, uE} Hom}
    {P : Program.{uO, uT, uSite} Tm} {a : Obj} (f : Firing O E P a) : f.rule ∈ P :=
  ⟨f.site, f.rule_site⟩

/-- The terms a check mentions. -/
def checkTerms {T : Type uT} : Check T → List T
  | .equal left right => [left, right]
  | .predicate _ pattern => [pattern]
  | .count pattern _ => [pattern]

/-- Every term of a rule. -/
def Rule.terms (r : Rule Tm) : List (Tm r.locals) :=
  r.body.take ++ r.body.read ++ r.body.tell.map Prod.fst ++ r.body.tell.map Prod.snd ++
    r.body.checks.flatMap checkTerms ++ r.body.produce ++ r.collect

/-- The terms a state mentions: its knowledge and the labels of its present occurrences. -/
def State.Mentions {O : Type uOcc} (s : State Tm O) (t : Tm s.frame) : Prop :=
  t ∈ s.knowledge.map Prod.fst ∨ t ∈ s.knowledge.map Prod.snd ∨ ∃ o ∈ s.present, s.label o = t

/-! ## Checks at a solution -/

section Checks

variable (X : Frames Tm Hom) {O : Type uOcc}

/-- The present occurrences whose labels a solution equates with a pattern. -/
noncomputable def matchesAt {a b : Obj} (σ : Hom a b) (row : O → Tm a) (present : Finset O)
    (pattern : Tm a) : Finset O := by
  classical
  exact present.filter fun o => X.E (X.act σ pattern) (X.act σ (row o))

theorem mem_matchesAt {a b : Obj} (σ : Hom a b) (row : O → Tm a) (present : Finset O)
    (pattern : Tm a) (o : O) :
    o ∈ matchesAt X σ row present pattern ↔ o ∈ present ∧ X.E (X.act σ pattern) (X.act σ (row o)) := by
  classical
  unfold matchesAt
  convert Finset.mem_filter

/-- **A check at a solution**: an equation guard holds, the predicate query's quantifier holds of the
present occurrences matching its pattern, or exactly the counted number of present occurrences match. Occurrence labels are read
through the solution. -/
def checkHolds {a b : Obj} (σ : Hom a b) (row : O → Tm a) (present : Finset O) : Check (Tm a) → Prop
  | .equal left right => X.E (X.act σ left) (X.act σ right)
  | .predicate q pattern => q.Holds present fun o => X.E (X.act σ pattern) (X.act σ (row o))
  | .count pattern number => (matchesAt X σ row present pattern).card = number

/-- The predicate query `none` is the count zero. -/
theorem none_iff_count_zero {a b : Obj} (σ : Hom a b) (row : O → Tm a) (present : Finset O)
    (pattern : Tm a) :
    checkHolds X σ row present (.predicate .none pattern) ↔
      checkHolds X σ row present (.count pattern 0) := by
  simp only [checkHolds, Quantifier.holds_none, Finset.card_eq_zero]
  constructor
  · intro none
    ext o
    simp only [mem_matchesAt, Finset.notMem_empty, iff_false, not_and]
    exact none o
  · intro empty o present' equated
    have inside : o ∈ matchesAt X σ row present pattern := (mem_matchesAt X σ row present pattern o).mpr
      ⟨present', equated⟩
    rw [empty] at inside
    exact Finset.notMem_empty o inside

end Checks

/-! ## What a firing determines -/

/-- Relabel the made identities by the produced atoms, in order; every other identity keeps its label. -/
def relabel {O : Type uOcc} [DecidableEq O] {a : Obj} (old : O → Tm a) :
    List O → List (Tm a) → O → Tm a
  | o' :: rest, t :: ts, o => if o = o' then t else relabel old rest ts o
  | _, _, o => old o

namespace Firing

section Opening

variable (X : Frames Tm Hom) {O : Type uOcc} {E : Extensions.{uO, uH, uE} Hom} {P : Program Tm}
  {a : Obj} (f : Firing O E P a)

/-- The rule's body along the opening, at the extended frame. -/
def opened : RuleInstance (Tm (E.target f.ext)) := f.rule.body.map (X.act f.opening)

/-- The collect patterns along the opening. -/
def collectOpened : List (Tm (E.target f.ext)) := f.rule.collect.map (X.act f.opening)

end Opening

variable (X : Frames Tm Hom) {O : Type uOcc} {E : Extensions.{uO, uH, uE} Hom} {P : Program Tm}
  (s : State Tm O) (f : Firing O E P s.frame)

/-- The atom at a selected occurrence, read at the extended frame. -/
def row (o : O) : Tm (E.target f.ext) := X.act (E.weaken f.ext) (s.label o)

/-- The equations of patterns with the labels of the selected occurrences. -/
def matching (patterns : List (Tm (E.target f.ext))) (selected : List O) :
    EquationStore (Tm (E.target f.ext)) :=
  patterns.zipWith (fun pattern o => (pattern, f.row X s o)) selected

/-- **The information**: the knowledge along the extension, the take and read equations, and the
opened tells. -/
def information : EquationStore (Tm (E.target f.ext)) :=
  X.applyStore (E.weaken f.ext) s.knowledge ++ f.matching X s (f.opened X).take f.selection.taken ++
    f.matching X s (f.opened X).read f.selection.read ++ (f.opened X).tell

/-- **Freshness of the opening**: every instantiation of the state's frame and every instantiation of
the rule's unknowns are realized by one instantiation of the extended frame, on what the state
mentions and on the rule's terms. -/
def Fresh : Prop :=
  ∀ (b : Obj) (g : Hom s.frame b) (h : Hom f.rule.locals b), ∃ u : Hom (E.target f.ext) b,
    (∀ t, s.Mentions t → X.E (X.act u (X.act (E.weaken f.ext) t)) (X.act g t)) ∧
      ∀ t ∈ f.rule.terms, X.E (X.act u (X.act f.opening t)) (X.act h t)

/-- **The shapes**: a fresh opening, distinct takes and made identities, one selected occurrence per pattern, one produced
atom per made identity, one seen set per collect pattern. -/
def Shapes : Prop :=
  f.Fresh X s ∧ f.selection.taken.Nodup ∧ f.selection.made.Nodup ∧
    f.rule.body.take.length = f.selection.taken.length ∧
    f.rule.body.read.length = f.selection.read.length ∧
    f.rule.body.produce.length = f.selection.made.length ∧
    f.rule.collect.length = f.seen.length

/-- **The guard predicate at a solution**: every opened check holds, and each collect pattern sees
exactly its claimed occurrences. -/
def Holds {b : Obj} (σ : Hom (E.target f.ext) b) : Prop :=
  (∀ c ∈ (f.opened X).checks, checkHolds X σ (f.row X s) s.present c) ∧
    ∀ q ∈ (f.collectOpened X).zip f.seen, matchesAt X σ (f.row X s) s.present q.1 = q.2

variable [DecidableEq O]

/-- **Admission, derived**: the shapes, the enabling of the selection, solvable information, and the
guard predicate at every solution of the information. -/
def Admits : Prop :=
  f.Shapes X s ∧ Enabled (fun _ : O => ()) s.present (f.selection.commit (T := Unit)) ∧
    X.Solvable (f.information X s) ∧ X.Entails (f.information X s) (fun _ σ => f.Holds X s σ)

/-- **The result**: the extended frame, the information as knowledge, the fired occurrences, and the
made identities labelled by the opened produced atoms. -/
def result : State Tm O :=
  ⟨E.target f.ext, f.information X s, fire s.present (f.selection.commit (T := Unit)),
    relabel (f.row X s) f.selection.made (f.opened X).produce⟩

end Firing

/-! ## The step -/

variable (X : Frames Tm Hom) (O : Type uOcc) [DecidableEq O] (E : Extensions.{uO, uH, uE} Hom)
  (P : Program Tm)

/-- **The step of a program.** Its admission is `Firing.Admits`, computed from the rule, the opening
and the selection. -/
def step : Interface.Step.Standard X O (State Tm O) (fun s => Firing O E P s.frame) where
  frame s := s.frame
  knowledge s := s.knowledge
  present s := s.present
  selection f := f.selection
  target f := E.target f.ext
  extension f := E.weaken f.ext
  information {s} f := f.information X s
  transported := by
    intro s f e member
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨e, member, rfl⟩)))
  Shapes {s} f := f.Shapes X s
  Holds {s} f _ σ := f.Holds X s σ
  Admits {s} f := f.Admits X s
  admits_iff _ := Iff.rfl
  preparedResult {s} f _ := f.result X s
  present_preparedResult _ _ := rfl
  preparedSettle f _ := X.id (E.target f.ext)
  knowledge_preparedResult {s} f _ := (Frames.applyStore_id (X := X) (f.information X s)).symm

variable {X O E P}

/-- **Admission of the step of a program, spelled out**: a fresh opening, the shapes, the occurrences
(takes and reads present, takes not read, made identities fresh), solvable information, every opened
check at every solution, and every collect query at every solution. -/
theorem admits_iff {s : State Tm O} (f : Firing O E P s.frame) :
    (step X O E P).Admits f ↔ f.Fresh X s ∧
      (f.selection.taken.Nodup ∧ f.selection.made.Nodup ∧
        f.rule.body.take.length = f.selection.taken.length ∧
        f.rule.body.read.length = f.selection.read.length ∧
        f.rule.body.produce.length = f.selection.made.length ∧
        f.rule.collect.length = f.seen.length) ∧
      Enabled (fun _ : O => ()) s.present (f.selection.commit (T := Unit)) ∧
      X.Solvable (f.information X s) ∧
      (∀ c ∈ (f.opened X).checks,
        X.Entails (f.information X s) (fun _ σ => checkHolds X σ (f.row X s) s.present c)) ∧
      ∀ q ∈ (f.collectOpened X).zip f.seen,
        X.Entails (f.information X s) (fun _ σ => matchesAt X σ (f.row X s) s.present q.1 = q.2) := by
  show f.Admits X s ↔ _
  unfold Firing.Admits Firing.Shapes Firing.Holds
  constructor
  · rintro ⟨⟨fresh, shapes⟩, enabled, solvable, asks⟩
    exact ⟨fresh, shapes, enabled, solvable, fun c member b σ solved => (asks b σ solved).1 c member,
      fun q member b σ solved => (asks b σ solved).2 q member⟩
  · rintro ⟨fresh, shapes, enabled, solvable, checks, collected⟩
    exact ⟨⟨fresh, shapes⟩, enabled, solvable, fun b σ solved =>
      ⟨fun c member => checks c member b σ solved, fun q member => collected q member b σ solved⟩⟩

theorem result_eq {s : State Tm O} (f : Firing O E P s.frame) (admitted : (step X O E P).Admits f) :
    (step X O E P).result f admitted = f.result X s := rfl

/-! ## Takes and reads constrain; results carry the produced atoms -/

namespace Firing

variable {s : State Tm O} (f : Firing O E P s.frame)

omit [DecidableEq O] in
theorem matching_mem {patterns : List (Tm (E.target f.ext))} {selected : List O}
    {p : Tm (E.target f.ext)} {o : O} (inside : (p, o) ∈ patterns.zip selected) :
    (p, f.row X s o) ∈ f.matching X s patterns selected := by
  unfold matching
  rw [← List.map_uncurry_zip_eq_zipWith]
  exact List.mem_map.mpr ⟨(p, o), inside, rfl⟩

omit [DecidableEq O] in
/-- **A take constrains**: every solution of the information equates each opened take pattern with the
label of its taken row, read at the extended frame. -/
theorem take_solved {b : Obj} {σ : Hom (E.target f.ext) b} (solved : X.Models σ (f.information X s))
    {p : Tm (E.target f.ext)} {o : O} (inside : (p, o) ∈ (f.opened X).take.zip f.selection.taken) :
    X.E (X.act σ p) (X.act σ (f.row X s o)) :=
  solved _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (f.matching_mem inside))))

omit [DecidableEq O] in
/-- **A read constrains** in the same way. -/
theorem read_solved {b : Obj} {σ : Hom (E.target f.ext) b} (solved : X.Models σ (f.information X s))
    {p : Tm (E.target f.ext)} {o : O} (inside : (p, o) ∈ (f.opened X).read.zip f.selection.read) :
    X.E (X.act σ p) (X.act σ (f.row X s o)) :=
  solved _ (List.mem_append_left _ (List.mem_append_right _ (f.matching_mem inside)))

omit [DecidableEq O] in
/-- **A tell constrains**: every solution of the information solves each opened tell. -/
theorem tell_solved {b : Obj} {σ : Hom (E.target f.ext) b} (solved : X.Models σ (f.information X s))
    {e : Equation (Tm (E.target f.ext))} (inside : e ∈ (f.opened X).tell) : X.Solves σ e :=
  solved _ (List.mem_append_right _ inside)

omit [DecidableEq O] in
/-- **The information refines the knowledge along the extension.** -/
theorem knowledge_solved {b : Obj} {σ : Hom (E.target f.ext) b}
    (solved : X.Models σ (f.information X s)) :
    X.Models (X.comp σ (E.weaken f.ext)) s.knowledge :=
  (Frames.models_applyStore (E.weaken f.ext) σ s.knowledge).mp
    (Frames.models_of_subset (fun _ member => List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ member))) solved)

theorem relabel_of_not_mem {a : Obj} (old : O → Tm a) :
    ∀ (made : List O) (rows : List (Tm a)) {o : O}, o ∉ made → relabel old made rows o = old o
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | o' :: rest, t :: ts, o, absent => by
      have other : o ≠ o' := fun same => absent (List.mem_cons.mpr (Or.inl same))
      have later : o ∉ rest := fun inside => absent (List.mem_cons.mpr (Or.inr inside))
      simp only [relabel, ite_eq_right other]
      exact relabel_of_not_mem old rest ts later

theorem relabel_zip {a : Obj} (old : O → Tm a) :
    ∀ (made : List O) (rows : List (Tm a)), made.Nodup → made.length = rows.length →
      ∀ x ∈ made.zip rows, relabel old made rows x.1 = x.2
  | [], _, _, _, _, inside => by simp at inside
  | _ :: _, [], _, lengths, _, _ => by simp at lengths
  | o' :: rest, t :: ts, nodup, lengths, x, inside => by
      rcases List.mem_cons.mp inside with first | later
      · subst first
        simp [relabel]
      · have notHead : x.1 ≠ o' := by
          intro same
          have inRest : x.1 ∈ rest := (List.of_mem_zip later).1
          exact (List.nodup_cons.mp nodup).1 (same ▸ inRest)
        simp only [relabel, ite_eq_right notHead]
        exact relabel_zip old rest ts (List.nodup_cons.mp nodup).2 (Nat.succ.inj lengths) x later

/-- **A made identity carries its opened produced atom.** -/
theorem result_label_made (shapes : f.Shapes X s) {o : O} {t : Tm (E.target f.ext)}
    (inside : (o, t) ∈ f.selection.made.zip (f.opened X).produce) :
    (f.result X s).label o = t := by
  have lengths : f.selection.made.length = (f.opened X).produce.length := by
    simp only [opened, RuleInstance.map, List.length_map]
    exact shapes.2.2.2.2.2.1.symm
  exact relabel_zip (f.row X s) f.selection.made (f.opened X).produce shapes.2.2.1 lengths (o, t) inside

/-- **Every other identity keeps its label, read at the extended frame.** -/
theorem result_label_other {o : O} (absent : o ∉ f.selection.made) :
    (f.result X s).label o = f.row X s o :=
  relabel_of_not_mem (f.row X s) f.selection.made (f.opened X).produce absent

end Firing

/-! ## A firing depends on its site only through the site's rule -/

namespace Firing

section Transport

variable {O' : Type uOcc} {E' : Extensions.{uO, uH, uE} Hom} {P' : Program.{uO, uT, uSite} Tm}
  {a : Obj}

/-- **Relocation**: the same firing at another occurrence of its rule, in any program. -/
def relocate {Q : Program.{uO, uT, uQ} Tm} (f : Firing O' E' P' a) (occurrence : Q.Occurrences f.rule) :
    Firing O' E' Q a :=
  ⟨f.rule, occurrence, f.ext, f.opening, f.selection, f.seen⟩

/-- **A firing at its occurrence**: the same firing of the program `{f.rule}`, with one site. -/
def single (f : Firing O' E' P' a) : Firing O' E' ({f.rule} : Program Tm) a :=
  f.relocate ⟨PUnit.unit, rfl⟩

/-- **The firing at a site made from a firing of the site's rule.** -/
def atSite (i : P'.Site) {Q : Program.{uO, uT, uQ} Tm} (g : Firing O' E' Q a)
    (same : P'.rule i = g.rule) : Firing O' E' P' a :=
  g.relocate ⟨i, same⟩

/-- The same firing as a firing of the left summand of a sum. -/
def inl {Q : Program.{uO, uT, uSite} Tm} (f : Firing O' E' P' a) : Firing O' E' (P' + Q) a :=
  f.relocate ⟨.inl f.site, f.rule_site⟩

/-- The same firing as a firing of the right summand of a sum. -/
def inr {Q : Program.{uO, uT, uSite} Tm} (f : Firing O' E' Q a) : Firing O' E' (P' + Q) a :=
  f.relocate ⟨.inr f.site, f.rule_site⟩

/-- **The firing of the support**: the same firing, of the bag of the support of its program. -/
def toSupport (f : Firing O' E' P' a) : Firing O' E' (Program.ofSet P'.support) a :=
  f.relocate (Program.ofSetOccurrence f.member)

/-- The rule of a firing of the bag of a set is a member of the set. -/
theorem mem_ofSet {R : Set (Rule Tm)} (f : Firing O' E' (Program.ofSet R) a) : f.rule ∈ R :=
  Program.mem_ofSet.mp f.member

/-- The rule of a firing of the bag of a list is an entry of the list. -/
theorem mem_ofList {rules : List (Rule Tm)} (f : Firing O' E' (Program.ofList rules) a) :
    f.rule ∈ rules :=
  Program.mem_ofList.mp f.member

/-- A firing of a one-site program fires its rule. -/
theorem singleton_rule {r : Rule Tm} (f : Firing O' E' ({r} : Program Tm) a) : f.rule = r :=
  f.rule_site.symm

@[simp] theorem relocate_rule {Q : Program.{uO, uT, uQ} Tm} (f : Firing O' E' P' a)
    (occurrence : Q.Occurrences f.rule) : (f.relocate occurrence).rule = f.rule :=
  rfl

@[simp] theorem relocate_ext {Q : Program.{uO, uT, uQ} Tm} (f : Firing O' E' P' a)
    (occurrence : Q.Occurrences f.rule) : (f.relocate occurrence).ext = f.ext :=
  rfl

@[simp] theorem relocate_opening {Q : Program.{uO, uT, uQ} Tm} (f : Firing O' E' P' a)
    (occurrence : Q.Occurrences f.rule) : (f.relocate occurrence).opening = f.opening :=
  rfl

@[simp] theorem relocate_selection {Q : Program.{uO, uT, uQ} Tm} (f : Firing O' E' P' a)
    (occurrence : Q.Occurrences f.rule) : (f.relocate occurrence).selection = f.selection :=
  rfl

@[simp] theorem relocate_seen {Q : Program.{uO, uT, uQ} Tm} (f : Firing O' E' P' a)
    (occurrence : Q.Occurrences f.rule) : (f.relocate occurrence).seen = f.seen :=
  rfl

@[simp] theorem relocate_occurrence {Q : Program.{uO, uT, uQ} Tm} (f : Firing O' E' P' a)
    (occurrence : Q.Occurrences f.rule) : (f.relocate occurrence).occurrence = occurrence :=
  rfl

/-- Relocating a firing back to its own occurrence gives the firing. -/
@[simp] theorem relocate_self (f : Firing O' E' P' a) : f.relocate f.occurrence = f :=
  rfl

/-- A firing of the bag of a set is determined by its rule and the rest: its occurrence is the
member's own site. -/
theorem ofSet_ext {R : Set (Rule Tm)} {f g : Firing O' E' (Program.ofSet R) a} (rule : f.rule = g.rule)
    (ext : f.ext = g.ext) (opening : HEq f.opening g.opening) (selection : f.selection = g.selection)
    (seen : f.seen = g.seen) : f = g := by
  obtain ⟨rule, occurrence, ext, opening, selection, seen⟩ := f
  obtain ⟨rule', occurrence', ext', opening', selection', seen'⟩ := g
  dsimp only at *
  subst rule ext selection seen
  obtain rfl := eq_of_heq opening
  obtain rfl : occurrence = occurrence' := Subsingleton.elim _ _
  rfl

/-- **Over the support and back**: a firing of the bag of the support, moved to an occurrence of its
rule and projected back to the support, is the firing. -/
theorem toSupport_relocate (g : Firing O' E' (Program.ofSet P'.support) a)
    (occurrence : P'.Occurrences g.rule) : (g.relocate occurrence).toSupport = g :=
  ofSet_ext rfl rfl HEq.rfl rfl rfl

variable [DecidableEq O'] (s : State Tm O')

/-- **Relocation keeps admission.** -/
theorem admits_relocate {Q : Program.{uO, uT, uQ} Tm} (f : Firing O' E' P' s.frame)
    (occurrence : Q.Occurrences f.rule) :
    (step X O' E' Q).Admits (f.relocate occurrence) ↔ (step X O' E' P').Admits f :=
  Iff.rfl

/-- **Relocation keeps the result.** -/
theorem result_relocate {Q : Program.{uO, uT, uQ} Tm} (f : Firing O' E' P' s.frame)
    (occurrence : Q.Occurrences f.rule) : (f.relocate occurrence).result X s = f.result X s :=
  rfl

/-- **A step of a program is a step at the occurrence its firing uses**: admission and result are
those of the same firing of the program `{f.rule}`. -/
theorem admits_single (f : Firing O' E' P' s.frame) :
    (step X O' E' ({f.rule} : Program Tm)).Admits f.single ↔ (step X O' E' P').Admits f :=
  Iff.rfl

theorem result_single (f : Firing O' E' P' s.frame) :
    f.single.result X s = f.result X s :=
  rfl

end Transport

end Firing

/-! ## The transition relation of a program depends only on its support -/

variable (X) (O) (E) in
/-- **The transition relation of a program**: some admitted firing of the program leads from the first
state to the second. -/
def Transition (P : Program.{uO, uT, uSite} Tm) (s s' : State Tm O) : Prop :=
  ∃ (f : Firing O E P s.frame) (admitted : (step X O E P).Admits f), (step X O E P).result f admitted = s'

/-- **The transition relation of a program is the one of its support.** Two programs with the same
support have the same steps; multiplicities are not seen by the relation (they are counted in
`AnswerCounts`). -/
theorem transition_iff_of_support {P : Program.{uO, uT, uSite} Tm} {Q : Program.{uO, uT, uQ} Tm}
    (same : P.support = Q.support) (s s' : State Tm O) :
    Transition X O E P s s' ↔ Transition X O E Q s s' := by
  have move : ∀ {P : Program.{uO, uT, uSite} Tm} {Q : Program.{uO, uT, uQ} Tm},
      P.support ⊆ Q.support → Transition X O E P s s' → Transition X O E Q s s' := by
    intro P Q sub ⟨f, admitted, reached⟩
    obtain ⟨j, holds⟩ := sub f.member
    exact ⟨f.relocate ⟨j, holds⟩, admitted, reached⟩
  have move' : ∀ {P : Program.{uO, uT, uQ} Tm} {Q : Program.{uO, uT, uSite} Tm},
      P.support ⊆ Q.support → Transition X O E P s s' → Transition X O E Q s s' := by
    intro P Q sub ⟨f, admitted, reached⟩
    obtain ⟨j, holds⟩ := sub f.member
    exact ⟨f.relocate ⟨j, holds⟩, admitted, reached⟩
  exact ⟨move same.le, move' same.ge⟩

/-- **The set view**: a program steps as the bag of its support. -/
theorem transition_ofSet_support (P : Program.{uO, uT, uSite} Tm) (s s' : State Tm O) :
    Transition X O E (Program.ofSet P.support) s s' ↔ Transition X O E P s s' :=
  transition_iff_of_support (Program.support_ofSet P.support) s s'

/-- **A program steps exactly when one of its rules steps on its own**: the transition relation of a
program is the union, over the rules that occur, of the transition relations of the one-site
programs. -/
theorem transition_iff_exists_mem (P : Program.{uO, uT, uSite} Tm) (s s' : State Tm O) :
    Transition X O E P s s' ↔ ∃ r ∈ P, Transition X O E ({r} : Program Tm) s s' := by
  constructor
  · rintro ⟨f, admitted, reached⟩
    exact ⟨f.rule, f.member, f.single, admitted, reached⟩
  · rintro ⟨r, ⟨i, holds⟩, f, admitted, reached⟩
    exact ⟨f.relocate ⟨i, holds.trans f.rule_site⟩, admitted, reached⟩

#print axioms step
#print axioms admits_iff
#print axioms none_iff_count_zero
#print axioms Firing.take_solved
#print axioms Firing.read_solved
#print axioms Firing.tell_solved
#print axioms Firing.knowledge_solved
#print axioms Firing.result_label_made
#print axioms Firing.result_label_other
#print axioms Program.mem_ofSet
#print axioms Program.mem_insert
#print axioms Program.mem_add
#print axioms Firing.admits_relocate
#print axioms Firing.result_relocate
#print axioms transition_iff_of_support
#print axioms transition_ofSet_support
#print axioms transition_iff_exists_mem

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax
