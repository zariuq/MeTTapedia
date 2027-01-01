module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.Necessity

/-!
# Prefix CCS: an instance of the hosting theorem, and two limits of the derivation

**The instance.** Over the signature of prefix CCS (`Ccs.sig`: processes, names, member lists), the derivation
computes the presentation `Ccs.derived` from the language definition (`Ccs.derives`). It is in the class
(`Ccs.admissible`): the similarity is syntactic, every sort has a closed term, every taken member is headed by a
prefix, and every unknown of a made member is rigid in a taken member. So the compiled program hosts its soup
semantics (`Ccs.hosting`, an instance of `soupHosting`).

**One run.** `a.0 | ā.0` steps to `0` in the soup semantics (`Ccs.pair_steps`). The program answers from the
initial state of `a.0 | ā.0` by silent firings and then one firing of the rule of a reaction, reaching a state that
hosts `0` (`Ccs.run`). No rule of a reaction is admitted at that initial state (`Ccs.no_reaction_at_start`), so the
silent part is not empty: the bag is heated first. Negative: `0` has no step (`Ccs.null_has_no_step`).

**CCS with sums stays refused**: it derives nothing, over any signature (`ccsWithSums_not_derived`).

**A sort with no closed term (a control).** A signature with every string as a sort
(`everyStringSignature`) has a sort with no closed term (`everyStringSignature_isEmpty`). Over it every store is
solvable, heating fires at every occurrence, and the prefix CCS program derived over it hosts no term whose runs end
(`ccsEveryString_not_hosted`). The term signature of the derivation has only sorts with closed terms
(`termSignature_inhabited`).

**A taken unit is refused, and why.** Prefix CCS with the rule `{0, ...rest} ~> {0, ...rest}` is refused
(`ccsIdle_refused`) and derives nothing (`ccsIdle_not_derived`); so is a rule that takes the empty bag
(`ccsEmptyBag_not_derived`). With the reaction the derivation reads from the rule (`Ccs.reads_idle`), the
presentation violates `takes_members` (`Ccs.derivedIdle_violates`), and no weak correspondence hosts `0` at its
initial state (`Ccs.derivedIdle_not_hosted`). A rule that takes a bare unknown is refused (`ccsAny_refused`): in the
definition the unknown also stands for a whole composition, and for none.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup

open Mettapedia.GSLT
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Reflection (ReflectionProfile)
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
open Interface.Frames (Frame)

/-! ## The recognizer's readings -/

/-- The recognizer reads prefix CCS as `ccsPrefixShape`. -/
theorem recognize_ccsPrefix : recognize ccsPrefix = .ok ccsPrefixShape := by
  have accepted := ccsPrefix_accepted
  unfold verdict at accepted
  cases h : recognize ccsPrefix with
  | ok shape =>
      rw [h] at accepted
      cases accepted
      rfl
  | error reason =>
      rw [h] at accepted
      cases accepted

/-- **CCS with sums derives nothing**, over any signature, lexicon, profile and similarity. -/
theorem ccsWithSums_not_derived {S : Signature} [DecidableEq S.Srt] (X : Lexicon S) (profile : ReflectionProfile)
    (K : Similarity S) : derive X ccsWithoutRestriction profile K = none :=
  derive_of_refused X ccsWithoutRestriction_refused profile K

/-- **A language with a reaction that takes the unit derives nothing**, over any signature. -/
theorem ccsIdle_not_derived {S : Signature} [DecidableEq S.Srt] (X : Lexicon S) (profile : ReflectionProfile)
    (K : Similarity S) : derive X ccsIdle profile K = none :=
  derive_of_refused X ccsIdle_refused profile K

/-- **A language with a reaction that takes a bag derives nothing**, over any signature. -/
theorem ccsEmptyBag_not_derived {S : Signature} [DecidableEq S.Srt] (X : Lexicon S) (profile : ReflectionProfile)
    (K : Similarity S) : derive X ccsEmptyBag profile K = none :=
  derive_of_refused X ccsEmptyBag_refused profile K

/-- `{p, ...rest} ~> {p, ...rest}`: a rule that takes a bare unknown. -/
def ccsAnyRule : RewriteRule where
  name := "Any"
  typeContext := [("p", .base "Proc")]
  premises := []
  left := .collection .hashBag [.fvar "p"] (some "rest")
  right := .collection .hashBag [.fvar "p"] (some "rest")

/-- Prefix CCS with the rule that takes a bare unknown. -/
def ccsAny : LanguageDef.Source :=
  { ccsPrefix with name := "CCSPrefixAny", rewrites := ccsPrefix.rewrites ++ [ccsAnyRule] }

/-- **A reaction that takes a bare unknown is refused**, naming the reaction and the unknown. -/
theorem ccsAny_refused : verdict ccsAny = .refused (.takesUnknown "Any" "p") := by decide +kernel

/-- **A language with a reaction that takes a bare unknown derives nothing**, over any signature. -/
theorem ccsAny_not_derived {S : Signature} [DecidableEq S.Srt] (X : Lexicon S) (profile : ReflectionProfile)
    (K : Similarity S) : derive X ccsAny profile K = none :=
  derive_of_refused X ccsAny_refused profile K

/-! ## A signature with a sort that has no closed term (a control) -/

/-- The sort of a parameter in the control signature: a sort, the member lists, or the string `""` for a parameter
that binds. -/
def everyStringParam : TermParam → List (Option String) × Option String
  | .simple _ (.base t) => ([], some t)
  | .simple _ (.collection _ _) => ([], none)
  | _ => ([], some "")

/-- **A signature with every string as a sort**: the constructors at their categories, the member lists, and every
other string a sort with no former. -/
def everyStringSignature (L : LanguageDef.Source) (shape : Shape) : Signature where
  Srt := Option String
  Op
    | some s => {c : String // (ctor? L c).map (·.category) = some s}
    | none => Bool
  arity := fun {s} o => match s, o with
    | some _, c => (((ctor? L c.1).map (·.params)).getD []).map everyStringParam
    | none, false => []
    | none, true => [([], some shape.soupSort), ([], none)]

instance (L : LanguageDef.Source) (shape : Shape) : DecidableEq (everyStringSignature L shape).Srt :=
  inferInstanceAs (DecidableEq (Option String))

/-- The constructor with a label, at its sort. -/
def everyStringFormer (L : LanguageDef.Source) (shape : Shape) (c : String) :
    Option (Σ s : (everyStringSignature L shape).Srt, (everyStringSignature L shape).Op s) :=
  match h : ctor? L c with
  | some g => some ⟨some g.category, Subtype.mk c (by simp [h])⟩
  | none => none

/-- Its lexicon: every name is itself. -/
def everyStringLexicon (L : LanguageDef.Source) (shape : Shape) : Lexicon (everyStringSignature L shape) where
  sort s := if L.terms.any (·.category == s) then some (some s) else none
  former := everyStringFormer L shape
  list := none
  nil := false
  cons := true
  dropQuote := none

/-- **The control signature has a sort with no closed term**: any string that is the sort of no constructor. -/
theorem everyStringSignature_isEmpty (L : LanguageDef.Source) (shape : Shape) (s : String)
    (unused : ∀ g ∈ L.terms, g.category ≠ s) : IsEmpty (ClosedTerm (everyStringSignature L shape) (some s)) :=
  ⟨fun t => match t with
    | .var v => nomatch v
    | .op (.inl o) _ => by
        obtain ⟨c, found⟩ := o
        cases h : ctor? L c with
        | none =>
            rw [h] at found
            cases found
        | some g =>
            rw [h] at found
            exact unused g (List.mem_of_find?_eq_some h) (Option.some.inj found)
    | .op (.inr op) _ => nomatch op.key⟩

/-- Prefix CCS has no constructor of the sort with the empty name. -/
theorem ccsPrefix_everyString_isEmpty :
    IsEmpty (ClosedTerm (everyStringSignature ccsPrefix ccsPrefixShape) (some "")) :=
  everyStringSignature_isEmpty _ _ "" (by decide +kernel)

/-- The derivation over the control signature computes a presentation of prefix CCS. -/
theorem ccsPrefix_derives_everyString :
    (derive (everyStringLexicon ccsPrefix ccsPrefixShape) ccsPrefix ReflectionProfile.empty (syntactic _)).isSome =
      true := by
  decide +kernel

/-- **The presentation of prefix CCS derived over the control signature.** -/
def ccsEveryString : Presentation (everyStringSignature ccsPrefix ccsPrefixShape) :=
  (derive (everyStringLexicon ccsPrefix ccsPrefixShape) ccsPrefix ReflectionProfile.empty (syntactic _)).get
    ccsPrefix_derives_everyString

theorem ccsEveryString_takes : ∀ r ∈ ccsEveryString.reactions, r.take.length ≠ 0 := by decide +kernel

/-- **Over a sort with no closed term the program does not host the null process**: its source state has no step,
and the program has a run from its initial state that does not end. -/
theorem ccsEveryString_not_hosted
    (C : WeakCorrespondence (soupSource ccsEveryString) (soupTarget ccsEveryString)) :
    ¬ C.related (ccsEveryString.stateOf ccsEveryString.former.unitT)
      (initialState ccsEveryString.former ccsEveryString.former.unitT) :=
  ccsEveryString.not_related_of_empty_sort ccsPrefix_everyString_isEmpty C
    (ccsEveryString.terminal_of_soup_zero _ ccsEveryString.soup_unitT fun r member empty =>
      ccsEveryString_takes r member (by rw [empty]; rfl))
    ⟨0, Finset.mem_singleton_self 0⟩

/-! ## Prefix CCS over its own sorts -/

namespace Ccs

/-- The sorts of prefix CCS: processes, names, and the member lists of the soup. -/
inductive Srt where
  | proc
  | name
  | list
  deriving DecidableEq

/-- The formers of prefix CCS. -/
inductive Op : Srt → Type where
  | nil : Op .proc
  | par : Op .proc
  | act : Op .proc
  | coact : Op .proc
  | tau : Op .proc
  | zero : Op .name
  | next : Op .name
  | lnil : Op .list
  | lcons : Op .list

/-- **The signature of prefix CCS**: every sort has a closed term. -/
abbrev sig : Signature where
  Srt := Srt
  Op := Op
  arity := fun {s} o => match s, o with
    | _, .nil => []
    | _, .par => [([], .list)]
    | _, .act => [([], .name), ([], .proc)]
    | _, .coact => [([], .name), ([], .proc)]
    | _, .tau => [([], .proc)]
    | _, .zero => []
    | _, .next => [([], .name)]
    | _, .lnil => []
    | _, .lcons => [([], .proc), ([], .list)]

instance : DecidableEq sig.Srt := inferInstanceAs (DecidableEq Srt)

/-- The signature by the names of the language definition. -/
def lexicon : Lexicon sig where
  sort
    | "Proc" => some .proc
    | "Name" => some .name
    | _ => none
  former
    | "CNil" => some ⟨_, Op.nil⟩
    | "CPar" => some ⟨_, Op.par⟩
    | "CAct" => some ⟨_, Op.act⟩
    | "CCoAct" => some ⟨_, Op.coact⟩
    | "CTau" => some ⟨_, Op.tau⟩
    | "NZero" => some ⟨_, Op.zero⟩
    | "NNext" => some ⟨_, Op.next⟩
    | _ => none
  list := .list
  nil := Op.lnil
  cons := Op.lcons
  dropQuote := none

/-- The bag former: parallel composition and the null process. -/
abbrev former : BagFormer sig where
  proc := Srt.proc
  list := Srt.list
  bag := Op.par
  nil := Op.lnil
  cons := Op.lcons
  unit := Op.nil
  bag_arity := rfl
  nil_arity := rfl
  cons_arity := rfl
  unit_arity := rfl

section Terms

variable {V : Type} {D : V → MetaArity sig} {Γ : Ctx sig}

/-- `a.p`. -/
def actT (a : Term (signature sig D) Γ Srt.name) (p : Term (signature sig D) Γ former.proc) :
    Term (signature sig D) Γ former.proc :=
  .op (.inl Op.act) (.cons a (.cons p .nil))

/-- `ā.p`. -/
def coactT (a : Term (signature sig D) Γ Srt.name) (p : Term (signature sig D) Γ former.proc) :
    Term (signature sig D) Γ former.proc :=
  .op (.inl Op.coact) (.cons a (.cons p .nil))

/-- `τ.p`. -/
def tauT (p : Term (signature sig D) Γ former.proc) : Term (signature sig D) Γ former.proc :=
  .op (.inl Op.tau) (.cons p .nil)

/-- The first name. -/
def zeroT : Term (signature sig D) Γ Srt.name := .op (.inl Op.zero) .nil

end Terms

/-- Every sort has a closed term. -/
theorem inhabited : ∀ s : sig.Srt, Nonempty (ClosedTerm sig s)
  | .proc => ⟨former.unitT⟩
  | .name => ⟨zeroT⟩
  | .list => ⟨former.nilT⟩

/-! ### The derived presentation -/

/-- The unknowns of synchronization as the derivation finds them: the name and the two continuations. -/
def reactSites : List (String × MetaArity sig) :=
  [("a", ([], .name)), ("p", ([], .proc)), ("q", ([], .proc))]

/-- Their arities, by position. -/
def reactArity : Fin 3 → MetaArity sig := fun i => (reactSites.get i).2

/-- **Synchronization**: take `a.p` and `ā.q`, make `p` and `q`. -/
abbrev react : Reaction sig former.proc where
  frame := ⟨Fin 3, reactArity⟩
  take := [actT (generator reactArity 0) (generator reactArity 1),
    coactT (generator reactArity 0) (generator reactArity 2)]
  make := [generator reactArity 1, generator reactArity 2]
  spelling i := (reactSites.get i).1

/-- The unknown of the silent prefix: its continuation. -/
def tauSites : List (String × MetaArity sig) := [("p", ([], .proc))]

/-- Its arity. -/
def tauArity : Fin 1 → MetaArity sig := fun i => (tauSites.get i).2

/-- **The silent prefix**: take `τ.p`, make `p`. -/
abbrev tau : Reaction sig former.proc where
  frame := ⟨Fin 1, tauArity⟩
  take := [tauT (generator tauArity 0)]
  make := [generator tauArity 0]
  spelling i := (tauSites.get i).1

/-- **The derived presentation of prefix CCS.** -/
abbrev derived : Presentation sig where
  former := former
  reactions := [react, tau]
  similarity := syntactic sig

/-- **The derivation computes it** from the language definition. -/
theorem derives : derive lexicon ccsPrefix ReflectionProfile.empty (syntactic sig) = some derived := by
  rw [derive, readAll, recognize_ccsPrefix]
  rfl

/-! ### It is in the class -/

theorem syntactic_syntactic : (syntactic sig).Syntactic := fun _ _ same => same

/-- Every taken member is headed by a prefix. -/
theorem headed : ∀ x ∈ derived.reactions, ∀ t ∈ x.take, derived.former.Headed t := by
  intro x member t inside
  rcases List.mem_cons.mp member with rfl | member
  · rcases List.mem_cons.mp inside with rfl | inside
    · exact ⟨Op.act, _, rfl, (by intro same; cases same), (by intro same; cases same)⟩
    · obtain rfl := List.mem_singleton.mp inside
      exact ⟨Op.coact, _, rfl, (by intro same; cases same), (by intro same; cases same)⟩
  · obtain rfl := List.mem_singleton.mp member
    obtain rfl := List.mem_singleton.mp inside
    exact ⟨Op.tau, _, rfl, (by intro same; cases same), (by intro same; cases same)⟩

/-- Every unknown of a made member is rigid in a taken member. -/
theorem bound : ∀ x ∈ derived.reactions, ∀ u ∈ x.make, ∀ i ∈ mentioned u, ∃ t ∈ x.take, i ∈ rigidUnknowns t := by
  intro x member
  rcases List.mem_cons.mp member with rfl | member
  · decide
  · obtain rfl := List.mem_singleton.mp member
    decide

/-- **The derived presentation of prefix CCS is in the class.** -/
theorem admissible : derived.Admissible :=
  derived.admissible_of_syntactic syntactic_syntactic inhabited headed bound

/-- **The compiled program hosts the soup semantics of prefix CCS.** -/
noncomputable def hosting : WeakCorrespondence (soupSource derived) (soupTarget derived) :=
  soupHosting derived admissible

/-! ### One run -/

/-- `a.0`. -/
def out : ClosedTerm sig former.proc := actT zeroT former.unitT

/-- `ā.0`. -/
def inp : ClosedTerm sig former.proc := coactT zeroT former.unitT

/-- `a.0 | ā.0`. -/
def pair : ClosedTerm sig former.proc := former.bagOf [out, inp]

theorem out_isMember : former.IsMember out :=
  former.isMember_of_head (o := Op.act) (by intro same; cases same) (by intro same; cases same)

theorem inp_isMember : former.IsMember inp :=
  former.isMember_of_head (o := Op.coact) (by intro same; cases same) (by intro same; cases same)

/-- The grounding of synchronization by a name and two continuations. -/
def reactGrounding (a : ClosedTerm sig Srt.name) (p q : ClosedTerm sig former.proc) :
    Assignment reactArity (noUnknowns sig)
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => p
  | ⟨2, _⟩ => q
  | ⟨n + 3, h⟩ => absurd h (by omega)

/-- **`a.0 | ā.0` steps to `0`** in the soup semantics. -/
theorem pair_steps : (soupSource derived).Step (derived.stateOf pair) (derived.stateOf former.unitT) := by
  let h : Grounding sig react.frame := reactGrounding zeroT former.unitT former.unitT
  have outEq : instantiate h (actT (generator reactArity 0) (generator reactArity 1)) = out :=
    congrArg₂ actT (instantiate_generator h 0) (instantiate_generator h 1)
  have inpEq : instantiate h (coactT (generator reactArity 0) (generator reactArity 2)) = inp :=
    congrArg₂ coactT (instantiate_generator h 0) (instantiate_generator h 2)
  have first : (instantiate h (generator reactArity 1) : ClosedTerm sig former.proc) = former.unitT :=
    instantiate_generator h 1
  have second : (instantiate h (generator reactArity 2) : ClosedTerm sig former.proc) = former.unitT :=
    instantiate_generator h 2
  have taken : derived.takenClasses react h + 0 = derived.soup pair := by
    have left : derived.takenClasses react h =
        ({derived.classOf out} : Multiset derived.MemberClass) + ({derived.classOf inp} + 0) := by
      have list : [derived.classOf (instantiate h (actT (generator reactArity 0) (generator reactArity 1))),
          derived.classOf (instantiate h (coactT (generator reactArity 0) (generator reactArity 2)))] =
          [derived.classOf out, derived.classOf inp] :=
        congrArg₂ (fun a b => [derived.classOf a, derived.classOf b]) outEq inpEq
      exact congrArg Multiset.ofList list
    have right : derived.soup pair = {derived.classOf out} + ({derived.classOf inp} + 0) := by
      show derived.soup (former.bagOf [out, inp]) = _
      rw [derived.soup_bagOf, List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons,
        List.sum_nil, derived.soup_of_isMember out_isMember, derived.soup_of_isMember inp_isMember]
    rw [add_zero, left, right]
  have made : derived.madeSoup react h + 0 = derived.soup former.unitT := by
    show [derived.soup (instantiate h (generator reactArity 1)),
      derived.soup (instantiate h (generator reactArity 2))].sum + 0 = _
    rw [first, second, derived.soup_unitT]
    simp
  have reacts := Presentation.Reacts.mk (P := derived) react List.mem_cons_self h 0
  rw [taken, made] at reacts
  exact soupSource_step_of_reacts derived reacts

/-- No instance of a taken member is `a.0 | ā.0`. -/
theorem not_similar_pair {x : Reaction sig former.proc} (member : x ∈ derived.reactions)
    (h : Grounding sig x.frame) {t : Term (signature sig x.frame.arity) [] former.proc} (inside : t ∈ x.take) :
    ¬ derived.Similar (instantiate h t) pair := fun similar =>
  ((headed x member t inside).isMember h).2.2 out (former.listOf [inp])
    (derived.similar_eq syntactic_syntactic similar)

/-- **No rule of a reaction is admitted at the initial state of `a.0 | ā.0`**: its one occurrence is the bag. -/
theorem no_reaction_at_start (f : SoupFiring (compile derived) (initialState former pair))
    {x : Reaction sig former.proc} (member : x ∈ derived.reactions) (isRule : f.rule = former.reactionRule x) :
    ¬ f.Admits (knowledgeOf derived.similarity) (initialState former pair) := by
  intro admitted
  obtain ⟨h, value', takes, -⟩ := Presentation.Reads.fires derived inhabited (derived.initial_reads pair) f x
    isRule (admissible.determined x member) admitted
  obtain ⟨t, ts, takeEq⟩ : ∃ t ts, x.take = t :: ts := by
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨_, _, rfl⟩
    · obtain rfl := List.mem_singleton.mp member
      exact ⟨_, _, rfl⟩
  rw [takeEq] at takes
  obtain ⟨o, rest, first, -, -⟩ := List.forall₂_cons_left_iff.mp takes
  exact not_similar_pair member h (by rw [takeEq]; exact List.mem_cons_self) first

/-- **The run**: from the initial state of `a.0 | ā.0`, silent firings and then one firing of the rule of a
reaction reach a state that hosts `0`. -/
theorem run : ∃ (s₁ : SoupState sig) (f : SoupFiring (compile derived) s₁),
    Relation.ReflTransGen (SilentStep (soupTarget derived) derived.Hosts (fun _ => derived.potential)
      (derived.stateOf pair)) (initialState former pair) s₁ ∧
    (∃ x ∈ derived.reactions, f.rule = former.reactionRule x) ∧
    f.Admits (knowledgeOf derived.similarity) s₁ ∧
    derived.Hosts (derived.stateOf former.unitT) (f.result (knowledgeOf derived.similarity) s₁) :=
  admissible.step_answered (soupHosting_initial derived admissible pair) pair_steps

/-- Every reaction of prefix CCS takes a member. -/
theorem takes : ∀ r ∈ derived.reactions, r.take ≠ [] := by
  intro r member
  rcases List.mem_cons.mp member with rfl | member
  · exact List.cons_ne_nil _ _
  · obtain rfl := List.mem_singleton.mp member
    exact List.cons_ne_nil _ _

/-- **Negative: `0` has no step.** -/
theorem null_has_no_step (b : (soupSource derived).Term) :
    ¬ (soupSource derived).Step (derived.stateOf former.unitT) b := by
  intro step
  obtain ⟨r, member, h, rest, w, taken, -, -⟩ := derived.step_from step
  have le : derived.takenClasses r h ≤ derived.takenClasses r h + rest := le_self_add
  rw [← taken, derived.soup_unitT] at le
  exact derived.takenClasses_ne_zero r h (takes r member) (Multiset.le_zero.mp le)

/-! ### Why a taken unit is refused -/

/-- The rule that takes the unit has no unknown. -/
def idleSites : List (String × MetaArity sig) := []

/-- **The reaction that takes the unit**: take `0`, make `0`. -/
abbrev idle : Reaction sig former.proc where
  frame := ⟨Fin 0, fun i => (idleSites.get i).2⟩
  take := [former.unitT]
  make := [former.unitT]
  spelling i := (idleSites.get i).1

/-- **It is the derivation's reading of the refused rule** (`ccsIdleRule`). -/
theorem reads_idle :
    (readFrom lexicon [] false former.proc ⟨"Idle", [.apply "CNil" []], [.apply "CNil" []], some "rest"⟩).map
      ReadReaction.reaction = some idle := rfl

/-- **Prefix CCS with the reaction that takes the unit**: the presentation the derivation computes from `ccsIdle`
without the recognizer's check on taken members. -/
abbrev derivedIdle : Presentation sig where
  former := former
  reactions := [react, tau, idle]
  similarity := syntactic sig

/-- Its reactions are those of prefix CCS and the reaction that takes the unit. -/
theorem derivedIdle_reactions : derivedIdle.reactions = derived.reactions ++ [idle] := rfl

/-- It violates `takes_members`. -/
theorem derivedIdle_violates : ¬ ∀ x ∈ derivedIdle.reactions, ∀ (h : Grounding sig x.frame), ∀ t ∈ x.take,
    derivedIdle.former.IsMember (instantiate h t) := fun members =>
  (members idle (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
    (fun i => i.elim0) former.unitT (List.mem_singleton_self _)).1 (former.instantiate_unitT _)

/-- Every source run from `0` ends: it has no step. -/
theorem derivedIdle_terminates :
    Acc (fun after before => (soupSource derivedIdle).Step before after) (derivedIdle.stateOf former.unitT) :=
  derivedIdle.terminal_of_soup_zero _ derivedIdle.soup_unitT fun r member => by
    rcases List.mem_cons.mp member with rfl | member
    · exact List.cons_ne_nil _ _
    · rcases List.mem_cons.mp member with rfl | member
      · exact List.cons_ne_nil _ _
      · obtain rfl := List.mem_singleton.mp member
        exact List.cons_ne_nil _ _

/-- The program has a run from `0` that does not end. -/
theorem derivedIdle_diverges :
    ¬ Acc (fun next state => (soupTarget derivedIdle).Step state next) (initialState former former.unitT) :=
  derivedIdle.diverges_of_recurrent {v | v = former.unitT} (by
    rintro v rfl
    exact ⟨idle, fun i => i.elim0, former.unitT,
      derivedIdle.reaction_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))),
      congrArg (fun t => [t]) (former.instantiate_unitT _), derivedIdle.similar_refl _, former.unitT, rfl,
      (congrArg (fun t => former.unitT ∈ [t]) (former.instantiate_unitT (fun i : Fin 0 => i.elim0))).mpr
        (List.mem_singleton_self _)⟩) rfl

/-- **The refusal is forced**: with the reaction that takes the unit, no weak correspondence hosts `0` at its
initial state. -/
theorem derivedIdle_not_hosted (C : WeakCorrespondence (soupSource derivedIdle) (soupTarget derivedIdle)) :
    ¬ C.related (derivedIdle.stateOf former.unitT) (initialState former former.unitT) :=
  derivedIdle.not_hosted_of_diverges derivedIdle_terminates derivedIdle_diverges C

end Ccs

#print axioms ccsWithSums_not_derived
#print axioms ccsIdle_not_derived
#print axioms ccsEmptyBag_not_derived
#print axioms ccsAny_refused
#print axioms everyStringSignature_isEmpty
#print axioms ccsEveryString_not_hosted
#print axioms Ccs.derives
#print axioms Ccs.admissible
#print axioms Ccs.hosting
#print axioms Ccs.pair_steps
#print axioms Ccs.no_reaction_at_start
#print axioms Ccs.run
#print axioms Ccs.null_has_no_step
#print axioms Ccs.reads_idle
#print axioms Ccs.derivedIdle_violates
#print axioms Ccs.derivedIdle_not_hosted

end Mettapedia.GSLT.Compilation.Hosting.Soup
