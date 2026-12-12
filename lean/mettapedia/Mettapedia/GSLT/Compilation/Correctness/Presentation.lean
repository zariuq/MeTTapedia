module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.FiringDerivations
public import Mettapedia.GSLT.Compilation.Hosting.Premises.ContextualInference

/-!
# The compilation of an inductive GSLT to the transform step is correct

**The class.** An inductive GSLT is given by a presentation (`Presentation`): a type of rule
occurrences, its sites, and at each site an ordered inference over the contextual judgments of a
binding signature (`ContextualInference`). The signature is second-order abstract syntax: binders,
object contexts, capture-avoiding substitution and metavariables with parameter contexts are native.
A judgment has a head and intrinsically sorted arguments in an object context. The step judgment of a
GSLT is one head; relations, typing and conversion judgments are others. A premise at an extended object
context is a premise under binders; its new variables are fresh by construction. There may be infinitely
many sites, for instance one rule per ambient context; finite presentations are the compact case.

**The source relation.** A presentation derives the least set of judgments closed under every
instance of every rule occurrence (`Holds`). Its proofs are ordered inference trees whose nodes are
instances: a site, an assignment of the rule's unknowns, and the ordered citations of its premises
(`Instance`, `inferences`).

**The compilation** (`compile`) keeps the sites: the rule at a site is the inference read as one
transform rule that reads its premises in order and makes its conclusion
(`ContextualInference.compile`). The compiled rule reads back to the source rule (`readBack_compile`),
so the compilation is one to one (`compile_one_to_one`).

**The target relation.** The transform step of the compiled program is the contextual step of
constraint multiset rewriting (`RuleSyntax.step` over declaration frames). Calls are layered on it: a
call at a rule occurrence fires the compiled rule in the occurrence's entry world, which presents the
rule's ordered premise schemata (`premiseWorld`). The firing must be admitted by the step; one
contextual assignment observes its made atom as the answer and each read occurrence as a cited premise
(`FiringClosure.Choice.realizes`). The answers are the least closure of these firings (`Call`,
`firings`).

**The theorem** (`compile_correct`), for every presentation and every labelling of answers by
judgments, with no hypothesis of determinism:

* **(a)** the compiled program's call program is the source's (`calls_eq`); hence the transform step
  answers exactly what the presentation derives (`leastModel_eq`, and `transform_iff_holds` when every
  judgment is a label);
* **(b)** one source rule gives one transform rule, at the same site (`compile_one_to_one`);
* **(c)** every admitted firing carries the source rule's site and ordered premise citations, and every
  source instance is such a firing (`instance_of_call`, `call_of_instance`); the derivations of the two
  sides have the same call traces, node by node (`derivation_trace_iff`).

**Non-determinism.** Nothing selects among rules, instances or citations: overlapping rules, several
instances of one rule and several proofs of one judgment all remain, each with its own trace. A strategy
that decides these choices is a sub-relation of this one (`Extensions.StrategySection.kept_le`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.OSLF.Binding (Signature Ctx)
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Interface (Frames)
open Interface.Frames (Frame)
open RuleSyntax (Program State)
open RuleSyntax.Contextual (declarations)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits (Enabled)
open Hosting.Premises (ContextualInference)
open Hosting.Premises.CallReturn (OrderedRuleSystem Walk)
open Hosting.Premises.CallReturn.FiringClosure (Choice)
open Mettapedia.TypeTheory (IndexedPolynomial)

variable {S : Signature} {Head : Type} {arity : Head → List (Ctx S × S.Srt)}

/-- **An inductive GSLT, presented**: its rule occurrences (sites) and, at each, an ordered inference
over the contextual judgments of a binding signature. -/
structure Presentation (arity : Head → List (Ctx S × S.Srt)) where
  Site : Type
  rule : Site → ContextualInference arity

namespace Presentation

/-! ## The source relation -/

/-- **What a presentation derives**: the least set of judgments at the object frame `B` closed under
every instance of every rule occurrence. -/
inductive Holds (G : Presentation arity) {B : Frame S} : Judgment arity B → Prop
  | rule (site : G.Site) (assignment : Assignment (G.rule site).frame.arity B.arity) :
      (∀ premise ∈ (G.rule site).premises, Holds G (premise.instantiate assignment)) →
      Holds G ((G.rule site).conclusion.instantiate assignment)

variable (G : Presentation arity) {B : Frame S} {Request Value : Type}
  (label : Request → Value → Judgment arity B)

/-- **An instance of a rule occurrence answering `(q, v)`**: an assignment of the rule's unknowns at
which its conclusion is the label of `(q, v)`, and the ordered citations whose labels are its premises
at that assignment. -/
structure Instance (q : Request) (v : Value) where
  site : G.Site
  assignment : Assignment (G.rule site).frame.arity B.arity
  premises : List (Request × Value)
  concludes : (G.rule site).conclusion.instantiate assignment = label q v
  cites : List.Forall₂ (fun premise citation => premise.instantiate assignment = label citation.1 citation.2)
    (G.rule site).premises premises

/-- **The source as an ordered inference system**: a rule answering `(q, v)` is an instance, with its
site and its ordered premise citations. -/
def inferences : OrderedRuleSystem Request Value G.Site where
  Rule answer := G.Instance label answer.1 answer.2
  premises instance_ := instance_.premises
  site instance_ := instance_.site

/-! ## The compilation -/

/-- **The compilation**: at each site, the source inference read as one transform rule that reads the
premises in order and makes the conclusion. -/
def compile : Program.{1, 0, 0} (Judgment arity) where
  Site := G.Site
  rule site := (G.rule site).compile

/-- **Reading a transform rule back**: a rule that takes nothing, tells nothing, checks nothing,
collects nothing and makes one atom is the inference that reads its reads and concludes its made
atom. Any other rule reads back to nothing. -/
def readBack (rule : RuleSyntax.Rule (Judgment arity)) : Option (ContextualInference arity) :=
  match rule.body.take, rule.body.tell, rule.body.checks, rule.body.produce, rule.collect with
  | [], [], [], [conclusion], [] => some ⟨rule.locals, rule.body.read, conclusion⟩
  | _, _, _, _, _ => none

omit G in
/-- A compiled rule reads back to its source. -/
theorem readBack_compile (source : ContextualInference arity) : readBack source.compile = some source := rfl

omit G in
/-- **The compilation of a rule is injective.** -/
theorem compileRule_injective : Function.Injective (ContextualInference.compile (arity := arity)) := by
  intro first second same
  have back := congrArg readBack same
  rw [readBack_compile, readBack_compile] at back
  exact Option.some.inj back

/-- **(b) One source rule gives one transform rule**: the compiled program has the presentation's sites,
and the transform rule at each site reads back to the source rule there. -/
theorem compile_one_to_one :
    G.compile.Site = G.Site ∧ ∀ site : G.Site, readBack (G.compile.rule site) = some (G.rule site) :=
  ⟨rfl, fun _ => rfl⟩

/-! ## The transform step of the compiled program, with calls -/

/-- The identities at which a rule's premises are present: `some k` for the `k`-th premise. -/
def premiseReads (source : ContextualInference arity) : List (Option ℕ) :=
  (List.range source.premises.length).map some

/-- **The entry world of a rule occurrence**: its ordered premise schemata, present at the rule's own
frame, with no knowledge. The identity `none` is free for the atom a firing makes. -/
def premiseWorld (source : ContextualInference arity) : State (Judgment arity) (Option ℕ) where
  frame := source.frame
  knowledge := []
  present := (premiseReads source).toFinset
  label place := match place with
    | some k => source.premises.getD k source.conclusion
    | none => source.conclusion

/-- **A call answered by the transform step at a rule occurrence**: a firing of the compiled program in
that occurrence's entry world, admitted by the step and observed at `(q, v)` through one contextual
assignment (`Choice.realizes`), which fires the rule at that site. Its premises are the ordered
citations of the occurrences it reads. -/
structure Call (q : Request) (v : Value) where
  site : G.Site
  choice : Choice (E := declarations S) (P := G.compile) (Value := Value)
    (fun _ : Request => premiseWorld (G.rule site)) (b := B) q
  realized : choice.realizes (judgmentFrames arity) label
  answers : choice.result = v
  atSite : choice.firing.site = site

/-- **The transform step's calls as an ordered inference system**: a rule answering `(q, v)` is a call,
with its site and its ordered premise citations. -/
def firings : OrderedRuleSystem Request Value G.Site where
  Rule answer := G.Call label answer.1 answer.2
  premises call := call.choice.premises
  site call := call.site

/-! ## Firings and instances -/

variable {G label}

/-- **Soundness of one firing**, in any entry world: an admitted firing of the compiled rule at a site,
observed through an assignment, is an instance of the source rule there. Its assignment is the firing's
assignment after its opening, and its citations are the firing's. -/
theorem instance_of_choice {world : Request → State (Judgment arity) (Option ℕ)} {q : Request}
    (choice : Choice (E := declarations S) (P := G.compile) (Value := Value) world (b := B) q)
    (realized : choice.realizes (judgmentFrames arity) label) {site : G.Site}
    (atSite : choice.firing.site = site) :
    ∃ assignment : Assignment (G.rule site).frame.arity B.arity,
      (G.rule site).conclusion.instantiate assignment = label q choice.result ∧
      List.Forall₂ (fun premise citation => premise.instantiate assignment = label citation.1 citation.2)
        (G.rule site).premises choice.premises := by
  have reads := Choice.observes_reads (judgmentFrames arity) label realized
  obtain ⟨term, member, produced⟩ := Choice.observes_produced (judgmentFrames arity) label realized
  obtain ⟨⟨rule, ⟨index, onSite⟩, ext, opening, selection, seen⟩, σ, output, result, premises⟩ := choice
  subst onSite
  change index = site at atSite
  subst atSite
  refine ⟨Assignment.compose σ opening, ?_, ?_⟩
  · have isConclusion : term = (G.rule index).conclusion := List.mem_singleton.mp member
    subst isConclusion
    exact ((judgmentFrames arity).act_comp σ opening _).trans produced
  · exact reads.imp fun premise _ observed =>
      ((judgmentFrames arity).act_comp σ opening premise).trans observed

/-- **(c) Every call carries an instance with its site and its ordered citations.** -/
theorem instance_of_call {q : Request} {v : Value} (call : G.Call label q v) :
    ∃ instance_ : G.Instance label q v, instance_.site = call.site ∧ instance_.premises = call.choice.premises := by
  obtain ⟨assignment, concludes, cites⟩ := instance_of_choice call.choice call.realized call.atSite
  exact ⟨⟨call.site, assignment, call.choice.premises, concludes.trans (congrArg (label q) call.answers), cites⟩,
    rfl, rfl⟩

private theorem forall₂_premiseReads {α : Type} {R : α → Option ℕ → Prop} :
    ∀ {items : List α}, (∀ (k : ℕ) (inside : k < items.length), R items[k] (some k)) →
      List.Forall₂ R items ((List.range items.length).map some) := by
  intro items each
  refine List.forall₂_iff_get.mpr ⟨by simp, ?_⟩
  intro k first second
  simpa using each k first

private theorem premiseWorld_label (source : ContextualInference arity) (k : ℕ)
    (inside : k < source.premises.length) :
    (premiseWorld source).label (some k) = source.premises[k] := by
  simp [premiseWorld, List.getD_eq_getElem?_getD, inside]

private theorem premiseWorld_enabled (source : ContextualInference arity) :
    Enabled (fun _ : Option ℕ => ()) (premiseWorld source).present
      ((⟨[], premiseReads source, [none]⟩ : Selection (Option ℕ)).commit (T := Unit)) := by
  constructor <;> simp [premiseWorld, premiseReads, Selection.commit]

/-- **(c) Every instance is a call**: the canonical firing of the compiled rule in the occurrence's
entry world, reading its premises in order, realizes the instance with the same site and citations. -/
theorem call_of_instance {q : Request} {v : Value} (instance_ : G.Instance label q v) :
    ∃ call : G.Call label q v, call.site = instance_.site ∧ call.choice.premises = instance_.premises := by
  let source := G.rule instance_.site
  let τ := instance_.assignment
  let choice := ContextualInference.choice (world := fun _ : Request => premiseWorld source) (question := q)
    (P := G.compile) (source := source) ⟨instance_.site, rfl⟩ (premiseReads source) none τ τ
    instance_.premises v
  have realized : choice.realizes (judgmentFrames arity) label := by
    refine (ContextualInference.choice_iff (world := fun _ : Request => premiseWorld source) (question := q)
      (P := G.compile) (source := source) ⟨instance_.site, rfl⟩ (premiseReads source) none τ τ
      instance_.premises v label).mpr ⟨premiseWorld_enabled source, (fun _ member => nomatch member), ?_,
        instance_.concludes, ?_⟩
    · exact forall₂_premiseReads fun k inside => by
        change source.premises[k].instantiate τ = ((premiseWorld source).label (some k)).instantiate τ
        rw [premiseWorld_label source k inside]
    · have aligned : source.premises.length = instance_.premises.length := instance_.cites.length_eq
      have cited := forall₂_premiseReads (items := instance_.premises) (R := fun citation place =>
        ((premiseWorld source).label place).instantiate τ = label citation.1 citation.2) (by
          intro k inside
          have inRule : k < source.premises.length := aligned ▸ inside
          rw [premiseWorld_label source k inRule]
          simpa using (List.forall₂_iff_get.mp instance_.cites).2 k inRule inside)
      rw [← aligned] at cited
      exact cited
  exact ⟨⟨instance_.site, choice, realized, rfl, rfl⟩, rfl, rfl⟩

/-! ## The correctness theorem -/

variable (G label) [DecidableEq Value]

/-- **The compiled program's calls are the presentation's**: at every request, a rule occurrence and an
ordered list of premise citations enter the calls of the transform step exactly when they enter the
calls of the source inferences. -/
theorem calls_eq : (G.firings label).calls = (G.inferences label).calls := by
  have entries : ∀ (q : Request) (site : G.Site)
      (body : Hosting.Premises.CallReturn.Body Request Value PEmpty),
      (G.firings label).calls.entry q site body ↔ (G.inferences label).calls.entry q site body := by
    intro q site body
    constructor
    · rintro ⟨value, call, rfl, rfl⟩
      obtain ⟨instance_, sameSite, samePremises⟩ := instance_of_call call
      exact ⟨value, instance_, sameSite, by
        change Hosting.Premises.CallReturn.requestBody call.choice.premises value =
          Hosting.Premises.CallReturn.requestBody instance_.premises value
        rw [samePremises]⟩
    · rintro ⟨value, instance_, rfl, rfl⟩
      obtain ⟨call, sameSite, samePremises⟩ := call_of_instance instance_
      exact ⟨value, call, sameSite, by
        change Hosting.Premises.CallReturn.requestBody instance_.premises value =
          Hosting.Premises.CallReturn.requestBody call.choice.premises value
        rw [samePremises]⟩
  change Hosting.Premises.CallReturn.Program.mk _ _ _ = Hosting.Premises.CallReturn.Program.mk _ _ _
  congr 1
  funext q site body
  exact propext (entries q site body)

/-- **(a) The relations coincide**: the transform step of the compiled program answers `(q, v)` exactly
when the presentation's inferences do. -/
theorem leastModel_eq : (G.firings label).calls.leastModel = (G.inferences label).calls.leastModel := by
  rw [calls_eq]

/-- **(c) Derivations correspond trace by trace**: a call trace, with its rule sites, its requests and
its ordered premise replies, is the trace of a derivation by the transform step exactly when it is the
trace of a source derivation. -/
theorem derivation_trace_iff (q : Request) (v : Value)
    (path : OrderedRuleSystem.Trace Request Value G.Site) :
    (∃ proof : (G.firings label).Derivation q v, OrderedRuleSystem.Derivation.trace _ proof = path) ↔
      ∃ proof : (G.inferences label).Derivation q v, OrderedRuleSystem.Derivation.trace _ proof = path := by
  rw [← OrderedRuleSystem.walk_iff_derivation_trace, ← OrderedRuleSystem.walk_iff_derivation_trace,
    calls_eq]

/-! ## The source relation is the least model of its inferences -/

variable {G label}

omit [DecidableEq Value] in
/-- A source derivation derives its label. -/
theorem holds_of_derivation {answer : Request × Value}
    (proof : (G.inferences label).signature.Fix () answer) : G.Holds (label answer.1 answer.2) := by
  refine IndexedPolynomial.Fix.eliminate (G.inferences label).signature
    (fun _ answer _ => G.Holds (label answer.1 answer.2)) ?_ () answer proof
  intro _ answer instance_ _ ih
  change G.Instance label answer.1 answer.2 at instance_
  change ∀ position : Fin instance_.premises.length,
    G.Holds (label instance_.premises[position].1 instance_.premises[position].2) at ih
  rw [← instance_.concludes]
  refine Holds.rule instance_.site instance_.assignment fun premise member => ?_
  obtain ⟨k, inside, rfl⟩ := List.getElem_of_mem member
  have aligned : (G.rule instance_.site).premises.length = instance_.premises.length :=
    instance_.cites.length_eq
  have same := (List.forall₂_iff_get.mp instance_.cites).2 k inside (aligned ▸ inside)
  simp only [List.get_eq_getElem] at same
  rw [same]
  exact ih ⟨k, aligned ▸ inside⟩

omit [DecidableEq Value] in
/-- A judgment the presentation derives has a source derivation at every request and answer it labels,
when every judgment is a label. -/
theorem derivation_of_holds (surjective : ∀ judgment : Judgment arity B, ∃ q v, label q v = judgment)
    {judgment : Judgment arity B} (holds : G.Holds judgment) :
    ∀ q v, label q v = judgment → Nonempty ((G.inferences label).Derivation q v) := by
  classical
  let pick (j : Judgment arity B) : Request × Value :=
    ⟨(surjective j).choose, (surjective j).choose_spec.choose⟩
  have picked (j : Judgment arity B) : label (pick j).1 (pick j).2 = j :=
    (surjective j).choose_spec.choose_spec
  induction holds with
  | rule site assignment _ ih =>
      intro q v labelled
      let citations := (G.rule site).premises.map fun premise => pick (premise.instantiate assignment)
      have cites : List.Forall₂ (fun premise citation => premise.instantiate assignment = label citation.1 citation.2)
          (G.rule site).premises citations := by
        refine List.forall₂_iff_get.mpr ⟨by simp [citations], fun k first second => ?_⟩
        simp only [List.get_eq_getElem, citations, List.getElem_map]
        exact (picked _).symm
      let instance_ : G.Instance label q v := ⟨site, assignment, citations, labelled.symm, cites⟩
      have child (k : Fin citations.length) :
          Nonempty ((G.inferences label).Derivation citations[k].1 citations[k].2) := by
        have inside : k.val < (G.rule site).premises.length := by simpa [citations] using k.isLt
        have entry : citations[k] = pick (((G.rule site).premises[k.val]'inside).instantiate assignment) := by
          simp [citations]
        refine ih _ (List.getElem_mem inside) _ _ ?_
        rw [entry]
        exact picked _
      exact ⟨IndexedPolynomial.Fix.roll (polynomial := (G.inferences label).signature) instance_
        fun k => Classical.choice (child k)⟩

/-- **The source inferences derive exactly what the presentation derives**, when every judgment is a
label. -/
theorem inferences_iff_holds (surjective : ∀ judgment : Judgment arity B, ∃ q v, label q v = judgment)
    (q : Request) (v : Value) :
    (G.inferences label).calls.leastModel q v ↔ G.Holds (label q v) := by
  rw [← OrderedRuleSystem.nonempty_derivation_iff_leastModel]
  exact ⟨fun ⟨proof⟩ => holds_of_derivation proof,
    fun holds => derivation_of_holds surjective holds q v rfl⟩

variable (G label)

/-- **(a) The transform step of the compiled program answers exactly the judgments the presentation
derives**, when every judgment is a label. -/
theorem transform_iff_holds (surjective : ∀ judgment : Judgment arity B, ∃ q v, label q v = judgment)
    (q : Request) (v : Value) :
    (G.firings label).calls.leastModel q v ↔ G.Holds (label q v) := by
  rw [leastModel_eq]
  exact inferences_iff_holds surjective q v

/-- **The compilation of an inductive GSLT to the transform step is correct**, with no hypothesis of
determinism:

* **(a)** the transform step of the compiled program answers exactly what the source inferences
  answer;
* **(b)** the compiled program has the source's sites, and its rule at each site reads back to the source
  rule there;
* **(c)** every admitted firing carries an instance with the same site and the same ordered premise
  citations, and conversely; derivations on both sides have the same call traces. -/
theorem compile_correct :
    (G.firings label).calls.leastModel = (G.inferences label).calls.leastModel ∧
    (G.compile.Site = G.Site ∧ ∀ site : G.Site, readBack (G.compile.rule site) = some (G.rule site)) ∧
    (∀ (q : Request) (v : Value) (call : G.Call label q v),
      ∃ instance_ : G.Instance label q v, instance_.site = call.site ∧ instance_.premises = call.choice.premises) ∧
    (∀ (q : Request) (v : Value) (instance_ : G.Instance label q v),
      ∃ call : G.Call label q v, call.site = instance_.site ∧ call.choice.premises = instance_.premises) ∧
    ∀ (q : Request) (v : Value) (path : OrderedRuleSystem.Trace Request Value G.Site),
      (∃ proof : (G.firings label).Derivation q v, OrderedRuleSystem.Derivation.trace _ proof = path) ↔
        ∃ proof : (G.inferences label).Derivation q v, OrderedRuleSystem.Derivation.trace _ proof = path :=
  ⟨leastModel_eq G label, compile_one_to_one G, fun _ _ => instance_of_call, fun _ _ => call_of_instance,
    derivation_trace_iff G label⟩

/-! ## Growing presentations

An inductive GSLT may have infinitely many rule occurrences. It is then the directed union of its finite
stages. Maps of presentations (`Hom`) keep the rule at each site; extensions of a theory by new rules and
renamings of rule occurrences are maps. Derivation, and so the transform step of the compiled program,
is carried along every map (`Holds.map`, `transform_map`). The stage on a set of sites (`restrict`)
compiles to the compiled program on those sites (`compile_restrict`). Derivation is finitary: a judgment
is derived exactly when some finite stage derives it (`holds_iff_finite`), and for any directed family of
stages that covers the sites, exactly when one stage derives it (`holds_iff_directed`); likewise on the
transform step (`transform_iff_finite`, `transform_iff_directed`). Maps here keep the signature and the
judgment heads; maps that translate sorts, operators or heads are not treated. -/

section Growth

/-! ## Maps of presentations -/

/-- **A map of presentations**: each site goes to a site holding the same rule. -/
structure Hom (G H : Presentation arity) where
  map : G.Site → H.Site
  rule_map : ∀ site, H.rule (map site) = G.rule site

/-- The identity map. -/
def Hom.id (G : Presentation arity) : Hom G G := ⟨fun site => site, fun _ => rfl⟩

/-- Maps compose. -/
def Hom.comp {G H K : Presentation arity} (second : Hom H K) (first : Hom G H) : Hom G K :=
  ⟨fun site => second.map (first.map site), fun site => (second.rule_map _).trans (first.rule_map site)⟩

/-- A rule occurrence derives the instances of any inference equal to its rule. -/
theorem Holds.of_rule_eq {H : Presentation arity} {source : ContextualInference arity} (site : H.Site)
    (same : H.rule site = source) (assignment : Assignment source.frame.arity B.arity)
    (premises : ∀ premise ∈ source.premises, H.Holds (premise.instantiate assignment)) :
    H.Holds (source.conclusion.instantiate assignment) := by
  subst same
  exact Holds.rule site assignment premises

/-- **Derivation is carried along every map of presentations.** -/
theorem Holds.map {G H : Presentation arity} (φ : Hom G H) {judgment : Judgment arity B}
    (holds : G.Holds judgment) : H.Holds judgment := by
  induction holds with
  | rule site assignment _ ih =>
      exact Holds.of_rule_eq (φ.map site) (φ.rule_map site) assignment ih

/-! ## Stages -/

/-- **The stage on a set of sites**: the sub-presentation keeping exactly those rule occurrences. -/
def restrict (sites : Set G.Site) : Presentation arity :=
  ⟨sites, fun site => G.rule site.1⟩

/-- **The compilation commutes with stages**: the compiled stage holds, at each of its sites, the rule
of the compiled presentation there. -/
theorem compile_restrict (sites : Set G.Site) (site : sites) :
    (G.restrict sites).compile.rule site = G.compile.rule site.1 :=
  rfl

/-- A stage includes into the presentation. -/
def restrictHom (sites : Set G.Site) : Hom (G.restrict sites) G :=
  ⟨Subtype.val, fun _ => rfl⟩

/-- A stage includes into a larger stage. -/
def restrictMono {small large : Set G.Site} (inside : small ⊆ large) :
    Hom (G.restrict small) (G.restrict large) :=
  ⟨fun site => ⟨site.1, inside site.2⟩, fun _ => rfl⟩

/-- **Derivation is finitary**: a judgment is derived exactly when it is derived by the stage on some
finite set of sites. -/
theorem holds_iff_finite {judgment : Judgment arity B} :
    G.Holds judgment ↔ ∃ finite : Finset G.Site, (G.restrict ↑finite).Holds judgment := by
  classical
  constructor
  · intro holds
    induction holds with
    | rule site assignment _ ih =>
        choose stage derived using ih
        let used : Finset G.Site := insert site
          ((G.rule site).premises.attach.toFinset.biUnion fun premise => stage premise.1 premise.2)
        refine ⟨used, Holds.rule (G := G.restrict ↑used) ⟨site, Finset.mem_insert_self _ _⟩ assignment
          fun premise member => ?_⟩
        have inside : (↑(stage premise member) : Set G.Site) ⊆ ↑used := by
          intro other found
          exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
            ⟨⟨premise, member⟩, List.mem_toFinset.mpr (List.mem_attach _ _), found⟩)
        exact Holds.map (G.restrictMono inside) (derived premise member)
  · rintro ⟨finite, derived⟩
    exact Holds.map (G.restrictHom ↑finite) derived

/-- **Directed growth**: for a directed family of stages covering the sites, a judgment is derived
exactly when one stage derives it. -/
theorem holds_iff_directed {Index : Type} [Nonempty Index] (stage : Index → Set G.Site)
    (directed : Directed (· ⊆ ·) stage) (covers : ∀ site, ∃ index, site ∈ stage index)
    {judgment : Judgment arity B} :
    G.Holds judgment ↔ ∃ index, (G.restrict (stage index)).Holds judgment := by
  classical
  constructor
  · intro holds
    have gathered : ∀ finite : Finset G.Site, ∃ index, (↑finite : Set G.Site) ⊆ stage index := by
      intro finite
      induction finite using Finset.induction_on with
      | empty => exact ⟨Classical.arbitrary Index, by simp⟩
      | insert site rest _ ih =>
          obtain ⟨first, restInside⟩ := ih
          obtain ⟨second, siteInside⟩ := covers site
          obtain ⟨both, firstBelow, secondBelow⟩ := directed first second
          refine ⟨both, ?_⟩
          intro other found
          rcases Finset.mem_insert.mp found with rfl | later
          · exact secondBelow siteInside
          · exact firstBelow (restInside later)
    obtain ⟨finite, derived⟩ := (G.holds_iff_finite).mp holds
    obtain ⟨index, inside⟩ := gathered finite
    exact ⟨index, Holds.map (G.restrictMono inside) derived⟩
  · rintro ⟨index, derived⟩
    exact Holds.map (G.restrictHom (stage index)) derived

/-! ## On the transform step -/

/-- **The transform step is carried along every map of presentations**, when every judgment is a
label. -/
theorem transform_map {H : Presentation arity} (φ : Hom G H)
    (surjective : ∀ judgment : Judgment arity B, ∃ q v, label q v = judgment) {q : Request} {v : Value}
    (answered : (G.firings label).calls.leastModel q v) : (H.firings label).calls.leastModel q v :=
  (H.transform_iff_holds label surjective q v).mpr
    (Holds.map φ ((G.transform_iff_holds label surjective q v).mp answered))

/-- **The transform step of a compiled presentation is finitary**: it answers `(q, v)` exactly when the
transform step of the compiled program of some finite stage does. -/
theorem transform_iff_finite (surjective : ∀ judgment : Judgment arity B, ∃ q v, label q v = judgment)
    (q : Request) (v : Value) :
    (G.firings label).calls.leastModel q v ↔
      ∃ finite : Finset G.Site, ((G.restrict ↑finite).firings label).calls.leastModel q v := by
  rw [G.transform_iff_holds label surjective, G.holds_iff_finite]
  exact exists_congr fun finite => ((G.restrict ↑finite).transform_iff_holds label surjective q v).symm

/-- **Directed growth on the transform step**: for a directed family of stages covering the sites, the
transform step of the compiled presentation answers `(q, v)` exactly when that of one compiled stage
does. -/
theorem transform_iff_directed (surjective : ∀ judgment : Judgment arity B, ∃ q v, label q v = judgment)
    {Index : Type} [Nonempty Index] (stage : Index → Set G.Site) (directed : Directed (· ⊆ ·) stage)
    (covers : ∀ site, ∃ index, site ∈ stage index) (q : Request) (v : Value) :
    (G.firings label).calls.leastModel q v ↔
      ∃ index, ((G.restrict (stage index)).firings label).calls.leastModel q v := by
  rw [G.transform_iff_holds label surjective, G.holds_iff_directed stage directed covers]
  exact exists_congr fun index => ((G.restrict (stage index)).transform_iff_holds label surjective q v).symm

end Growth

end Presentation

#print axioms Presentation.calls_eq
#print axioms Presentation.transform_iff_holds
#print axioms Presentation.compile_correct
#print axioms Presentation.compileRule_injective
#print axioms Presentation.holds_iff_finite
#print axioms Presentation.holds_iff_directed
#print axioms Presentation.transform_iff_finite
#print axioms Presentation.transform_iff_directed
#print axioms Presentation.transform_map


end Mettapedia.GSLT.Compilation.Correctness
