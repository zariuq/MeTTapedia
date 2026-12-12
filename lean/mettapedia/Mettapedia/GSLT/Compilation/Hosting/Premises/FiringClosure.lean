module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.OrderedDerivations
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Core

/-!
# Call closure of observed firings

A request selects its entry world. Each answer cites one actual firing
and one made occurrence. The premises are the ordered readings of the
firing's selected occurrences, seen through the same contextual
assignment as the answer. A call checks those readings through other
calls before returning the observation of the firing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn.FiringClosure

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Interface (Frames)
open RuleSyntax

universe uO uT uH uE uOcc u

variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}
  {O : Type uOcc} [DecidableEq O] {E : Extensions.{uO, uH, uE} Hom}
  {P : RuleSyntax.Program.{uO, uT, u} Tm} {Request Value : Type u}

variable (X : Frames Tm Hom) (world : Request → RuleSyntax.State Tm O) {b : Obj}
  (label : Request → Value → Tm b)

structure Choice (q : Request) where
  firing : Firing O E P (world q).frame
  assignment : Hom (E.target firing.ext) b
  output : O
  result : Value
  premises : List (Request × Value)

variable {world} {q : Request}

def Choice.realizes (choice : Choice (E := E) (P := P) (Value := Value) world (b := b) q) : Prop :=
  let state := world q
  let f := choice.firing
  let σ := choice.assignment
  (RuleSyntax.step X O E P).Admits (s := state) f ∧
    X.Models σ (f.information X state) ∧
    choice.output ∈ f.selection.made ∧
    X.E (X.act σ ((f.result X state).label choice.output)) (label q choice.result) ∧
    List.Forall₂ (fun claim occurrence => X.E (X.act σ (f.row X state occurrence)) (label claim.1 claim.2))
      choice.premises f.selection.read

/-- Each cited premise observes the instance of its written read pattern,
in the order selected by the firing. -/
theorem Choice.observes_reads {choice : Choice (E := E) (P := P) (Value := Value) world (b := b) q}
    (realized : choice.realizes X label) :
    List.Forall₂ (fun pattern citation =>
      X.E (X.act choice.assignment (X.act choice.firing.opening pattern)) (label citation.1 citation.2))
      choice.firing.rule.body.read choice.premises := by
  let f := choice.firing
  have matched : f.rule.body.read.length = f.selection.read.length := realized.1.1.2.2.2.2.1
  have cited : List.Forall₂ (fun citation occurrence =>
      X.E (X.act choice.assignment (f.row X (world q) occurrence)) (label citation.1 citation.2))
      choice.premises f.selection.read := realized.2.2.2.2
  refine List.forall₂_iff_get.mpr ⟨matched.trans cited.length_eq.symm, ?_⟩
  intro i patternBound citationBound
  have readBound := matched ▸ patternBound
  have zipBound : i < ((f.opened X).read.zip f.selection.read).length := by
    simp only [Firing.opened, RuleInstance.map, List.length_zip, List.length_map, Nat.lt_min]
    exact ⟨patternBound, readBound⟩
  have selected := List.getElem_mem zipBound
  simp only [List.getElem_zip, Firing.opened, RuleInstance.map, List.getElem_map] at selected
  exact (X.equivalence b).trans (f.read_solved realized.2.1 selected)
    ((List.forall₂_iff_get.mp cited).2 i citationBound readBound)

/-- A reply observes an instance of a produced atom of the selected rule. -/
theorem Choice.observes_produced {choice : Choice (E := E) (P := P) (Value := Value) world (b := b) q}
    (realized : choice.realizes X label) :
    ∃ term ∈ choice.firing.rule.body.produce,
      X.E (X.act choice.assignment (X.act choice.firing.opening term)) (label q choice.result) := by
  let f := choice.firing
  have shapes : f.Shapes X (world q) := realized.1.1
  have lengths : f.selection.made.length = (f.opened X).produce.length := by
    change f.selection.made.length = (f.rule.body.produce.map (X.act f.opening)).length
    rw [List.length_map]
    exact shapes.2.2.2.2.2.1.symm
  have inZip : choice.output ∈ (f.selection.made.zip (f.opened X).produce).map Prod.fst := by
    rw [List.map_fst_zip lengths.le]
    exact realized.2.2.1
  obtain ⟨⟨made, opened⟩, zipped, selected⟩ := List.mem_map.mp inZip
  have output := f.result_label_made (X := X) (s := world q) shapes zipped
  change made = choice.output at selected
  rw [selected] at output
  have openedMember : opened ∈ f.rule.body.produce.map (X.act f.opening) :=
    (List.of_mem_zip zipped).2
  obtain ⟨written, member, rfl⟩ := List.mem_map.mp openedMember
  have observed := realized.2.2.2.1
  change X.E (X.act choice.assignment ((f.result X (world q)).label choice.output)) _ at observed
  rw [output] at observed
  exact ⟨written, member, observed⟩

variable (world) [DecidableEq Value]

/-- The witness retains the realized firing, including its selected occurrences. -/
def orderedRules : OrderedRuleSystem.{u, max uO uT uH uE uOcc u} Request Value P.Site where
  Rule answer := {choice : Choice (E := E) (P := P) (Value := Value) world (b := b) answer.1 //
    choice.realizes X label ∧ choice.result = answer.2}
  premises choice := choice.val.premises
  site choice := choice.val.firing.site

def calls : CallReturn.Program Request Value (PEmpty.{u+1}) P.Site :=
  (orderedRules (E := E) (P := P) X world label).calls

def consequence : Answers Request Value →o Answers Request Value where
  toFun answers q value :=
    ∃ choice : Choice (E := E) (P := P) (Value := Value) world (b := b) q,
      choice.realizes X label ∧ (∀ claim ∈ choice.premises, answers claim.1 claim.2) ∧
        choice.result = value
  monotone' := by
    rintro previous next more q value ⟨choice, firing, cites, returned⟩
    exact ⟨choice, firing, fun claim member => more claim.1 claim.2 (cites claim member), returned⟩

omit [DecidableEq Value] in
/-- The consequence operator respects equivalence of the reply labels.
Readback of a particular proof uses the rule occurrence and premise
citations carried by the firing. -/
theorem consequence_iff_of_equivalent_labels (A : Answers Request Value) {q : Request} {v w : Value}
    (equiv : X.E (label q v) (label q w)) :
    consequence (E := E) (P := P) X world label A q v ↔
      consequence (E := E) (P := P) X world label A q w := by
  suffices transport : ∀ {a c : Value}, X.E (label q a) (label q c) →
      consequence (E := E) (P := P) X world label A q a →
      consequence (E := E) (P := P) X world label A q c from
    ⟨transport equiv, transport ((X.equivalence _).symm equiv)⟩
  rintro a c same ⟨choice, realized, cited, rfl⟩
  obtain ⟨admitted, models, made, observed, read⟩ := realized
  exact ⟨{choice with result := c},
    ⟨admitted, models, made, (X.equivalence _).trans observed same, read⟩, cited, rfl⟩

omit [DecidableEq Value] in
theorem least_firing_closure_iff_of_equivalent_labels {q : Request} {v w : Value}
    (equiv : X.E (label q v) (label q w)) :
    (consequence (E := E) (P := P) X world label).lfp q v ↔
      (consequence (E := E) (P := P) X world label).lfp q w := by
  let next := consequence (E := E) (P := P) X world label
  change next.lfp q v ↔ next.lfp q w
  rw [← next.map_lfp]
  exact consequence_iff_of_equivalent_labels X world label next.lfp equiv

theorem consequence_eq :
    (calls (E := E) (P := P) X world label).consequence =
      consequence (E := E) (P := P) X world label := by
  ext answers q value
  let system := orderedRules (E := E) (P := P) X world label
  change (∃ site body,
      (∃ (result : Value) (rule : system.Rule (q, result)),
        system.site rule = site ∧ body = requestBody (system.premises rule) result) ∧
      (withoutFresh body).holdsIn PEmpty.elim answers value) ↔ _
  constructor
  · rintro ⟨_, _, ⟨result, ⟨choice, fired, reported⟩, _, rfl⟩, waited⟩
    rw [withoutFresh_requestBody, requestBody_holds] at waited
    exact ⟨choice, fired, waited.1, reported.trans waited.2⟩
  · rintro ⟨choice, fired, waited, returned⟩
    refine ⟨choice.firing.site, _, ⟨choice.result, ⟨choice, fired, rfl⟩, rfl, rfl⟩, ?_⟩
    rw [withoutFresh_requestBody, requestBody_holds]
    exact ⟨waited, returned⟩

theorem leastModel_eq :
    (calls (E := E) (P := P) X world label).leastModel =
      (consequence (E := E) (P := P) X world label).lfp :=
  congrArg OrderHom.lfp (consequence_eq (E := E) (P := P) X world label)

/-- Every finite call walk returns an observation of the least closure
of contextual firings, and every observation in that closure returns.
Each walk enters the actual rule occurrence used for that firing. -/
theorem walk_iff_firing_closure (q : Request) (v : Value) :
    (∃ trace, Walk (calls (E := E) (P := P) X world label)
        ⟨.call q, []⟩ trace ⟨.returned v, []⟩) ↔
      (consequence (E := E) (P := P) X world label).lfp q v := by
  rw [← leastModel_eq, Program.leastModel_iff_derivable, Program.derivable]
  exact exists_congr fun _ => walk_iff _

/-- The positive call closure is the union of the finite rounds of the
same firing consequence operator. The stages count nested proof rounds. -/
theorem walk_iff_finite_round (q : Request) (v : Value) :
    (∃ trace, Walk (calls (E := E) (P := P) X world label)
        ⟨.call q, []⟩ trace ⟨.returned v, []⟩) ↔
      ∃ depth, (consequence (E := E) (P := P) X world label)^[depth] ⊥ q v := by
  rw [walk_iff_firing_closure, ← leastModel_eq,
    Program.leastModel_eq_iSup_iterate_of_no_fresh _ rfl]
  simp only [consequence_eq, iSup_apply, iSup_Prop_eq]

#print axioms walk_iff_finite_round

omit [DecidableEq Value] in
theorem leaf_observed {q : Request} {choice : Choice (E := E) (P := P) world (b := b) q}
    (fired : choice.realizes X label) (leaf : choice.premises = []) :
    (consequence (E := E) (P := P) X world label).lfp q choice.result := by
  let next := consequence (E := E) (P := P) X world label
  have ready : next next.lfp q choice.result := ⟨choice, fired, by simp [leaf], rfl⟩
  exact next.map_lfp ▸ ready

omit [DecidableEq Value] in
theorem ungrounded_request (q : Request)
    (needs : ∀ choice : Choice (E := E) (P := P) world (b := b) q,
      choice.realizes X label → ∃ reply, (q, reply) ∈ choice.premises) (value : Value) :
    ¬ (consequence (E := E) (P := P) X world label).lfp q value := by
  let next := consequence (E := E) (P := P) X world label
  let without : Answers Request Value := fun request _ => request ≠ q
  have closed : next without ≤ without := by
    rintro request reply ⟨choice, fired, cited, _⟩ equal
    subst request
    obtain ⟨answer, required⟩ := needs choice fired
    exact cited (q, answer) required rfl
  exact fun present => next.lfp_le closed q value present rfl

#print axioms Choice.observes_reads
#print axioms walk_iff_firing_closure

end Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn.FiringClosure
