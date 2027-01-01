module

public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.Conversion

/-!
# Conversion evidence on codes

A generator, a label and a claim of the conversion rules are coded by a tag and the codes of their fields, and every
number is read as each of them (`Decode.generator`, `Decode.label`, `Decode.claim`); so their codes are injective.
Reading a claim with a label is computable on codes, uniformly in the index of a family of relation environments with
computable tuples and in the data of a language: its rewrite rules, its equations and the signatures of its
constructors (`rules_computable`). Hence:

* checking a certificate of conversion, of a step whose internal conversions are conversion, or of a step modulo the
  equations is computable on codes, uniformly in the same data (`certifies_computable'`);
* the rules read the environment only through the tuples a relation query is offered, and monotonically
  (`rules_mono`), so for environments approximated by stages, a claim is derivable exactly when it is derivable at
  some stage (`derivable_iff_stages`), and a certificate is valid exactly when it is valid at some stage
  (`certifies_iff_stages`); an environment approximates itself (`constantStages`);
* when the stages have uniformly computable tuples, valid certificates with their claims are enumerable on codes
  (`certified_enumerable`), and so are the derivable claims, uniformly in the index of the environment and in the
  data of the language (`derivable_enumerable`); so are conversion (`equivalent_enumerable`), steps whose internal
  conversions are conversion, with their witnesses (`stepValid_enumerable`), and steps modulo the equations
  (`stepModulo_enumerable`).

A one-line certificate shows a pattern convertible to itself, and the same line between different patterns
certifies nothing (`certifies_examples`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.Conversion

open Mettapedia.Computability
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (Bindings mergeBindings)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Witness Frame Inputs stepEndpoints bindParameter ruleReduct? StepValid
  Equivalent declaredBoundaryPolicy StepModulo)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.EquationClosure (ordinary instantiate needsAssignment guardFrame)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule)
open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching (Assignment reduct? bodies extendBodies?)
open Mettapedia.OSLF.MeTTaIL.RuleBinding (admittedFor)
open Mettapedia.OSLF.MeTTaIL.ContextualMatching (Test)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (readsRaw)
open CodeComputable

/-! ## Codes -/

/-- The fields of a claim of conversion, and of a step modulo the equations. -/
abbrev ConvFields := Pattern × Pattern
/-- The fields of a claim about a step, and of the label of a step modulo the equations. -/
abbrev StepFields := Pattern × Witness × Pattern
/-- The fields of a claim about a premise. -/
abbrev PremiseFields := Frame × Bindings × Premise × Witness × Bindings
/-- The fields of a claim about a list of premises. -/
abbrev PremisesFields := Frame × Bindings × List Premise × List Witness × Bindings
/-- The fields of a claim about the members of a quantified premise. -/
abbrev MembersFields := Frame × Bindings × String × Premise × List Pattern × List Witness
/-- The evidence that an assignment is captured. -/
abbrev Evidence := List Test × List (Aligned × (ℕ × ℕ))
/-- The fields of an equation read by the ordinary matcher. -/
abbrev RawFields := ℕ × Orientation × Bindings × List Witness × Bindings
/-- The fields of an equation read through a local assignment. -/
abbrev AssignedFields := ℕ × Orientation × ℕ × Bindings × List Witness × Bindings
/-- The fields of an equation read by its declared binding. -/
abbrev DeclaredFields := ℕ × Orientation × ℕ × Evidence × Assignment × Assignment × List Witness × Bindings
/-- The fields of an edge. -/
abbrev EdgeFields := List ℕ × Pattern × Pattern × Generator
/-- The fields of the label of a relation query. -/
abbrev QueryFields := List Pattern × List Pattern × Bindings
/-- The fields of the label of a step premise. -/
abbrev ShownFields := Pattern × Pattern × Pattern

/-- The code of a generator: a tag and the code of its fields. -/
def generatorCode : Generator → ℕ
  | .law evidence => Nat.pair 0 (code evidence)
  | .raw index orientation initial witnesses final => Nat.pair 1 (code (index, orientation, initial, witnesses, final))
  | .assigned index orientation depth initial witnesses final =>
      Nat.pair 2 (code (index, orientation, depth, initial, witnesses, final))
  | .declared index orientation depth evidence captured actual witnesses final =>
      Nat.pair 3 (code (index, orientation, depth, evidence, captured, actual, witnesses, final))

instance : Coded Generator := ⟨generatorCode⟩

/-- The code of a label: a tag and the code of its fields. -/
def labelCode : Label → ℕ
  | .refl => Nat.pair 0 0
  | .symm => Nat.pair 1 0
  | .trans middle => Nat.pair 2 (code middle)
  | .edge path redex contractum generator => Nat.pair 3 (code (path, redex, contractum, generator))
  | .rule final => Nat.pair 4 (code final)
  | .fresh => Nat.pair 5 0
  | .query tuple presented extension => Nat.pair 6 (code (tuple, presented, extension))
  | .premiseStep redex contractum shown => Nat.pair 7 (code (redex, contractum, shown))
  | .forAll => Nat.pair 8 0
  | .nil => Nat.pair 9 0
  | .cons bindings => Nat.pair 10 (code bindings)
  | .modulo redex witness contractum => Nat.pair 11 (code (redex, witness, contractum))

instance : Coded Label := ⟨labelCode⟩

/-- The code of a claim: a tag and the code of its fields. -/
def claimCode : Claim → ℕ
  | .conv left right => Nat.pair 0 (code (left, right))
  | .step source witness target => Nat.pair 1 (code (source, witness, target))
  | .premise sites bindings condition witness result => Nat.pair 2 (code (sites, bindings, condition, witness, result))
  | .premises sites bindings conditions witnesses result =>
      Nat.pair 3 (code (sites, bindings, conditions, witnesses, result))
  | .members sites bindings parameter body elements witnesses =>
      Nat.pair 4 (code (sites, bindings, parameter, body, elements, witnesses))
  | .modulo source target => Nat.pair 5 (code (source, target))

instance : Coded Claim := ⟨claimCode⟩

theorem code_generator (generator : Generator) : code generator = generatorCode generator := rfl
theorem code_label (label : Label) : code label = labelCode label := rfl
theorem code_claim (claim : Claim) : code claim = claimCode claim := rfl

/-! ## Reading numbers -/

def Decode.evidence : Decoder Evidence :=
  Decoder.pair Uniform.Decode.tests (Decoder.list (Decoder.pair Uniform.Decode.aligned
    (Decoder.pair Decoder.nat Decoder.nat)))
def Decode.rawFields : Decoder RawFields :=
  Decoder.pair Decoder.nat (Decoder.pair Uniform.Decode.orientation (Decoder.pair Schematic.bindings
    (Decoder.pair (Decoder.list Schematic.witness) Schematic.bindings)))
def Decode.assignedFields : Decoder AssignedFields :=
  Decoder.pair Decoder.nat (Decoder.pair Uniform.Decode.orientation (Decoder.pair Decoder.nat
    (Decoder.pair Schematic.bindings (Decoder.pair (Decoder.list Schematic.witness) Schematic.bindings))))
def Decode.declaredFields : Decoder DeclaredFields :=
  Decoder.pair Decoder.nat (Decoder.pair Uniform.Decode.orientation (Decoder.pair Decoder.nat
    (Decoder.pair Decode.evidence (Decoder.pair Uniform.Decode.assignment (Decoder.pair Uniform.Decode.assignment
      (Decoder.pair (Decoder.list Schematic.witness) Schematic.bindings))))))

theorem lawGenerator_mk : CodeComputable Generator.law :=
  Uniform.Decode.tagged 0 fun _ => by simp only [code_generator, generatorCode]
theorem rawGenerator_mk : CodeComputable fun x : RawFields => Generator.raw x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 :=
  Uniform.Decode.tagged 1 fun _ => rfl
theorem assignedGenerator_mk : CodeComputable fun x : AssignedFields =>
    Generator.assigned x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 :=
  Uniform.Decode.tagged 2 fun x => by simp only [code_generator, generatorCode, Prod.mk.eta]
theorem declaredGenerator_mk : CodeComputable fun x : DeclaredFields =>
    Generator.declared x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 :=
  Uniform.Decode.tagged 3 fun x => by simp only [code_generator, generatorCode, Prod.mk.eta]

/-- The generator a number codes. -/
def generatorOf (n : ℕ) : Generator :=
  if n.unpair.1 = 0 then Generator.law (Uniform.Decode.lawEvidence.read n.unpair.2)
  else if n.unpair.1 = 1 then
    (fun x : RawFields => Generator.raw x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) (Decode.rawFields.read n.unpair.2)
  else if n.unpair.1 = 2 then
    (fun x : AssignedFields => Generator.assigned x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
      (Decode.assignedFields.read n.unpair.2)
  else
    (fun x : DeclaredFields =>
      Generator.declared x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2)
      (Decode.declaredFields.read n.unpair.2)

theorem generatorOf_code (generator : Generator) : generatorOf (code generator) = generator := by
  cases generator <;> simp [generatorOf, code_generator, generatorCode, Decoder.read_code]

theorem generatorOf_computable : CodeComputable generatorOf :=
  (CodeComputable.ite (Uniform.Decode.tagIs 0)
    (lawGenerator_mk.comp (Uniform.Decode.lawEvidence.computable.comp Uniform.Decode.second))
    (CodeComputable.ite (Uniform.Decode.tagIs 1)
      (rawGenerator_mk.comp (Decode.rawFields.computable.comp Uniform.Decode.second))
    (CodeComputable.ite (Uniform.Decode.tagIs 2)
      (assignedGenerator_mk.comp (Decode.assignedFields.computable.comp Uniform.Decode.second))
      (declaredGenerator_mk.comp (Decode.declaredFields.computable.comp Uniform.Decode.second))))).of_eq fun n => by
    simp only [decide_eq_true_eq, generatorOf]

/-- **Reading generators.** -/
def Decode.generator : Decoder Generator := ⟨generatorOf, generatorOf_code, generatorOf_computable⟩

def Decode.edgeFields : Decoder EdgeFields :=
  Decoder.pair (Decoder.list Decoder.nat) (Decoder.pair Schematic.pattern (Decoder.pair Schematic.pattern
    Decode.generator))
def Decode.queryFields : Decoder QueryFields :=
  Decoder.pair Schematic.patterns (Decoder.pair Schematic.patterns Schematic.bindings)
def Decode.shownFields : Decoder ShownFields :=
  Decoder.pair Schematic.pattern (Decoder.pair Schematic.pattern Schematic.pattern)
def Decode.stepFields : Decoder StepFields :=
  Decoder.pair Schematic.pattern (Decoder.pair Schematic.witness Schematic.pattern)

theorem transLabel_mk : CodeComputable Label.trans := Uniform.Decode.tagged 2 fun _ => rfl
theorem edgeLabel_mk : CodeComputable fun x : EdgeFields => Label.edge x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  Uniform.Decode.tagged 3 fun _ => rfl
theorem ruleLabel_mk : CodeComputable Label.rule := Uniform.Decode.tagged 4 fun _ => rfl
theorem queryLabel_mk : CodeComputable fun x : QueryFields => Label.query x.1 x.2.1 x.2.2 :=
  Uniform.Decode.tagged 6 fun _ => rfl
theorem shownLabel_mk : CodeComputable fun x : ShownFields => Label.premiseStep x.1 x.2.1 x.2.2 :=
  Uniform.Decode.tagged 7 fun _ => rfl
theorem consLabel_mk : CodeComputable Label.cons := Uniform.Decode.tagged 10 fun _ => rfl
theorem moduloLabel_mk : CodeComputable fun x : StepFields => Label.modulo x.1 x.2.1 x.2.2 :=
  Uniform.Decode.tagged 11 fun _ => rfl

/-- The label a number codes. -/
def labelOf (n : ℕ) : Label :=
  if n.unpair.1 = 0 then .refl
  else if n.unpair.1 = 1 then .symm
  else if n.unpair.1 = 2 then .trans (Schematic.pattern.read n.unpair.2)
  else if n.unpair.1 = 3 then
    (fun x : EdgeFields => Label.edge x.1 x.2.1 x.2.2.1 x.2.2.2) (Decode.edgeFields.read n.unpair.2)
  else if n.unpair.1 = 4 then .rule (Schematic.bindings.read n.unpair.2)
  else if n.unpair.1 = 5 then .fresh
  else if n.unpair.1 = 6 then
    (fun x : QueryFields => Label.query x.1 x.2.1 x.2.2) (Decode.queryFields.read n.unpair.2)
  else if n.unpair.1 = 7 then
    (fun x : ShownFields => Label.premiseStep x.1 x.2.1 x.2.2) (Decode.shownFields.read n.unpair.2)
  else if n.unpair.1 = 8 then .forAll
  else if n.unpair.1 = 9 then .nil
  else if n.unpair.1 = 10 then .cons (Schematic.bindings.read n.unpair.2)
  else (fun x : StepFields => Label.modulo x.1 x.2.1 x.2.2) (Decode.stepFields.read n.unpair.2)

theorem labelOf_code (label : Label) : labelOf (code label) = label := by
  cases label <;> simp [labelOf, code_label, labelCode, Decoder.read_code, read_patternCode]

theorem labelOf_computable : CodeComputable labelOf :=
  (CodeComputable.ite (Uniform.Decode.tagIs 0) (const Label.refl)
    (CodeComputable.ite (Uniform.Decode.tagIs 1) (const Label.symm)
    (CodeComputable.ite (Uniform.Decode.tagIs 2)
      (transLabel_mk.comp (Schematic.pattern.computable.comp Uniform.Decode.second))
    (CodeComputable.ite (Uniform.Decode.tagIs 3)
      (edgeLabel_mk.comp (Decode.edgeFields.computable.comp Uniform.Decode.second))
    (CodeComputable.ite (Uniform.Decode.tagIs 4)
      (ruleLabel_mk.comp (Schematic.bindings.computable.comp Uniform.Decode.second))
    (CodeComputable.ite (Uniform.Decode.tagIs 5) (const Label.fresh)
    (CodeComputable.ite (Uniform.Decode.tagIs 6)
      (queryLabel_mk.comp (Decode.queryFields.computable.comp Uniform.Decode.second))
    (CodeComputable.ite (Uniform.Decode.tagIs 7)
      (shownLabel_mk.comp (Decode.shownFields.computable.comp Uniform.Decode.second))
    (CodeComputable.ite (Uniform.Decode.tagIs 8) (const Label.forAll)
    (CodeComputable.ite (Uniform.Decode.tagIs 9) (const Label.nil)
    (CodeComputable.ite (Uniform.Decode.tagIs 10)
      (consLabel_mk.comp (Schematic.bindings.computable.comp Uniform.Decode.second))
      (moduloLabel_mk.comp (Decode.stepFields.computable.comp Uniform.Decode.second))))))))))))).of_eq fun n => by
    simp only [decide_eq_true_eq, labelOf]

/-- **Reading labels.** -/
def Decode.label : Decoder Label := ⟨labelOf, labelOf_code, labelOf_computable⟩

def Decode.convFields : Decoder ConvFields := Decoder.pair Schematic.pattern Schematic.pattern
def Decode.premiseFields : Decoder PremiseFields :=
  Decoder.pair Uniform.Decode.frame (Decoder.pair Schematic.bindings (Decoder.pair Uniform.Decode.premise
    (Decoder.pair Schematic.witness Schematic.bindings)))
def Decode.premisesFields : Decoder PremisesFields :=
  Decoder.pair Uniform.Decode.frame (Decoder.pair Schematic.bindings (Decoder.pair (Decoder.list Uniform.Decode.premise)
    (Decoder.pair (Decoder.list Schematic.witness) Schematic.bindings)))
def Decode.membersFields : Decoder MembersFields :=
  Decoder.pair Uniform.Decode.frame (Decoder.pair Schematic.bindings (Decoder.pair Schematic.string
    (Decoder.pair Uniform.Decode.premise (Decoder.pair Schematic.patterns (Decoder.list Schematic.witness)))))

theorem convClaim_mk : CodeComputable fun x : ConvFields => Claim.conv x.1 x.2 := Uniform.Decode.tagged 0 fun _ => rfl
theorem stepClaim_mk : CodeComputable fun x : StepFields => Claim.step x.1 x.2.1 x.2.2 :=
  Uniform.Decode.tagged 1 fun _ => rfl
theorem premiseClaim_mk : CodeComputable fun x : PremiseFields =>
    Claim.premise x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := Uniform.Decode.tagged 2 fun _ => rfl
theorem premisesClaim_mk : CodeComputable fun x : PremisesFields =>
    Claim.premises x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := Uniform.Decode.tagged 3 fun _ => rfl
theorem membersClaim_mk : CodeComputable fun x : MembersFields =>
    Claim.members x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 :=
  Uniform.Decode.tagged 4 fun x => by simp only [code_claim, claimCode, Prod.mk.eta]
theorem moduloClaim_mk : CodeComputable fun x : ConvFields => Claim.modulo x.1 x.2 :=
  Uniform.Decode.tagged 5 fun _ => rfl

/-- The claim a number codes. -/
def claimOf (n : ℕ) : Claim :=
  if n.unpair.1 = 0 then (fun x : ConvFields => Claim.conv x.1 x.2) (Decode.convFields.read n.unpair.2)
  else if n.unpair.1 = 1 then
    (fun x : StepFields => Claim.step x.1 x.2.1 x.2.2) (Decode.stepFields.read n.unpair.2)
  else if n.unpair.1 = 2 then
    (fun x : PremiseFields => Claim.premise x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (Decode.premiseFields.read n.unpair.2)
  else if n.unpair.1 = 3 then
    (fun x : PremisesFields => Claim.premises x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (Decode.premisesFields.read n.unpair.2)
  else if n.unpair.1 = 4 then
    (fun x : MembersFields => Claim.members x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
      (Decode.membersFields.read n.unpair.2)
  else (fun x : ConvFields => Claim.modulo x.1 x.2) (Decode.convFields.read n.unpair.2)

theorem claimOf_code (claim : Claim) : claimOf (code claim) = claim := by
  cases claim <;> simp [claimOf, code_claim, claimCode, Decoder.read_code]

theorem claimOf_computable : CodeComputable claimOf :=
  (CodeComputable.ite (Uniform.Decode.tagIs 0)
    (convClaim_mk.comp (Decode.convFields.computable.comp Uniform.Decode.second))
    (CodeComputable.ite (Uniform.Decode.tagIs 1)
      (stepClaim_mk.comp (Decode.stepFields.computable.comp Uniform.Decode.second))
    (CodeComputable.ite (Uniform.Decode.tagIs 2)
      (premiseClaim_mk.comp (Decode.premiseFields.computable.comp Uniform.Decode.second))
    (CodeComputable.ite (Uniform.Decode.tagIs 3)
      (premisesClaim_mk.comp (Decode.premisesFields.computable.comp Uniform.Decode.second))
    (CodeComputable.ite (Uniform.Decode.tagIs 4)
      (membersClaim_mk.comp (Decode.membersFields.computable.comp Uniform.Decode.second))
      (moduloClaim_mk.comp (Decode.convFields.computable.comp Uniform.Decode.second))))))).of_eq fun n => by
    simp only [decide_eq_true_eq, claimOf]

/-- **Reading claims.** -/
def Decode.claim : Decoder Claim := ⟨claimOf, claimOf_code, claimOf_computable⟩

/-- **Reading certificates**: lists of claims with labels. -/
def Decode.lines : Decoder (List (Claim × Label)) := Decoder.list (Decoder.pair Decode.claim Decode.label)

/-- Claims are equal exactly when their codes are. -/
instance : DecidableEq Claim := fun left right =>
  decidable_of_iff (code left = code right) ⟨fun same => Decode.claim.injective same, fun same => same ▸ rfl⟩

/-! ## Cases -/

/-- **Cases on a generator are computable on codes**, each case as a function of the argument and the fields. -/
theorem generator_cases {α γ : Type} [Coded α] [Coded γ] {generator : α → Generator}
    {onLaw : α → LawEvidence → γ} {onRaw : α → RawFields → γ} {onAssigned : α → AssignedFields → γ}
    {onDeclared : α → DeclaredFields → γ} (hGenerator : CodeComputable generator) (hLaw : CodeComputable₂ onLaw)
    (hRaw : CodeComputable₂ onRaw) (hAssigned : CodeComputable₂ onAssigned)
    (hDeclared : CodeComputable₂ onDeclared) :
    CodeComputable fun a => @Generator.casesOn (fun _ => γ) (generator a) (onLaw a)
      (fun index orientation initial witnesses final => onRaw a (index, orientation, initial, witnesses, final))
      (fun index orientation depth initial witnesses final =>
        onAssigned a (index, orientation, depth, initial, witnesses, final))
      (fun index orientation depth evidence captured actual witnesses final =>
        onDeclared a (index, orientation, depth, evidence, captured, actual, witnesses, final)) := by
  obtain ⟨trackGenerator, computableGenerator, tracksGenerator⟩ := hGenerator
  obtain ⟨t0, c0, h0⟩ := hLaw
  obtain ⟨t1, c1, h1⟩ := hRaw
  obtain ⟨t2, c2, h2⟩ := hAssigned
  obtain ⟨t3, c3, h3⟩ := hDeclared
  let tag : ℕ → ℕ := fun n => (trackGenerator n).unpair.1
  let fields : ℕ → ℕ := fun n => Nat.pair n (trackGenerator n).unpair.2
  have tagComputable : Computable tag :=
    Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp computableGenerator)
  have fieldsComputable : Computable fields :=
    Primrec₂.natPair.to_comp.comp Computable.id
      (Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp computableGenerator))
  have isTag : ∀ value : ℕ, Computable fun n => tag n == value :=
    fun value => (Primrec.beq.to_comp).comp tagComputable (Computable.const value)
  refine ⟨fun n => _root_.cond (tag n == 0) (t0 (fields n)) (_root_.cond (tag n == 1) (t1 (fields n))
      (_root_.cond (tag n == 2) (t2 (fields n)) (t3 (fields n)))), ?_, ?_⟩
  · exact Computable.cond (isTag 0) (c0.comp fieldsComputable) (Computable.cond (isTag 1)
      (c1.comp fieldsComputable) (Computable.cond (isTag 2) (c2.comp fieldsComputable) (c3.comp fieldsComputable)))
  · intro a
    beta_reduce
    simp only [tag, fields]
    rw [tracksGenerator]
    cases generator a with
    | law evidence => simpa [code_generator, generatorCode, code_pair] using h0 (a, evidence)
    | raw index orientation initial witnesses final =>
        simpa [code_generator, generatorCode, code_pair] using h1 (a, index, orientation, initial, witnesses, final)
    | assigned index orientation depth initial witnesses final =>
        simpa [code_generator, generatorCode, code_pair] using
          h2 (a, index, orientation, depth, initial, witnesses, final)
    | declared index orientation depth evidence captured actual witnesses final =>
        simpa [code_generator, generatorCode, code_pair] using
          h3 (a, index, orientation, depth, evidence, captured, actual, witnesses, final)

/-- **Cases on a label are computable on codes**, each case as a function of the argument and the fields. -/
theorem label_cases {α γ : Type} [Coded α] [Coded γ] {label : α → Label}
    {onRefl onSymm onFresh onForAll onNil : α → γ} {onTrans : α → Pattern → γ} {onEdge : α → EdgeFields → γ}
    {onRule onCons : α → Bindings → γ} {onQuery : α → QueryFields → γ} {onPremiseStep : α → ShownFields → γ}
    {onModulo : α → StepFields → γ} (hLabel : CodeComputable label) (hRefl : CodeComputable onRefl)
    (hSymm : CodeComputable onSymm) (hTrans : CodeComputable₂ onTrans) (hEdge : CodeComputable₂ onEdge)
    (hRule : CodeComputable₂ onRule) (hFresh : CodeComputable onFresh) (hQuery : CodeComputable₂ onQuery)
    (hPremiseStep : CodeComputable₂ onPremiseStep) (hForAll : CodeComputable onForAll)
    (hNil : CodeComputable onNil) (hCons : CodeComputable₂ onCons) (hModulo : CodeComputable₂ onModulo) :
    CodeComputable fun a => @Label.casesOn (fun _ => γ) (label a) (onRefl a) (onSymm a) (onTrans a)
      (fun path redex contractum generator => onEdge a (path, redex, contractum, generator)) (onRule a) (onFresh a)
      (fun tuple presented extension => onQuery a (tuple, presented, extension))
      (fun redex contractum shown => onPremiseStep a (redex, contractum, shown)) (onForAll a) (onNil a) (onCons a)
      (fun redex witness contractum => onModulo a (redex, witness, contractum)) := by
  obtain ⟨trackLabel, computableLabel, tracksLabel⟩ := hLabel
  obtain ⟨t0, c0, h0⟩ := hRefl
  obtain ⟨t1, c1, h1⟩ := hSymm
  obtain ⟨t2, c2, h2⟩ := hTrans
  obtain ⟨t3, c3, h3⟩ := hEdge
  obtain ⟨t4, c4, h4⟩ := hRule
  obtain ⟨t5, c5, h5⟩ := hFresh
  obtain ⟨t6, c6, h6⟩ := hQuery
  obtain ⟨t7, c7, h7⟩ := hPremiseStep
  obtain ⟨t8, c8, h8⟩ := hForAll
  obtain ⟨t9, c9, h9⟩ := hNil
  obtain ⟨t10, c10, h10⟩ := hCons
  obtain ⟨t11, c11, h11⟩ := hModulo
  let tag : ℕ → ℕ := fun n => (trackLabel n).unpair.1
  let fields : ℕ → ℕ := fun n => Nat.pair n (trackLabel n).unpair.2
  have tagComputable : Computable tag := Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp computableLabel)
  have fieldsComputable : Computable fields :=
    Primrec₂.natPair.to_comp.comp Computable.id (Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp computableLabel))
  have isTag : ∀ value : ℕ, Computable fun n => tag n == value :=
    fun value => (Primrec.beq.to_comp).comp tagComputable (Computable.const value)
  refine ⟨fun n => _root_.cond (tag n == 0) (t0 n) (_root_.cond (tag n == 1) (t1 n)
      (_root_.cond (tag n == 2) (t2 (fields n)) (_root_.cond (tag n == 3) (t3 (fields n))
      (_root_.cond (tag n == 4) (t4 (fields n)) (_root_.cond (tag n == 5) (t5 n)
      (_root_.cond (tag n == 6) (t6 (fields n)) (_root_.cond (tag n == 7) (t7 (fields n))
      (_root_.cond (tag n == 8) (t8 n) (_root_.cond (tag n == 9) (t9 n)
      (_root_.cond (tag n == 10) (t10 (fields n)) (t11 (fields n)))))))))))), ?_, ?_⟩
  · exact Computable.cond (isTag 0) c0 (Computable.cond (isTag 1) c1
      (Computable.cond (isTag 2) (c2.comp fieldsComputable) (Computable.cond (isTag 3) (c3.comp fieldsComputable)
      (Computable.cond (isTag 4) (c4.comp fieldsComputable) (Computable.cond (isTag 5) c5
      (Computable.cond (isTag 6) (c6.comp fieldsComputable) (Computable.cond (isTag 7) (c7.comp fieldsComputable)
      (Computable.cond (isTag 8) c8 (Computable.cond (isTag 9) c9
      (Computable.cond (isTag 10) (c10.comp fieldsComputable) (c11.comp fieldsComputable)))))))))))
  · intro a
    beta_reduce
    simp only [tag, fields]
    rw [tracksLabel]
    cases label a with
    | refl => simpa [code_label, labelCode] using h0 a
    | symm => simpa [code_label, labelCode] using h1 a
    | trans middle => simpa [code_label, labelCode, code_pair] using h2 (a, middle)
    | edge path redex contractum generator =>
        simpa [code_label, labelCode, code_pair] using h3 (a, path, redex, contractum, generator)
    | rule final => simpa [code_label, labelCode, code_pair] using h4 (a, final)
    | fresh => simpa [code_label, labelCode] using h5 a
    | query tuple presented extension =>
        simpa [code_label, labelCode, code_pair] using h6 (a, tuple, presented, extension)
    | premiseStep redex contractum shown =>
        simpa [code_label, labelCode, code_pair] using h7 (a, redex, contractum, shown)
    | forAll => simpa [code_label, labelCode] using h8 a
    | nil => simpa [code_label, labelCode] using h9 a
    | cons bindings => simpa [code_label, labelCode, code_pair] using h10 (a, bindings)
    | modulo redex witness contractum =>
        simpa [code_label, labelCode, code_pair] using h11 (a, redex, witness, contractum)

/-! ## Views -/

/-- The fields of a claim of conversion. -/
def claimConv : Claim → Option ConvFields
  | .conv left right => some (left, right)
  | _ => none

/-- The fields of a claim about a step. -/
def claimStep : Claim → Option StepFields
  | .step source witness target => some (source, witness, target)
  | _ => none

/-- The fields of a claim about a premise. -/
def claimPremise : Claim → Option PremiseFields
  | .premise sites bindings condition witness result => some (sites, bindings, condition, witness, result)
  | _ => none

/-- The fields of a claim about a list of premises. -/
def claimPremises : Claim → Option PremisesFields
  | .premises sites bindings conditions witnesses result => some (sites, bindings, conditions, witnesses, result)
  | _ => none

/-- The fields of a claim about the members of a quantified premise. -/
def claimMembers : Claim → Option MembersFields
  | .members sites bindings parameter body elements witnesses =>
      some (sites, bindings, parameter, body, elements, witnesses)
  | _ => none

/-- The fields of a claim about a step modulo the equations. -/
def claimModulo : Claim → Option ConvFields
  | .modulo source target => some (source, target)
  | _ => none

theorem claimConv_computable : CodeComputable claimConv :=
  (CodeComputable.ite ((Uniform.Decode.tagIs 0).comp code')
    (option_some (Decode.convFields.computable.comp (Uniform.Decode.second.comp code'))) (const none)).of_eq
    fun claim => by cases claim <;> simp [claimConv, code_claim, claimCode, Decoder.read_code]

theorem claimStep_computable : CodeComputable claimStep :=
  (CodeComputable.ite ((Uniform.Decode.tagIs 1).comp code')
    (option_some (Decode.stepFields.computable.comp (Uniform.Decode.second.comp code'))) (const none)).of_eq
    fun claim => by cases claim <;> simp [claimStep, code_claim, claimCode, Decoder.read_code]

theorem claimPremise_computable : CodeComputable claimPremise :=
  (CodeComputable.ite ((Uniform.Decode.tagIs 2).comp code')
    (option_some (Decode.premiseFields.computable.comp (Uniform.Decode.second.comp code'))) (const none)).of_eq
    fun claim => by cases claim <;> simp [claimPremise, code_claim, claimCode, Decoder.read_code]

theorem claimPremises_computable : CodeComputable claimPremises :=
  (CodeComputable.ite ((Uniform.Decode.tagIs 3).comp code')
    (option_some (Decode.premisesFields.computable.comp (Uniform.Decode.second.comp code'))) (const none)).of_eq
    fun claim => by cases claim <;> simp [claimPremises, code_claim, claimCode, Decoder.read_code]

theorem claimMembers_computable : CodeComputable claimMembers :=
  (CodeComputable.ite ((Uniform.Decode.tagIs 4).comp code')
    (option_some (Decode.membersFields.computable.comp (Uniform.Decode.second.comp code'))) (const none)).of_eq
    fun claim => by cases claim <;> simp [claimMembers, code_claim, claimCode, Decoder.read_code]

theorem claimModulo_computable : CodeComputable claimModulo :=
  (CodeComputable.ite ((Uniform.Decode.tagIs 5).comp code')
    (option_some (Decode.convFields.computable.comp (Uniform.Decode.second.comp code'))) (const none)).of_eq
    fun claim => by cases claim <;> simp [claimModulo, code_claim, claimCode, Decoder.read_code]

theorem witnessBase_computable : CodeComputable witnessBase :=
  (witness_cases (witness := fun w : Witness => w) (onBase := fun _ result => some result)
    (onStep := fun _ _ _ _ _ => (none : Option Bindings)) (onRule := fun _ _ _ _ => none)
    (onForAll := fun _ _ => none) CodeComputable.id (option_some snd) (const none) (const none) (const none)).of_eq
    fun w => by cases w <;> rfl

theorem witnessStep_computable : CodeComputable witnessStep :=
  (witness_cases (witness := fun w : Witness => w) (onBase := fun _ _ => none)
    (onStep := fun _ step candidate matched result => some (step, candidate, matched, result))
    (onRule := fun _ _ _ _ => none) (onForAll := fun _ _ => none) CodeComputable.id (const none) (option_some snd)
    (const none) (const none)).of_eq fun w => by cases w <;> rfl

theorem witnessRule_computable : CodeComputable witnessRule :=
  (witness_cases (witness := fun w : Witness => w) (onBase := fun _ _ => none) (onStep := fun _ _ _ _ _ => none)
    (onRule := fun _ index initial witnesses => some (index, initial, witnesses)) (onForAll := fun _ _ => none)
    CodeComputable.id (const none) (const none) (option_some snd) (const none)).of_eq fun w => by cases w <;> rfl

theorem witnessForAll_computable : CodeComputable witnessForAll :=
  (witness_cases (witness := fun w : Witness => w) (onBase := fun _ _ => none) (onStep := fun _ _ _ _ _ => none)
    (onRule := fun _ _ _ _ => none) (onForAll := fun _ bodies => some bodies) CodeComputable.id (const none)
    (const none) (const none) (option_some snd)).of_eq fun w => by cases w <;> rfl

theorem premiseFresh_computable : CodeComputable premiseFresh :=
  (premise_cases (premise := fun p : Premise => p) (onFresh := fun _ condition => some condition)
    (onCongruence := fun _ _ _ => none) (onScoped := fun _ _ => none) (onQuery := fun _ _ _ => none)
    (onForAll := fun _ _ _ _ => none) CodeComputable.id (option_some snd) (const none) (const none) (const none)
    (const none)).of_eq fun p => by cases p <;> rfl

theorem premiseQuery_computable : CodeComputable premiseQuery :=
  (premise_cases (premise := fun p : Premise => p) (onFresh := fun _ _ => none) (onCongruence := fun _ _ _ => none)
    (onScoped := fun _ _ => none) (onQuery := fun _ relation arguments => some (relation, arguments))
    (onForAll := fun _ _ _ _ => none) CodeComputable.id (const none) (const none) (const none) (option_some snd)
    (const none)).of_eq fun p => by cases p <;> rfl

theorem premiseForAll_computable : CodeComputable premiseForAll :=
  (premise_cases (premise := fun p : Premise => p) (onFresh := fun _ _ => none) (onCongruence := fun _ _ _ => none)
    (onScoped := fun _ _ => none) (onQuery := fun _ _ _ => none)
    (onForAll := fun _ collection parameter body => some (collection, parameter, body)) CodeComputable.id
    (const none) (const none) (const none) (const none) (option_some snd)).of_eq fun p => by cases p <;> rfl

/-! ## Tests on codes -/

/-- Equality is decided computably on codes, for a type that has a decoder. -/
theorem decide_eq_computable {α β : Type} [Coded α] [Coded β] [DecidableEq β] (decoder : Decoder β)
    {left right : α → β} (hLeft : CodeComputable left) (hRight : CodeComputable right) :
    CodeComputable fun a => decide (left a = right a) :=
  (beq_of_injective decoder.injective).comp (pair hLeft hRight)

/-- Membership by decided equality is computable on codes. -/
theorem listed_computable {α β : Type} [Coded α] [Coded β] [DecidableEq β] (decoder : Decoder β)
    {member : α → β} {members : α → List β} (hMember : CodeComputable member)
    (hMembers : CodeComputable members) : CodeComputable fun a => listed (member a) (members a) :=
  list_any (test := fun a candidate => decide (candidate = member a)) hMembers
    (decide_eq_computable decoder snd (hMember.comp fst))

/-- Matching by the ordinary matcher is computable on codes. -/
theorem ordinary_computable : CodeComputable₂ (ordinary .schematic) :=
  ((matchReading_computable (γ := Pattern) agrees_computable atBinding_computable).comp
    (pair fst (pair (const []) (pair (const 0) (pair fst snd))))).of_eq fun _ => rfl

/-! ## The rules of generators on codes -/

/-- The rule of an authored equation read by the ordinary matcher, at its oriented rule. -/
def rawBranch (redex contractum : Pattern) (equation : Equation) (r : RewriteRule) (initial : Bindings)
    (witnesses : List Witness) (final : Bindings) : Option (List Claim) :=
  if readsRaw equation && listed initial (ordinary .schematic r.left redex) &&
      decide (instantiate .schematic (Inputs.schematic.sitesOf r.left r.premises) final r.right =
        some contractum) then
    some [.premises (Inputs.schematic.start r) initial r.premises witnesses final]
  else none

/-- The rule of an authored equation read through a local assignment, at its oriented rule. -/
def assignedBranch (redex contractum : Pattern) (equation : Equation) (r : RewriteRule) (depth : ℕ)
    (initial : Bindings) (witnesses : List Witness) (final : Bindings) : Option (List Claim) :=
  if !readsRaw equation && needsAssignment .schematic r && redex.isWellScopedAt depth &&
      contractum.isWellScopedAt depth && listed initial (Inputs.schematic.matchLeft r redex) &&
      decide (ruleReduct? r final .schematic = some contractum) then
    some [.premises (Inputs.schematic.start r) initial r.premises witnesses final]
  else none

/-- The rule of an authored equation read by its declared binding, at its oriented rule and the binding. -/
def declaredBranch (redex contractum : Pattern) (equation : Equation) (r : RewriteRule) (spec : RuleBindingSpec)
    (depth : ℕ) (evidence : Evidence) (captured actual : Assignment) (witnesses : List Witness) (final : Bindings) :
    Option (List Claim) :=
  if !readsRaw equation && !needsAssignment .schematic r && admittedFor r spec &&
      redex.isWellScopedAt depth && contractum.isWellScopedAt depth &&
      capturedCheck r spec depth redex captured evidence &&
      decide (reduct? r spec depth actual = some contractum) then
    if r.premises.isEmpty then
      if decide (actual = captured) then some [] else none
    else if decide (extendBodies? spec depth captured final = some actual) then
      some [.premises (guardFrame .schematic r spec) (bodies captured) r.premises witnesses final]
    else none
  else none

section Branches

variable {α : Type} [Coded α] {redex contractum : α → Pattern} {equation : α → Equation} {r : α → RewriteRule}
  {initial final : α → Bindings} {witnesses : α → List Witness} {depth : α → ℕ}

theorem rawBranch_computable (hRedex : CodeComputable redex) (hContractum : CodeComputable contractum)
    (hEquation : CodeComputable equation) (hR : CodeComputable r) (hInitial : CodeComputable initial)
    (hWitnesses : CodeComputable witnesses) (hFinal : CodeComputable final) :
    CodeComputable fun a => rawBranch (redex a) (contractum a) (equation a) (r a) (initial a) (witnesses a)
      (final a) :=
  CodeComputable.ite
    (CodeComputable.and (CodeComputable.and (readsRaw_computable.comp hEquation)
      (listed_computable Schematic.bindings hInitial (ordinary_computable.comp (pair (rule_left.comp hR) hRedex))))
      (decide_eq_computable (Decoder.option Schematic.pattern)
        (applyBindingsMoved_computable'.comp (pair (sitesOf_computable.comp (pair (rule_left.comp hR)
          (rule_premises.comp hR))) (pair hFinal (pair (const 0) (rule_right.comp hR)))))
        (option_some hContractum)))
    (option_some (list_cons (premisesClaim_mk.comp (pair (start_computable'.comp hR) (pair hInitial
      (pair (rule_premises.comp hR) (pair hWitnesses hFinal))))) list_nil))
    (const none)

theorem assignedBranch_computable (hRedex : CodeComputable redex) (hContractum : CodeComputable contractum)
    (hEquation : CodeComputable equation) (hR : CodeComputable r) (hDepth : CodeComputable depth)
    (hInitial : CodeComputable initial) (hWitnesses : CodeComputable witnesses) (hFinal : CodeComputable final) :
    CodeComputable fun a => assignedBranch (redex a) (contractum a) (equation a) (r a) (depth a) (initial a)
      (witnesses a) (final a) :=
  CodeComputable.ite
    (CodeComputable.and (CodeComputable.and (CodeComputable.and (CodeComputable.and (CodeComputable.and
      (CodeComputable.not (readsRaw_computable.comp hEquation)) (needsAssignment_computable.comp hR))
      (isWellScopedAt_computable.comp (pair hDepth hRedex)))
      (isWellScopedAt_computable.comp (pair hDepth hContractum)))
      (listed_computable Schematic.bindings hInitial (matchLeft_computable'.comp (pair hR hRedex))))
      (decide_eq_computable (Decoder.option Schematic.pattern) (ruleReduct_computable'.comp (pair hR hFinal))
        (option_some hContractum)))
    (option_some (list_cons (premisesClaim_mk.comp (pair (start_computable'.comp hR) (pair hInitial
      (pair (rule_premises.comp hR) (pair hWitnesses hFinal))))) list_nil))
    (const none)

theorem declaredBranch_computable {spec : α → RuleBindingSpec} {evidence : α → Evidence}
    {captured actual : α → Assignment} (hRedex : CodeComputable redex) (hContractum : CodeComputable contractum)
    (hEquation : CodeComputable equation) (hR : CodeComputable r) (hSpec : CodeComputable spec)
    (hDepth : CodeComputable depth) (hEvidence : CodeComputable evidence) (hCaptured : CodeComputable captured)
    (hActual : CodeComputable actual) (hWitnesses : CodeComputable witnesses) (hFinal : CodeComputable final) :
    CodeComputable fun a => declaredBranch (redex a) (contractum a) (equation a) (r a) (spec a) (depth a)
      (evidence a) (captured a) (actual a) (witnesses a) (final a) := by
  -- The checks are composed before they meet their stated types, so that unification never unfolds them.
  have captures := capturedCheck_computable.comp (pair hR (pair hSpec (pair hDepth (pair hRedex
    (pair hCaptured hEvidence)))))
  have reducts := reduct_computable.comp (pair hR (pair hSpec (pair hDepth hActual)))
  have checked : CodeComputable fun a => !readsRaw (equation a) && !needsAssignment .schematic (r a) &&
      admittedFor (r a) (spec a) && (redex a).isWellScopedAt (depth a) && (contractum a).isWellScopedAt (depth a) &&
      capturedCheck (r a) (spec a) (depth a) (redex a) (captured a) (evidence a) &&
      decide (reduct? (r a) (spec a) (depth a) (actual a) = some (contractum a)) :=
    CodeComputable.and (CodeComputable.and (CodeComputable.and (CodeComputable.and (CodeComputable.and
      (CodeComputable.and (CodeComputable.not (readsRaw_computable.comp hEquation))
        (CodeComputable.not (needsAssignment_computable.comp hR)))
      (admittedFor_computable.comp (pair hR hSpec)))
      (isWellScopedAt_computable.comp (pair hDepth hRedex)))
      (isWellScopedAt_computable.comp (pair hDepth hContractum))) captures)
      (decide_eq_computable (Decoder.option Schematic.pattern) reducts (option_some hContractum))
  have same : CodeComputable fun a => decide (actual a = captured a) :=
    decide_eq_computable Uniform.Decode.assignment hActual hCaptured
  have extended : CodeComputable fun a =>
      decide (extendBodies? (spec a) (depth a) (captured a) (final a) = some (actual a)) :=
    decide_eq_computable (Decoder.option Uniform.Decode.assignment)
      (extendBodies_computable.comp (pair hSpec (pair hDepth (pair hCaptured hFinal)))) (option_some hActual)
  have conditions : CodeComputable fun a => [Claim.premises (guardFrame .schematic (r a) (spec a))
      (bodies (captured a)) (r a).premises (witnesses a) (final a)] :=
    list_cons (premisesClaim_mk.comp (pair (guardFrame_computable.comp (pair hR hSpec))
      (pair (bodies_computable.comp hCaptured) (pair (rule_premises.comp hR) (pair hWitnesses hFinal))))) list_nil
  unfold declaredBranch
  exact CodeComputable.ite checked
    (CodeComputable.ite (isEmpty_computable'.comp (rule_premises.comp hR))
      (CodeComputable.ite same (const (some [])) (const none))
      (CodeComputable.ite extended (option_some conditions) (const none)))
    (const none)

end Branches

/-! ## The rules of claims on codes

Below, a composition with a computable check is built from projections of known type before it meets its stated
type, so that unification compares it argument by argument instead of unfolding the check. A rule that matches on
the value of a view is compared with its composition by cases on that value. -/

/-- The inputs of the rule of a generator: the data of the language, the redex, the contractum and the
generator. -/
abbrev GeneratorInput := LanguageData × Pattern × Pattern × Generator

/-- **The rule of a generator is computable on codes**, in the data of the language. -/
theorem generatorRule_computable :
    CodeComputable fun x : GeneratorInput => generatorRule x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have redex : CodeComputable fun x : GeneratorInput => x.2.1 := fst.comp snd
  have contractum : CodeComputable fun x : GeneratorInput => x.2.2.1 := fst.comp (snd.comp snd)
  have equations : CodeComputable fun x : GeneratorInput => x.1.2.1 := fst.comp (snd.comp fst)
  have signatures : CodeComputable fun x : GeneratorInput => x.1.2.2 := snd.comp (snd.comp fst)
  refine (generator_cases (generator := fun x : GeneratorInput => x.2.2.2)
    (onLaw := fun x evidence => if derivedCheck x.1.2.2 x.2.1 x.2.2.1 evidence then some [] else none)
    (onRaw := fun x f => (x.1.2.1[f.1]?).bind fun equation =>
      rawBranch x.2.1 x.2.2.1 equation (orientedRule equation f.2.1) f.2.2.1 f.2.2.2.1 f.2.2.2.2)
    (onAssigned := fun x f => (x.1.2.1[f.1]?).bind fun equation =>
      assignedBranch x.2.1 x.2.2.1 equation (orientedRule equation f.2.1) f.2.2.1 f.2.2.2.1 f.2.2.2.2.1
        f.2.2.2.2.2)
    (onDeclared := fun x f => (x.1.2.1[f.1]?).bind fun equation =>
      (orientedRule equation f.2.1).bindings.bind fun spec =>
        declaredBranch x.2.1 x.2.2.1 equation (orientedRule equation f.2.1) spec f.2.2.1 f.2.2.2.1 f.2.2.2.2.1
          f.2.2.2.2.2.1 f.2.2.2.2.2.2.1 f.2.2.2.2.2.2.2)
    (snd.comp (snd.comp snd)) ?_ ?_ ?_ ?_).of_eq ?_
  · have lawHere : CodeComputable fun y : GeneratorInput × LawEvidence => y.1 := fst
    have law := derivedCheck_computable.comp (pair (signatures.comp lawHere) (pair (redex.comp lawHere)
      (pair (contractum.comp lawHere) (snd : CodeComputable fun y : GeneratorInput × LawEvidence => y.2))))
    exact CodeComputable.ite law (const (some [])) (const none)
  · have here : CodeComputable fun z : (GeneratorInput × RawFields) × Equation => z.1.1 := fst.comp fst
    have fields : CodeComputable fun z : (GeneratorInput × RawFields) × Equation => z.1.2 := snd.comp fst
    have found : CodeComputable fun z : (GeneratorInput × RawFields) × Equation => z.2 := snd
    have branch := rawBranch_computable (redex.comp here) (contractum.comp here) found
      (orientedRule_computable.comp (pair found (fst.comp (snd.comp fields))))
      (fst.comp (snd.comp (snd.comp fields))) (fst.comp (snd.comp (snd.comp (snd.comp fields))))
      (snd.comp (snd.comp (snd.comp (snd.comp fields))))
    exact bindOf _ (getElem?_computable (equations.comp fst) (fst.comp snd)) branch
  · have here : CodeComputable fun z : (GeneratorInput × AssignedFields) × Equation => z.1.1 := fst.comp fst
    have fields : CodeComputable fun z : (GeneratorInput × AssignedFields) × Equation => z.1.2 := snd.comp fst
    have found : CodeComputable fun z : (GeneratorInput × AssignedFields) × Equation => z.2 := snd
    have branch := assignedBranch_computable (redex.comp here) (contractum.comp here) found
      (orientedRule_computable.comp (pair found (fst.comp (snd.comp fields))))
      (fst.comp (snd.comp (snd.comp fields))) (fst.comp (snd.comp (snd.comp (snd.comp fields))))
      (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp fields)))))
      (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp fields)))))
    exact bindOf _ (getElem?_computable (equations.comp fst) (fst.comp snd)) branch
  · have fieldsAt : CodeComputable fun z : (GeneratorInput × DeclaredFields) × Equation => z.1.2 := snd.comp fst
    have found : CodeComputable fun z : (GeneratorInput × DeclaredFields) × Equation => z.2 := snd
    have oriented := orientedRule_computable.comp (pair found (fst.comp (snd.comp fieldsAt)))
    have here : CodeComputable fun w : ((GeneratorInput × DeclaredFields) × Equation) × RuleBindingSpec =>
        w.1.1.1 := fst.comp (fst.comp fst)
    have fields : CodeComputable fun w : ((GeneratorInput × DeclaredFields) × Equation) × RuleBindingSpec =>
        w.1.1.2 := snd.comp (fst.comp fst)
    have spec : CodeComputable fun w : ((GeneratorInput × DeclaredFields) × Equation) × RuleBindingSpec => w.2 :=
      snd
    have branch := declaredBranch_computable (redex.comp here) (contractum.comp here) (found.comp fst)
      (oriented.comp fst) spec (fst.comp (snd.comp (snd.comp fields)))
      (fst.comp (snd.comp (snd.comp (snd.comp fields))))
      (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp fields)))))
      (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp fields))))))
      (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp fields)))))))
      (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp fields)))))))
    exact bindOf _ (getElem?_computable (equations.comp fst) (fst.comp snd))
      (bindOf _ (rule_bindings.comp oriented) branch)
  · intro x
    rcases x with ⟨data, redex, contractum, generator⟩
    cases generator with
    | law evidence => rfl
    | raw index orientation initial witnesses final =>
        simp only [generatorRule]
        cases data.2.1[index]? <;> rfl
    | assigned index orientation depth initial witnesses final =>
        simp only [generatorRule]
        cases data.2.1[index]? <;> rfl
    | declared index orientation depth evidence captured actual witnesses final =>
        simp only [generatorRule]
        cases data.2.1[index]? with
        | none => rfl
        | some equation =>
            simp only [Option.bind_some]
            cases (orientedRule equation orientation).bindings <;> rfl

/-- The inputs of the rule of an edge: the data of the language, the two sides, the position, the redex, the
contractum and the generator. -/
abbrev EdgeInput := LanguageData × Pattern × Pattern × List ℕ × Pattern × Pattern × Generator

/-- **The rule of an edge is computable on codes**, in the data of the language. -/
theorem edgeRule_computable :
    CodeComputable fun x : EdgeInput =>
      edgeRule x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 := by
  have left : CodeComputable fun x : EdgeInput => x.2.1 := fst.comp snd
  have right : CodeComputable fun x : EdgeInput => x.2.2.1 := fst.comp (snd.comp snd)
  have path : CodeComputable fun x : EdgeInput => x.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have redex : CodeComputable fun x : EdgeInput => x.2.2.2.2.1 := fst.comp (snd.comp (snd.comp (snd.comp snd)))
  have contractum : CodeComputable fun x : EdgeInput => x.2.2.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))
  have generator : CodeComputable fun x : EdgeInput => x.2.2.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))
  exact CodeComputable.ite
    (CodeComputable.and (decide_eq_computable (Decoder.option Schematic.pattern)
        (subtermAt_computable.comp (pair left path) :) (option_some redex))
      (decide_eq_computable (Decoder.option Schematic.pattern)
        (plug_computable.comp (pair left (pair path contractum)) :) (option_some right)))
    (generatorRule_computable.comp (pair fst (pair redex (pair contractum generator))) :)
    (const none)

/-- The inputs of the rule of a step: the data of the language, the source, the witness, the target and the final
bindings. -/
abbrev StepInput := LanguageData × Pattern × Witness × Pattern × Bindings

/-- **The rule of a step is computable on codes**, in the data of the language. -/
theorem stepRule_computable :
    CodeComputable fun x : StepInput => stepRule x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have source : CodeComputable fun x : StepInput => x.2.1 := fst.comp snd
  have target : CodeComputable fun x : StepInput => x.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have final : CodeComputable fun x : StepInput => x.2.2.2.2 := snd.comp (snd.comp (snd.comp snd))
  have base : CodeComputable fun z : (StepInput × (ℕ × Bindings × List Witness)) × RewriteRule => z.1.1 :=
    fst.comp fst
  have initial : CodeComputable fun z : (StepInput × (ℕ × Bindings × List Witness)) × RewriteRule => z.1.2.2.1 :=
    fst.comp (snd.comp (snd.comp fst))
  have witnesses : CodeComputable fun z : (StepInput × (ℕ × Bindings × List Witness)) × RewriteRule =>
      z.1.2.2.2 := snd.comp (snd.comp (snd.comp fst))
  refine (bindOf (option := fun x : StepInput => witnessRule x.2.2.1)
    (fun x w => (x.1.1[w.1]?).bind fun rule =>
      if listed w.2.1 (Inputs.schematic.matchLeft rule x.2.1) &&
          decide (ruleReduct? rule x.2.2.2.2 .schematic = some x.2.2.2.1) then
        some [.premises (Inputs.schematic.start rule) w.2.1 rule.premises w.2.2 x.2.2.2.2]
      else none)
    (witnessRule_computable.comp (fst.comp (snd.comp snd)))
    (bindOf _ (getElem?_computable (fst.comp (fst.comp fst)) (fst.comp snd))
      (CodeComputable.ite
        (CodeComputable.and (listed_computable Schematic.bindings initial
            (matchLeft_computable'.comp (pair snd (source.comp base)) :))
          (decide_eq_computable (Decoder.option Schematic.pattern)
            (ruleReduct_computable'.comp (pair snd (final.comp base)) :) (option_some (target.comp base))))
        (option_some (list_cons (premisesClaim_mk.comp (pair (start_computable'.comp snd) (pair initial
          (pair (rule_premises.comp snd) (pair witnesses (final.comp base))))) :) list_nil))
        (const none)))).of_eq fun x => ?_
  rcases x with ⟨data, source, witness, target, final⟩
  simp only [stepRule]
  rcases witnessRule witness with _ | ⟨index, initial, witnesses⟩
  · rfl
  · simp only [Option.bind_some]
    cases data.1[index]? <;> rfl

/-- **The rule of a freshness premise is computable on codes.** -/
theorem freshRule_computable :
    CodeComputable fun x : PremiseFields => freshRule x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have sites : CodeComputable fun z : (PremiseFields × FreshnessCondition) × Bindings => z.1.1.1 :=
    fst.comp (fst.comp fst)
  have bindings : CodeComputable fun z : (PremiseFields × FreshnessCondition) × Bindings => z.1.1.2.1 :=
    fst.comp (snd.comp (fst.comp fst))
  have result : CodeComputable fun z : (PremiseFields × FreshnessCondition) × Bindings => z.1.1.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp (fst.comp fst))))
  refine (bindOf (option := fun x : PremiseFields => premiseFresh x.2.2.1)
    (fun x freshness => (witnessBase x.2.2.2.1).bind fun produced =>
      if decide (produced = x.2.2.2.2) &&
          listed x.2.2.2.2 (ReferenceStep.Guard.fresh (some x.1) x.2.1 freshness) then some []
      else none)
    (premiseFresh_computable.comp (fst.comp (snd.comp snd)))
    (bindOf _ (witnessBase_computable.comp (fst.comp (snd.comp (snd.comp (snd.comp fst)))))
      (CodeComputable.ite
        (CodeComputable.and (decide_eq_computable Schematic.bindings snd result)
          (listed_computable Schematic.bindings result
            (fresh_computable'.comp (pair sites (pair bindings (snd.comp fst))) :)))
        (const (some [])) (const none)))).of_eq fun x => ?_
  rcases x with ⟨sites, bindings, condition, witness, result⟩
  simp only [freshRule]
  rcases premiseFresh condition with _ | freshness <;> rcases witnessBase witness with _ | produced <;> rfl

/-- The inputs of the rule of a relation query: the index of the environment, the fields of the premise and the
fields of the label. -/
abbrev QueryInput (ι : Type) := ι × PremiseFields × QueryFields

/-- **The rule of a relation query is computable on codes**, in the index of a family of environments whose tuples
are computable on codes. -/
theorem queryRule_computable {ι : Type} [Coded ι] {env : ι → RelationEnv} (relations : TuplesComputable env) :
    CodeComputable fun x : QueryInput ι =>
      queryRule (env x.1) x.2.1.1 x.2.1.2.1 x.2.1.2.2.1 x.2.1.2.2.2.1 x.2.1.2.2.2.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have index : CodeComputable fun x : QueryInput ι => x.1 := fst
  have sites : CodeComputable fun x : QueryInput ι => x.2.1.1 := fst.comp (fst.comp snd)
  have bindings : CodeComputable fun x : QueryInput ι => x.2.1.2.1 := fst.comp (snd.comp (fst.comp snd))
  have result : CodeComputable fun x : QueryInput ι => x.2.1.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp (fst.comp snd))))
  have tuple : CodeComputable fun x : QueryInput ι => x.2.2.1 := fst.comp (snd.comp snd)
  have presented : CodeComputable fun x : QueryInput ι => x.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have extension : CodeComputable fun x : QueryInput ι => x.2.2.2.2 := snd.comp (snd.comp (snd.comp snd))
  have base : CodeComputable fun z : (QueryInput ι × (String × List Pattern)) × Bindings => z.1.1 := fst.comp fst
  have relation : CodeComputable fun z : (QueryInput ι × (String × List Pattern)) × Bindings => z.1.2.1 :=
    fst.comp (snd.comp fst)
  have arguments : CodeComputable fun z : (QueryInput ι × (String × List Pattern)) × Bindings => z.1.2.2 :=
    snd.comp (snd.comp fst)
  have zipped : CodeComputable fun z : (QueryInput ι × (String × List Pattern)) × Bindings =>
      z.1.1.2.2.1.zip z.1.1.2.2.2.1 :=
    (list_zipWith (combine := fun (_ : (QueryInput ι × (String × List Pattern)) × Bindings) (a b : Pattern) => (a, b))
      (.bvar 0) (.bvar 0) (tuple.comp base) (presented.comp base) (pair (fst.comp snd) (snd.comp snd))).of_eq
      fun _ => rfl
  have offeredHere := (provided_computable' relations (fun _ => LanguageDef.Source.empty "")).comp (pair (index.comp base)
    (pair (sites.comp base) (pair (bindings.comp base) (pair relation arguments))))
  have accepted := readFields_computable'.comp (pair (sites.comp base) (pair (bindings.comp base) (pair (const 0)
    (pair arguments (presented.comp base)))))
  have merged := mergeBindings_computable.comp (pair (bindings.comp base) (extension.comp base))
  refine (bindOf (option := fun x : QueryInput ι => premiseQuery x.2.1.2.2.1)
    (fun x (q : String × List Pattern) => (witnessBase x.2.1.2.2.2.1).bind fun produced =>
      if decide (produced = x.2.1.2.2.2.2) && listed x.2.2.1 (offered (env x.1) x.2.1.1 x.2.1.2.1 q.1 q.2) &&
          decide (x.2.2.1.length = x.2.2.2.1.length) &&
          listed x.2.2.2.2 (ReferenceStep.Guard.accept (some x.2.1.1) x.2.1.2.1 q.2 x.2.2.2.1) &&
          decide (mergeBindings x.2.1.2.1 x.2.2.2.2 = some x.2.1.2.2.2.2) then
        some ((x.2.2.1.zip x.2.2.2.1).map fun pair => Claim.conv pair.1 pair.2)
      else none)
    (premiseQuery_computable.comp (fst.comp (snd.comp (snd.comp (fst.comp snd)))))
    (bindOf _ (witnessBase_computable.comp (fst.comp (snd.comp (snd.comp (snd.comp (fst.comp (snd.comp fst)))))))
      (CodeComputable.ite
        (CodeComputable.and (CodeComputable.and (CodeComputable.and (CodeComputable.and
          (decide_eq_computable Schematic.bindings snd (result.comp base))
          (listed_computable Schematic.patterns (tuple.comp base) offeredHere))
          (nat_eq (list_length (tuple.comp base)) (list_length (presented.comp base))))
          (listed_computable Schematic.bindings (extension.comp base) accepted))
          (decide_eq_computable (Decoder.option Schematic.bindings) merged (option_some (result.comp base))))
        (option_some (list_map (image := fun _ (pair : Pattern × Pattern) => Claim.conv pair.1 pair.2) zipped
          (convClaim_mk.comp snd)))
        (const none)))).of_eq fun x => ?_
  rcases x with ⟨i, ⟨sites, bindings, condition, witness, result⟩, tuple, presented, extension⟩
  simp only [queryRule]
  rcases premiseQuery condition with _ | ⟨relation, arguments⟩ <;>
    rcases witnessBase witness with _ | produced <;> rfl

/-- **The rule of a step premise is computable on codes.** -/
theorem premiseStepRule_computable :
    CodeComputable fun x : PremiseFields × ShownFields =>
      premiseStepRule x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.1 x.2.2.1 x.2.2.2 := by
  have sites : CodeComputable fun x : PremiseFields × ShownFields => x.1.1 := fst.comp fst
  have bindings : CodeComputable fun x : PremiseFields × ShownFields => x.1.2.1 := fst.comp (snd.comp fst)
  have condition : CodeComputable fun x : PremiseFields × ShownFields => x.1.2.2.1 :=
    fst.comp (snd.comp (snd.comp fst))
  have result : CodeComputable fun x : PremiseFields × ShownFields => x.1.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp fst)))
  have redex : CodeComputable fun x : PremiseFields × ShownFields => x.2.1 := fst.comp snd
  have contractum : CodeComputable fun x : PremiseFields × ShownFields => x.2.2.1 := fst.comp (snd.comp snd)
  have shown : CodeComputable fun x : PremiseFields × ShownFields => x.2.2.2 := snd.comp (snd.comp snd)
  have level := level_computable.comp (pair sites condition)
  have base : CodeComputable fun w : (((PremiseFields × ShownFields) × (Witness × Pattern × Bindings × Bindings)) ×
      (Pattern × Pattern)) × Pattern => w.1.1.1 := fst.comp (fst.comp fst)
  have step : CodeComputable fun w : (((PremiseFields × ShownFields) × (Witness × Pattern × Bindings × Bindings)) ×
      (Pattern × Pattern)) × Pattern => w.1.1.2 := snd.comp (fst.comp fst)
  have ends : CodeComputable fun w : (((PremiseFields × ShownFields) × (Witness × Pattern × Bindings × Bindings)) ×
      (Pattern × Pattern)) × Pattern => w.1.2 := snd.comp fst
  have here : CodeComputable fun z : ((PremiseFields × ShownFields) × (Witness × Pattern × Bindings × Bindings)) ×
      (Pattern × Pattern) => z.1.1 := fst.comp fst
  have source : CodeComputable fun z : ((PremiseFields × ShownFields) × (Witness × Pattern × Bindings × Bindings)) ×
      (Pattern × Pattern) => z.2.1 := fst.comp snd
  have requested := request_computable'.comp (pair (sites.comp here) (pair (bindings.comp here)
    (pair (level.comp here) (pair source (result.comp here)))))
  have produced := outputs_computable'.comp (pair (sites.comp base) (pair (level.comp base) (pair (snd.comp ends)
    (pair (shown.comp base) (enter_computable'.comp (pair (bindings.comp base) (pair (fst.comp ends)
      (result.comp base))))))))
  have resolved := resolve_computable'.comp (pair (bindings.comp base) (pair (fst.comp ends)
    (pair (fst.comp (snd.comp (snd.comp step))) (result.comp base))))
  refine (bindOf (option := fun x : PremiseFields × ShownFields => witnessStep x.1.2.2.2.1)
    (fun x s => (stepEndpoints x.1.2.2.1).bind fun e =>
      (Inputs.schematic.request? x.1.1 x.1.2.1 (Inputs.schematic.level x.1.1 x.1.2.2.1) e.1 x.1.2.2.2.2).bind
        fun instantiated =>
          if decide (s.2.2.2 = x.1.2.2.2.2) &&
              listed s.2.2.1 (Inputs.schematic.outputs x.1.1 (Inputs.schematic.level x.1.1 x.1.2.2.1) e.2 x.2.2.2
                (Inputs.schematic.enter? x.1.2.1 e.1 x.1.2.2.2.2)) &&
              decide (Inputs.schematic.resolve? x.1.2.1 e.1 s.2.2.1 x.1.2.2.2.2 = some x.1.2.2.2.2) then
            some [.conv instantiated x.2.1, .step x.2.1 s.1 x.2.2.1, .conv x.2.2.1 s.2.1, .conv s.2.1 x.2.2.2]
          else none)
    (witnessStep_computable.comp (fst.comp (snd.comp (snd.comp (snd.comp fst)))))
    (bindOf _ (stepEndpoints_computable.comp (condition.comp fst))
      (bindOf _ requested
        (CodeComputable.ite
          (CodeComputable.and (CodeComputable.and
            (decide_eq_computable Schematic.bindings (snd.comp (snd.comp (snd.comp step))) (result.comp base))
            (listed_computable Schematic.bindings (fst.comp (snd.comp (snd.comp step))) produced))
            (decide_eq_computable (Decoder.option Schematic.bindings) resolved (option_some (result.comp base))))
          (option_some (list_cons (convClaim_mk.comp (pair snd (redex.comp base)))
            (list_cons (stepClaim_mk.comp (pair (redex.comp base) (pair (fst.comp step) (contractum.comp base))))
            (list_cons (convClaim_mk.comp (pair (contractum.comp base) (fst.comp (snd.comp step))))
            (list_cons (convClaim_mk.comp (pair (fst.comp (snd.comp step)) (shown.comp base))) list_nil)))))
          (const none))))).of_eq fun x => ?_
  rcases x with ⟨⟨sites, bindings, condition, witness, result⟩, redex, contractum, shown⟩
  simp only [premiseStepRule]
  rcases witnessStep witness with _ | ⟨step, candidate, matched, produced⟩ <;>
    rcases stepEndpoints condition with _ | ⟨source, target⟩ <;> try rfl
  simp only [Option.bind_some]
  cases Inputs.schematic.request? sites bindings (Inputs.schematic.level sites condition) source result <;> rfl

/-- **The rule of a quantified premise is computable on codes.** The rest variable of the collection is compared
with no rest variable in the code of patterns (`Schematic.optionString`). -/
theorem forAllRule_computable :
    CodeComputable fun x : PremiseFields => forAllRule x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have base : CodeComputable fun w : ((PremiseFields × (String × String × Premise)) × List Witness) ×
      (CollType × List Pattern × Option String) => w.1.1.1 := fst.comp (fst.comp fst)
  have quantified : CodeComputable fun w : ((PremiseFields × (String × String × Premise)) × List Witness) ×
      (CollType × List Pattern × Option String) => w.1.1.2 := snd.comp (fst.comp fst)
  have members := membersClaim_mk.comp (pair (localSites_computable.comp (pair (fst.comp base)
    (pair (fst.comp quantified) (pair (fst.comp (snd.comp quantified)) (snd.comp (snd.comp quantified))))))
    (pair (fst.comp (snd.comp base)) (pair (fst.comp (snd.comp quantified)) (pair (snd.comp (snd.comp quantified))
      (pair (fst.comp (snd.comp snd)) (snd.comp fst))))))
  have bindings : CodeComputable fun z : (PremiseFields × (String × String × Premise)) × List Witness =>
      z.1.1.2.1 := fst.comp (snd.comp (fst.comp fst))
  have collection : CodeComputable fun z : (PremiseFields × (String × String × Premise)) × List Witness =>
      z.1.2.1 := fst.comp (snd.comp fst)
  have found : CodeComputable fun v : ((PremiseFields × (String × String × Premise)) × List Witness) × Pattern =>
      v.2 := snd
  have viewed := bindOf (fun _ found => collectionView found) (lookup_computable.comp (pair bindings collection))
    (collectionView_computable.comp found)
  refine (bindOf (option := fun x : PremiseFields => premiseForAll x.2.2.1)
    (fun x f => (witnessForAll x.2.2.2.1).bind fun bodies =>
      ((x.2.1.lookup f.1).bind collectionView).bind fun view =>
        if decide (view.2.2 = none) && decide (x.2.2.2.2 = x.2.1) then
          some [.members (Inputs.schematic.localSites x.1 f.1 f.2.1 f.2.2) x.2.1 f.2.1 f.2.2 view.2.1 bodies]
        else none)
    (premiseForAll_computable.comp (fst.comp (snd.comp snd)))
    (bindOf _ (witnessForAll_computable.comp (fst.comp (snd.comp (snd.comp (snd.comp fst)))))
      (bindOf _ viewed
        (CodeComputable.ite
          (CodeComputable.and (decide_eq_computable Schematic.optionString (snd.comp (snd.comp snd)) (const none))
            (decide_eq_computable Schematic.bindings (snd.comp (snd.comp (snd.comp (snd.comp base))))
              (fst.comp (snd.comp base))))
          (option_some (list_cons members list_nil)) (const none))))).of_eq fun x => ?_
  rcases x with ⟨sites, bindings, condition, witness, result⟩
  simp only [forAllRule]
  rcases premiseForAll condition with _ | ⟨collection, parameter, body⟩ <;>
    rcases witnessForAll witness with _ | bodies <;> try rfl
  simp only [Option.bind_some]
  rcases (bindings.lookup collection).bind collectionView with _ | ⟨kind, elements, _ | tail⟩ <;> rfl

/-- **The rule of no premise is computable on codes.** -/
theorem premisesNil_computable :
    CodeComputable fun x : PremisesFields => premisesNil x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 :=
  CodeComputable.ite
    (CodeComputable.and (CodeComputable.and (isEmpty_computable'.comp (fst.comp (snd.comp snd)))
        (isEmpty_computable'.comp (fst.comp (snd.comp (snd.comp snd)))))
      (decide_eq_computable Schematic.bindings (snd.comp (snd.comp (snd.comp snd))) (fst.comp snd)))
    (const (some [])) (const none)

/-- **The rule of a nonempty list of premises is computable on codes.** -/
theorem premisesCons_computable :
    CodeComputable fun x : PremisesFields × Bindings =>
      premisesCons x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2 := by
  have sites : CodeComputable fun x : PremisesFields × Bindings => x.1.1 := fst.comp fst
  have bindings : CodeComputable fun x : PremisesFields × Bindings => x.1.2.1 := fst.comp (snd.comp fst)
  have conditions : CodeComputable fun x : PremisesFields × Bindings => x.1.2.2.1 :=
    fst.comp (snd.comp (snd.comp fst))
  have witnesses : CodeComputable fun x : PremisesFields × Bindings => x.1.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp fst)))
  have result : CodeComputable fun x : PremisesFields × Bindings => x.1.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp fst)))
  refine (bindOf (option := fun x : PremisesFields × Bindings => x.1.2.2.1.head?)
    (fun x condition => x.1.2.2.2.1.head?.map fun witness =>
      [Claim.premise x.1.1 x.1.2.1 condition witness x.2,
        Claim.premises (Inputs.schematic.next x.1.1) x.2 x.1.2.2.1.tail x.1.2.2.2.1.tail x.1.2.2.2.2])
    (list_head? conditions)
    (option_map (list_head? (witnesses.comp fst))
      (list_cons (premiseClaim_mk.comp (pair (sites.comp (fst.comp fst)) (pair (bindings.comp (fst.comp fst))
          (pair (snd.comp fst) (pair snd (snd.comp (fst.comp fst)))))))
        (list_cons (premisesClaim_mk.comp (pair (next_computable'.comp (sites.comp (fst.comp fst)))
            (pair (snd.comp (fst.comp fst)) (pair (list_tail (conditions.comp (fst.comp fst)))
              (pair (list_tail (witnesses.comp (fst.comp fst))) (result.comp (fst.comp fst)))))))
          list_nil)))).of_eq fun x => ?_
  rcases x with ⟨⟨sites, bindings, conditions, witnesses, result⟩, middle⟩
  cases conditions <;> cases witnesses <;> rfl

/-- **The rule of no member is computable on codes.** -/
theorem membersNil_computable :
    CodeComputable fun x : MembersFields => membersNil x.2.2.2.2.1 x.2.2.2.2.2 :=
  CodeComputable.ite
    (CodeComputable.and (isEmpty_computable'.comp (fst.comp (snd.comp (snd.comp (snd.comp snd)))))
      (isEmpty_computable'.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))))
    (const (some [])) (const none)

/-- **The rule of members is computable on codes.** -/
theorem membersCons_computable :
    CodeComputable fun x : MembersFields × Bindings =>
      membersCons x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2 x.2 := by
  have sites : CodeComputable fun x : MembersFields × Bindings => x.1.1 := fst.comp fst
  have bindings : CodeComputable fun x : MembersFields × Bindings => x.1.2.1 := fst.comp (snd.comp fst)
  have parameter : CodeComputable fun x : MembersFields × Bindings => x.1.2.2.1 := fst.comp (snd.comp (snd.comp fst))
  have body : CodeComputable fun x : MembersFields × Bindings => x.1.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp fst)))
  have elements : CodeComputable fun x : MembersFields × Bindings => x.1.2.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp (snd.comp fst))))
  have witnesses : CodeComputable fun x : MembersFields × Bindings => x.1.2.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp (snd.comp fst))))
  refine (bindOf (option := fun x : MembersFields × Bindings => x.1.2.2.2.2.1.head?)
    (fun x element => x.1.2.2.2.2.2.head?.map fun witness =>
      [Claim.premise x.1.1 (bindParameter x.1.2.1 x.1.2.2.1 element) x.1.2.2.2.1 witness x.2,
        Claim.members x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1.tail x.1.2.2.2.2.2.tail])
    (list_head? elements)
    (option_map (list_head? (witnesses.comp fst))
      (list_cons (premiseClaim_mk.comp (pair (sites.comp (fst.comp fst))
          (pair (bindParameter_computable'.comp (pair (bindings.comp (fst.comp fst))
            (pair (parameter.comp (fst.comp fst)) (snd.comp fst))))
          (pair (body.comp (fst.comp fst)) (pair snd (snd.comp (fst.comp fst)))))))
        (list_cons (membersClaim_mk.comp (pair (sites.comp (fst.comp fst)) (pair (bindings.comp (fst.comp fst))
            (pair (parameter.comp (fst.comp fst)) (pair (body.comp (fst.comp fst))
              (pair (list_tail (elements.comp (fst.comp fst))) (list_tail (witnesses.comp (fst.comp fst)))))))))
          list_nil)))).of_eq fun x => ?_
  rcases x with ⟨⟨sites, bindings, parameter, body, elements, witnesses⟩, result⟩
  cases elements <;> cases witnesses <;> rfl

/-- The inputs of the rules: the index of the environment, the data of the language, the claim and the label. -/
abbrev RulesInput (ι : Type) := (ι × LanguageData) × Claim × Label

/-- **The rules of conversion are computable on codes**, uniformly in the index of a family of relation
environments whose tuples are computable on codes, in the data of a language, in the claim and in the label. -/
theorem rules_computable {ι : Type} [Coded ι] {env : ι → RelationEnv} (relations : TuplesComputable env) :
    CodeComputable fun x : RulesInput ι => rules (env x.1.1) x.1.2 x.2.1 x.2.2 := by
  have index : CodeComputable fun x : RulesInput ι => x.1.1 := fst.comp fst
  have data : CodeComputable fun x : RulesInput ι => x.1.2 := snd.comp fst
  have claim : CodeComputable fun x : RulesInput ι => x.2.1 := fst.comp snd
  refine (label_cases (label := fun x : RulesInput ι => x.2.2)
    (onRefl := fun x => (claimConv x.2.1).bind fun f => if decide (f.1 = f.2) then some [] else none)
    (onSymm := fun x => (claimConv x.2.1).bind fun f => some [Claim.conv f.2 f.1])
    (onTrans := fun x middle => (claimConv x.2.1).bind fun f => some [Claim.conv f.1 middle, Claim.conv middle f.2])
    (onEdge := fun x e => (claimConv x.2.1).bind fun f => edgeRule x.1.2 f.1 f.2 e.1 e.2.1 e.2.2.1 e.2.2.2)
    (onRule := fun x final => (claimStep x.2.1).bind fun s => stepRule x.1.2 s.1 s.2.1 s.2.2 final)
    (onFresh := fun x => (claimPremise x.2.1).bind fun p => freshRule p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (onQuery := fun x q => (claimPremise x.2.1).bind fun p =>
      queryRule (env x.1.1) p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 q.1 q.2.1 q.2.2)
    (onPremiseStep := fun x s => (claimPremise x.2.1).bind fun p =>
      premiseStepRule p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 s.1 s.2.1 s.2.2)
    (onForAll := fun x => (claimPremise x.2.1).bind fun p => forAllRule p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (onNil := fun x => Option.casesOn (motive := fun _ => Option (List Claim)) (claimPremises x.2.1)
      ((claimMembers x.2.1).bind fun m => membersNil m.2.2.2.2.1 m.2.2.2.2.2)
      fun p => premisesNil p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (onCons := fun x middle => Option.casesOn (motive := fun _ => Option (List Claim)) (claimPremises x.2.1)
      ((claimMembers x.2.1).bind fun m => membersCons m.1 m.2.1 m.2.2.1 m.2.2.2.1 m.2.2.2.2.1 m.2.2.2.2.2 middle)
      fun p => premisesCons p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 middle)
    (onModulo := fun x s => (claimModulo x.2.1).bind fun m =>
      some [Claim.conv m.1 s.1, Claim.step s.1 s.2.1 s.2.2, Claim.conv s.2.2 m.2])
    (snd.comp snd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).of_eq ?_
  · exact bindOf _ (claimConv_computable.comp claim)
      (CodeComputable.ite (decide_eq_computable Schematic.pattern (fst.comp snd) (snd.comp snd)) (const (some []))
        (const none))
  · exact bindOf _ (claimConv_computable.comp claim)
      (option_some (list_cons (convClaim_mk.comp (pair (snd.comp snd) (fst.comp snd))) list_nil))
  · exact bindOf _ (claimConv_computable.comp (claim.comp fst))
      (option_some (list_cons (convClaim_mk.comp (pair (fst.comp snd) (snd.comp fst)))
        (list_cons (convClaim_mk.comp (pair (snd.comp fst) (snd.comp snd))) list_nil)))
  · have here : CodeComputable fun z : (RulesInput ι × EdgeFields) × ConvFields => z.1.1 := fst.comp fst
    have edge : CodeComputable fun z : (RulesInput ι × EdgeFields) × ConvFields => z.1.2 := snd.comp fst
    have sides : CodeComputable fun z : (RulesInput ι × EdgeFields) × ConvFields => z.2 := snd
    have ruled := edgeRule_computable.comp (pair (data.comp here) (pair (fst.comp sides) (pair (snd.comp sides)
      (pair (fst.comp edge) (pair (fst.comp (snd.comp edge)) (pair (fst.comp (snd.comp (snd.comp edge)))
        (snd.comp (snd.comp (snd.comp edge)))))))))
    exact bindOf _ (claimConv_computable.comp (claim.comp fst)) ruled
  · have here : CodeComputable fun z : (RulesInput ι × Bindings) × StepFields => z.1.1 := fst.comp fst
    have final : CodeComputable fun z : (RulesInput ι × Bindings) × StepFields => z.1.2 := snd.comp fst
    have step : CodeComputable fun z : (RulesInput ι × Bindings) × StepFields => z.2 := snd
    have ruled := stepRule_computable.comp (pair (data.comp here) (pair (fst.comp step)
      (pair (fst.comp (snd.comp step)) (pair (snd.comp (snd.comp step)) final))))
    exact bindOf _ (claimStep_computable.comp (claim.comp fst)) ruled
  · have ruled := freshRule_computable.comp (snd : CodeComputable fun z : RulesInput ι × PremiseFields => z.2)
    exact bindOf _ (claimPremise_computable.comp claim) ruled
  · have here : CodeComputable fun z : (RulesInput ι × QueryFields) × PremiseFields => z.1.1 := fst.comp fst
    have query : CodeComputable fun z : (RulesInput ι × QueryFields) × PremiseFields => z.1.2 := snd.comp fst
    have premise : CodeComputable fun z : (RulesInput ι × QueryFields) × PremiseFields => z.2 := snd
    have ruled := (queryRule_computable relations).comp (pair (index.comp here) (pair premise query))
    exact bindOf _ (claimPremise_computable.comp (claim.comp fst)) ruled
  · have shown : CodeComputable fun z : (RulesInput ι × ShownFields) × PremiseFields => z.1.2 := snd.comp fst
    have premise : CodeComputable fun z : (RulesInput ι × ShownFields) × PremiseFields => z.2 := snd
    have ruled := premiseStepRule_computable.comp (pair premise shown)
    exact bindOf _ (claimPremise_computable.comp (claim.comp fst)) ruled
  · have ruled := forAllRule_computable.comp (snd : CodeComputable fun z : RulesInput ι × PremiseFields => z.2)
    exact bindOf _ (claimPremise_computable.comp claim) ruled
  · have none := membersNil_computable.comp (snd : CodeComputable fun z : RulesInput ι × MembersFields => z.2)
    have empty := premisesNil_computable.comp (snd : CodeComputable fun z : RulesInput ι × PremisesFields => z.2)
    exact option_casesOn (claimPremises_computable.comp claim) (bindOf _ (claimMembers_computable.comp claim) none)
      empty
  · have middle : CodeComputable fun z : (RulesInput ι × Bindings) × MembersFields => z.1.2 := snd.comp fst
    have members : CodeComputable fun z : (RulesInput ι × Bindings) × MembersFields => z.2 := snd
    have middle' : CodeComputable fun z : (RulesInput ι × Bindings) × PremisesFields => z.1.2 := snd.comp fst
    have premises : CodeComputable fun z : (RulesInput ι × Bindings) × PremisesFields => z.2 := snd
    have more := membersCons_computable.comp (pair members middle)
    have next := premisesCons_computable.comp (pair premises middle')
    exact option_casesOn (claimPremises_computable.comp (claim.comp fst))
      (bindOf _ (claimMembers_computable.comp (claim.comp fst)) more) next
  · exact bindOf _ (claimModulo_computable.comp (claim.comp fst))
      (option_some (list_cons (convClaim_mk.comp (pair (fst.comp snd) (fst.comp (snd.comp fst))))
        (list_cons (stepClaim_mk.comp (snd.comp fst))
        (list_cons (convClaim_mk.comp (pair (snd.comp (snd.comp (snd.comp fst))) (snd.comp snd))) list_nil))))
  · intro x
    rcases x with ⟨⟨i, data⟩, claim, label⟩
    cases label <;> cases claim <;> rfl

/-- **Checking a certificate of conversion is computable on codes**, uniformly in the index of a family of relation
environments whose tuples are computable on codes, in the data of a language, in the certificate and in the
claim. -/
theorem certifies_computable' {ι : Type} [Coded ι] {env : ι → RelationEnv} (relations : TuplesComputable env) :
    CodeComputable fun x : (ι × LanguageData) × List (Claim × Label) × Claim =>
      certifies (rules (env x.1.1) x.1.2) x.2.1 x.2.2 :=
  certifies_computable (rules := fun i : ι × LanguageData => rules (env i.1) i.2) Decode.claim.injective
    (rules_computable relations)

/-! ## Growing environments -/

/-- The tuples offered at an environment are offered at every environment with more tuples. -/
theorem offered_mono {env₁ env₂ : RelationEnv}
    (sub : ∀ relation request, env₁.tuples relation request ⊆ env₂.tuples relation request)
    {sites : Frame} {bindings : Bindings} {relation : String} {arguments tuple : List Pattern}
    (mem : tuple ∈ offered env₁ sites bindings relation arguments) :
    tuple ∈ offered env₂ sites bindings relation arguments := by
  unfold offered ReferenceStep.Guard.provided at mem ⊢
  revert mem
  cases ReferenceStep.Guard.offer (some sites) bindings arguments with
  | none => exact fun mem => mem
  | some request =>
      intro mem
      simp only [List.mem_append] at mem ⊢
      exact mem.imp id fun provided => sub relation request provided

/-- The tuples offered at an environment are offered at some stage of an approximation of it. -/
theorem offered_exhaust {relEnv : RelationEnv} (approx : Approximation relEnv) {sites : Frame}
    {bindings : Bindings} {relation : String} {arguments tuple : List Pattern}
    (mem : tuple ∈ offered relEnv sites bindings relation arguments) :
    ∃ n, tuple ∈ offered (approx.stage n) sites bindings relation arguments := by
  unfold offered ReferenceStep.Guard.provided at mem ⊢
  revert mem
  cases ReferenceStep.Guard.offer (some sites) bindings arguments with
  | none => intro mem; simp at mem
  | some request =>
      intro mem
      simp only [List.mem_append] at mem ⊢
      rcases mem with builtin | provided
      · exact ⟨0, .inl builtin⟩
      · obtain ⟨n, staged⟩ := approx.exhaust relation request tuple provided
        exact ⟨n, .inr staged⟩

/-- A relation query read at an environment is read at every environment with more tuples. -/
theorem queryRule_mono {env₁ env₂ : RelationEnv}
    (sub : ∀ relation request, env₁.tuples relation request ⊆ env₂.tuples relation request)
    {sites : Frame} {bindings : Bindings} {condition : Premise} {witness : Witness} {result : Bindings}
    {tuple presented : List Pattern} {extension : Bindings} {claims : List Claim}
    (ruled : queryRule env₁ sites bindings condition witness result tuple presented extension = some claims) :
    queryRule env₂ sites bindings condition witness result tuple presented extension = some claims := by
  cases condition <;> cases witness <;> simp only [queryRule, premiseQuery, witnessBase] at ruled ⊢ <;>
    try cases ruled
  next relation arguments produced =>
    split at ruled
    next checked =>
      simp only [Bool.and_eq_true, listed_iff, decide_eq_true_eq] at checked
      obtain ⟨⟨⟨⟨same, offeredTuple⟩, lengths⟩, accepted⟩, merged⟩ := checked
      cases ruled
      exact ite_eq_left (by
        simp only [Bool.and_eq_true, listed_iff, decide_eq_true_eq]
        exact ⟨⟨⟨⟨same, offered_mono sub offeredTuple⟩, lengths⟩, accepted⟩, merged⟩)
    next => cases ruled

/-- A relation query read at an environment is read at some stage of an approximation of it. -/
theorem queryRule_exhaust {relEnv : RelationEnv} (approx : Approximation relEnv)
    {sites : Frame} {bindings : Bindings} {condition : Premise} {witness : Witness} {result : Bindings}
    {tuple presented : List Pattern} {extension : Bindings} {claims : List Claim}
    (ruled : queryRule relEnv sites bindings condition witness result tuple presented extension = some claims) :
    ∃ n, queryRule (approx.stage n) sites bindings condition witness result tuple presented extension =
      some claims := by
  cases condition <;> cases witness <;> simp only [queryRule, premiseQuery, witnessBase] at ruled ⊢ <;>
    try cases ruled
  next relation arguments produced =>
    split at ruled
    next checked =>
      simp only [Bool.and_eq_true, listed_iff, decide_eq_true_eq] at checked
      obtain ⟨⟨⟨⟨same, offeredTuple⟩, lengths⟩, accepted⟩, merged⟩ := checked
      cases ruled
      obtain ⟨n, staged⟩ := offered_exhaust approx offeredTuple
      exact ⟨n, ite_eq_left (by
        simp only [Bool.and_eq_true, listed_iff, decide_eq_true_eq]
        exact ⟨⟨⟨⟨same, staged⟩, lengths⟩, accepted⟩, merged⟩)⟩
    next => cases ruled

/-- **The rules read the environment monotonically**: a rule that applies at an environment applies, with the same
premises, at every environment with more tuples. Only relation queries read the environment. -/
theorem rules_mono {env₁ env₂ : RelationEnv}
    (sub : ∀ relation request, env₁.tuples relation request ⊆ env₂.tuples relation request)
    {data : LanguageData} {claim : Claim} {label : Label} {claims : List Claim}
    (ruled : rules env₁ data claim label = some claims) : rules env₂ data claim label = some claims := by
  cases claim <;> cases label <;> first | exact ruled | exact queryRule_mono sub ruled

/-- A rule that applies at an environment applies, with the same premises, at some stage of an approximation of
it. -/
theorem rules_exhaust {relEnv : RelationEnv} (approx : Approximation relEnv) {data : LanguageData} {claim : Claim}
    {label : Label} {claims : List Claim} (ruled : rules relEnv data claim label = some claims) :
    ∃ n, rules (approx.stage n) data claim label = some claims := by
  cases claim <;> cases label <;> first | exact ⟨0, ruled⟩ | exact queryRule_exhaust approx ruled

/-- **A claim is derivable over an approximated environment exactly when it is derivable at some stage.** -/
theorem derivable_iff_stages {relEnv : RelationEnv} (approx : Approximation relEnv) (data : LanguageData)
    (claim : Claim) :
    Derivable (rules relEnv data) claim ↔ ∃ n, Derivable (rules (approx.stage n) data) claim :=
  derivable_stages (fun n _ _ _ ruled => rules_mono (approx.sub n) ruled)
    (fun le _ _ _ ruled => rules_mono (approx.mono le) ruled) (fun _ _ _ ruled => rules_exhaust approx ruled)

/-- **A certificate is valid over an approximated environment exactly when it is valid at some stage**: a certificate
reads finitely many tuples. -/
theorem certifies_iff_stages {relEnv : RelationEnv} (approx : Approximation relEnv) (data : LanguageData)
    (lines : List (Claim × Label)) (claim : Claim) :
    certifies (rules relEnv data) lines claim = true ↔
      ∃ n, certifies (rules (approx.stage n) data) lines claim = true :=
  certifies_stages (fun n _ _ _ ruled => rules_mono (approx.sub n) ruled)
    (fun le _ _ _ ruled => rules_mono (approx.mono le) ruled) (fun _ _ _ ruled => rules_exhaust approx ruled) lines
    claim

/-- An environment approximates itself, at every stage. -/
def constantStages (relEnv : RelationEnv) : Approximation relEnv where
  stage _ := relEnv
  sub _ _ _ _ member := member
  mono _ _ _ _ member := member
  exhaust _ _ _ member := ⟨0, member⟩

/-! ## Enumeration -/

/-- **Derivable claims are enumerable on codes**, uniformly in the index of a family of environments and in the
data of a language, when each environment of the family is approximated by stages whose tuples are computable on
codes, uniformly in the index and the stage. The claims are read from a type with a decoder. -/
theorem derivable_enumerable {ι β : Type} [Coded ι] [Coded β] {env : ι → RelationEnv}
    (approx : ∀ i, Approximation (env i)) (stages : TuplesComputable fun x : ι × ℕ => (approx x.1).stage x.2)
    (decoder : Decoder β) {claim : β → Claim} (claimed : CodeComputable claim) :
    EnumerableOnCodes fun (a : ι × LanguageData) (b : β) => Derivable (rules (env a.1) a.2) (claim b) := by
  have index : CodeComputable fun x : ((ι × LanguageData) × ℕ) × Claim × Label => x.1.1.1 := fst.comp (fst.comp fst)
  have stage : CodeComputable fun x : ((ι × LanguageData) × ℕ) × Claim × Label => x.1.2 := snd.comp fst
  have data : CodeComputable fun x : ((ι × LanguageData) × ℕ) × Claim × Label => x.1.1.2 := snd.comp (fst.comp fst)
  have rest : CodeComputable fun x : ((ι × LanguageData) × ℕ) × Claim × Label => x.2 := snd
  have computes := (rules_computable stages).comp (pair (pair (pair index stage) data) rest)
  have read : CodeComputable fun x : (ι × LanguageData) × β => claim x.2 := claimed.comp snd
  obtain ⟨listed, re, agrees⟩ := derivable_enumerable_stages
    (rules := fun (a : ι × LanguageData) (n : ℕ) => rules ((approx a.1).stage n) a.2)
    (claim := fun _ b => claim b) Decode.claim.injective decoder.injective computes read Decode.lines.read
    Decode.lines.computable Decode.lines.read_code decoder.read decoder.computable decoder.read_code
  exact ⟨listed, re, fun a b => (agrees a b).trans (derivable_iff_stages (approx a.1) a.2 (claim b)).symm⟩

/-- **Valid certificates are enumerable on codes**, with the claims they certify, uniformly in the index of the
environment and in the data of the language, when each environment is approximated by stages with uniformly
computable tuples. -/
theorem certified_enumerable {ι : Type} [Coded ι] {env : ι → RelationEnv}
    (approx : ∀ i, Approximation (env i)) (stages : TuplesComputable fun x : ι × ℕ => (approx x.1).stage x.2) :
    EnumerableOnCodes fun (a : ι × LanguageData) (p : List (Claim × Label) × Claim) =>
      certifies (rules (env a.1) a.2) p.1 p.2 = true := by
  have checked := certifies_computable' stages
  have stage : CodeComputable fun x : ℕ × (ι × LanguageData) × List (Claim × Label) × Claim => x.1 := fst
  have index : CodeComputable fun x : ℕ × (ι × LanguageData) × List (Claim × Label) × Claim => x.2.1.1 :=
    fst.comp (fst.comp snd)
  have data : CodeComputable fun x : ℕ × (ι × LanguageData) × List (Claim × Label) × Claim => x.2.1.2 :=
    snd.comp (fst.comp snd)
  have rest : CodeComputable fun x : ℕ × (ι × LanguageData) × List (Claim × Label) × Claim => x.2.2 :=
    snd.comp snd
  have computes := checked.comp (pair (pair (pair index stage) data) rest)
  exact enumerable_of_test (test := fun n (y : (ι × LanguageData) × List (Claim × Label) × Claim) =>
      certifies (rules ((approx y.1.1).stage n) y.1.2) y.2.1 y.2.2) computes
    fun a p => certifies_iff_stages (approx a.1) a.2 p.1 p.2

/-- **Conversion is enumerable on codes**, uniformly in the index of the environment and in the language: one
enumerable relation lists, for every index and every language, exactly the convertible pairs. -/
theorem equivalent_enumerable {ι : Type} [Coded ι] {env : ι → RelationEnv}
    (approx : ∀ i, Approximation (env i)) (stages : TuplesComputable fun x : ι × ℕ => (approx x.1).stage x.2) :
    ∃ listed : ℕ × ℕ → Prop, REPred listed ∧ ∀ (i : ι) (L : LanguageDef.Source) (left right : Pattern),
      listed (code (i, dataOf L), code (left, right)) ↔ Equivalent (env i) L left right := by
  obtain ⟨listed, re, agrees⟩ := derivable_enumerable approx stages Decode.convFields convClaim_mk
  exact ⟨listed, re, fun i L left right =>
    (agrees (i, dataOf L) (left, right)).trans (derivable_iff (env i) L (.conv left right))⟩

/-- **Steps whose internal conversions are conversion are enumerable on codes**, with their witnesses, uniformly in
the index of the environment and in the language. -/
theorem stepValid_enumerable {ι : Type} [Coded ι] {env : ι → RelationEnv}
    (approx : ∀ i, Approximation (env i)) (stages : TuplesComputable fun x : ι × ℕ => (approx x.1).stage x.2) :
    ∃ listed : ℕ × ℕ → Prop, REPred listed ∧ ∀ (i : ι) (L : LanguageDef.Source) (source : Pattern) (witness : Witness)
      (target : Pattern), listed (code (i, dataOf L), code (source, witness, target)) ↔
        StepValid (env i) L source witness target (declaredBoundaryPolicy (env i) L) := by
  obtain ⟨listed, re, agrees⟩ := derivable_enumerable approx stages Decode.stepFields stepClaim_mk
  exact ⟨listed, re, fun i L source witness target =>
    (agrees (i, dataOf L) (source, witness, target)).trans (derivable_iff (env i) L (.step source witness target))⟩

/-- **Steps modulo the equations are enumerable on codes**, uniformly in the index of the environment and in the
language. -/
theorem stepModulo_enumerable {ι : Type} [Coded ι] {env : ι → RelationEnv}
    (approx : ∀ i, Approximation (env i)) (stages : TuplesComputable fun x : ι × ℕ => (approx x.1).stage x.2) :
    ∃ listed : ℕ × ℕ → Prop, REPred listed ∧ ∀ (i : ι) (L : LanguageDef.Source) (source target : Pattern),
      listed (code (i, dataOf L), code (source, target)) ↔ StepModulo (env i) L source target := by
  obtain ⟨listed, re, agrees⟩ := derivable_enumerable approx stages Decode.convFields moduloClaim_mk
  exact ⟨listed, re, fun i L source target =>
    (agrees (i, dataOf L) (source, target)).trans (derivable_iff (env i) L (.modulo source target))⟩

/-- The stages of a family of environments with computable tuples, each environment approximating itself, have
computable tuples. -/
theorem constantStages_computable {ι : Type} [Coded ι] {env : ι → RelationEnv} (relations : TuplesComputable env) :
    TuplesComputable fun x : ι × ℕ => (constantStages (env x.1)).stage x.2 :=
  (relations.comp (pair (fst.comp fst) snd)).of_eq fun _ => rfl

/-! ## Examples -/

/-- A one-line certificate shows a pattern convertible to itself, at every environment and for every language; the
same line between different patterns is not admitted, so it certifies nothing. A line is admitted only after the
claims it rests on: symmetry certifies a claim after the claim it is read from, and not before. -/
theorem certifies_examples (env : RelationEnv) (data : LanguageData) {left right : Pattern}
    (different : left ≠ right) :
    certifies (rules env data) [(.conv left left, .refl)] (.conv left left) = true ∧
      certifies (rules env data) [(.conv left right, .refl)] (.conv left right) = false ∧
      certifies (rules env data) [(.conv left left, .refl), (.conv left left, .symm)] (.conv left left) = true ∧
      certifies (rules env data) [(.conv right left, .symm)] (.conv right left) = false := by
  simp [certifies, established, acceptLine, rules, different]

#print axioms rules_computable
#print axioms certifies_computable'
#print axioms rules_mono
#print axioms derivable_iff_stages
#print axioms certifies_iff_stages
#print axioms certified_enumerable
#print axioms derivable_enumerable
#print axioms equivalent_enumerable
#print axioms stepValid_enumerable
#print axioms stepModulo_enumerable
#print axioms certifies_examples

end Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.Conversion
