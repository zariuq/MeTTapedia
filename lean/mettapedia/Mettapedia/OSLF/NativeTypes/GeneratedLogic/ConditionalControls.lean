module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ConditionalConversions
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ConditionalClasses

/-!
# A scoped proof, repeated arguments and a wrong-sort call

The first condition opens a name at index zero and invokes the item
rule on that name. Its parent crosses from a request to an answer.
The batch rule checks a relation on each occurrence, including two
identical entries. A further control shows why an untyped call alone
cannot be used to infer a typed event.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Conditional

open Mettapedia.OSLF.MeTTaIL
open Syntax Match ReferenceStep
open Engine (RelationEnv)
open Mettapedia.GSLT.Compilation.Correctness
open TypedOccurrences (Formation Sites Typing Demand)
open AuthoredStages.RuleObservations (positions)

namespace Controls

open Mettapedia.GSLT.LanguageDef.WellSorted (HasType UsesBareCollection)
open TypedFirings (compile visits)
open TypedOccurrences (Step)

def item := TypeExpr.base "Item"
def request := TypeExpr.base "Request"
def answer := TypeExpr.base "Answer"
def vector := TypeExpr.collection .vec item

def atom (name : String) := Pattern.apply name []
def start := atom "Start"
def done := atom "Done"
def sample := atom "A"
def pair := Pattern.collection .vec [sample,sample] none
def localCall : ScopedStepPremise := ⟨[item],item,.bvar 0,.bvar 0⟩
def inspectItem := Premise.relationQuery "Check" [.fvar "element"]

def echo : RewriteRule := ⟨"Echo",[("z",item)],[],.fvar "z",.fvar "z",none⟩
def ask : RewriteRule := ⟨"Request",[],[.scopedStep localCall],start,done,none⟩
def batch : RewriteRule := ⟨"Batch",[("xs",vector)],[.forAll "xs" "element" inspectItem],
  .collection .vec [] (some "xs"),done,none⟩

def constant (label sort : String) : GrammarRule where
  label := label
  category := sort
  params := []
  syntaxPattern := []

def language := LanguageDef.Source.ofRows "Application" [.plain "Item",.plain "Request",.plain "Answer"]
  [constant "A" "Item",constant "Start" "Request",constant "Done" "Answer"] [] [echo,ask,batch]

def service : RelationEnv :=
  ⟨fun name xs => if name == "Check" && xs == [sample] then [[sample]] else []⟩

def modes : Sites language where
  Site := Fin 3
  index i := i
  formation
    | 0 => ⟨item,item,[("z",[],item)],[]⟩
    | 1 => ⟨request,answer,[],[.call [item] item item]⟩
    | _ => ⟨vector,answer,[("xs",[],vector)],[.each [] item (.relation [item])]⟩

abbrev J := HasType language .empty
abbrev P := compile service modes

def localProof := Witness.rule 0 [("z",.bvar 0)] []
def parent := Witness.rule 1 [] [.premiseStep localProof (.bvar 0) [] []]
def subjects : Bindings := [("xs",pair)]
def inspected := Witness.base (bindParameter subjects "element" sample)
def batchProof := Witness.rule 2 subjects [.forAll [inspected,inspected]]

theorem direct : modes.direct := fun _ => rfl

private theorem formed {name sort} (inBook : constant name sort ∈ language.terms) :
    J [] (atom name) (.base sort) :=
  .constructor inBook (by simp [UsesBareCollection,GrammarRule.bareParams,constant]) .nil

theorem starting : J [] start request := formed (by decide)
theorem ending : J [] done answer := formed (by decide)
theorem offered : J [] sample item := formed (by decide)
theorem both : J [] pair vector :=
  .collection (.cons offered (.cons offered (.nil _ _)))

theorem none_assigned {Γ} : TypedOccurrences.Assigned language .empty Γ [] [] := by
  intro _ _ _ mem
  cases mem

theorem one_assigned {Γ ty p x} (ok : J Γ p ty) :
    TypedOccurrences.Assigned language .empty Γ [(x,[],ty)] [(x,p)] := by
  intro y Δ a here t read
  obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp here) |>.imp_right Prod.mk.inj
  simp [Bindings.lookup] at read
  cases read
  exact ok

def inside : TypedOccurrences.Trace service language modes .empty [item] item item
    (.bvar 0) localProof (.bvar 0) :=
  .rule (sites := modes) (0 : Fin 3) (initial := [("z",.bvar 0)]) (final := [("z",.bvar 0)])
    (proofs := []) (.bvar rfl) (by decide) (one_assigned (.bvar rfl))
    (.nil (.supplied (by decide) .nil)) (by decide) (.bvar rfl)

def outer : TypedOccurrences.Trace service language modes .empty [] request answer start parent done :=
  .rule (sites := modes) (1 : Fin 3) (initial := []) (final := [])
    (proofs := [.premiseStep localProof (.bvar 0) [] []])
    starting (by decide) none_assigned
    (.cons [] (.call (s := .bvar 0) (t := .bvar 0) (request := .bvar 0)
      rfl (.localStep localCall) rfl (by decide) inside (by decide) (by decide))
      none_assigned (.nil .nil)) (by decide) ending

def scopedReport : Observation := ⟨.under 1 (.rule 0),[1,0],
  [(⟨.sent,[item],item⟩,.bvar 0),(⟨.captured "z",[item],item⟩,.bvar 0),
    (⟨.reply,[item],item⟩,.bvar 0)]⟩

theorem observed_scoped :
    Emitted P J [] request answer start done parent ([1,0] : List (Fin 3)) scopedReport :=
  emitted_iff.mpr ⟨outer,rfl,by unfold names; decide,by decide⟩

theorem wrong_telescope :
    ¬ Emitted P J [] request answer start done parent ([1,0] : List (Fin 3))
      {scopedReport with payloads := [(⟨.reply,[],item⟩,.bvar 0)]} := by
  intro h
  have bad : J [] (.bvar 0) item := h.formation.2.2.1 _ List.mem_cons_self
  cases bad with
  | bvar h => cases h

def checkedMember :
    TypedOccurrences.Port service language modes .empty [] []
      (Inputs.schematic.localSites (Inputs.schematic.start batch) "xs" "element" inspectItem)
      (bindParameter subjects "element" sample) inspectItem (.relation [item]) inspected
      (bindParameter subjects "element" sample) :=
  .relation (by decide +kernel) ⟨[sample],by decide +kernel,.cons offered .nil⟩

def repeated : TypedOccurrences.Trace service language modes .empty [] vector answer pair batchProof done :=
  .rule (sites := modes) (2 : Fin 3) (initial := subjects) (final := subjects)
    (proofs := [.forAll [inspected,inspected]]) both (by decide) (one_assigned both)
    (.cons subjects (.each (k := .vec) (elements := [sample,sample]) rfl
      ⟨rfl,.inl List.suffix_rfl⟩
      (.cons _ offered checkedMember (.cons _ offered checkedMember .nil)))
      (one_assigned both) (.nil (.supplied (by decide) .nil))) (by decide) ending

def visitField : Payload := (⟨.member "element",[],item⟩,sample)
def queryField : Payload := (⟨.argument "Check",[],item⟩,sample)

def repeatedReport : Observation := ⟨.rule 2,[2],
  [(⟨.captured "xs",[],vector⟩,pair),visitField,queryField,visitField,queryField,
    (⟨.returned "xs",[],vector⟩,pair)]⟩

theorem repeated_observed :
    Emitted P J [] vector answer pair done batchProof ([2] : List (Fin 3)) repeatedReport :=
  emitted_iff.mpr ⟨repeated,rfl,by unfold names; decide,by decide⟩

theorem missing_member :
    ¬ Emitted P J [] vector answer pair done batchProof ([2] : List (Fin 3))
      {repeatedReport with payloads :=
        [(⟨.captured "xs",[],vector⟩,pair),visitField,queryField,(⟨.returned "xs",[],vector⟩,pair)]} := by
  intro event
  have wrong := repeated_observed.2.2.symm.trans event.2.2
  exact absurd wrong (by decide)

def wrong : Witness := .rule 0 [("z",start)] []

/-- A raw call of the echo rule at a request is possible. Its actual
formation expects an item, which rules out the typed occurrence. -/
theorem raw_only :
    CallFirings.Returns (CallConversion.compile ⊥
      (Mettapedia.GSLT.Compilation.ScopedPremiseCorrespondence.RequestInputs.translate
        .schematic service language))
      (.inl start) (Mettapedia.GSLT.Compilation.ScopedPremiseCorrespondence.answer (wrong,start)) ∧
    ¬ ∃ trace, TypedFirings.Fires P J [] request request start wrong start trace := by
  refine ⟨(CallConversion.returns_iff_checked ..).mpr (by decide),?_⟩
  intro issued
  have step : Step service language modes .empty [] request request start wrong start :=
    TypedFirings.step_iff.mp issued
  obtain ⟨i,index,sort,_⟩ := TypedOccurrences.Step.site step
  change Fin 3 at i
  have first : i = 0 := Fin.ext index
  rw [first] at sort
  exact absurd sort (by decide)

open Mettapedia.GSLT

def exactAtoms : Policy J where
  Atom _ := Pattern
  holds p t := t.val = p

def label := encode ⟨[],request⟩ ⟨[],answer⟩ scopedReport observed_scoped.formation.2.2.1
abbrev system := structureOf exactAtoms (inProgram P J)
def query : HigherOrderModal.Formula vocabulary exactAtoms.Atom ⟨[],request⟩ :=
  .event (j := ⟨[],answer⟩) label.skeleton
    (n := 2) (fun i => if i.val = 0 then none else some (⟨2,by decide⟩ : Fin 3))
    (fun i => .atom (if i.val = 0 then done else .bvar 0))

/-- The answer and the local reply are seen on one firing. -/
theorem joint : HigherOrderModal.Holds system query ⟨start,starting⟩ := by
  let target : Term J ⟨[],answer⟩ := ⟨done,ending⟩
  have enabled : system.act label ⟨start,starting⟩ target := by
    refine ⟨rfl,parent,([1,0] : List (Fin 3)),?_⟩
    rw [label,observe_encode]
    exact observed_scoped
  refine ⟨HigherOrderModal.reply (X := Term J) label.skeleton label.payload target,enabled,?_⟩
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    have eq := Subsingleton.elim i (0 : Fin 1)
    subst i
    rfl

open Quantified.Equations

def leftState : State := ⟨start,by constructor <;> rfl⟩
def rightState : State := ⟨done,by constructor <;> rfl⟩

theorem class_evidence :
    Nonempty (SourceFibre service modes .empty .syntax request answer
      (project service language .syntax leftState) scopedReport.requested
      (project service language .syntax rightState) scopedReport) := by
  apply (typed_reflection _ _ _ _ _ _ _ _ _ _ direct rfl).mp
  exact ⟨rfl,leftState,rightState,.refl _,⟨parent,([1,0] : List (Fin 3)),observed_scoped⟩,rfl⟩

end Controls
end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Conditional
