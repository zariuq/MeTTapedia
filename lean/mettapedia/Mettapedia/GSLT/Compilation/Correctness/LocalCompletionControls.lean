module

public import Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationUseMatcher

/-!
# Empty sorts and open equation instances

An equation with an unused parameter of an empty sort is a valid
declaration. It has no closed instance. A binder of that sort provides
exactly the missing value, even if neither endpoint mentions it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.TypedOccurrences

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType FreeTypeContext)
open ResolvedEquations ResolvedEquations.Use

/-- A base sort with no constructor must be supplied by the ambient
context. Even an explicit substitution needs a typed replacement. -/
theorem supplied_in_context {l : LanguageDef.Source} {n : String} {Γ : List TypeExpr} {p : Pattern}
    (empty : ∀ c ∈ l.terms, c.category ≠ n)
    (typed : HasType l .empty Γ p (.base n)) : TypeExpr.base n ∈ Γ := by
  cases typed with
  | bvar atSlot => exact List.mem_of_getElem? atSlot
  | fvar found => simp [FreeTypeContext.empty] at found
  | constructor member => exact (empty _ member rfl).elim
  | collectionConstructor member => exact (empty _ member rfl).elim
  | subst body value =>
    rcases List.mem_cons.mp (supplied_in_context empty body) with same | prior
    · exact supplied_in_context empty (same.symm ▸ value)
    · exact prior
termination_by sizeOf p
decreasing_by
  all_goals subst_vars
  all_goals simp
  omega

namespace EmptySort

def obj := TypeExpr.base "T"
def vacant := TypeExpr.base "Void"
def constant (n : String) : GrammarRule where
  label := n
  category := "T"
  params := []
  syntaxPattern := []
def a := Pattern.apply "A" []
def b := Pattern.apply "B" []

def law : Equation :=
  ⟨"E",[("z",vacant)],[],a,b,some ⟨[("z",[])],[]⟩⟩

def language := LanguageDef.Source.ofRows "Unused" [.plain "T",.plain "Void"]
  [constant "A",constant "B"] [law] []

def reading := (TypedOccurrenceReader.read language []).toOption.get (by decide +kernel)

def row := (accept language reading ⟨⟨0,by decide⟩,{},[]⟩).get (by decide +kernel)

def form : Formation := ⟨obj,obj,[("z",[],vacant)],[]⟩

theorem recovered : formation row .forward = .ok form := by
  have found : (formation row .forward).toOption = some form := by decide +kernel
  cases h : formation row .forward <;> simp [h,Except.toOption] at found
  exact congrArg Except.ok found

abbrev judge := HasType language .empty
def inspect := OpenTypingSearch.typed language .empty
def receipt := Receipt.rule [] []

/-- A partial lookup and a successful raw match do not suffice. -/
theorem partial_match :
    Substitutes judge [] form.locals receipt ∧
    EquationClosure.Instance .schematic Engine.RelationEnv.empty language ⊥ law .forward 0 a b := by
  refine ⟨(substitutions [] inspect form.locals receipt).sound 0 (by decide +kernel),?_⟩
  unfold EquationClosure.Instance
  dsimp only
  rw [ite_eq_left (by decide +kernel)]
  exact ⟨rfl,[],by decide +kernel,[],[],.equationalNil _,by decide +kernel⟩

def Occurs (Γ : List TypeExpr) (T : Setoid Pattern) : Prop :=
    ∃ (p : ConversionReads.Ports)
        (fire : ConversionReads.Firing language Γ.length a b (row.compiled.atSide .forward) p),
      p.available Engine.RelationEnv.empty language T ∧
        Formed row .forward judge Γ a b (Use.receipt fire)

/-- Computing with the compiled equation requires exactly an opening
of the missing sort, at any position in the ambient telescope. -/
theorem occurs_iff (Γ : List TypeExpr) (T : Setoid Pattern) :
    Occurs Γ T ↔ vacant ∈ Γ := by
  constructor
  · rintro ⟨_,_,_,f,computed,ok⟩
    cases Except.ok.inj (computed.symm.trans recovered)
    obtain ⟨_,_,total⟩ := Typed.completion judge Γ ok (by decide)
    obtain ⟨t,_,typed⟩ := total "z" [] vacant (by simp [form])
    have absent : ∀ c ∈ language.terms, c.category ≠ "Void" := by decide +kernel
    exact supplied_in_context absent typed
  · intro mem
    have same : row.law = law := by decide +kernel
    obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp mem
    have source : Instance row .forward judge Γ a b receipt Engine.RelationEnv.empty language T := by
      refine ⟨form,recovered,⟨?_,?_,?_,?_⟩,?_⟩
      · exact .constructor (rule := constant "A") (by decide) (by simp [constant,
          Mettapedia.GSLT.LanguageDef.WellSorted.UsesBareCollection,GrammarRule.bareParams]) .nil
      · exact .constructor (rule := constant "B") (by decide) (by simp [constant,
          Mettapedia.GSLT.LanguageDef.WellSorted.UsesBareCollection,GrammarRule.bareParams]) .nil
      · exact ⟨⟨by simp [Covered], by simp [WithTyping.Assigned,Bindings.lookup]⟩,
               ⟨by simp [Covered], by simp [WithTyping.Assigned,Bindings.lookup]⟩⟩
      · intro x Δ t here _
        cases List.mem_singleton.mp here
        exact ⟨.bvar i,.bvar found⟩
      · rw [same]
        unfold InstanceAt
        dsimp only
        rw [ite_eq_left (by decide +kernel)]
        exact ⟨by decide +kernel,⟨[],.equationalNil _⟩,by decide +kernel⟩
    obtain ⟨p,fire,_,ready,formed⟩ := (Use.instance_iff ..).mp source
    exact ⟨p,fire,ready,formed⟩

theorem closed (T : Setoid Pattern) : ¬ Occurs [] T := by simp [occurs_iff]

theorem under_binder (T : Setoid Pattern) : Occurs [obj,vacant] T := by simp [occurs_iff]

def step : RewriteRule :=
  ⟨"Step",[("z",vacant)],[],a,b,some ⟨[("z",[])],[]⟩⟩

def system := LanguageDef.Source.ofRows "Unused" [.plain "T",.plain "Void"]
  [constant "A",constant "B"] [] [step]

def reader := (TypedOccurrenceReader.read system []).toOption.get (by decide +kernel)

abbrev code := TypedFirings.compile Engine.RelationEnv.empty reader.sites

def site : code.Site := (ModuleReplay.accept reader {position := 0}).get (by decide +kernel)

abbrev computes (Γ : List TypeExpr) :=
  TypedFirings.Fires code (HasType system .empty) Γ obj obj a (.rule 0 [] []) b [site]

/-- The selected rewrite, including its invisible z, is read from the
actual declaration. Its emitted instruction has exactly the same domain
as the corresponding equation. -/
theorem computes_iff (Γ : List TypeExpr) : computes Γ ↔ vacant ∈ Γ := by
  have shape : code.formation site = form := by decide +kernel
  constructor
  · intro step
    obtain ⟨_,_,total⟩ := firing_completion step (by rw [shape]; decide)
    rw [shape] at total
    obtain ⟨t,_,typed⟩ := total "z" [] vacant (by simp [form])
    have absent : ∀ c ∈ system.terms, c.category ≠ "Void" := by decide +kernel
    exact supplied_in_context absent typed
  · intro mem
    obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp mem
    rw [computes,ModuleReplay.rule_iff,shape]
    refine ⟨by decide +kernel,?_,by decide +kernel,?_,?_,by decide +kernel,?_⟩
    · exact .constructor (rule := constant "A") (by decide) (by simp [constant,
        Mettapedia.GSLT.LanguageDef.WellSorted.UsesBareCollection,GrammarRule.bareParams]) .nil
    · simp [TypedFirings.available,Bindings.lookup]
    · have empty : (code.code site).tests = [] := by decide +kernel
      rw [empty]
      apply TypedFirings.Sequence.nil
      intro x Δ t here _
      cases List.mem_singleton.mp here
      exact ⟨.bvar i,.bvar found⟩
    · exact .constructor (rule := constant "B") (by decide) (by simp [constant,
        Mettapedia.GSLT.LanguageDef.WellSorted.UsesBareCollection,GrammarRule.bareParams]) .nil

theorem no_closed_step : ¬ computes [] := by simp [computes_iff]

theorem open_step : computes [obj,vacant] := by simp [computes_iff]

#print axioms computes_iff
#print axioms no_closed_step
#print axioms open_step

#print axioms occurs_iff
#print axioms partial_match
#print axioms closed
#print axioms under_binder

end EmptySort
end Mettapedia.GSLT.Compilation.Correctness.TypedOccurrences
