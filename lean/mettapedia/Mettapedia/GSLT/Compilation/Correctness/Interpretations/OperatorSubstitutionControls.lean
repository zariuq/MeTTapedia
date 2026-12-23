module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionActions
import Mettapedia.Tools.KernelReflexivity

/-!
# Controls for open images

The right and wrong answers below differ by one choice of index,
binder, argument order, or occurrence. The dependent example works
in every receiving signature.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.Control.OperatorTemplates (Rule build)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ContextSubstitution (lift substitute substituteList_eq_map)
open TelescopeAbstraction (BetaSteps)
open DependentJudgments

namespace Controls

open SourceOperands (value values)
open FormationSensitive (ContextFormation Judgment Typing)
open Pattern (literalHead evalHead)

def pair (x y : Atom) : Atom := .expression [.grounded (.string "Pair"),x,y]
def lam (x : Atom) : Atom := .expression [.symbol "lam",x]

/-- The first argument is a function and the second is its operand. -/
def call : Rule := .named "Call" 2 (.apply evalHead [.bvar 0,.bvar 1]) (by decide)

def captureInput : List Atom :=
  [.expression [.symbol "x.",.expression [.symbol "y.",pair (.symbol "x") (.symbol "y")]],
    .symbol "y"]

private theorem binderX : SourceOperands.binder "x." = .ok (some "x") := by
  have stop : "x.".endsWith "." := by
    rw [String.endsWith_eq_endsWith_toSlice,String.Slice.endsWith_string_iff,String.copy_toSlice]
    decide
  have name : ("x.".dropEnd 1).copy = "x" := by
    apply String.toList_inj.mp
    simp [String.reduceToList]
  simp [SourceOperands.binder,stop,name,show "x.".length = 2 by decide]
  rfl

private theorem binderY : SourceOperands.binder "y." = .ok (some "y") := by
  have stop : "y.".endsWith "." := by
    rw [String.endsWith_eq_endsWith_toSlice,String.Slice.endsWith_string_iff,String.copy_toSlice]
    decide
  have name : ("y.".dropEnd 1).copy = "y" := by
    apply String.toList_inj.mp
    simp [String.reduceToList]
  simp [SourceOperands.binder,stop,name,show "y.".length = 2 by decide]
  rfl

private theorem explicitTwo (names : Binders) : store names (.symbol s!"^{2}") = pure (.bvar 2) := by
  have read : SourceOperands.boundName 3 names s!"^{2}" = .ok (.bvar 2,.var 2) := by
    have := indexText 3 2 names
    rw [dite_eq_left (by decide : 2 < 3)] at this
    exact this
  exact (storeReference read).choose_spec.2.2

theorem applied_under_shadowing :
    imageAt [some "y"] call captureInput =
      .ok (lam (pair (.symbol s!"^{1}") (.symbol s!"^{0}"))) := by
  simp [imageAt,captureInput,pair,store,storeAll,binderX,binderY,List.findIdx?_cons]
  kernel_reflexivity

theorem captured_answer_impossible :
    imageAt [some "y"] call captureInput ≠
      .ok (lam (pair (.symbol s!"^{0}") (.symbol s!"^{0}"))) := by
  rw [applied_under_shadowing]
  simp [lam,pair]

/-- A new local name shadows the first argument's outer name. The
middle field is unused. The last field is moved and repeated. -/
def moveCopy : Rule := .named "MoveCopy" 3
  (.lambda (some "x") (.apply (literalHead "Four") [.bvar 3,.bvar 1,.bvar 3,.bvar 0])) (by decide)

theorem exchange_and_copy :
    imageAt [some "x",some "y",some "z"] moveCopy
      [.symbol "x",.symbol "y",.symbol "z"] =
      .ok (lam (.expression [.grounded (.string "Four"),
        .symbol s!"^{3}",.symbol s!"^{1}",.symbol s!"^{3}",.symbol s!"^{0}"])) := by
  simp [imageAt,store,storeAll,List.findIdx?_cons]
  kernel_reflexivity

def nominal (sort word : String) : Atom :=
  .expression [.expression [.symbol "Free",.symbol sort],.symbol word]

private theorem leafRun (a : Atom) (s : Leaves) :
    (leaf a).run s = .ok (.fvar (toString s.size),s.push a) := rfl

theorem literal_not_a_reference :
    image call [.expression [.symbol "x.",nominal "Person" "x"],nominal "Place" "x"] =
      .ok (nominal "Person" "x") := by
  simp [image,imageAt,nominal,store,storeAll,binderX,leafRun,show call.arity = 2 by rfl]
  simp only [bind,Except.bind]
  have constant (x y : String) : applySpines
      (build [call] call.symbol [.lambda (some "x") (.fvar x),.fvar y]) = .fvar x := by
    simp [call,Rule.named,build,Control.OperatorTemplates.lookup,ContextSubstitution.substitute,
      Control.OperatorTemplates.slots,applySpines,allSpines,consume,Substitution.instantiateBVar,
      Substitution.instantiateBVarAt]
  rw [constant,emit,Nat.toNat?_repr]
  simp; rfl

theorem literal_sorts_do_not_merge :
    image call [.expression [.symbol "x.",nominal "Person" "x"],nominal "Place" "x"] ≠
      .ok (nominal "Place" "x") := by
  rw [literal_not_a_reference]
  simp [nominal]

def spine : Rule := .named "Spine" 3 (.apply evalHead [.bvar 0,.bvar 2,.bvar 1]) (by decide)

theorem append_to_neutral_spine :
    imageAt [some "f",some "a",some "b"] spine
      [.expression [.symbol "@apply",.symbol "f"],.symbol "a",.symbol "b"] =
      .ok (.expression [.symbol "@apply",.symbol s!"^{0}",.symbol s!"^{2}",.symbol s!"^{1}"]) := by
  simp [imageAt,store,storeAll,List.findIdx?_cons]
  kernel_reflexivity

def suspend : Rule := .named "Suspend" 1 (.lambda (some "x") (.bvar 1)) (by decide)

def group (n : Nat) (body : Atom) : Atom :=
  .expression [.symbol "@bind",.grounded (.int n),body]

private theorem two : SourceOperands.natural (.grounded (.int 2)) = .ok 2 := by
  simp [SourceOperands.natural]
  rfl

theorem simultaneous_shadowing :
    imageAt [some "x"] suspend [group 2
      (.expression [.symbol "x.",.expression [.symbol "x.",
        pair (.symbol s!"^{2}") (.symbol "x")]])] =
      .ok (lam (group 2 (lam (lam (pair (.symbol s!"^{3}") (.symbol s!"^{0}")))))) := by
  simp only [imageAt,group,pair,storeAll,store.eq_6,
    store.eq_4 _ "x." _ (by decide),binderX,store.eq_5,explicitTwo]
  simp [store,List.findIdx?_cons,show suspend.arity = 1 by rfl]
  rw [two]
  simp only [bind,Except.bind,SourceOperands.group,Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size]
  kernel_reflexivity

theorem short_group_rejected :
    imageAt [some "x"] suspend [group 2 (lam (.symbol "x"))] =
      .error "too few abstractions for the group" := by
  have binderLam : SourceOperands.binder "lam" = .ok none := by simp [SourceOperands.binder]; rfl
  simp [imageAt,group,lam,store,storeAll,List.findIdx?_cons,binderLam,
    show suspend.arity = 1 by rfl]
  rw [two]
  simp only [bind,Except.bind,SourceOperands.group,Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size]
  rfl

theorem noncanonical_index_rejected :
    imageAt [some "x"] suspend [.symbol "^00"] = .error "noncanonical binder index" := by
  have parsed : ("^00".drop 1).toString.toNat? = some 0 := by
    have digits : ("^00".drop 1).toString = "00" := by
      rw [String.Slice.toString_eq]
      apply String.toList_inj.mp
      simp [String.reduceToList]
    rw [digits,String.toNat?_eq_some_ofDigitChars]
    · simp [Nat.ofDigitChars_eq_foldl,String.reduceToList]
    · exact String.isNat_of_isDigit (by decide) (by simp [String.reduceToList])
  have incorrect : "^00" ≠ s!"^{0}" := by
    intro eq
    have := congrArg String.toList eq
    simp [String.reduceToList,show toString "^" = "^" by rfl] at this
  have hat : "^00".startsWith "^" = true := by simp
  simp only [imageAt,storeAll,store,hat,ite_true,parsed,beq_iff_eq,incorrect,ite_false]
  rfl

theorem missing_operand_rejected :
    image call [lam (.symbol s!"^{0}")] = .error "wrong template arity" := by
  kernel_reflexivity

theorem open_inequality_can_collapse :
    (Pattern.bvar 0 ≠ .apply (literalHead "A") []) ∧
    ∃ σ : ContextSubstitution.Assignment,
      substitute σ (.bvar 0) = substitute σ (.apply (literalHead "A") []) := by
  exact ⟨by simp,ContextSubstitution.single (.apply (literalHead "A") []),rfl⟩

/-- The second operand is a term of the type supplied by the first
operand. Selecting only the term leaves a dependent result type. -/
def dependent : Context 2 := .snoc (.snoc .nil (.head (.sort Tower.zero))) (.var 0)

def project : Rule := .named "Project" 2 (.bvar 1) (by decide)

theorem dependent_formed (e : Entry) : ContextFormation (rules e) dependent := by
  let Δ : Context 1 := .snoc .nil (.head (.sort Tower.zero))
  have base : ContextFormation (rules e) Δ :=
    .snoc .nil (.headType (.sort Tower.zero)) (.sort _)
  have last : Typing (rules e) Δ (.var 0) (.head (.sort Tower.zero)) := .var 0
  exact .snoc base last (.sort _)

theorem dependent_result (T : Motion.Theory) :
    ∃ a p t, imageAt [some "x",some "A"] project [.symbol "A",.symbol "x"] = .ok a ∧
      value T 2 [some "x",some "A"] a = .ok (p,t) ∧ t = .var 0 ∧
      Judgment (rules T.entry) dependent t (.var 1) := by
  have display : Display T true project.image := .index _
  have opened : OpenBody T.entry project (.var (0 : Fin 2)) :=
    ⟨.var (1 : Fin 2),.index (1 : Fin 2),rfl⟩
  have inputs : ∀ a ∈ [Atom.symbol "A",.symbol "x"], Operand T a := by
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨.reference _,.reference _⟩
  have read : values T 2 [some "x",some "A"] [.symbol "A",.symbol "x"] =
      .ok [(.bvar 1,.var 1),(.bvar 0,.var 0)] := by
    simp [values,value,SourceOperands.boundName]
    kernel_reflexivity
  have assigned : [(.bvar 1,.var 1),(.bvar 0,.var 0)].map
      (Prod.snd (α := Pattern) (β := Term 2)) = forward (ids (n := 2)) := by
    kernel_reflexivity
  have typed : Typing (rules T.entry) dependent (.var 0) (.var 1) := .var 0
  have idSub : FormationSensitive.CtxMor (rules T.entry) dependent dependent ids := by
    intro i
    rw [subst_ids]
    exact .var i
  obtain ⟨a,p,t,made,seen,steps,judged⟩ :=
    opened.typedImage display inputs read assigned typed (dependent_formed _) idSub
  change ConversionCoherence.StepStar (rules T.entry) (.var 0 : Term 2) t at steps
  change Judgment (rules T.entry) dependent t (.var 1) at judged
  have stable := DependentFormation.rigid_result (R := rules T.entry) rfl (by rfl) steps
  exact ⟨a,p,t,made,seen,stable.symm,judged⟩

/-- Reversing the inputs would use x as a type. No conversion or
universe lift in the receiving theory can make this a valid assignment. -/
theorem dependent_swap_impossible (e : Entry) :
    ¬ FormationSensitive.CtxMor (rules e) dependent dependent (renSub Fin.rev) := by
  intro wrong
  have first : Typing (rules e) dependent (.var 0) (.head (.sort Tower.zero)) := wrong 1
  have join : ConversionCoherence.ChurchRosser (rules e) :=
    EmptyRootConversion.churchRosser (rules e) rfl LevelTower.headEq_symmetric
  have adjustment : TypeAdjustment (rules e) (.var (1 : Fin 2)) (.head (.sort Tower.zero)) :=
    first.toRaw.variableAdjustment
  have fixed : DependentFormation.rigid (.var (1 : Fin 2) : Term 2) := rfl
  exact DependentFormation.no_rigid_head rfl join fixed
    (DependentFormation.rigid_adjustment rfl join fixed adjustment (.refl _))

#print axioms applied_under_shadowing
#print axioms literal_not_a_reference
#print axioms simultaneous_shadowing
#print axioms dependent_result
#print axioms dependent_swap_impossible

end Controls

end Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution
