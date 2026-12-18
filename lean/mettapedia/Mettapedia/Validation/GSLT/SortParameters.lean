module

public import Mettapedia.GSLT.Compilation.Correctness.SortEvidence
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricEquality
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricBodies
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricRelations
public import Mettapedia.GSLT.LanguageDef.ParametricConservativity
public import Mettapedia.GSLT.LanguageDef.ModuleSource.RuleOrigins
public import Mettapedia.Languages.MeTTa.PLeaTTa.Source.Reader

/-!
# Controls for changes of sort context

A context judgment at one parameter need not hold at another. After
instantiating the two parameters by one sort, the two statements coincide.
This is why reflection compares the instance with its own compiled rules.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.SortParameters
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open SortInstantiation
open Mettapedia.OSLF.Binding.ContextualFamily (Judgment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)

def heads : Sorts := fun c =>
  if c = "Expr" then some 0 else if c = "Pair" then some 2 else none

abbrev constructors : Schemes heads Constructor := Schemes.ofList []
abbrev relations : Schemes heads Relation :=
  Schemes.ofList [⟨[],by simp,⟨"Allowed",[],[]⟩⟩]

abbrev obj (V : Type) := Constructor.signature constructors V
abbrev arity (V : Type) := arities constructors relations V
abbrev closed (V : Type) : Frame (obj V) := ⟨Empty,Empty.elim⟩

def allowed (a : Ty heads Bool) : Judgment (arity Bool) (closed Bool) :=
  ⟨⟨⟨0,by decide⟩,fun x => False.elim (List.not_mem_nil x.property)⟩, [a], .nil⟩

/-- Only contexts binding the first of two distinct parameters are admitted. -/
def source : Presentation (arity Bool) :=
  ⟨Unit, fun _ => ⟨closed Bool, [], allowed (.param false)⟩⟩

theorem first : source.Holds (allowed (.param false)) :=
  Presentation.Holds.rule (G := source) (B := closed Bool) () (fun i => nomatch i)
    (fun _ h => nomatch h)

theorem second : ¬ source.Holds (allowed (.param true)) := by
  intro h
  have inv : ∀ j : Judgment (arity Bool) (closed Bool), source.Holds j →
      j.context = [Ty.param false] := by
    intro j proof
    cases proof
    rfl
  have eq := List.cons.inj (inv _ h) |>.1
  have raw := congrArg Ty.expr eq
  cases raw

def identify : Bool → Ty heads Empty := fun _ => .con "Expr" [] (by decide)

theorem after_instantiation :
    let φ := change constructors relations identify
    (φ.presentation source).Holds (φ.judgment (allowed (.param true))) := by
  intro φ
  have collapse : φ.judgment (allowed (.param true)) = φ.judgment (allowed (.param false)) := by
    have ext {B : Frame (obj Empty)} (x y : Judgment (arity Empty) B)
        (head : x.head = y.head) (ctx : x.context = y.context) : x = y := by
      obtain ⟨h,c,a⟩ := x
      obtain ⟨h',c',b⟩ := y
      change h = h' at head
      change c = c' at ctx
      subst h' c'
      have nullary : arity Empty h = [] := by
        obtain ⟨⟨i,hi⟩,slots⟩ := h
        change i < 1 at hi
        have : i = 0 := by omega
        subst i
        rfl
      have args_nil {T : Mettapedia.OSLF.Binding.Signature} {ps Γ}
          (x y : Mettapedia.OSLF.Binding.Args T ps Γ) (e : ps = []) : x = y := by
        subst ps
        cases x; cases y; rfl
      have h := args_nil (T := Mettapedia.OSLF.Binding.ContextualFamily.signature
        (obj Empty) B.arity) a b nullary
      cases h
      rfl
    apply ext
    · rfl
    · change [Ty.subst identify (Ty.param true)] = [Ty.subst identify (Ty.param false)]
      simp [identify]
  rw [collapse]
  exact φ.holds first

end Mettapedia.Validation.GSLT.SortParameters

#print axioms Mettapedia.GSLT.LanguageDef.Parametric.SortExpr.subst_comp
#print axioms Mettapedia.GSLT.LanguageDef.Parametric.Ordinary.schemas_bijective
#print axioms Mettapedia.GSLT.LanguageDef.Parametric.Ordinary.typed_iff
#print axioms Mettapedia.GSLT.LanguageDef.Parametric.Unification.solve_most_general
#print axioms Mettapedia.GSLT.LanguageDef.Parametric.Unification.solve_iff
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.SortInference.determined_arguments
#print axioms Mettapedia.GSLT.Compilation.Correctness.SortInstantiation.compile_subst
#print axioms Mettapedia.GSLT.Compilation.Correctness.SortInstantiation.Family.firing_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.SortInstantiation.Family.transform_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.SortInstantiation.HypotheticalFamily.transform_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.ParametricSource.readBack
#print axioms Mettapedia.GSLT.Compilation.Correctness.SortEvidence.accepts_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.SortEvidence.unique
#print axioms Mettapedia.GSLT.Compilation.Correctness.SortEvidence.exists_unique
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDeclarations.selected_exact
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricBodies.projected_iff
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricRelations.closed_iff
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDeclarations.provider_rules
#print axioms Mettapedia.GSLT.LanguageDef.Parametric.Inclusion.occurrence_subst
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricImports.linked_inclusion
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricImports.linked_rule
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.RuleOrigins.join_distinct
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.RuleOrigins.prefix_fresh
#print axioms Mettapedia.Languages.MeTTa.PLeaTTa.Source.Runtime.parseTokens_eq_linear
#print axioms Mettapedia.Validation.GSLT.SortParameters.after_instantiation
