module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Coverage
public import Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Authored
public import Mettapedia.GSLT.Compilation.Correctness.RedexSupport
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
public import Mettapedia.Tools.KernelReflexivity
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import all Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public meta import Mettapedia.GSLT.Parsing.ParserProfileSemantics
import all Mettapedia.GSLT.Parsing.ParserProfileSemantics
public meta import Mettapedia.OSLF.MeTTaIL.CoreLanguageDef
import all Mettapedia.OSLF.MeTTaIL.CoreLanguageDef
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.CollectionCarrierPolicy
import all Mettapedia.GSLT.LanguageDef.ModuleSource.CollectionCarrierPolicy
public meta import Mettapedia.GSLT.LanguageDef.PositiveInterface
import all Mettapedia.GSLT.LanguageDef.PositiveInterface
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticSignature
import all Mettapedia.GSLT.LanguageDef.ModuleSource.StaticSignature
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.BinderArity
import all Mettapedia.GSLT.LanguageDef.ModuleSource.BinderArity
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedBindingRead
import all Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedBindingRead
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Syntax
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Syntax
public meta import Mettapedia.GSLT.LanguageDef.ModuleAlgebra.Presentation
import all Mettapedia.GSLT.LanguageDef.ModuleAlgebra.Presentation
public meta import Mettapedia.OSLF.MeTTaIL.Substitution
import all Mettapedia.OSLF.MeTTaIL.Substitution
public meta import Mettapedia.OSLF.MeTTaIL.CollectionLaws
import all Mettapedia.OSLF.MeTTaIL.CollectionLaws
public meta import Mettapedia.GSLT.LanguageDef.WellSortedChecker
import all Mettapedia.GSLT.LanguageDef.WellSortedChecker
public meta import Mettapedia.GSLT.LanguageDef.LanguageSortInference
import all Mettapedia.GSLT.LanguageDef.LanguageSortInference
public meta import Mettapedia.GSLT.LanguageDef.LogicExtension
import all Mettapedia.GSLT.LanguageDef.LogicExtension
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.CollectionLiteralKinds
import all Mettapedia.GSLT.LanguageDef.ModuleSource.CollectionLiteralKinds
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.Repr

@[expose] public section

/-!
# The coverage theorem on authored modules

Three modules, each elaborated from the text the runtime's controls load:

* `CommBasic` (from `Authored`): processes, a flattening bag `Par` with unit `Nil`, an output, an
  input whose body is an abstraction over names.
* `Shapes`: a binder slot over two names (`Two`), a binder slot declared with a base sort
  (`Short`), a bag and a vector argument beside a name (`Tag`, `Line`), a bare vector constructor
  (`Seq`) and the flattening bag `Par`.
* `Policy`: the flattening bag `Par` with unit `Nil`, and a vector `Box` of its own sort that
  declares a unit of another sort. The stage's semantics gives `Box` no laws (`box_no_law`), and
  the listing reads none either (`box_policy`), so the empty box is listed (`policy_terms_other_one`).

All three are in the class of the coverage theorem (`commBasic_listable`, `shapes_listable`,
`policy_listable`); a set collection, a binder slot over an abstraction, a binder of a variable
number of names and a repeated label are not (`set_outside`, `higher_outside`, `multi_outside`,
`twice_outside`).

The listing of `Listing`, evaluated in the kernel, gives the answers the runtime gives for the
same modules at small sizes (`commBasic_contexts_four`, `shapes_contexts_two`, `shapes_terms_three`,
`policy_contexts_other_two`, ...). The answers were recorded from the runtime and are compared
here; they are data, and nothing below depends on them.

**Coverage of the service.** For a stage whose language is in the class, every context of the
separation service's context action (`Scoped.typedContexts`) is listed by the runtime, up to the
declared collection laws and binder names (`service_covered`); on the authored module this is
`authored_covered`. The motivating separator's context `{ [] | a(y).0 }` is the listed context
`("Par" HOLE ("Inp" ("A") (v0. ("Nil"))))` of size four (`beside_covered`).

**Negative controls.** The declared laws are not the total relation: they keep the constructors
of a pattern within an alphabet that contains the collection constructors with laws and their
units (`laws_within`), so the separator's endpoints are not equal modulo the laws
(`laws_not_total`), and a listed context of the right sorts with a different element beside the
hole does not equal the motivating one (`outBeside_differs`). An empty listing does not satisfy the
coverage statement (`empty_listing_fails`).
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.CoverageControls

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open Mettapedia.GSLT.LanguageDef (ConstructorsWithin)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (AlgebraRule)
open Listing Coverage
open Scoped (typedContexts)

section Declarations

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open Mettapedia.OSLF.MeTTaIL.LanguageDefDSL

Module Shapes {
  Theory Shapes() {
    Types {
      Proc;
      Name;
    }
    Terms {
      "Nil" .  |- "0" : Proc;
      "A" .  |- "a" : Name;
      "B" .  |- "b" : Name;
      "Out" . x:Name |- "out" x : Proc;
      "Two" . ^[x,y].body:[Name -> Name -> Proc] |- "two" body : Proc;
      "Short" . ^x.body:[Proc] |- "short" x "." body : Proc;
      "Tag" . x:Name, ps:HashBag(Proc) |- "tag" x "{" ps sep("|") "}" : Proc;
      "Line" . x:Name, ps:Vec(Proc) |- "line" x "[" ps sep(",") "]" : Proc;
      "Seq" . ps:Vec(Proc) |- "[" ps sep(",") "]" : Proc;
      "Par" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "Nil"];
    }
    Rewrites {
      "Drop" . x:Name |- "Out"(x) ~> "Nil"();
    }
  }
  theory Shapes()
}

Module Policy {
  Theory Policy() {
    Types {
      Proc;
      Other;
    }
    Terms {
      "Nil" .  |- "0" : Proc;
      "Out" .  |- "out" : Proc;
      "Par" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "Nil"];
      "Box" . ps:Vec(Other) |- "box" "[" ps sep(",") "]" : Other ![unit "Nil"];
    }
  }
  theory Policy()
}

end Declarations

open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-! ## The modules -/

/-- The language of the entry theory of `Shapes`, as module elaboration computes it. -/
def shapes : LanguageDef.Source := module_language_view% Shapes.language.toOption

theorem shapes_loaded : Shapes.language.toOption = some shapes := by kernel_reflexivity

theorem shapes_valid : shapes.validate = [] := by decide +kernel

/-- The language of the entry theory of `Policy`, as module elaboration computes it. -/
def policy : LanguageDef.Source := module_language_view% Policy.language.toOption

theorem policy_loaded : Policy.language.toOption = some policy := by kernel_reflexivity

theorem policy_valid : policy.validate = [] := by decide +kernel

/-! ## The class -/

theorem commBasic_listable : Listable Authored.language := by decide +kernel

theorem shapes_listable : Listable shapes := by decide +kernel

theorem policy_listable : Listable policy := by decide +kernel

/-- A constructor with the given parameters and no concrete syntax. -/
def plain (label category : String) (params : List TermParam) : GrammarRule where
  label := label
  category := category
  params := params
  syntaxPattern := []

/-- A set collection: the runtime lists no element of a set. -/
def withSet : LanguageDef.Source := LanguageDef.Source.ofRows "WithSet" [.plain "Proc"]
  [plain "Nil" "Proc" [], plain "Set" "Proc" [.simple "ps" (.collection .hashSet (.base "Proc"))]]
  [] []

/-- A binder slot whose binder is an abstraction, not a name of a base sort. -/
def withHigher : LanguageDef.Source := LanguageDef.Source.ofRows "WithHigher" [.plain "Proc", .plain "Name"]
  [plain "Nil" "Proc" [],
    plain "Ho" "Proc"
      [.abstractionNamed none "body" (.arrow (.arrow (.base "Name") (.base "Proc")) (.base "Proc"))]]
  [] []

/-- A binder of a variable number of names. -/
def withMulti : LanguageDef.Source := LanguageDef.Source.ofRows "WithMulti" [.plain "Proc", .plain "Name"]
  [plain "Nil" "Proc" [],
    plain "Many" "Proc"
      [.multiAbstractionNamed ["xs"] "body" (.arrow (.multiBinder (.base "Name")) (.base "Proc"))]]
  [] []

/-- A repeated label. -/
def twice : LanguageDef.Source := LanguageDef.Source.ofRows "Twice" [.plain "Proc"]
  [plain "Nil" "Proc" [], plain "Nil" "Proc" []] [] []

theorem set_outside : ¬ Listable withSet := by decide +kernel

theorem higher_outside : ¬ Listable withHigher := by decide +kernel

theorem multi_outside : ¬ Listable withMulti := by decide +kernel

theorem twice_outside : ¬ Listable twice := by decide +kernel

/-- Validation rejects the repeated label (`listable_of_valid` needs no label hypothesis). -/
theorem twice_invalid : twice.validate ≠ [] := by decide +kernel

/-- The runtime lists no set element, whatever the size. -/
theorem no_set_elements (T : Scope → String → Nat → List Term) (scope : Scope) (element : String)
    (policy : Policy) (total : Nat) : elements T scope .hashSet element policy total = [] := rfl

/-! ## The listing and the runtime's answers -/

theorem commBasic_contexts_zero : contexts Authored.language.terms "Proc" 0 = [("Proc", .hole)] := by
  decide +kernel

theorem commBasic_contexts_one : contexts Authored.language.terms "Proc" 1 = [] := by
  decide +kernel

theorem commBasic_contexts_two :
    contexts Authored.language.terms "Proc" 2 =
      [("Proc", .node "Inp" [.node "A" [], .bind 0 (.hole)]),
        ("Proc", .node "Inp" [.node "B" [], .bind 0 (.hole)])] := by
  decide +kernel

theorem commBasic_contexts_three : contexts Authored.language.terms "Proc" 3 = [] := by
  decide +kernel

theorem commBasic_contexts_four :
    contexts Authored.language.terms "Proc" 4 =
      [("Proc", .node "Par" [.hole, .node "Out" [.node "A" [], .node "A" []]]),
        ("Proc", .node "Par" [.hole, .node "Out" [.node "A" [], .node "B" []]]),
        ("Proc", .node "Par" [.hole, .node "Out" [.node "B" [], .node "A" []]]),
        ("Proc", .node "Par" [.hole, .node "Out" [.node "B" [], .node "B" []]]),
        ("Proc", .node "Par" [.hole, .node "Inp" [.node "A" [], .bind 0 (.node "Nil" [])]]),
        ("Proc", .node "Par" [.hole, .node "Inp" [.node "B" [], .bind 0 (.node "Nil" [])]]),
        ("Proc", .node "Inp" [.node "A" [], .bind 0 (.node "Inp" [.var 0, .bind 1 (.hole)])]),
        ("Proc", .node "Inp" [.node "A" [], .bind 0 (.node "Inp" [.node "A" [], .bind 1 (.hole)])]),
        ("Proc", .node "Inp" [.node "A" [], .bind 0 (.node "Inp" [.node "B" [], .bind 1 (.hole)])]),
        ("Proc", .node "Inp" [.node "B" [], .bind 0 (.node "Inp" [.var 0, .bind 1 (.hole)])]),
        ("Proc", .node "Inp" [.node "B" [], .bind 0 (.node "Inp" [.node "A" [], .bind 1 (.hole)])]),
        ("Proc", .node "Inp" [.node "B" [], .bind 0 (.node "Inp" [.node "B" [], .bind 1 (.hole)])])] := by
  decide +kernel

theorem commBasic_terms_one : terms Authored.language.terms [] "Proc" 1 = [.node "Nil" []] := by
  decide +kernel

theorem commBasic_terms_three :
    terms Authored.language.terms [] "Proc" 3 =
      [.node "Out" [.node "A" [], .node "A" []],
        .node "Out" [.node "A" [], .node "B" []],
        .node "Out" [.node "B" [], .node "A" []],
        .node "Out" [.node "B" [], .node "B" []],
        .node "Inp" [.node "A" [], .bind 0 (.node "Nil" [])],
        .node "Inp" [.node "B" [], .bind 0 (.node "Nil" [])]] := by
  decide +kernel

theorem shapes_contexts_one :
    contexts shapes.terms "Proc" 1 =
      [("Proc", .node "Two" [.bind 0 (.bind 1 (.hole))]),
        ("Proc", .node "Short" [.bind 0 (.hole)]),
        ("Proc", .node "Seq" [.hole])] := by
  decide +kernel

theorem shapes_contexts_two :
    contexts shapes.terms "Proc" 2 =
      [("Proc", .node "Seq" [.hole, .node "Nil" []]),
        ("Proc", .node "Seq" [.node "Nil" [], .hole]),
        ("Proc", .node "Seq" [.hole, .node "Seq" []]),
        ("Proc", .node "Seq" [.node "Seq" [], .hole]),
        ("Proc", .node "Par" [.hole, .node "Seq" []]),
        ("Proc", .node "Two" [.bind 0 (.bind 1 (.node "Two" [.bind 2 (.bind 3 (.hole))]))]),
        ("Proc", .node "Two" [.bind 0 (.bind 1 (.node "Short" [.bind 2 (.hole)]))]),
        ("Proc", .node "Two" [.bind 0 (.bind 1 (.node "Seq" [.hole]))]),
        ("Proc", .node "Short" [.bind 0 (.node "Two" [.bind 1 (.bind 2 (.hole))])]),
        ("Proc", .node "Short" [.bind 0 (.node "Short" [.bind 1 (.hole)])]),
        ("Proc", .node "Short" [.bind 0 (.node "Seq" [.hole])]),
        ("Proc", .node "Seq" [.node "Two" [.bind 0 (.bind 1 (.hole))]]),
        ("Proc", .node "Seq" [.node "Short" [.bind 0 (.hole)]]),
        ("Proc", .node "Seq" [.node "Seq" [.hole]])] := by
  decide +kernel

theorem shapes_terms_three :
    terms shapes.terms [] "Proc" 3 =
      [.node "Two" [.bind 0 (.bind 1 (.node "Out" [.var 1]))],
        .node "Two" [.bind 0 (.bind 1 (.node "Out" [.var 0]))],
        .node "Two" [.bind 0 (.bind 1 (.node "Out" [.node "A" []]))],
        .node "Two" [.bind 0 (.bind 1 (.node "Out" [.node "B" []]))],
        .node "Two" [.bind 0 (.bind 1 (.node "Two" [.bind 2 (.bind 3 (.node "Nil" []))]))],
        .node "Two" [.bind 0 (.bind 1 (.node "Two" [.bind 2 (.bind 3 (.node "Seq" []))]))],
        .node "Two" [.bind 0 (.bind 1 (.node "Short" [.bind 2 (.var 2)]))],
        .node "Two" [.bind 0 (.bind 1 (.node "Short" [.bind 2 (.node "Nil" [])]))],
        .node "Two" [.bind 0 (.bind 1 (.node "Short" [.bind 2 (.node "Seq" [])]))],
        .node "Two" [.bind 0 (.bind 1 (.node "Seq" [.node "Nil" []]))],
        .node "Two" [.bind 0 (.bind 1 (.node "Seq" [.node "Seq" []]))],
        .node "Short" [.bind 0 (.node "Out" [.node "A" []])],
        .node "Short" [.bind 0 (.node "Out" [.node "B" []])],
        .node "Short" [.bind 0 (.node "Two" [.bind 1 (.bind 2 (.var 0))])],
        .node "Short" [.bind 0 (.node "Two" [.bind 1 (.bind 2 (.node "Nil" []))])],
        .node "Short" [.bind 0 (.node "Two" [.bind 1 (.bind 2 (.node "Seq" []))])],
        .node "Short" [.bind 0 (.node "Short" [.bind 1 (.var 1)])],
        .node "Short" [.bind 0 (.node "Short" [.bind 1 (.var 0)])],
        .node "Short" [.bind 0 (.node "Short" [.bind 1 (.node "Nil" [])])],
        .node "Short" [.bind 0 (.node "Short" [.bind 1 (.node "Seq" [])])],
        .node "Short" [.bind 0 (.node "Seq" [.var 0])],
        .node "Short" [.bind 0 (.node "Seq" [.node "Nil" []])],
        .node "Short" [.bind 0 (.node "Seq" [.node "Seq" []])],
        .node "Tag" [.node "A" [], .coll .hashBag "Proc" []],
        .node "Tag" [.node "B" [], .coll .hashBag "Proc" []],
        .node "Line" [.node "A" [], .coll .vec "Proc" []],
        .node "Line" [.node "B" [], .coll .vec "Proc" []],
        .node "Seq" [.node "Out" [.node "A" []]],
        .node "Seq" [.node "Out" [.node "B" []]],
        .node "Seq" [.node "Two" [.bind 0 (.bind 1 (.node "Nil" []))]],
        .node "Seq" [.node "Two" [.bind 0 (.bind 1 (.node "Seq" []))]],
        .node "Seq" [.node "Short" [.bind 0 (.var 0)]],
        .node "Seq" [.node "Short" [.bind 0 (.node "Nil" [])]],
        .node "Seq" [.node "Short" [.bind 0 (.node "Seq" [])]],
        .node "Seq" [.node "Seq" [.node "Nil" []]],
        .node "Seq" [.node "Seq" [.node "Seq" []]],
        .node "Seq" [.node "Nil" [], .node "Nil" []],
        .node "Seq" [.node "Nil" [], .node "Seq" []],
        .node "Seq" [.node "Seq" [], .node "Nil" []],
        .node "Seq" [.node "Seq" [], .node "Seq" []],
        .node "Par" [.node "Seq" [], .node "Seq" []]] := by
  decide +kernel

theorem policy_terms_other_one : terms policy.terms [] "Other" 1 = [.node "Box" []] := by
  decide +kernel

theorem policy_terms_other_two : terms policy.terms [] "Other" 2 = [.node "Box" [.node "Box" []]] := by
  decide +kernel

theorem policy_terms_other_three :
    terms policy.terms [] "Other" 3 =
      [.node "Box" [.node "Box" [.node "Box" []]], .node "Box" [.node "Box" [], .node "Box" []]] := by
  decide +kernel

theorem policy_terms_proc_one : terms policy.terms [] "Proc" 1 = [.node "Nil" [], .node "Out" []] := by
  decide +kernel

theorem policy_terms_proc_three :
    terms policy.terms [] "Proc" 3 = [.node "Par" [.node "Out" [], .node "Out" []]] := by
  decide +kernel

theorem policy_contexts_proc_one : contexts policy.terms "Proc" 1 = [] := by
  decide +kernel

theorem policy_contexts_proc_two :
    contexts policy.terms "Proc" 2 = [("Proc", .node "Par" [.hole, .node "Out" []])] := by
  decide +kernel

theorem policy_contexts_other_one : contexts policy.terms "Other" 1 = [("Other", .node "Box" [.hole])] := by
  decide +kernel

theorem policy_contexts_other_two :
    contexts policy.terms "Other" 2 =
      [("Other", .node "Box" [.hole, .node "Box" []]),
        ("Other", .node "Box" [.node "Box" [], .hole]),
        ("Other", .node "Box" [.node "Box" [.hole]])] := by
  decide +kernel

/-! ## The laws the listing reads -/

/-- The vector `Box` of `Policy`. -/
def box : GrammarRule := policy.terms[3]'(by decide +kernel)

/-- The flattening bag `Par` of `Policy`. -/
def par : GrammarRule := policy.terms[2]'(by decide +kernel)

theorem box_member : box ∈ policy.terms := List.getElem_mem _

theorem par_member : par ∈ policy.terms := List.getElem_mem _

theorem box_label : box.label = "Box" ∧ box.category = "Other" := by decide +kernel

theorem box_algebraOf : algebraOf policy.terms box = none := by decide +kernel

/-- **`Box` has no law**: its declared unit is a constant of another sort. -/
theorem box_no_law (kind : CollType) (algebra : CollectionAlgebra) :
    ¬ AlgebraRule policy box kind algebra := by
  intro law
  have found := algebraOf_of_law law
  rw [box_algebraOf] at found
  exact absurd found (by simp)

/-- The listing reads no law for `Box`. -/
theorem box_policy : policyOf policy.terms box = ⟨some "Box", none, false⟩ := by decide +kernel

/-- Reading the declaration as written instead would refuse the empty box, which no law relates
to another value. -/
theorem box_declared_reading : countOk ⟨some "Box", box.algebra?.bind (·.unit), false⟩ [] = false := by
  decide +kernel

/-- **`Par` has its declared laws**, and the listing reads them. -/
theorem par_law : ∃ kind, AlgebraRule policy par kind ⟨true, some "Nil"⟩ :=
  algebraOf_law par_member (by decide +kernel)

theorem par_policy : policyOf policy.terms par = ⟨some "Par", some "Nil", true⟩ := by decide +kernel

/-! ## Coverage of the service -/

/-- **The service's typed contexts are listed by the runtime.** For a stage whose language is in
the class, every context of the separation service's context action equals, with any admitted
program plugged in, the translation of a context the runtime lists at some size with the same
program plugged in, modulo the declared collection laws and binder names. -/
theorem service_covered (A : IndExecution.Language) (listable : Listable A.stage.language)
    {i o : String} (c : (typedContexts A).Context i o) :
    ∃ size r, r ∈ contextIn A.stage.language.terms [] i o size ∧
      ∀ x, (typedContexts A).admits i x →
        Laws A.stage.language
          (translate A.stage.language.terms (fun _ => x.eraseBinderMetadata) 0 r)
          ((typedContexts A).plug c x).eraseBinderMetadata :=
  listed_context listable c.2

/-- **On the authored module.** -/
theorem authored_covered {i o : String} (c : (typedContexts Authored.authored).Context i o) :
    ∃ size r, r ∈ contextIn Authored.language.terms [] i o size ∧
      ∀ x, (typedContexts Authored.authored).admits i x →
        Laws Authored.language
          (translate Authored.language.terms (fun _ => x.eraseBinderMetadata) 0 r)
          ((typedContexts Authored.authored).plug c x).eraseBinderMetadata :=
  service_covered Authored.authored commBasic_listable c

/-- The context `{ [] | a(y).0 }` as the runtime lists it. -/
def besideListed : Term := .node "Par" [.hole, .node "Inp" [.node "A" [], .bind 0 (.node "Nil" [])]]

theorem beside_translated (x : Pattern) :
    translate Authored.language.terms (fun _ => x.eraseBinderMetadata) 0 besideListed =
      (Authored.beside.fill x).eraseBinderMetadata := by
  rfl

/-- **The motivating separator's context is listed at size four.** -/
theorem beside_covered :
    ("Proc", besideListed) ∈ contexts Authored.language.terms "Proc" 4 ∧
      ∀ x, Laws Authored.language
        (translate Authored.language.terms (fun _ => x.eraseBinderMetadata) 0 besideListed)
        (Authored.beside.fill x).eraseBinderMetadata := by
  refine ⟨?_, fun x => Laws.of_eq (beside_translated x)⟩
  rw [commBasic_contexts_four]
  decide +kernel

/-! ## Negative controls -/

/-- **The declared laws keep the constructors of a pattern within an alphabet** that contains every
collection constructor with laws and its unit. -/
theorem laws_within {lang : LanguageDef.Source} {allowed : String → Prop}
    (carriers : RedexSupport.includesCarriers allowed lang) {p q : Pattern} (h : Laws lang p q) :
    ConstructorsWithin allowed p ↔ ConstructorsWithin allowed q := by
  induction h with
  | rel a b step =>
      cases step with
      | law c derived => exact RedexSupport.within_fill c (RedexSupport.carrier carriers derived)
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The constructors of `CommBasic` with laws, their units, and the input and the names. -/
def alphabet : List String := ["Par", "Nil", "Inp", "A", "B"]

theorem commBasic_carriers : RedexSupport.includesCarriers (· ∈ alphabet) Authored.language :=
  (RedexSupport.covers_input (s := Authored.beside.fill Authored.inert) (names := [])
    (by decide +kernel)).2.1

theorem within_iff (p : Pattern) :
    ConstructorsWithin (· ∈ alphabet) p ↔ OccurringLabels.labels p ⊆ alphabet :=
  RedexSupport.Alphabet.term alphabet p

/-- **The declared laws do not identify the separator's endpoints.** -/
theorem laws_not_total :
    ¬ Laws Authored.language Authored.inert (Authored.send Authored.nameA Authored.nameA) := by
  intro same
  have within := (laws_within commBasic_carriers same).mp ((within_iff _).mpr (by decide))
  exact absurd ((within_iff _).mp within) (by decide)

/-- `{ [] | a<a> }`: a listed context of the right sorts with another element beside the hole. -/
def outBeside : Term := .node "Par" [.hole, .node "Out" [.node "A" [], .node "A" []]]

theorem outBeside_listed : ("Proc", outBeside) ∈ contexts Authored.language.terms "Proc" 4 := by
  rw [commBasic_contexts_four]
  decide +kernel

/-- **A listed context that is not the motivating one**: with the inert process plugged in, the
two are not equal modulo the declared laws. -/
theorem outBeside_differs :
    ¬ Laws Authored.language
      (translate Authored.language.terms (fun _ => Authored.inert.eraseBinderMetadata) 0 outBeside)
      (Authored.beside.fill Authored.inert).eraseBinderMetadata := by
  intro same
  have within := (laws_within commBasic_carriers same).mpr ((within_iff _).mpr (by decide +kernel))
  exact absurd ((within_iff _).mp within) (by decide +kernel)

/-- **The coverage statement fails for an empty listing**: a typed context exists. -/
theorem empty_listing_fails :
    ¬ ∀ c : OneHoleContext,
      Typed.checkContext Authored.language [] "Proc" (.base "Proc") c = true →
        ∃ (_ : Nat) (r : Term), r ∈ ([] : List Term) ∧
          ∀ x, Typed.Program Authored.language "Proc" x →
            Laws Authored.language
              (translate Authored.language.terms (fun _ => x.eraseBinderMetadata) 0 r)
              (c.fill x).eraseBinderMetadata := by
  intro covered
  obtain ⟨_, _, member, _⟩ := covered Authored.beside Authored.beside_typed
  exact List.not_mem_nil member

#print axioms listAt_sound
#print axioms listAt_complete
#print axioms context_complete
#print axioms listed_context
#print axioms listed_context_declared
#print axioms listed_in_contexts
#print axioms Laws.declared
#print axioms Laws.onePass
#print axioms algebraOf_law
#print axioms algebraOf_of_law
#print axioms listable_iff
#print axioms listable_of_valid
#print axioms service_covered
#print axioms authored_covered
#print axioms beside_covered
#print axioms commBasic_listable
#print axioms shapes_listable
#print axioms policy_listable
#print axioms set_outside
#print axioms higher_outside
#print axioms multi_outside
#print axioms twice_outside
#print axioms twice_invalid
#print axioms commBasic_contexts_four
#print axioms shapes_contexts_two
#print axioms shapes_terms_three
#print axioms policy_contexts_other_two
#print axioms box_no_law
#print axioms box_policy
#print axioms par_law
#print axioms laws_within
#print axioms laws_not_total
#print axioms outBeside_differs
#print axioms empty_listing_fails

end Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.CoverageControls

end
