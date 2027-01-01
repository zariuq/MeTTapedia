module

public import Mettapedia.GSLT.Control.StrategyBlockMeaning
public import Mettapedia.GSLT.Control.StrategyRoles
public import Mettapedia.GSLT.Compilation.EvaluationFocusBlocks
public import Mettapedia.GSLT.LanguageDef.ModuleSource.LocalStrategies

/-! # Selecting a module-local strategy for the public addressed compiler -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAddressedClauses
open LanguageDef.ModuleSource (Module Document ApplicationPolicy elaborate UniqueStrategy selectStrategy StrategyError)
open Control.AuthoredEvaluation (DerivationError)
open Control.AuthoredEvaluation.Named (StrategyBlock Means resolve_iff_means)
open EvaluationAuthoredScopedRule (BuildError effective)
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source)
open Control.StrategyRoles (forRole)

inductive LocalError where
  | selection (why : StrategyError)
  | build (why : BuildError)
  deriving Repr

/-- Load the selected theory before resolving a local key. A single
elaboration supplies the signature and the machine's guest rules. -/
def compileLocal (lib : ModuleProgram.Library) (d : Document) (name : String)
    (theoryName : Option String := none) (policy : ApplicationPolicy := .nominal) : Except LocalError Compiled := do
  let some src := d.atTheory theoryName | throw (.build (.source (.source .noEntry)))
  let lang ← (elaborate lib src policy).mapError (LocalError.build ∘ BuildError.source ∘ DerivationError.source)
  let block ← (selectStrategy (forRole lang .evaluation d.strategies) (entryName src) name).mapError .selection
  (compileAtLanguage lang (entryName src) block).mapError .build

def compileDocumentTree (lib : ModuleProgram.Library) (tree : Mettapedia.Languages.MeTTa.OSLFCore.Atom) (name : String)
    (theoryName : Option String := none) (policy : ApplicationPolicy := .nominal) : Except LocalError Compiled := do
  let doc ← (LanguageDef.ModuleSource.LbnfDecode.decodeDocument tree).mapError
    (LocalError.build ∘ BuildError.source ∘ DerivationError.syntax)
  compileLocal lib doc name theoryName policy

/-- The selected entry keeps every result of the standalone compiler,
including its refusal when the chosen fields or row placements are invalid. -/
theorem local_eq_inline {lib : ModuleProgram.Library} {d : Document} {name : String} {theoryName : Option String}
    {src : Module} {block : StrategyBlock} (policy : ApplicationPolicy)
    (entry : d.atTheory theoryName = some src) {l : LanguageDef.Source} (load : elaborate lib src policy = .ok l)
    (unique : UniqueStrategy (forRole l .evaluation d.strategies) (entryName src) name block) :
    compileLocal lib d name theoryName policy = (compileBlock lib src block policy).mapError .build := by
  have found := (LanguageDef.ModuleSource.select_iff ..).mpr unique
  simp [compileLocal,compileBlock,entry,load,found,bind,Except.bind,Except.mapError]

/-- Selection refers to a unique occurrence, even if an identical declaration
appears twice. Successful evaluation uses the original elaborated presentation. -/
theorem local_iff (lib : ModuleProgram.Library) (d : Document) (name : String) (theoryName : Option String)
    (policy : ApplicationPolicy) (p : Compiled) :
    compileLocal lib d name theoryName policy = .ok p ↔
      ∃ src block, d.atTheory theoryName = some src ∧
        UniqueStrategy (forRole p.machine.language .evaluation d.strategies) (entryName src) name block ∧
        elaborate lib src policy = .ok p.machine.language ∧ Means (entryName src) p.machine.language block p.machine.spec := by
  constructor
  · intro made
    cases entry : d.atTheory theoryName with
    | none => simp [compileLocal,entry,throw] at made
    | some src =>
      cases load : elaborate lib src policy with
      | error why => simp [compileLocal,entry,load,Except.mapError,bind,Except.bind] at made
      | ok l =>
        cases choose : selectStrategy (forRole l .evaluation d.strategies) (entryName src) name with
        | error why => simp [compileLocal,entry,load,choose,Except.mapError,bind,Except.bind] at made
        | ok b =>
          have unique := (LanguageDef.ModuleSource.select_iff ..).mp choose
          rw [local_eq_inline policy entry load unique] at made
          cases stand : compileBlock lib src b policy with
          | error why => simp [stand,Except.mapError] at made
          | ok result =>
            have eq : result = p := by simpa [stand,Except.mapError] using made
            subst result
            obtain ⟨source,reading⟩ := (compileBlock_iff ..).mp stand
            obtain rfl : l = p.machine.language := Except.ok.inj (load.symm.trans source)
            exact ⟨src,b,rfl,unique,source,(resolve_iff_means ..).mp reading⟩
  · rintro ⟨src,b,entry,unique,source,control⟩
    rw [local_eq_inline policy entry source unique,(compileBlock_iff ..).mpr ⟨source,(resolve_iff_means ..).mpr control⟩]; rfl

theorem local_coverage (lib : ModuleProgram.Library) (d : Document) (name : String) (theoryName : Option String)
    (policy : ApplicationPolicy) :
    (∃ p, compileLocal lib d name theoryName policy = .ok p) ↔
      ∃ src block l s, d.atTheory theoryName = some src ∧
        UniqueStrategy (forRole l .evaluation d.strategies) (entryName src) name block ∧
        elaborate lib src policy = .ok l ∧ Means (entryName src) l block s ∧
        Control.AuthoredEvaluation.RecursiveSearch.Family l s ∧ Covered (effective l) := by
  constructor
  · rintro ⟨p,produced⟩
    obtain ⟨src,b,entry,unique,source,control⟩ := (local_iff ..).mp produced
    exact ⟨src,b,_,_,entry,unique,source,control,p.machine.allowed,(table_iff _).mp ⟨p.rows,p.sourceRows⟩⟩
  · rintro ⟨src,b,l,s,entry,unique,source,control,admitted,covered⟩
    obtain ⟨rows,fromSource⟩ := (table_iff _).mpr covered
    let program : Compiled := ⟨⟨l,s,admitted⟩,rows,fromSource⟩
    exact ⟨program,(local_iff ..).mpr ⟨src,b,entry,unique,source,control⟩⟩

/-- Source readback from a complete parsed document, including the selected
theory, the unique key, the independent strategy meaning and the program
returned by compilation. -/
theorem document_tree_iff (lib : ModuleProgram.Library) (tree : Mettapedia.Languages.MeTTa.OSLFCore.Atom)
    (key : String) (theoryName : Option String) (policy : ApplicationPolicy) (p : Compiled) :
    compileDocumentTree lib tree key theoryName policy = .ok p ↔
      ∃ d src block, LanguageDef.ModuleSource.LbnfDecode.decodeDocument tree = .ok d ∧
        d.atTheory theoryName = some src ∧
        UniqueStrategy (forRole p.machine.language .evaluation d.strategies) (entryName src) key block ∧
        elaborate lib src policy = .ok p.machine.language ∧ Means (entryName src) p.machine.language block p.machine.spec := by
  cases h : LanguageDef.ModuleSource.LbnfDecode.decodeDocument tree with
  | error why => simp [compileDocumentTree,h,Except.mapError,bind,Except.bind]
  | ok d =>
    simp [compileDocumentTree,h,Except.mapError,bind,Except.bind,local_iff]

theorem local_permute (lib : ModuleProgram.Library) (src : Module) {as bs : List StrategyBlock} (perm : as.Perm bs)
    (name : String) (overrideName : Option String) (policy : ApplicationPolicy) :
    compileLocal lib ⟨src,as⟩ name overrideName policy = compileLocal lib ⟨src,bs⟩ name overrideName policy := by
  simp only [compileLocal,LanguageDef.ModuleSource.Document.atTheory]
  have same (l : LanguageDef.Source) (target : String) :
      selectStrategy (forRole l .evaluation as) target name =
      selectStrategy (forRole l .evaluation bs) target name :=
    LanguageDef.ModuleSource.select_permute (perm.filter _) _ _
  simp_rw [same]

end Mettapedia.GSLT.Compilation.EvaluationAddressedClauses
