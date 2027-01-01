module

public import Mettapedia.GSLT.Compilation.EvaluationStructuralValues
public import Mettapedia.GSLT.Compilation.EvaluationAdministration

/-! # Emitting recursive constructor returns into the public Transform compiler

The ordinary generator emits the demand frames and root rule wrappers. Each
strict data constructor adds a return from its completed reduction state. The
extension is an ordinary module theory and goes through the same admission
and lowering as the original generated presentation.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStructuralValues
open Mettapedia.OSLF.MeTTaIL
open Syntax
open EvaluationMachineLowering (Layout emitFor BaseSlotsFor RootSelection)
open EvaluationMachineLowering.Administration (whole Fires layout_fires_iff Implements)
open LanguageDef.ModuleSource (ApplicationPolicy Document Theory)

def recursiveReturn (n : Layout) (g : GrammarRule) : RewriteRule :=
  let from_ := whole (n.reduce g.category) g n.forbidden
  let to_ := whole (n.ret g.category) g n.forbidden
  EvaluationMachineLowering.controlRule (n.stem ++ "Data_" ++ g.label)
    [(EvaluationMachineLowering.register n.forbidden g.params.length "continuation",.base (n.kont g.category))]
    from_.schema to_.schema

def returns (n : Layout) (code : Code) (terms : List GrammarRule) :=
  terms.filterMap fun g => match code.fields g.label with
    | some (_ :: _) => some (recursiveReturn n g)
    | _ => none

/-- On every actual operand vector and continuation the emitted row has
exactly one possible returned configuration. Only the reduction control fits. -/
theorem return_rows {n : Layout} {code : Code} {l : LanguageDef.Source} {g : GrammarRule} (inLang : g ∈ l.terms)
    {i more} (recursive : code.fields g.label = some (i :: more)) :
    Implements (returns n code l.terms) (n.stem ++ "Data_" ++ g.label)
      (whole (n.reduce g.category) g n.forbidden) (whole (n.ret g.category) g n.forbidden) := by
  refine ⟨recursiveReturn n g,List.mem_filterMap.mpr ⟨g,inLang,by simp [recursive]⟩,rfl,?_⟩
  exact layout_fires_iff _ _ _ _

/-- Hidden value-root occurrences remain available to raw guest premises.
Only constructor-headed rules can be classified this way. -/
def visibleRoots (code : Code) (l : LanguageDef.Source) : RootSelection l :=
  ⟨l.rewrites.zipIdx.filter (fun (r,_) => match r.left with
    | .apply head _ => (code.fields head).isNone | _ => false),List.filter_sublist ..⟩

theorem visible_iff {code : Code} {l : LanguageDef.Source} {r : RewriteRule} {i : Nat} :
    (r,i) ∈ (visibleRoots code l).val ↔ l.rewrites[i]? = some r ∧
      ∃ head args, r.left = .apply head args ∧ code.fields head = none := by
  simp only [visibleRoots,List.mem_filter,List.mk_mem_zipIdx_iff_getElem?]
  cases r.left <;> simp

def unheaded (r : RewriteRule) := match r.left with | .apply .. => false | _ => true

def addReturns (p : Program) (base : EvaluationMachineLowering.Code) : EvaluationMachineLowering.Code :=
  let extra := returns base.layout p.code p.language.terms
  let extended : Theory := ⟨"StructuralEvaluation",[],
    .extend (some (.apply ["Evaluation"] [])) [.rewrites extra]⟩
  {base with module_ := {base.module_ with
    theories := base.module_.theories ++ [extended],entry := some (["StructuralEvaluation"],[])}}

inductive LowerError where
  | source (message : String)
  | nonconstructorRoot (rule : String)
  | emission (reason : EvaluationMachineLowering.Refusal)
  | target (reason : ModuleProgram.Error)

def emit (p : Program) : Except LowerError EvaluationMachineLowering.Code :=
  match p.language.rewrites.find? unheaded with
  | some r => .error (.nonconstructorRoot r.name)
  | none =>
    let keepGuest := p.language.rewrites.any (fun r => !r.premises.isEmpty)
    ((emitFor p.language p.code.demand keepGuest (visibleRoots p.code p.language)).mapError .emission).map (addReturns p)

theorem emit_coverage (p : Program) :
    (∃ emitted, emit p = .ok emitted) ↔
      (∀ r ∈ p.language.rewrites, ∃ h args, r.left = .apply h args) ∧
      BaseSlotsFor p.language p.code.demand ∧ ∀ pair ∈ (visibleRoots p.code p.language).val,
        ∃ s, TypeExpr.base s ∈ Uniform.WellFormedCheck.ruleSorts p.language pair.1 := by
  have heads : p.language.rewrites.find? unheaded = none ↔
      ∀ r ∈ p.language.rewrites, ∃ h args, r.left = .apply h args := by
    rw [List.find?_eq_none]
    apply forall_congr'; intro r; apply imp_congr_right; intro _
    cases h : r.left <;> simp [unheaded,h]
  rw [←heads,←EvaluationMachineLowering.selected_coverage _ _ (p.language.rewrites.any (fun r => !r.premises.isEmpty))]
  cases root : p.language.rewrites.find? unheaded with
  | some r => simp [emit,root]
  | none =>
    cases h : emitFor p.language p.code.demand (p.language.rewrites.any (fun r => !r.premises.isEmpty)) (visibleRoots p.code p.language) <;>
      simp [emit,root,h,Except.mapError,Except.map]

def lowerLocal (lib : ModuleProgram.Library) (d : Document) (key : String) (supply : List String)
    (target : Option String := none) (policy : ApplicationPolicy := .nominal) :
    Except LowerError (Σ c : EvaluationMachineLowering.Code, ModuleProgram.Output (.base c.sort)) := do
  let p ← (compileLocal lib d key target policy).mapError .source
  let c ← emit p
  return ⟨c,← (c.compile supply).mapError .target⟩

theorem lowerLocal_iff {lib : ModuleProgram.Library} {d : Document} {key : String} {target : Option String}
    {supply : List String} {policy : ApplicationPolicy} {c : EvaluationMachineLowering.Code} {out : ModuleProgram.Output (.base c.sort)} :
    lowerLocal lib d key supply target policy = .ok ⟨c,out⟩ ↔
      (∃ p, compileLocal lib d key target policy = .ok p ∧ emit p = .ok c) ∧ c.compile supply = .ok out := by
  cases got : compileLocal lib d key target policy with
  | error reason => simp [lowerLocal,got,Except.mapError,bind,Except.bind]
  | ok m =>
    cases e : emit m with
    | error reason => simp [lowerLocal,got,e,Except.mapError,bind,Except.bind]
    | ok target =>
      cases f : target.compile supply with
      | error reason =>
        simp only [lowerLocal,got,e,f,Except.mapError,bind,Except.bind,Except.ok.injEq,exists_eq_left']
        constructor
        · intro h; cases h
        · rintro ⟨rfl,h⟩
          rw [f] at h
          cases h
      | ok program =>
        constructor
        · intro h
          have eq : (⟨target,program⟩ : Σ c : EvaluationMachineLowering.Code, ModuleProgram.Output (.base c.sort)) = ⟨c,out⟩ := by
            simpa [lowerLocal,got,e,f,Except.mapError,bind,Except.bind,pure,Except.pure] using h
          cases eq
          exact ⟨⟨_,rfl,e⟩,f⟩
        · rintro ⟨⟨machine,hm,h⟩,compiled⟩
          obtain rfl := Except.ok.inj hm
          obtain rfl := Except.ok.inj (e.symm.trans h)
          obtain rfl := Except.ok.inj (f.symm.trans compiled)
          simp [lowerLocal,got,e,f,Except.mapError,bind,Except.bind,pure,Except.pure]

theorem lowerLocal_correct {lib : ModuleProgram.Library} {d : Document} {key : String} {target : Option String}
    {supply : List String} {policy : ApplicationPolicy} {c : EvaluationMachineLowering.Code} {out : ModuleProgram.Output (.base c.sort)}
    (compiled : lowerLocal lib d key supply target policy = .ok ⟨c,out⟩) (env : Engine.RelationEnv)
    (sorted : out.entry.SortedRows env) (data : Uniform.QueryPremises.DataRows env out.entry.language) :
    Uniform.CompiledGSLT.RunsAsSortedGSLT env out.entry.language out.entry.language.eraseBinderMetadata (.base c.sort) supply ∧
      Uniform.EquationRules.compile out.entry.language supply = .ok out.rules :=
  EvaluationMachineLowering.emitted_correct (lowerLocal_iff.mp compiled).2 env sorted data

end Mettapedia.GSLT.Compilation.EvaluationStructuralValues
