module

public import Mettapedia.GSLT.Compilation.EvaluationOrdinaryAdmission
import all Mettapedia.GSLT.Compilation.EvaluationSourceContractions

/-! # Public evaluation from ordinary row typings

The operational directory, equation discipline, provider interface, and
executable checks of the uniform compiler are discharged in the theorem.
The remaining local evidence is structural validation and typing of the
inferred variable context for each generated rule.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
open Mettapedia.OSLF.MeTTaIL
open Syntax
open GeneralFirstOrderProjection (FirstOrder)
open Control.AuthoredEvaluation (Spec Machine deriveModule)
open LanguageDef.ModuleSource (ApplicationPolicy)
open LanguageDef.SortedRewriting (RuleTyping)
open Administration (rawRows operationalRow)
open private control_head from Mettapedia.GSLT.Compilation.EvaluationSourceContractions

private theorem raw_headed {l : LanguageDef.Source} {s : Spec} {c : Code} (em : emitFor l s false = .ok c) :
    ∀ r ∈ rawRows c, ∃ h args, r.left = .apply h args := by
  intro r member
  rw [emitted_rows em] at member
  simp only [rows,Bool.false_eq_true,↓reduceIte,List.nil_append,List.mem_append] at member
  rcases member with (control | halt) | wrap
  · obtain ⟨g,_,ins⟩ := List.mem_flatMap.mp control
    obtain ⟨ty,args,one | two⟩ := control_head _ _ _ _ ins
    · exact ⟨_,_,one⟩
    · exact ⟨_,_,two⟩
  · obtain ⟨ty,_,rfl⟩ := List.mem_map.mp halt; exact ⟨_,_,rfl⟩
  · obtain ⟨⟨old,i⟩,_,one⟩ := List.mem_flatMap.mp wrap
    obtain ⟨ty,_,rfl⟩ := List.mem_map.mp one; exact ⟨_,_,rfl⟩

private theorem same_guest {lib : ModuleProgram.Library} {source : LanguageDef.ModuleSource.Module} {text : String}
    {policy : ApplicationPolicy} {m : Machine} {guest : ModuleProgram.Entry}
    (derived : deriveModule lib source text policy = .ok m) (read : ModuleProgram.read lib source policy = .ok guest)
    (fo : FirstOrderRows m.language) (src : OrdinarySource m.language) : guest.language.eraseBinderMetadata = m.language := by
  have authored := ((Control.AuthoredEvaluation.deriveModule_iff ..).mp derived).1
  have total := ((ModuleProgram.read_iff (policy := policy) ..).mp read).1
  have lang : LanguageDef.ModuleSource.elaborate lib source policy = .ok guest.language := by
    simp [LanguageDef.ModuleSource.elaborate,total,Except.map]
  have same := Except.ok.inj (lang.symm.trans authored)
  rw [same]
  have known := specified_of_first_order (l := m.language) (fun g mem => by
    intro p ins; have h := List.all_eq_true.mp (src.ordinary g mem).1 p ins
    cases p with
    | simple x t => cases t <;> first | exact ⟨_,_,rfl⟩ | contradiction
    | _ => contradiction) fo
  have rs := List.map_eq_self_iff.mpr (fun r mem => LanguageDef.ModuleSource.CheckedBindingRead.erase_eq_of_specified (List.all_eq_true.mp known r mem))
  have eqs := LanguageDef.EquationSemantics.equations_eq_nil_of_isEquationFree m.admitted.equationFree
  unfold Syntax.LanguageDef.Source.eraseBinderMetadata
  rw [rs,eqs,List.map_nil,←eqs]

/-- At the public compiler the target control tables need no separate
hypotheses. Declarative row typing at the state sort supplies uniform
admission for any number of ordinary sorts, constructors and demand slots. -/
theorem prepares_of_typed_rows {lib : ModuleProgram.Library} {source : LanguageDef.ModuleSource.Module} {text root : String}
    {policy : ApplicationPolicy} {m : Machine} {guest entry : ModuleProgram.Entry} {c : Code} (supply : List String)
    (derived : deriveModule lib source text policy = .ok m) (guestRead : ModuleProgram.read lib source policy = .ok guest)
    (guestChecks : SortedExecution.guestChecks m guest supply = true) (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    (decl : root ∈ m.language.typeNames) (em : emit m = .ok c) (read : ModuleProgram.read [] c.module_ = .ok entry)
    (valid : entry.language.eraseBinderMetadata.validate = [])
    (localTyping : ∀ r ∈ entry.language.eraseBinderMetadata.rewrites,
      BoundContext r ∧ RuleTyping entry.language.eraseBinderMetadata r
        (Uniform.WellFormedCheck.ruleScope entry.language.eraseBinderMetadata r (.base c.sort)) (.base c.sort)) :
    Nonempty (SortedExecution.Prepared lib source text root supply policy) := by
  obtain ⟨inventory,checked⟩ := read_checked_source ordinary fo em root decl read
  obtain ⟨terms,eqs⟩ := read_signature ordinary em read
  have free := read_equationFree ordinary em read
  have sigs := read_signatures ordinary fo em read
  apply SortedExecution.prepares_of_readings derived guestRead em read guestChecks (same_guest derived guestRead fo ordinary) checked free
  rw [sigs]
  apply uniform_of_typed (fun g mem => emitted_base_params _ _ ordinary g (terms ▸ mem))
    (LanguageDef.EquationSemantics.equations_eq_nil_of_isEquationFree free) valid
  intro r mem
  have rows := read_row_shape ordinary fo em inventory mem
  have found := List.mem_map_of_mem (f := operationalRow) mem
  rw [inventory] at found
  obtain ⟨old,ins,eq⟩ := List.mem_map.mp found
  obtain ⟨h,args,head⟩ := raw_headed em old ins
  exact ⟨⟨h,args,(congrArg RewriteRule.left eq).symm.trans head⟩,rows.1,rows.2.1,rows.2.2.1,rows.2.2.2,localTyping r mem⟩

#print axioms prepares_of_typed_rows
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
