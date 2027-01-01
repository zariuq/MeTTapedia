module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.EtaBindingTransport
public import Mettapedia.OSLF.MeTTaIL.DeclaredMatching

/-! # Instantiating a fixed dependency across freshly inserted binders

For a fixed contextual value, weakening each old occurrence argument gives
exactly its old instance weakened into the eta-expanded context. The law
also reflects every refusal by the scoped instantiator.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.EtaOccurrenceAddresses
open Mettapedia.OSLF.MeTTaIL
open Syntax CaptureBindingSpec RuleBinding Substitution
open Mettapedia.OSLF.MeTTaIL.ContextSubstitution (substitute substitute_comp)

private theorem substitute_at (xs : List Pattern) (deps depth extra : Nat) (len : xs.length = deps) (body : Pattern) :
    substitute (occurrenceAssignment deps (depth+extra) (xs.map (liftBVars 0 extra))) body =
      liftBVars 0 extra (substitute (occurrenceAssignment deps depth xs) body) := by
  rw [←substitute_shiftAssignment,substitute_comp]
  apply congrArg (Mettapedia.OSLF.MeTTaIL.ContextSubstitution.substitute · body)
  funext i
  rw [substitute_shiftAssignment]
  by_cases inside : i < deps
  · have ix : i < xs.length := len ▸ inside
    simp [occurrenceAssignment,inside,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ix]
  · simp [occurrenceAssignment,inside,liftBVars]
    omega

theorem instantiate_weaken (v : ContextualValue) (ambient depth extra : Nat) (args : List Pattern) :
    instantiateValue? v ambient (depth+extra) (args.map (liftBVars 0 extra)) =
      (instantiateValue? v ambient depth args).map (liftBVars 0 extra) := by
  have scope (p : Pattern) : (liftBVars 0 extra p).isWellScopedAt (depth+extra+ambient) =
      p.isWellScopedAt (depth+ambient) := by
    rw [show depth+extra+ambient = depth+ambient+extra by omega,isWellScopedAt_liftBVars_iff (Nat.zero_le _) extra]
  have allowed : (args.map (liftBVars 0 extra)).all (fun p => p.isWellScopedAt (depth+extra+ambient)) =
      args.all (fun p => p.isWellScopedAt (depth+ambient)) := by simp [List.all_map,Function.comp_def,scope]
  unfold instantiateValue?
  simp only [List.length_map,allowed]
  by_cases sameAmbient : v.ambient = ambient
  · by_cases len : args.length = v.dependencies.length
    · simp [sameAmbient,len,
        substitute_at args v.dependencies.length depth extra len v.body,scope]
      repeat first | split | rfl
    · simp [sameAmbient,len]
  · simp [sameAmbient]

/-- Every moved explicit occurrence commutes with the real instance
operation, for every contextual value and ambient context. -/
theorem Move.instances {l : LanguageDef.Source} {r : RewriteRule} {old new_ : MetavariableOccurrence} (m : Move l r old new_)
    (v : ContextualValue) (ambient : Nat) :
    ∃ before after_, occurrenceDepthAtSite? r old.site old.path = some before ∧
      occurrenceDepthAtSite? (CoreReduction.etaLongRule l r) new_.site new_.path = some after_ ∧
      instantiateValue? v ambient after_ new_.arguments =
        (instantiateValue? v ambient before old.arguments).map (liftBVars 0 (after_-before)) := by
  obtain ⟨before,after_,oldDepth,newDepth,le,shift⟩ := m.depths
  refine ⟨before,after_,oldDepth,newDepth,?_⟩
  rw [shift,←instantiate_weaken,Nat.add_sub_of_le le]

#print axioms Move.instances
end Mettapedia.GSLT.LanguageDef.ModuleSource.EtaOccurrenceAddresses
