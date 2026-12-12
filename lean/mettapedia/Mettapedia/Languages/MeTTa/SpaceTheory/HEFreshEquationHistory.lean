module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEFreshEquationLookup

/-! # A second HE call must respect the first call's live names

The two callers may now use different private names. The new permutation
agrees with the old one wherever it was observed and pairs the actual
fresh outputs from the two independent supplies. No requirement is made
on the earlier permutation outside the finite live interface. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEFreshEquationHistory
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE
open Spec.Type.RuntimeRefinement (renameTypeVars)
open Spec.Type.Presentation.TypeSubst (typeVars)
open Spec.Type.Presentation (encodeModelAtom_vars_eq_typeVars)
open Spec.Type.Presentation.ScopeObservation (typeVars_renameTypeVars renameTypeVars_comp renameTypeVars_congr_on_typeVars)
open Spec.Bindings.ScopeObservation (renameBindings)
open HEWorldStepRenaming.TraceExtension (bindingNames assignmentNames bindings_agree)
open EquationBatchAllocation (Allocation allocate instanceOf sourceNames protectedNames)
open HEEquationWordAlignment (opened)
open Mettapedia.Machines.NameSupplies.OrbitRepresentatives (extend_pair)

private theorem record_scope (e : Bindings) : EquationScope.bindingNames e = bindingNames e := by
  simp only [EquationScope.bindingNames,bindingNames,encodeModelAtom_vars_eq_typeVars]
  rfl

theorem protected_renamed (p : Equiv.Perm String) (kept : List String) (live : List Atom)
    (q : Atom) (env : Bindings) :
    protectedNames (kept.map p) (live.map (renameTypeVars p)) (renameTypeVars p q) (renameBindings p env) =
      (protectedNames kept live q env).map p := by
  simp [protectedNames,EquationScope.visibleNames,record_scope,bindingNames,assignmentNames,renameBindings,
    List.flatMap_map,List.map_flatMap,encodeModelAtom_vars_eq_typeVars,typeVars_renameTypeVars]

/-- Two allocations made *after* a prior correspondence. Their next
reads may occur in any shared captured equation space, including one
edited since the prior call. The same extension works for every budget. -/
theorem next_lookup (prior : Equiv.Perm String) (s : Space) (kept : List String)
    (live : List Atom) (q : Atom) (env : Bindings) (leftSeed rightSeed : Nat) :
    ∃ next : Equiv.Perm String,
      (∀ a ∈ protectedNames kept live q env, next a = prior a) ∧
      ∀ n, CheckedEquationFrontier.query s (kept.map prior) (live.map (renameTypeVars prior))
          (renameTypeVars prior q) (renameBindings prior env) rightSeed n =
        (CheckedEquationFrontier.query s kept live q env leftSeed n).map (List.map (opened next)) := by
  let F := protectedNames kept live q env
  let G := protectedNames (kept.map prior) (live.map (renameTypeVars prior))
    (renameTypeVars prior q) (renameBindings prior env)
  let a := allocate s F leftSeed
  let b := allocate s G rightSeed
  have size := List.nodup_dedup (s.atoms.flatMap typeVars)
  obtain ⟨p,agrees,images⟩ := extend_pair F prior ((sourceNames s).map a.name) ((sourceNames s).map b.name)
    (List.Nodup.map a.injective size) (List.Nodup.map b.injective size) (by simp)
    (fun x mem => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem; exact a.avoids i)
    (fun x mem => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem; rw [← protected_renamed]; exact b.avoids i)
  have coordinate (r : Atom) (mem : r ∈ s.atoms) :
      renameTypeVars p (instanceOf a r) = instanceOf b r := by
    change renameTypeVars p (renameTypeVars a.name r) = renameTypeVars b.name r
    rw [renameTypeVars_comp]
    apply renameTypeVars_congr_on_typeVars
    intro x h
    rw [List.map_map,List.map_eq_map_iff] at images
    exact images x (List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨r,mem,h⟩))
  have qfixed : renameTypeVars p q = renameTypeVars prior q := by
    apply renameTypeVars_congr_on_typeVars
    intro x h; apply agrees
    simp [F,protectedNames,EquationScope.visibleNames,encodeModelAtom_vars_eq_typeVars,h]
  have efixed : renameBindings p env = renameBindings prior env := by
    apply bindings_agree; intro x h; apply agrees
    simp [F,protectedNames,EquationScope.visibleNames,record_scope,h]
  refine ⟨p,agrees,fun n => ?_⟩
  have halves (i : Atom × Nat) (mem : i ∈ s.atoms.zipIdx) (l r : Atom)
      (parse : CheckedEquationFrontier.asEquation i.1 = some (l,r)) :
      renameTypeVars p (instanceOf a l) = instanceOf b l ∧
      renameTypeVars p (instanceOf a r) = instanceOf b r := by
    have elsewhere : i.1 ∈ s.atoms := by simpa using List.mem_map_of_mem (f := Prod.fst) mem
    rw [CheckedEquationFrontier.asEquation_sound parse] at elsewhere
    simpa [instanceOf,renameTypeVars] using coordinate _ elsewhere
  change CheckedEquationFrontier.scan (fun _ => instanceOf b) s (renameTypeVars prior q) (renameBindings prior env) n =
    (CheckedEquationFrontier.scan (fun _ => instanceOf a) s q env n).map (List.map (opened p))
  exact (congrArg₂ (fun atom record => CheckedEquationFrontier.scan (fun _ => instanceOf b) s atom record n)
    qfixed efixed).symm.trans (HEFreshEquationLookup.scan_renamed p
      (fun _ => instanceOf a) (fun _ => instanceOf b) s q env n halves)

end Mettapedia.Languages.MeTTa.SpaceTheory.HEFreshEquationHistory
