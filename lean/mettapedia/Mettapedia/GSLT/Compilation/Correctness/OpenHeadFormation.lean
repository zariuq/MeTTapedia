module

public import Mettapedia.GSLT.Compilation.Correctness.TypedOperatorMaps

/-!
# Transferring the local typing of a head rule

The formal application computes the same ordered assignment as an
actual match, before instantiating the ambient variables. This makes
the receiver's local typing check independent of the particular source
proof. Every constructor declaration that can supply this input sort
and arity is included in the test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.HeadRule

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open ContextSubstitution (substitute)
open Expansion (values at_head values_id)
open LanguageDef.WellSorted
open TypedOccurrences (Formation Assigned)
open Control.OperatorTemplates (slots)

variable {r : RewriteRule} {k : Syntax.LanguageDef.Source} {sets : Bindings}
  {F : FreeTypeContext} {Γ : List TypeExpr} {s : Pattern} {profile : Formation}

theorem Shape.assigned (h : Shape r) {args : List Pattern} (len : args.length = h.parameters.length)
    (matched : sets ∈ Inputs.schematic.matchLeft r (.apply h.operator args)) :
    ∃ formal, Inputs.schematic.matchLeft r h.subject = [formal] ∧
      sets = values (substitute (slots args)) formal := by
  let base := (List.range h.parameters.length).map Pattern.bvar
  obtain ⟨bs,_,one⟩ := at_head h.operator _ base h.distinct (by simp [base])
  have same := one id
  rw [List.map_id,values_id] at same
  have full : base.map (substitute (slots args)) = args := by
    apply List.ext_getElem (by simp [base,len])
    intro j _ inside
    simp [base,substitute,slots,List.getElem?_eq_getElem inside]
  have actual := one (substitute (slots args))
  rw [full] at actual
  rw [h.reading,actual] at matched
  exact ⟨bs,by rw [h.reading];exact same,List.mem_singleton.mp matched⟩

private theorem lookup (g : Pattern → Pattern) (bs : Bindings) (name : String) :
    (values g bs).lookup name = (bs.lookup name).map g := by
  simp only [Bindings.lookup,Expansion.values_find,Option.map_map,Function.comp_def]

def acceptsLocal (k : Syntax.LanguageDef.Source) (Δ : List TypeExpr) (formal : Bindings)
    (x : String × List TypeExpr × TypeExpr) : Bool :=
  (formal.lookup x.1).any fun p => x.2.1.isEmpty && checkHasType k .empty Δ p x.2.2

def aligned (k : Syntax.LanguageDef.Source) (h : Shape r) (profile : Formation) : Bool :=
  match Inputs.schematic.matchLeft r h.subject with
  | [formal] =>
    k.terms.all fun op =>
      if op.label = h.operator ∧ profile.input = .base op.category ∧
          op.params.length = h.parameters.length ∧ !usesBareCollection? op then
        (op.params.mapM parameterType?).any fun Δ => profile.locals.all (acceptsLocal k Δ formal)
      else true
  | _ => false

/-- A direct head rule has no later calls to fill its parameters.
The formal match must supply each of them. -/
theorem locally {h : Shape r} (ok : aligned k h profile)
    (subject : HasType k F Γ s profile.input)
    (matched : sets ∈ Inputs.schematic.matchLeft r s) :
    Assigned k F Γ profile.locals sets ∧
    TypedOccurrences.Residual (HasType k F) Γ profile.locals sets := by
  obtain ⟨args,rfl,len⟩ := h.inputs matched
  obtain ⟨bs,generic,rfl⟩ := h.assigned len matched
  rw [aligned,generic] at ok
  generalize input : profile.input = t at subject
  generalize cmp : h.operator = c at subject
  cases subject with
  | @constructor _ op _ inside ordinary typed =>
    have exactLength := typed.length_eq.symm.trans len
    have regular : usesBareCollection? op = false :=
      Bool.eq_false_iff.mpr (fun bare => ordinary ((usesBareCollection?_eq_true_iff op).mp bare))
    have valid := List.all_eq_true.mp ok op inside
    simp only [cmp,input,exactLength,regular,Bool.not_false,true_and,ite_true] at valid
    cases checked : op.params.mapM parameterType? with
    | none => rw [checked] at valid; contradiction
    | some Δ =>
      rw [checked,Option.any_some] at valid
      constructor
      · intro x locals typ declared val read
        have check := List.all_eq_true.mp valid _ declared
        rw [lookup] at read
        obtain ⟨p,seen,rfl⟩ := Option.map_eq_some_iff.mp read
        rw [acceptsLocal] at check
        simp only [seen,Option.any_some,Bool.and_eq_true,List.isEmpty_iff] at check
        rw [check.1,List.nil_append]
        exact Control.OperatorTemplates.Typing.atInputs typed checked check.2
      · intro x locals typ declared absent
        rw [lookup,Option.map_eq_none_iff] at absent
        have check := List.all_eq_true.mp valid _ declared
        simp [acceptsLocal,absent] at check

#print axioms locally

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.HeadRule
