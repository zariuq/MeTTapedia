module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredDefinedMaps
public import Mettapedia.GSLT.Compilation.Correctness.ParameterBindings

/-!
# Total operation definitions from declared equations

Consider a defining equation with a constructor applied to distinct
parameters on the left. Its body can use those parameters repeatedly,
in another order and under additional binders. Any list of arguments
of the declared length has exactly one reading at the head. All
parameters are captured at the root, so the resulting substitution
can be performed at every occurrence of the body.

The proof computes the answer through the actual emitted matcher and
constructor. The choice of such a definition at a name and arity can
therefore be used for a total change of representatives.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Expansion

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open EquationClosure (ordinary)
open ScopedPremiseCorrespondence.RequestInputs (translate)
open ConditionalSearch (representatives outputs)
open ScopedEquationExecution (orientedRule)


def values (f : Pattern → Pattern) (bs : Bindings) : Bindings :=
  bs.map fun u => (u.1,f u.2)

theorem values_names (f : Pattern → Pattern) (bs : Bindings) :
    (values f bs).map Prod.fst = bs.map Prod.fst := by
  simp [values,List.map_map,Function.comp_def]

theorem values_id (bs : Bindings) : values id bs = bs := by
  induction bs with
  | nil => rfl
  | cons h t ih => exact congrArg (h :: ·) ih

/-- Every parameter is recovered once. The result order is the order
of the actual matcher, which need not be the parameter order. -/
theorem ordered (site : Pattern) (root : binderFree site = true)
    (names : List String) (args : List Pattern) (unique : names.Nodup)
    (arity : args.length = names.length) (i : Nat) :
    ∃ bs : Bindings, (bs.map Prod.fst).Perm names ∧ ∀ f : Pattern → Pattern,
      matchArgsReading Frame.agrees (Inputs.atBinding site) [] 0 i
        (names.map Pattern.fvar) (args.map f) = [values f bs] := by
  refine ⟨ParameterBindings.collect names args,ParameterBindings.keys names args arity,?_⟩
  intro f
  rw [ParameterBindings.fields site root names (args.map f) unique
    ((List.length_map _).trans arity) i,ParameterBindings.mapped]
  rfl

theorem at_head (op : String) (names : List String) (args : List Pattern)
    (unique : names.Nodup) (arity : args.length = names.length) :
    ∃ bs : Bindings, (bs.map Prod.fst).Perm names ∧ ∀ f : Pattern → Pattern,
      ordinary .schematic (.apply op (names.map .fvar)) (.apply op (args.map f)) = [values f bs] := by
  refine ⟨ParameterBindings.collect names args,ParameterBindings.keys names args arity,?_⟩
  intro f
  rw [ParameterBindings.head op names (args.map f) unique
    ((List.length_map _).trans arity),ParameterBindings.mapped]
  rfl

theorem binderFree_sites (op : String) (names : List String) :
    binderFree (Inputs.schematic.sitesOf (.apply op (names.map .fvar)) []) = true := by
  change binderFreeList [.apply op (names.map .fvar)] = true
  simp only [binderFreeList,binderFree,Bool.and_true]
  apply ReferenceStep.binderFreeList_of_mem
  intro p hp
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
  rfl

variable (env : Engine.RelationEnv) (l : LanguageDef.Source)

theorem application {i : Nat} {e : Equation} {op : String} {params : List String}
    (decl : l.equations[i]? = some e)
    (left : e.left = .apply op (params.map Pattern.fvar))
    (unset : e.bindings = none) (plain : e.premises = [])
    (args : List Pattern) (d : Nat) (bs : Bindings)
    (one : ordinary .schematic (.apply op (params.map .fvar)) (.apply op args) = [bs]) :
    read env l {position := i} d (.apply op args) =
      some (applyBindingsScoped (Inputs.schematic.sitesOf e.left []) bs 0 e.right) := by
  rw [left]
  refine (at_equation env l).mpr ⟨_,decl,?_⟩
  have nil : ConditionalSearch.finish (translate .schematic env l) []
      (representatives [] env l) 0 [] bs = [bs] := rfl
  have applied := applyBindingsMoved?_of_keepsCaptures
    (keepsCaptures_of_binderFree (binderFree_sites op params) e.right) bs
  simp only [EquationFirings.orient,readsRaw_of_none unset,EquationClosure.usable,ite_true,
    EquationFirings.ordinary,outputs,EquationFirings.Domain.accepts,orientedRule,left,plain,
    EquationFirings.ordinary_match,one]
  have empty (sites : Frame) : ScopedPremiseCorrespondence.RequestInputs.tests .schematic
      sites [] = [] := rfl
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,empty,nil,List.filterMap_cons,
    ScopedPatterns.emit,ScopedPatterns.build_moved,applied]
  rfl

theorem definition_available {i : Nat} {e : Equation} {op : String} {params : List String}
    (decl : l.equations[i]? = some e)
    (left : e.left = .apply op (params.map Pattern.fvar))
    (distinct : params.Nodup) (unset : e.bindings = none) (plain : e.premises = [])
    (args : List Pattern) (length : args.length = params.length) (d : Nat) :
    (read env l {position := i} d (.apply op args)).isSome := by
  obtain ⟨bs,_,one⟩ := at_head op params args distinct length
  have hit := one id
  rw [List.map_id,values_id] at hit
  rw [application env l decl left unset plain args d bs hit]
  rfl

/-- A request for expansion names the particular equation and the
parameters of its constructor side. Repeated names would impose a
domain test, so they do not justify a total application. -/
structure Definition where
  position : Nat
  operator : String
  parameters : List String
  deriving DecidableEq

namespace Definition

def verify (u : Definition) :=
  (l.equations[u.position]?).any fun e =>
    decide u.parameters.Nodup &&
    decide (e.left = .apply u.operator (u.parameters.map Pattern.fvar)) &&
    e.bindings.isNone && e.premises.isEmpty &&
    e.right.isWellScopedAt 0 && e.right.freeFvarNames.all u.parameters.contains

theorem verify_iff (u : Definition) :
    verify l u = true ↔ ∃ e, l.equations[u.position]? = some e ∧
      u.parameters.Nodup ∧ e.left = .apply u.operator (u.parameters.map .fvar) ∧
      e.bindings = none ∧ e.premises = [] ∧ e.right.isWellScopedAt 0 ∧
      e.right.freeFvarNames ⊆ u.parameters := by
  unfold verify
  cases l.equations[u.position]? with
  | none => simp
  | some e => simp [and_assoc,List.subset_def]

def choose (items : List Definition) : Plan :=
  fun _ _ op args => (items.find? fun u =>
    u.operator == op && u.parameters.length == args.length).map fun u => {position := u.position}

theorem available (items : List Definition) (all : items.all (verify l)) :
    Available env l (choose items) := by
  intro path d op args u hit
  obtain ⟨entry,atKey,rfl⟩ := Option.map_eq_some_iff.mp hit
  have shape := (verify_iff l entry).mp (List.all_eq_true.mp all entry (List.mem_of_find?_eq_some atKey))
  obtain ⟨e,decl,distinct,left,unset,plain,_⟩ := shape
  have chosen := List.find?_some atKey
  simp only [Bool.and_eq_true,beq_iff_eq] at chosen
  exact definition_available env l decl (by rw [left,chosen.1]) distinct unset plain
    args chosen.2.symm d

/-- Adding definitions is optional. Rejection means that one of the
listed declarations did not justify a total operation, even if a single
input happened to match it. -/
def interpret {A B : Stage} (f : A ⟶ B) (items : List Definition) : Option (DefinedMap A B) :=
  if ok : items.all (verify B.definition) then
    some ⟨f,choose items,available B.provider B.definition items ok⟩
  else none

theorem interpret_iff {A B : Stage} (f : A ⟶ B) (items : List Definition) :
    (interpret f items).isSome ↔ ∀ u ∈ items, verify B.definition u := by
  rw [← List.all_eq_true]
  unfold interpret
  split <;> simp_all

#print axioms interpret
#print axioms interpret_iff

end Definition

#print axioms ordered
#print axioms definition_available

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Expansion
