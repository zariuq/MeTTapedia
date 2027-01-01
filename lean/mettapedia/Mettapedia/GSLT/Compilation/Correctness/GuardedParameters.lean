module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementGuardsAt
public import Mettapedia.GSLT.Compilation.Correctness.ReplacementOccurrences

/-!
# Checks and quantified checks at a parameterized operation

Freshness and its iterations over collection members do not extend
the assignment outside their scope. The returned evidence contains
one entry per checked occurrence, including repeated elements. The
calculation agrees with the scoped premise judgment for every
internal conversion policy.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Guarded

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match

def condition : Premise → Bool
  | .freshness _ => true
  | .forAll _ _ p => condition p
  | _ => false

def check (f : Frame) (bs : Bindings) : Premise → Option Witness
  | .freshness fc => (Guard.fresh (some f) bs fc).head?.map Witness.base
  | .forAll name parameter p => do
    let .collection _ xs none ← bs.lookup name | none
    let inner := Inputs.schematic.localSites f name parameter p
    return .forAll (← xs.mapM fun x => check inner (bindParameter bs parameter x) p)
  | _ => none
termination_by structural p => p

def sequence (f : Frame) (bs : Bindings) : List Premise → Option (List Witness)
  | [] => some []
  | p :: ps => do return (← check f bs p) :: (← sequence (Inputs.schematic.next f) bs ps)

variable {env : Engine.RelationEnv} {l : LanguageDef.Source} {f : Frame} {bs out : Bindings}
  {p : Premise} {d : Witness} {ds : List Witness} {policy : InternalBoundaryPolicy}

theorem fresh (c : FreshnessCondition) :
    Inputs.PremiseValid .schematic env l f bs (.freshness c) d out policy ↔
      check f bs (.freshness c) = some d ∧ out = bs := by
  have shape : Guard.fresh (some f) bs c = [] ∨ Guard.fresh (some f) bs c = [bs] := by
    unfold Guard.fresh
    split <;> first | exact .inl rfl | split <;> simp
  rw [check]
  constructor
  · intro h
    cases h with
    | base _ member | equationalFreshness member | presentedFreshness member =>
      rw [Guard.read_fresh,Inputs.scope] at member
      rcases shape with no | yes
      · rw [no] at member; contradiction
      · rw [yes] at member ⊢
        obtain rfl := List.mem_singleton.mp member
        exact ⟨rfl,rfl⟩
    | step ends _ _ _ _ | equationalStep ends _ _ _ _ _ _ | presentedStep ends _ _ _ _ _ _ =>
      contradiction
  · rintro ⟨hit,unchanged⟩
    subst out
    rcases shape with no | yes
    · rw [no] at hit; contradiction
    rw [yes] at hit
    cases hit
    have mem : bs ∈ Guard.observe (Inputs.schematic.scope f) env l bs (.freshness c) := by
      rw [Guard.read_fresh,Inputs.scope,yes]
      exact List.mem_cons_self
    cases policy with
    | presentation => exact .base rfl mem
    | equational => exact .equationalFreshness mem
    | presented => exact .presentedFreshness mem

private theorem members (parameter : String) (xs : List Pattern)
    (ih : ∀ {a w b}, Inputs.PremiseValid .schematic env l f a p w b policy ↔
      check f a p = some w ∧ b = a) :
    Inputs.ForAllValid .schematic env l f bs parameter p xs ds policy ↔
      xs.mapM (fun x => check f (bindParameter bs parameter x) p) = some ds := by
  induction xs generalizing ds with
  | nil =>
    constructor
    · intro h; cases h <;> rfl
    · intro h
      cases h
      cases policy with
      | presentation => exact .nil
      | equational => exact .equationalNil
      | presented => exact .presentedNil
  | cons x xs each =>
    rw [List.mapM_cons]
    constructor
    · intro valid
      cases valid with
      | cons first rest | equationalCons first rest | presentedCons first rest =>
        have left := (ih.mp first).1
        rw [left,each.mp rest]
        rfl
    · intro seen
      obtain ⟨head,first,tail⟩ := Option.bind_eq_some_iff.mp seen
      obtain ⟨ts,rest,eq⟩ := Option.bind_eq_some_iff.mp tail
      cases eq
      have value := ih.mpr ⟨first,rfl⟩
      have more := each.mpr rest
      cases policy with
      | presentation => exact .cons value more
      | equational => exact .equationalCons value more
      | presented => exact .presentedCons value more

theorem check_iff (eligible : condition p) :
    Inputs.PremiseValid .schematic env l f bs p d out policy ↔
      check f bs p = some d ∧ out = bs := by
  induction p generalizing f bs d out with
  | freshness c => exact fresh c
  | forAll name parameter p ih =>
    rw [check]
    constructor
    · intro yes
      cases yes with
      | base bad _ => contradiction
      | step ends _ _ _ _ | equationalStep ends _ _ _ _ _ _ | presentedStep ends _ _ _ _ _ _ =>
        contradiction
      | forAll known valid | equationalForAll known valid | presentedForAll known valid =>
        have doneAt := (members _ _ (ih eligible)).mp valid
        rw [known]
        simp only [Option.bind_eq_bind,Option.bind_some,doneAt,and_true]
        rfl
    · rintro ⟨seen,rfl⟩
      obtain ⟨entry,found,here⟩ := Option.bind_eq_some_iff.mp seen
      split at here
      · obtain ⟨answers,ok,eq⟩ := Option.bind_eq_some_iff.mp here
        cases eq
        have checks := (members _ _ (ih eligible)).mpr ok
        cases policy with
        | presentation => exact .forAll found checks
        | equational => exact .equationalForAll found checks
        | presented => exact .presentedForAll found checks
      · contradiction
  | _ => contradiction

theorem sequence_iff {ps} (eligible : ps.all condition) :
    Inputs.PremisesValid .schematic env l f bs ps ds out policy ↔
      sequence f bs ps = some ds ∧ out = bs := by
  induction ps generalizing f bs ds out with
  | nil =>
    constructor
    · intro yes; cases yes <;> exact ⟨rfl,rfl⟩
    · rintro ⟨seen,rfl⟩
      cases seen
      cases policy with
      | presentation => exact .nil _
      | equational => exact .equationalNil _
      | presented => exact .presentedNil _
  | cons p ps ih =>
    rw [List.all_cons] at eligible
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp eligible
    rw [sequence]
    constructor
    · intro yes
      cases yes with
      | cons first rest | equationalCons first rest | presentedCons first rest =>
        obtain ⟨read,rfl⟩ := (check_iff head).mp first
        obtain ⟨more,rfl⟩ := (ih tail).mp rest
        rw [read,more]
        exact ⟨rfl,rfl⟩
    · rintro ⟨seen,rfl⟩
      obtain ⟨value,given,doneAt⟩ := Option.bind_eq_some_iff.mp seen
      obtain ⟨answers,known,eq⟩ := Option.bind_eq_some_iff.mp doneAt
      cases eq
      have left := (check_iff (env := env) (l := l) (policy := policy) head).mpr ⟨given,rfl⟩
      have right := (ih tail).mpr ⟨known,rfl⟩
      cases policy with
      | presentation => exact .cons left right
      | equational => exact .equationalCons left right
      | presented => exact .presentedCons left right

#print axioms check_iff
#print axioms sequence_iff

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Guarded
