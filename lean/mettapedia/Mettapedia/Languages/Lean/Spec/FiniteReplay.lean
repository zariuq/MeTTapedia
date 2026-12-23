module

public import Mettapedia.Languages.Lean.Spec.ConstantRenaming
public import Mettapedia.Languages.Lean.Spec.Versions.EvidenceTransport

/-!
# Replaying a checked value in another environment

* **A judgment uses a finite part of its environment** (`TypedDefEq.finite_part`): finitely many of
  its constants and equations derive it already. This is the finite support of a derivation
  (`Revision.Derives.support`) read for the judgment `TypedDefEq`.
* **A checked value can be replayed wherever that part is** (`TypedDeclStep.replay`). An environment
  that shows the constants and equations used by a theorem or a safe definition, under any names,
  admits the value under any free name. Nothing else about the two environments matters: not the
  order of their declarations, not the constants that the value does not use, and not their policies
  for axioms.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean Revision.Evidence

variable {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop} {U : Nat}
  {safety : DefinitionSafety} {Γ : List LocalDecl} {a b A : Expr}

/-- The part of `E` that declares only the constants of `cs`. -/
def Env.only (E : Env) (cs : List Name) : Env :=
  ⟨fun c => if c ∈ cs then E.lookup c else none, E.quotInit⟩

theorem Env.only_lookup {cs : List Name} {c : Name} {ci : ConstInfo} :
    (E.only cs).lookup c = some ci ↔ c ∈ cs ∧ E.lookup c = some ci := by
  simp only [Env.only]
  split <;> simp_all

/-- **A judgment uses finitely many constants and equations.** -/
theorem TypedDefEq.finite_part (H : TypedDefEq true pg E eqs U safety Γ a b A) :
    ∃ (cs : List Name) (laws : List Equation), (∀ df ∈ laws, eqs df) ∧
      TypedDefEq true pg (E.only cs) (· ∈ laws) U safety Γ a b A := by
  obtain ⟨facts, here, rebuild⟩ := (Revision.Derives.legacy_iff.mpr H).support
  let name : Need → Option Name
    | .signature n _ _ | .declaration n _ => some n
    | _ => none
  let law : Need → Option Equation
    | .equation df => some df
    | _ => none
  refine ⟨facts.filterMap name, facts.filterMap law, fun df mem => ?_,
    Revision.Derives.legacy_iff.mp (rebuild (.legacy pg (E.only _) (· ∈ facts.filterMap law))
      ⟨rfl, rfl⟩ fun fact mem => ?_)⟩
  · obtain ⟨fact, mem, same⟩ := List.mem_filterMap.mp mem
    cases fact <;> cases same
    simpa only [Holds, Revision.Theory.legacy_equations] using here _ mem
  · have uses {n : Name} (same : name fact = some n) : n ∈ facts.filterMap name :=
      List.mem_filterMap.mpr ⟨fact, mem, same⟩
    have holds := here fact mem
    cases fact with
    | signature n _ _ =>
      obtain ⟨ci, found, rest⟩ := holds
      exact ⟨ci, Env.only_lookup.mpr ⟨uses rfl, found⟩, rest⟩
    | declaration n _ => exact Env.only_lookup.mpr ⟨uses rfl, holds⟩
    | project | eta => exact holds
    | equation df =>
      simp only [Holds, Revision.Theory.legacy_equations]
      exact List.mem_filterMap.mpr ⟨_, mem, rfl⟩

/-- **A checked value can be replayed wherever its dependencies are.** For a theorem or a safe
definition that `E` admits there are finitely many constants and equations of `E` such that every
environment that shows these, under the names given by any `f`, admits the renamed value exactly
when its new name is free. -/
theorem TypedDeclStep.replay {policy next : AxiomPolicy} {ci : ConstInfo}
    (step : TypedDeclStep true pg policy (E, eqs) (E.extend ci, eqs))
    (safe : constAllowed .safe ci) (value : ci.deltaValue? ≠ none) :
    ∃ (cs : List Name) (laws : List Equation), (∀ df ∈ laws, eqs df) ∧
      ∀ {f : Name → Name} {E' : Env} {eqs' : Equation → Prop},
        Env.Renames f (E.only cs) (· ∈ laws) E' eqs' → isQuotFamily (f ci.name) = false →
        (TypedDeclStep true pg next (E', eqs') (E'.extend (ci.rename f), eqs') ↔
          E'.lookup (f ci.name) = none) := by
  obtain ⟨-, -, v, u, checks⟩ := (value_iff safe value).mp step
  obtain ⟨cs, laws, known, type⟩ := checks.type.finite_part
  obtain ⟨ds, more, known', typed⟩ := checks.typed.finite_part
  refine ⟨cs ++ ds, laws ++ more, List.forall_mem_append.mpr ⟨known, known'⟩,
    fun {f E' eqs'} h plain => ?_⟩
  have part : ci.Checks true pg (E.only (cs ++ ds)) (· ∈ laws ++ more) v u :=
    { checks with
      type := type.envMono (fun found => Env.only_lookup.mpr
          ((Env.only_lookup.mp found).imp_left (List.mem_append_left _)))
        fun _ => List.mem_append_left _
      typed := typed.envMono (fun found => Env.only_lookup.mpr
          ((Env.only_lookup.mp found).imp_left (List.mem_append_right _)))
        fun _ => List.mem_append_right _ }
  rw [value_iff ((ConstInfo.constAllowed_rename ci _).mpr safe)
    (by rw [(part.rename h).value]; exact nofun), ConstInfo.name_rename]
  exact ⟨And.left, fun free => ⟨free, plain, _, _, part.rename h⟩⟩

end Mettapedia.Languages.Lean.Spec
