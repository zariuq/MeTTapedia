module

public import Mettapedia.GSLT.Compilation.Correctness.VerifiedAssignmentsEndpoints
public import Mettapedia.GSLT.Compilation.Correctness.VerifiedAssignmentsRules

/-!
# Specialize the record checks to the actual SplitRequests installation

The same ticket function as the authored Batch replay reads the
selected sort vector for each occurrence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split.OpenJob.Verified

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Mettapedia.GSLT.LanguageDef WellSorted
open Mettapedia.OSLF.MeTTaIL.ContextSubstitution (Assignment)
open Batch.Phase (direct front back)

open Engine (RelationEnv)
open TypedOccurrences (Formation Demand Port Ports Assigned Fillers)
open VerifiedAssignments (Ready CheckedPort CheckedPorts proposed)

def visit (E : RelationEnv) (Γ : List TypeExpr) (c : Call) : (stage E).Visit :=
  ⟨{ question with ambient := Γ },c.start,c.proof,c.finish,Batch.tickets entry c⟩

abbrev tickets : VerifiedAssignments.Offers entry := ticket entry

abbrev Run (E : RelationEnv) (Γ : List TypeExpr) (c : Call) :=
  Ready tickets question.free E Γ T T c.start c.proof c.finish

abbrev Field := CheckedPort tickets question.free
abbrev Panel := CheckedPorts tickets question.free
abbrev Fields := Assigned entry.language question.free

variable {E : RelationEnv} {Γ : List TypeExpr} {c : Call} {i : Nat} {form : Formation}
    {r : RewriteRule} {f : Frame} {bs mid final : Bindings} {x y : Pattern} {w : Witness}
    {p : Premise} {d : Demand} {ps : List Premise} {ds : List Demand} {ws : List Witness}
    {ctx : TypedOccurrences.Context}

theorem described (hi : i < 8) (lookup : formations[i]? = some form) :
    description entry i = some form := by
  have eq := congrArg (fun xs => xs[i]?) selected
  simp only [List.getElem?_map,List.getElem?_range,hi,Option.map_some,lookup] at eq
  exact Option.some.inj eq

theorem fire (hi : i < 8) (lookup : formations[i]? = some form)
    (decl : entry.language.rewrites[i]? = some r)
    (source : HasType entry.language question.free Γ x form.input)
    (matched : bs ∈ schematic.matchLeft r x)
    (initially : Fields Γ form.locals bs)
    (children : Panel E Γ (schematic.start r) form.locals bs r.premises form.premises ws final)
    (made : ruleReduct? r final .schematic = some y)
    (target : HasType entry.language question.free Γ y form.output) :
    Ready tickets question.free E Γ form.input form.output x (.rule i bs ws) y :=
  VerifiedAssignments.fire (O := tickets) rfl (described hi lookup) decl source matched
    initially children made target

theorem Run.observed (h : Run E Γ c) : (visit E Γ c).observed := by
  apply VerifiedAssignments.Ready.observed (O := tickets) _ h
  have length : entry.language.rewrites.length = 8 := by rw [rules];rfl
  rw [length]
  exact retained

#print axioms fire
#print axioms Run.observed

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split.OpenJob.Verified
