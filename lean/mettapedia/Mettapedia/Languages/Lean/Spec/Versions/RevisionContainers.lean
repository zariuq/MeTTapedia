module

public import Mettapedia.Languages.Lean.Spec.Versions.RevisionHistory

/-!
# Replay of specialized applications after adding the public headers

A supplied earlier block is only a candidate. Check it against the
current signature, permission index and computation list, including
the safety of each equation. Then check the public type formers before
the headers and the applications of containers afterwards.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Core

open Theory Layout Block Check
open _root_.Lean (DefinitionSafety)
open Lean4Lean

variable {t : Theory} {eqL : List Equation} {fuel : Nat} {r : Request}
    {d : InductDecl} {prior : List Request} {s : DefinitionSafety}

def availableB (t : Theory) (eqL : List Equation) (s : DefinitionSafety) (r : Request) : Bool :=
  r.agrees .v438 &&
    r.records.all (fun ci => foundB (t.visible.lookup ci.name) ci && decide (constAllowed s ci)) &&
    r.known t.index && (r.published t.index).all (fun df => decide (eqAllowed s df) &&
      eqL.any fun e => Block.Equation.sameB e df && e.isUnsafe == df.isUnsafe) &&
    ((r.d.types.take r.d.norig).zip (r.explicit.getD [])).all
      fun (ty,f) => decide (t.index ty.name = some f)

theorem available_sound (laws : ∀ df ∈ eqL, t.equations df)
    (yes : availableB t eqL s r) : Available t s r.d := by
  simp only [availableB,Bool.and_eq_true,Request.agrees_iff,List.all_eq_true,
    Check.foundB_iff,decide_eq_true_eq,List.any_eq_true,beq_iff_eq] at yes
  obtain ⟨⟨⟨⟨shape,records⟩,known⟩,rules⟩,flags⟩ := yes
  refine ⟨r,rfl,shape,records,known,?_,?_⟩
  · intro df h
    obtain ⟨safe,e,mem,same,tag⟩ := rules df h
    have eq := Block.Equation.eq_of_sameB same
    rw [tag] at eq
    change e = df at eq
    exact ⟨eq ▸ laws e mem,safe⟩
  · intro n f hit
    obtain ⟨⟨ty,a⟩,seen,eq⟩ := Option.map_eq_some_iff.mp hit
    have name := List.find?_some seen
    have perm := flags (ty,a) (List.mem_of_find?_eq_some seen)
    change a = f at eq
    change nameEqB ty.name n = true at name
    rw [← nameEqB_iff.mp name,← eq]
    exact perm

def present (t : Theory) (eqL : List Equation) (s : DefinitionSafety)
    (prior : List Request) (d : InductDecl) : Bool :=
  prior.any fun r => availableB t eqL s { r with d }

theorem present_sound (laws : ∀ df ∈ eqL, t.equations df) (d : InductDecl)
    (yes : present t eqL s prior d) : Available t s d := by
  obtain ⟨r,_,checked⟩ := List.any_eq_true.mp yes
  exact available_sound laws
    (r := {r with d}) checked

def stages (t : Theory) (headers : Theory) (eqL : List Equation)
    (s : DefinitionSafety) (prior : List Request) (fuel : Nat) (d : InductDecl) : Bool :=
  match Nested.stagedClaims (present t eqL s prior) (prior.map Request.d)
      (sortOf false t.guard t.visible eqL s fuel)
      (fieldOracle false headers.guard headers.visible eqL s fuel) d (decide (s = .unsafe)) with
  | .ok (xs,ys) =>
    xs.all (Check.checkClaim false t.guard t.visible eqL s fuel) &&
    ys.all (Check.checkClaim false headers.guard headers.visible eqL s fuel)
  | _ => false

theorem stages_sound {headers : Theory}
    (laws : ∀ df ∈ eqL, t.equations df) (yes : stages t headers eqL s prior fuel d) :
    Nested.Staged (typedJ false t.guard t.visible t.equations s) (Available t s)
      (typedJ false headers.guard headers.visible t.equations s) d (decide (s = .unsafe)) := by
  unfold stages at yes
  split at yes
  · rename_i xs ys issued
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp yes
    exact Nested.stagedClaims_sound (present_sound laws) issued
      (Check.allAt_of_check laws a) (Check.allAt_of_check laws b)
  · contradiction

end Mettapedia.Languages.Lean.Spec.Revision.Core
