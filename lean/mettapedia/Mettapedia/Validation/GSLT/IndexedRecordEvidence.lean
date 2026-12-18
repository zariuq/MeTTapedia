module

public import Mettapedia.Validation.GSLT.IndexedRecordRows

/-!
# Checked profiles and certificates of indexed operations

The program retains the success of the profile checker and the actual
receipts of the two ends of every edge. Extract the successful profile
proposals at that same allowance. A rule contributes its context, the
two conclusion fields and then one pair of fields per premise.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.IndexedRecord

open Lean (Json toJson)
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.IndexedSource
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ModuleSource.LbnfDecode (Decode)
open FamilyRecord (array tag)

open ContextualOperationDeclarations (Operation)

variable (p : Program) (i : p.entry.program.Index)

def operation : Operation :=
  let same := congrArg List.length p.entry.order
  p.entry.operations.get (i.cast (by
    change p.entry.registration.profiles.length = p.entry.operations.length
    simpa only [List.length_map] using same))

theorem operation_key :
    (p.entry.registration.profiles.get i).1 = Lean.Name.mkSimple (operation p i).name := by
  have eq := congrArg (fun ks => ks[i.val]?) p.entry.order
  have len := congrArg List.length p.entry.order
  simp only [List.length_map] at len
  have hi : i.val < p.entry.registration.profiles.length := i.isLt
  simp only [List.getElem?_map,List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (i.isLt.trans_eq len),Option.map_some,Option.some.injEq] at eq
  exact eq

def profile : Decode Json := do
  let op := operation p i
  let role := if p.entry.toSource.isHead op then "family" else "operation"
  TelescopeRecord.profileData (symbols p.entry) role op.name (op.arguments.map (·.name))
    (TelescopeRecord.locals op.arguments) (p.entry.program.profile i)

/-- A profile proposal is read only from the branch whose universe and
typing were verified by the selected program. -/
def formation :
    {result : Tower.Head × TelescopeRecord.Evidence.Proof 0 // Tower.IsUniverse result.1 ∧
      p.entry.verify .nil (p.entry.program.profile i).type (.head result.1)
        ⟨.nil,result.2⟩} := by
  have ok := List.all_eq_true.mp p.complete _ (List.get_mem _ i)
  unfold Entry.certify at ok
  split at ok
  · rename_i u proof _
    obtain ⟨level,seen⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨(u,proof),of_decide_eq_true level,seen⟩
  · contradiction

def profileCheck : Json :=
  let result := (formation p i).val
  TelescopeRecord.Evidence.record (.scope (.snoc .nil (p.entry.program.profile i).type))
    (.snoc .nil result.1 result.2)

variable {n : Nat} {e : Entry} {Γ : Tower.Ctx n} {k : Kind}

def pairChecks (a : Edge e Γ k) : List Json :=
  [TelescopeRecord.Evidence.record (.field Γ a.endpoints.left a.receipt.leftType) a.receipt.left,
   TelescopeRecord.Evidence.record (.field Γ a.endpoints.right a.receipt.rightType) a.receipt.right]

variable {forms : Notation} {fuel : Nat} (r : Rule e k forms fuel)

def ruleChecks : List Json :=
  TelescopeRecord.Evidence.record (.scope r.clause.frame.context) r.result.receipt.left.context ::
    (pairChecks r.result ++ r.calls.flatMap pairChecks)

theorem check_count : (ruleChecks r).length = 3 + 2 * r.written.premises.length := by
  rw [← r.count]
  simp [ruleChecks,pairChecks,List.length_flatMap]
  omega

/-- Captured slots are listed in declaration order. A slot of capture
width two receives the outer binder before the inner one. -/
def location (kind : Kind) (j : Index p kind) (start count : Nat) : Json :=
  let origin := (source p kind j).1
  let row := (citation p kind j).row
  let role := match kind with
    | .step => "rewrite"
    | .equation => "equation"
  array [.str origin.name,toJson origin.inst,toJson j.val,toJson start,toJson count,.str role,
    .str row.written.name,toJson row.clause.frame.slots.reverse]

def ledger : List Json × List Json :=
  let profiles := List.ofFn (profileCheck p)
  let segment := fun k : Kind =>
    List.ofFn fun j : Index p k => (location p k j,ruleChecks (citation p k j).row)
  let rec ranges (start : Nat) : List ((Nat → Nat → Json) × List Json) → List Json
    | [] => []
    | (site,checks) :: rest =>
      site start checks.length :: ranges (start+checks.length) rest
  let slots := segment .step ++ segment .equation
  (ranges profiles.length slots,profiles ++ slots.flatMap Prod.snd)

#print axioms operation_key
#print axioms check_count

end Mettapedia.Validation.GSLT.IndexedRecord
