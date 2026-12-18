module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofProfiles
public import Mettapedia.GSLT.Compilation.Correctness.TypedProofCodes
public import Mettapedia.Validation.GSLT.TypedProofDiagram

/-!
# Replaying finite parts of changing proof families

The compiled arrow is read from the templates and lookup entries
computed on its source. Its declared meaning must survive even when
the receiver identifies positions. The open proof also distinguishes
using enough names to type a proof from using enough names to compare
its context with another proof.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.TypedProofFragments

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.Control (SyntaxAction)
open Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open DependentJudgments (report)
open TypedProofDiagram (D cone candidate file sample typ)

theorem unseen (xs : List String) (key : String) (outside : key ∉ xs) (t : TypeExpr) :
    let F : FreeTypeContext := fun x => if x = key then some t else none
    F ≠ FreeTypeContext.empty ∧ F.restrictTo xs = FreeTypeContext.empty.restrictTo xs := by
  intro F
  constructor
  · intro equality
    have wrong := congrFun equality key
    simp [F,FreeTypeContext.empty] at wrong
  · funext x
    by_cases h : x = key
    · subst x
      simp [FreeTypeContext.restrictTo,outside]
    · simp [FreeTypeContext.restrictTo,F,h,FreeTypeContext.empty]

variable {A B : Table.Object}

def code {a : A ⟶ B} (m : Table.Support a) :=
  Table.Code.encode (SyntaxAction.templates m.val.images) m.val.sort m.val.index a

def read {a : A ⟶ B} (m : Table.Support a) :=
  (Table.Code.check A B (code m)).any fun v => Table.equality.compare m v.2

def run : Decode Nat := do
  let some q := D.inspectCone (Table.reader Nat) file (fun _ => candidate,fun _ => 0) cone
    | throw "the four stages did not check"
  let p := (q.arrows ⟨0,by decide +kernel⟩).2
  let v := (q.arrows ⟨1,by decide +kernel⟩).2
  let d := (q.arrows ⟨2,by decide +kernel⟩).2
  let u := (q.arrows ⟨3,by decide +kernel⟩).2
  let two := Table.equality.combine p v
  let terminal := Table.equality.combine two u
  let destination := Table.equality.combine d u
  let offer := code d
  let parses := fun code => (Table.Code.check (q.objects 0) (q.objects 2) code).isSome
  let malformed := (("Pair",2,Pattern.bvar 2) :: offer.1,offer.2)
  let wrongSort := (offer.1,[("T","Unknown")],offer.2.2)
  let wrongRule := (offer.1,offer.2.1,[(0,0)],offer.2.2.2)
  let short := (offer.1,offer.2.1,offer.2.2.1,[2])
  let A := (q.objects 0).stage
  let request := sample 0 0 true
  let extra := {request with context := ("unused",typ) :: request.context}
  let hidden := {request with context := ("parameter",.base "Other") :: request.context}
  let some ordinary := (request.issue A 0).head? | throw "missing open proof"
  let some more := (extra.issue A 0).head? | throw "missing weakened proof"
  let observe := fun (record : Record A) names =>
    ((record.data.request names).issue A 0).head?
  let some seen := observe ordinary ["parameter"] | throw "support of the free parameter"
  let some partialRead := observe more ["parameter"] | throw "weakening by an unused parameter"
  let some whole := observe more ["parameter","unused"] | throw "full context"
  let same := Record.check Interpretation.identity seen
  report "finite proof tables" [
    ("operator with reversed slots",read p),
    ("operator with a compound image",read v),
    ("declaration choice",read d),
    ("non-injective arrow",read u),
    ("two vocabularies",read two),
    ("three vocabularies",read terminal),
    ("direct and composite agree",Table.equality.compare terminal destination),
    ("distinct declarations before the merge",!Table.equality.compare d two),
    ("unbound formal slot",!parses malformed),
    ("sort mismatch",!parses wrongSort),
    ("uncited declaration",!parses wrongRule),
    ("missing slot",!parses short),
    ("omitted required name",(observe ordinary []).isNone),
    ("shadowing a used name",(hidden.issue A 0).isEmpty),
    ("agreement on the names used in the proof",same partialRead),
    ("disagreement on an unused name",!same whole)]

#print axioms unseen

end Mettapedia.Validation.GSLT.TypedProofFragments
