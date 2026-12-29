module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicAgreement
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RawTyping

/-!
# Reference questions for a mixed article

A question mentions just reference syntax. Each constructor is
checked under the same telescope of parameters and type formers.
The answer for one constructor may choose all its field levels at
once. Neither the spelling nor a source derivation occurs here.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory familyJ)
open Revision.Layout (Request)
open Revision.Core (Event)
open RowPermissions (marker)
open FamilyReading (Questions Row Markers binders)
open CoreReadback (Book)
open RawArticle (CheckTerm obligations)

namespace PublicArticle

inductive Test where
  | term (q : CheckTerm)
  | telescope (d : InductDecl)
  | level (d : InductDecl) (ty : InductiveType)
  | markers (r : Request) (a : Features)
  | constructor (d : InductDecl) (a : Features) (p : Nat × Constructor)

def Test.holds (t : Theory) : Test → Prop
  | .term q => q.holds t
  | .telescope d => (familyJ t .safe).TelWF d.uvars [] (binders d)
  | .level d ty => ty.level.WF d.uvars ∧ ty.level ≈ d.resultLevel
  | .markers r a => Markers a (marker r) r.d
  | .constructor d a p =>
    ∃ us, Row t d.uvars .safe d a p.1 p.2.ret 0 (binders d).reverse p.2.fields us

def family (r : Request) (a : Features) : List Test :=
  .telescope r.d :: .markers r a ::
    (r.d.types.map (.level r.d) ++ r.d.ctors.map (.constructor r.d a))

def ordinary (α : AxiomPolicy) (e : Event) : List Test := (obligations α e).map .term

theorem at_ordinary (α : AxiomPolicy) (e : Event) (t : Theory) :
    (∀ q ∈ ordinary α e, q.holds t) ↔ ∀ q ∈ obligations α e, q.holds t := by
  rw [ordinary,List.forall_mem_map]
  rfl

theorem at_family {N : Type} {r : Request} {R : Book N r.d.uvars}
    (safe : R.safety = .safe) (a : Features) :
    (∀ q ∈ family r a, q.holds R.theory) ↔ Questions R r.d (marker r) a := by
  rw [family,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_append,
    List.forall_mem_map,List.forall_mem_map]
  constructor
  · rintro ⟨header,marks,levels,rows⟩
    refine ⟨?_,levels,marks,?_⟩
    · rw [safe]; exact header
    · unfold FamilyReading.Bodies
      rw [safe]; exact rows
  · rintro ⟨header,levels,marks,rows⟩
    unfold FamilyReading.Bodies at rows
    rw [safe] at header rows
    exact ⟨header,marks,levels,rows⟩

end PublicArticle
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
