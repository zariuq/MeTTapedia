module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyObligations
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MemberRendering

/-!
# Reading a mutual constructor table

The marker of a structure requires a bounded elimination policy.
For every public member, its local variable is licensed by the actual
header. The table therefore asks precisely for the field and result
comparisons, indexed by the original constructor positions.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.Lean
open Spec
open CodedDerivations
open CoreReadback (Book)
open FamilyFormation
open FieldIndices (Scope)
open Articles (Judged)
open Files (Names Issued)
open Ordinary (From)
open GuardedPremises (Facts)
open MixedReadback (Correspondence)
open EquationPermission (policy)
open ScopedConstructors (Owners)
open InductiveFiles (Family)
open _root_.Lean (Name)

namespace FamilyReading

noncomputable section

def Markers (a : Features) (mark : Nat → Option Bool) (d : InductDecl) :=
  ∀ i, i < d.ntypes → (mark i).isSome → a.impredicative = false

structure Inputs (U : Nat) (P : Name → Prop) (d : InductDecl) : Prop where
  fields : ∀ pair ∈ d.ctors, ∀ f ∈ pair.2.fields, Outside U P f
  indices : ∀ pair ∈ d.ctors, ∀ e ∈ pair.2.ret, Scoped U P e

def Bodies {N : Type} {U : Nat} (R : Book N U) (d : InductDecl) (a : Features) (Γ : List Expr) :=
  ∀ pair ∈ d.ctors, ∃ us, Row R.theory U R.safety d a pair.1 pair.2.ret 0 Γ pair.2.fields us

variable {N : Type} {U : Nat} {R : Book N U}
    {D : ReadbackScope.Reader N U R.names} {Ω : List (Ty H Empty)}
    {hs : Facts Judged (Names N) Ω} {env src : Scope (Names N) Ω}
    {Γ : List Expr} {d : InductDecl} {ns : Owners Ω} {mark : Nat → Option Bool}
    {members : List (Family (Names N) Ω)}

theorem Levels.bounded (ctx : Levels R env hs) (a : Features) :
    From (Issued R.old) ⟨Ω,hs,EliminationTags.ask .bounded (policy .v438 a)⟩ ↔
      a.impredicative = false := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have lines : ∀ j, Issued R.old j → Isolation.apart EliminationTags.chosen j :=
    fun j h => (DeclaredFeatures.issued_separate j h).tag
  have locals : ∀ j ∈ hs, Isolation.apart EliminationTags.chosen j := by
    intro j h
    cases ctx.locals _ h <;> unfold Isolation.apart <;> exact rfl
  let p : Recursors.Policy := ⟨a.large && !a.impredicative,a.k,a.large⟩
  have tag : policy (B := Names N) (Γ := Ω) .v438 a =
      RecursorTarget.describe .v438 a.impredicative p := by
    unfold EquationPermission.policy RecursorTarget.describe RecursorTarget.mode EquationPermission.kind p
    cases a.impredicative <;> cases a.large <;> rfl
  rw [tag]
  refine (Ordinary.from_iff C _).trans ((EliminationTags.derives_iff noParameters R.places C lines locals
    .bounded .v438 a.impredicative p).trans ?_)
  simp [EliminationTags.allowed,p]

theorem written_rows (book : MixedReadback.Forward R) (ctx : Context R env hs Γ)
    (sites : Sites d.ntypes 0 src env ns)
    (listed : ∀ x ∈ ns, FieldFormation.among (.var x) ∈ hs)
    (a : Features) (level : d.resultLevel.WF U) (scope : Inputs U R.names d)
    (written : MemberRendering.rows src ns mark d = some members)
    (formed : Markers a mark d ∧ Bodies R d a Γ) :
    ∀ m ∈ members, m.Checks (Issued R.old) hs (env.universeAt d.resultLevel) (policy .v438 a) := by
  have bounded := (ctx.forward_levels book).bounded a
  obtain ⟨markers,typed⟩ := formed
  intro m present
  obtain ⟨i,slot⟩ := List.getElem?_of_mem present
  constructor
  · intro marked
    have pos : i < d.ntypes :=
      (List.getElem?_eq_some_iff.mp slot).1.trans_eq (MemberRendering.length written)
    obtain ⟨_,other,_,flag,_⟩ := MemberRendering.at_position written
      (List.getElem?_eq_getElem (show i < d.types.length from pos))
    cases Option.some.inj (other.symm.trans slot)
    exact bounded.mpr (markers i pos (by rwa [← flag]))
  · intro ts found
    obtain ⟨j,atSlot⟩ := List.getElem?_of_mem found
    obtain ⟨ty,c,atType,atCtor⟩ := MemberRendering.reflect_position written slot atSlot
    obtain ⟨owner,_,encoded⟩ := MemberRendering.aligned written atType slot atCtor atSlot
    have member : (i,c) ∈ d.ctors :=
      InductDecl.mem_ctors.mpr ⟨ty,atType,List.mem_of_getElem? atCtor⟩
    exact ⟨listed _ (List.mem_of_getElem? owner),
      written_row book ctx sites owner a level (scope.fields _ member) (scope.indices _ member) encoded
        (typed _ member)⟩

theorem rows (book : Correspondence R D) (ctx : Context R env hs Γ)
    (sites : Sites d.ntypes 0 src env ns)
    (listed : ∀ x ∈ ns, FieldFormation.among (.var x) ∈ hs)
    (a : Features) (level : d.resultLevel.WF U) (scope : Inputs U R.names d)
    (written : MemberRendering.rows src ns mark d = some members) :
    (∀ m ∈ members, m.Checks (Issued R.old) hs (env.universeAt d.resultLevel) (policy .v438 a)) ↔
      Markers a mark d ∧ Bodies R d a Γ := by
  have bounded := (ctx.universes book).bounded a
  constructor
  · intro checked
    constructor
    · intro i pos marked
      have atType := List.getElem?_eq_getElem (show i < d.types.length from pos)
      obtain ⟨m,slot,_,flag,_⟩ := MemberRendering.at_position written atType
      exact bounded.mp ((checked m (List.mem_of_getElem? slot)).1 (by rwa [flag]))
    · rintro ⟨i,c⟩ member
      obtain ⟨ty,atType,ctor⟩ := InductDecl.mem_ctors.mp member
      obtain ⟨j,atCtor⟩ := List.getElem?_of_mem ctor
      obtain ⟨m,ts,slot,read⟩ := MemberRendering.at_constructor written atType atCtor
      obtain ⟨owner,_,encoded⟩ := MemberRendering.aligned written atType slot atCtor read
      exact (questions book ctx sites owner a level (scope.fields _ member) (scope.indices _ member) encoded).mp
        (((checked m (List.mem_of_getElem? slot)).2 ts (List.mem_of_getElem? read)).2)
  · exact written_rows book.forward ctx sites listed a level scope written

end
end FamilyReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
