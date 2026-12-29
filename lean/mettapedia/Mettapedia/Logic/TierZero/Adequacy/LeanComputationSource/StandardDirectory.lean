module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CanonicalFamilies
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicationSlots
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.StandardQuestions

/-!
# The public records used by the standard assumptions

The four reserved addresses are local to the article. Checking
the directory only compares earlier library entries and records.
A quotient entry must also have its equality dependency in scope.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Core (Event)
open DeclarationOrder (Library)
open LeanDeclarations.Revised (records)
open PublicationOrder (Vacant)
open PublicationSlots (Slot Listed Displayed Paired)
open ThreeFamilies (Symbol)
open QuotientAdmission (SafeEqDecl)

namespace StandardDirectory

noncomputable section

variable {N : Type}

def equality (f : Symbol → N) : Slot N :=
  ⟨f 0,NameTransport.move f (ThreeFamilies.equality .v438),eqName,.family Revision.Controls.eqNew⟩

def equivalence (f : Symbol → N) : Slot N :=
  ⟨f 1,NameTransport.move f (ThreeFamilies.equivalence .v438),iffName,.family CanonicalGroupReplay.iffNew⟩

def existence (f : Symbol → N) : Slot N :=
  ⟨f 2,NameTransport.move f (ThreeFamilies.existence .v438),nonemptyName,.family CanonicalGroupReplay.nonemptyNew⟩

def quotient (f : Symbol → N) : Slot N :=
  ⟨f 3,NameTransport.move f (StandardQuestions.quotient .v438),quotName,.quotient⟩

structure Directory (f : Symbol → N) (old : Library N) (t : Theory) : Prop where
  eq : Listed (equality f) old t
  iff : Listed (equivalence f) old t
  nonempty : Listed (existence f) old t
  quot : Listed (quotient f) old t
  depends : f 3 ∈ old.map Prod.fst → f 0 ∈ old.map Prod.fst

variable {t : Theory} {f : Symbol → N} {old : Library N}
    {i : N} {S : Files.Says N} {e : Event}

theorem initial (f : Symbol → N) : Directory f [] .empty :=
  ⟨PublicationSlots.initial _,PublicationSlots.initial _,PublicationSlots.initial _,
    PublicationSlots.initial _,by simp⟩

structure Matches (f : Symbol → N) (old : Library N) (t : Theory)
    (i : N) (S : Files.Says N) (e : Event) : Prop where
  eq : Paired (equality f) t i S e
  iff : Paired (equivalence f) t i S e
  nonempty : Paired (existence f) t i S e
  quot : Paired (quotient f) t i S e
  earlier : i = f 3 → f 0 ∈ old.map Prod.fst

theorem Directory.advance (prior : Directory f old t) (alignment : Matches f old t i S e)
    (free : Vacant t e) (distinct : ((records t e).map ConstInfo.name).Nodup) :
    Directory f ((i,S) :: old) (e.commit t) := by
  refine ⟨prior.eq.advance alignment.eq free distinct,prior.iff.advance alignment.iff free distinct,
    prior.nonempty.advance alignment.nonempty free distinct,prior.quot.advance alignment.quot free distinct,?_⟩
  rw [List.map_cons]
  intro seen
  exact .tail _ ((List.mem_cons.mp seen).elim (fun h => alignment.earlier h.symm) prior.depends)

theorem eq_records (seen : Displayed t (equality f)) : SafeEqDecl t.env := by
  refine ⟨2,1,0,[eqName],eqReflName,false,false,?_,
    .ctorInfo eqReflName 1 canonicalEqReflType eqName 0 2 0 false,?_,Nat.zero_lt_one,rfl⟩
  · exact seen.records _ List.mem_cons_self
  · exact seen.records _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem iff_records (seen : Displayed t (equivalence f)) : IffInstalled t.env :=
  ⟨seen.records _ List.mem_cons_self,seen.records _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

theorem ne_records (seen : Displayed t (existence f)) : NonemptyInstalled t.env :=
  ⟨seen.records _ List.mem_cons_self,seen.records _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

theorem eq_visible (t : Theory) (f : Symbol → N) :
    (equality f).name ∈ (records t (equality f).event).map ConstInfo.name :=
  List.mem_cons_self

theorem Directory.equality_at (ok : Directory f old t) (used : f 0 ∈ old.map Prod.fst) :
    SafeEqDecl t.env := by
  obtain ⟨⟨a,S⟩,member,eq⟩ := List.mem_map.mp used
  change a = f 0 at eq
  subst a
  exact eq_records (ok.eq.from_source member)

theorem Directory.quotient_at (ok : Directory f old t) (used : (f 3,S) ∈ old) :
    SafeEqDecl t.env ∧ t.revision.Installed t.env := by
  have data := ok.quot.from_source used
  have eq := ok.equality_at (ok.depends (List.mem_map_of_mem used))
  exact ⟨eq,data.flag rfl,eq.eqInstalled,data.records⟩

theorem Directory.eq_line (ok : Directory f old t) (inst : EqInstalled t.env) :
    (f 0,(equality f).scheme) ∈ old := by
  obtain ⟨_,_,_,_,_,_,_,_,hit,_⟩ := inst
  exact ok.eq.from_record hit

theorem Directory.iff_line (ok : Directory f old t) (inst : IffInstalled t.env) :
    (f 1,(equivalence f).scheme) ∈ old :=
  ok.iff.from_record inst.1

theorem Directory.ne_line (ok : Directory f old t) (inst : NonemptyInstalled t.env) :
    (f 2,(existence f).scheme) ∈ old :=
  ok.nonempty.from_record inst.1

theorem Directory.quot_line (ok : Directory f old t) (inst : t.revision.Installed t.env) :
    (f 3,(quotient f).scheme) ∈ old :=
  ok.quot.from_record (inst.2.2 _ List.mem_cons_self)

end
end StandardDirectory
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
