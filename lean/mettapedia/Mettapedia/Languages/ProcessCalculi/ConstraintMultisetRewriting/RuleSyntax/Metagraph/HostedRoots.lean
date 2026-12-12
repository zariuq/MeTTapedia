module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RootCommit
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Hosting.Hosting

/-! # The existing plain-source hosting on the addressed root step
The translator and its fresh choices are unchanged. The insertion/erasure
batch is not the definition of source reduction: adequacy composes with the
existing simulation and reflection for plain branches. This does not turn
nested-world movement into ordinary constructor descent.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.HostedRoots
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Hosting SourceLanguage
variable {S : Signature} {Γ : Ctx S} {star : S.Srt} (N : Nodes S Γ star)
variable {κ : Keys S} {Ty : Type}

def AtRoot (P : SourceLanguage.Program κ Γ star Ty) (s next : HostState S) : Prop :=
  ∃ (f : Firing Nat (Contextual.declarations S) (translate N P) s.frame) (live : Finset Nat),
    RootCommit.batch? s.present f.selection (fun _ => true) (fun _ => true) = some live ∧
    RootCommit.Allowed (Interface.Frames.contextual S) (RootCommit.flat s) f ∧
    RootCommit.project (RootCommit.issue (Interface.Frames.contextual S) (RootCommit.flat s) f
      (RootCommit.flatOutput (Interface.Frames.contextual S) (RootCommit.flat s) f) live) = next

theorem atRoot_iff (P : SourceLanguage.Program κ Γ star Ty) (s next : HostState S) :
    AtRoot N P s next ↔ Hosting.Fires N P s next := by
  constructor
  · rintro ⟨f,live,ok,guards,published⟩
    refine ⟨f,?_⟩
    exact (RootCommit.root_adequacy (Interface.Frames.contextual S) (RootCommit.flat s) f
      (RootCommit.flatOutput (Interface.Frames.contextual S) (RootCommit.flat s) f) next).mp ⟨live,ok,guards,published⟩
  · rintro ⟨f,adm,after⟩
    exact ⟨f,(RootCommit.root_adequacy (Interface.Frames.contextual S) (RootCommit.flat s) f
      (RootCommit.flatOutput (Interface.Frames.contextual S) (RootCommit.flat s) f) next).mpr ⟨adm,after⟩⟩

variable {D : Discipline S Γ star} {P : SourceLanguage.Program κ Γ star D.Ty} {supply : Nat → Term S Γ star}

theorem simulate_plain (plainP : PlainProgram P) {w w' : World κ Γ star} {b : Branch κ Γ star D.Ty}
    {bs : Multiset (Branch κ Γ star D.Ty)} (move : Move D P supply w b w' bs)
    {s : HostState S} {a : Nat} (rep : Represents N P w.scope b s a) (plain : PlainBranch b)
    {b' : Branch κ Γ star D.Ty} (child : b' ∈ bs) (live : Solvable b'.store) :
    ∃ s' a', AtRoot N P s s' ∧ Represents N P w'.scope b' s' a' ∧ PlainBranch b' := by
  obtain ⟨t,i,fire,rest⟩ := Hosting.simulation N plainP move rep plain child live
  exact ⟨t,i,(atRoot_iff N P s t).mpr fire,rest⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.HostedRoots
