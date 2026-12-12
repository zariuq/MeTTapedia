module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains

/-! # Write authority for a specified root firing
The store preflight and issue operation are those of the canonical step.
Preserve the identity of the selected firing rather than concluding that
some other rule could have produced the same final state. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RootFiringAuthority
open RuleDomains
open Interface (Frames)
variable {Obj O : Type} {Hom : Obj → Obj → Type} {Tm : Obj → Type} {Q : Program Tm}
  {E : Extensions Hom} (Y : Frames Tm Hom) [DecidableEq O]

abbrev Permissions (Tm : Obj → Type) (O : Type) := (O → Bool) × (∀ a, O → Tm a → Bool)

def permits {a : Obj} (can : Permissions Tm O) (f : Firing O E Q a) : Bool :=
  f.selection.taken.all can.1 && (f.selection.made.zip (f.opened Y).produce).all
    (fun p => can.2 (E.target f.ext) p.1 p.2)

def Publishes (can : Permissions Tm O) (s t : State Tm O) (f : Firing O E Q s.frame) : Prop :=
  ∃ live, (∀ p ∈ f.selection.made.zip (f.opened Y).produce, can.2 (E.target f.ext) p.1 p.2 = true) ∧
    RootCommit.batch? s.present f.selection can.1 (fun _ => true) = some live ∧
    RootCommit.Allowed Y (RootCommit.flat s) f ∧
    RootCommit.project (RootCommit.issue Y (RootCommit.flat s) f (RootCommit.flatOutput Y (RootCommit.flat s) f) live) = t

theorem selected_exact (can : Permissions Tm O) (s t : State Tm O) (f : Firing O E Q s.frame) :
    Publishes Y can s t f ↔ f.Admits Y s ∧ f.result Y s = t ∧ permits Y can f = true := by
  constructor
  · rintro ⟨live,makes,physical,legal,eq⟩
    obtain ⟨enabled,takes,_,result⟩ := (RootCommit.batch_exact ..).mp physical
    have raw := (RootCommit.root_adequacy Y (RootCommit.flat s) f _ t).mp
      ⟨live,(RootCommit.batch_exact ..).mpr ⟨enabled,by simp,by simp,result⟩,legal,eq⟩
    exact ⟨raw.1,raw.2,by simpa [permits,List.all_eq_true] using And.intro takes makes⟩
  · rintro ⟨ready,result,go⟩
    obtain ⟨takes,makes⟩ := Bool.and_eq_true_iff.mp go
    obtain ⟨live,raw,legal,eq⟩ := (RootCommit.root_adequacy Y (RootCommit.flat s) f (RootCommit.flatOutput Y (RootCommit.flat s) f) t).mpr ⟨ready,result⟩
    obtain ⟨enabled,_,trivialMakes,end_⟩ := (RootCommit.batch_exact ..).mp raw
    exact ⟨live,List.all_eq_true.mp makes,(RootCommit.batch_exact ..).mpr
      ⟨enabled,List.all_eq_true.mp takes,trivialMakes,end_⟩,legal,eq⟩

theorem fires_iff (can : Permissions Tm O) (s t : State Tm O) :
    Fires (E:=E) (.roots Q) Y s t can ↔
      ∃ f : Firing O E Q s.frame, f.Admits Y s ∧ f.result Y s = t ∧ permits Y can f = true :=
  exists_congr fun f => selected_exact Y can s t f

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RootFiringAuthority

