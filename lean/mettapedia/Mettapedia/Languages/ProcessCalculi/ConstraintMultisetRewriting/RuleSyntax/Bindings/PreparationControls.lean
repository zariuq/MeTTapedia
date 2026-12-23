module

public import Mettapedia.Logic.LP.TermEquality

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Preparation
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.ConsultTrials

/-!
# Single-cut reuse, current ranking, and inconsistent tells

The first computation uses a dormant referral. A change to that expert
has no effect on the original proposal and can still defeat it in a
larger comparison. The second computation puts a proposed numeral into
the equation store. The resource edit stays legal even when the numeral
contradicts the row that was read.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Preparation.Controls

open Worlds.Packages (extend)
open LocalProgram (execute consistent Event)
open Examples (X Tm c)

section Experts
open Consult (Row)
open Consult.Decisions (D A)
open Consult.Trials (before after initial surviving joint own_queue lost_priority)

def saved : Locality.Choice (extend X Row) (consistent (extend X Row)) (D X) before :=
  ⟨initial,own_queue.1.1⟩

theorem still_valid :
    check (extend X Row) (consistent (extend X Row)) (D X) before saved
      after.present after.label = true ∧
    joint.allows initial ∧ ¬ joint.allows surviving := by
  refine ⟨(check_iff ..).mpr ?_,lost_priority.2.2⟩
  exact ⟨⟨surviving,own_queue.2.2.1⟩,rfl,rfl,rfl,rfl⟩

theorem consumed :
    check (extend X Row) (consistent (extend X Row)) (D X) before saved
      {1,2} before.label = false := by decide +kernel

theorem destination_occupied :
    check (extend X Row) (consistent (extend X Row)) (D X) before saved
      {0,1,2,3} before.label = false := by decide +kernel

end Experts

abbrev Hom := fun _ _ : PUnit => Mettapedia.Logic.LP.Subst RuleSyntax.Controls.atoms

inductive Number (a : PUnit) : Type → Type → Type 1
  | numeral : Number a ℕ (Tm a)

def world : Snapshot Tm ℕ ℕ := ⟨PUnit.unit,[],{0},fun _ => c 1⟩

def tell (a : PUnit) (old fresh : Tm a) : Change Tm Hom ℕ ℕ a :=
  ⟨a,X.id a,⟨[],[0],[]⟩,[((old,fresh),1)],[],[]⟩

def system : LocalProgram.System Number Tm Hom ℕ ℕ where
  Site _ := Unit
  Input _ := ℕ
  prior _ _ := 1
  service _ := fun op => match op with
    | .numeral => fun n x => x = c n
  code a _ n :=
    Adaptive.ask .slot 0 fun read =>
      Adaptive.ask (.call .numeral) n fun fresh =>
        Adaptive.done (tell a (read.getD (c 0)) fresh)

def proposed (n : ℕ) : Event system world := by
  let p := tell world.frame (c 1) (c n)
  let log : Adaptive.History (LocalProgram.Questions Tm ℕ ℕ Number world.frame) :=
    [Adaptive.entry .slot 0 (some (c 1)),Adaptive.entry (.call .numeral) n (c n)]
  refine ⟨(),n,log,p,?_⟩
  unfold LocalProgram.issued
  simp only [system,Adaptive.asks]
  exact ⟨some (c 1),[Adaptive.entry (.call .numeral) n (c n)],rfl,rfl,
    c n,[],rfl,rfl,.done _,fun _ h => nomatch h⟩

theorem resource_ok (n : ℕ) : (proposed n).change.Legal world := by
  change (tell world.frame (c 1) (c n)).Legal world
  refine ⟨List.nodup_nil,List.nodup_nil,rfl,?_,?_,?_,?_,fun _ h => nomatch h⟩ <;>
    simp [Change.commit,Selection.commit,world,tell]

theorem accepts_iff (n : ℕ) :
    (execute X (consistent X) system).allows (proposed n) ↔ n = 1 := by
  constructor
  · rintro ⟨_,b,σ,model⟩
    have same : c 1 = c n := model (c 1,c n) (List.mem_singleton_self _)
    exact (Mettapedia.Logic.LP.Term.const.inj same).symm
  · rintro rfl
    refine ⟨resource_ok 1,PUnit.unit,X.id PUnit.unit,?_⟩
    intro e mem
    change e ∈ [(c 1,c 1)] at mem
    obtain rfl := List.mem_singleton.mp mem
    rfl

theorem refuses_contradiction : ¬ (execute X (consistent X) system).allows (proposed 2) :=
  fun h => (by decide : (2 : ℕ) ≠ 1) ((accepts_iff 2).mp h)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Preparation.Controls
