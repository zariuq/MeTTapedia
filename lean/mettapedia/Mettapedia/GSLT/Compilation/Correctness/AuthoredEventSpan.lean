module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredSymbolMaps
public import Mettapedia.GSLT.Control.SelectedFiring
public import Mettapedia.GSLT.Core.FilteredEventSpan

/-!
# An exact comparison of occurrences under filtered growth

The observation names the endpoint representatives, the two conversion
levels, the position, the fresh openings there, and the actual tree
of rule and premise occurrences. It does not distinguish proofs of a
single equality at one level.

At a fixed stage one can check this data against the authored rules
or the emitted Transform calls. Both actions on proof trees respect
arbitrary maps of the source declarations. Consequently their colimits
agree on the entire fibre of events over each pair of terms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Structural

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.OSLF.MeTTaIL Syntax
open ReferenceStep (Witness StepValid)
open Mettapedia.GSLT.Control (FrameAction Focus Selected FramedAt)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Address)
open IndexedOperational (OperationalTheory EventSpan)
open ScopedContexts (policy fires)
open Mettapedia.GSLT.ProofRelevant (ExactTranslation)

structure Event where
  start : Pattern
  before : Pattern
  place : Address
  focus : Focus Witness
  after : Pattern
  finish : Pattern
  enter : Nat
  leave : Nat

namespace Event

variable {A B C : Stage} (f : A ⟶ B) (g : B ⟶ C)

def act (e : Event) : Event :=
  ⟨f.term e.start,f.term e.before,e.place,e.focus.map f.presentation.symbols f.proof,
    f.term e.after,f.term e.finish,e.enter,e.leave⟩

theorem act_id (A : Stage) (e : Event) : e.act (𝟙 A) = e := by
  obtain ⟨x,u,p,⟨xs,a,d,b⟩,v,y,i,j⟩ := e
  change Event.mk ((SymbolMap.identity A).term x) ((SymbolMap.identity A).term u) p
    ⟨xs,(SymbolMap.identity A).term a,(SymbolMap.identity A).proof d,(SymbolMap.identity A).term b⟩
    ((SymbolMap.identity A).term v) ((SymbolMap.identity A).term y) i j = _
  rw [SymbolMap.term_id,SymbolMap.term_id,SymbolMap.term_id,SymbolMap.proof_id,
    SymbolMap.term_id,SymbolMap.term_id,SymbolMap.term_id]

theorem act_comp (e : Event) : e.act (f ≫ g) = (e.act f).act g := by
  have t := f.term_comp g
  have w := f.proof_comp g
  change e.act (f.comp g) = _
  simp only [act,Focus.map,t,w]

def declared (A : Stage) (x : Pattern) (d : Witness) (y : Pattern) :=
  StepValid A.provider A.definition x d y (policy A.provider A.definition A.reading)

def source (A : Stage) (e : Event) :=
  (ReferenceStep.EquationClosure.level .schematic A.provider A.definition e.enter).r e.start e.before ∧
  Selected A.places (declared A) e.before e.place e.after e.focus ∧
  (ReferenceStep.EquationClosure.level .schematic A.provider A.definition e.leave).r e.after e.finish

def program (A : Stage) (e : Event) :=
  (ConditionalExecution.layer A.result.program e.enter).r e.start e.before ∧
  Selected A.places (fires A.reading A.select A.result.program) e.before e.place e.after e.focus ∧
  (ConditionalExecution.layer A.result.program e.leave).r e.after e.finish

theorem check_iff (A : Stage) (e : Event) : program A e ↔ source A e := by
  have queries : fires A.reading A.select A.result.program = declared A :=
    funext fun x => funext fun d => funext fun y =>
      propext (ScopedContexts.fires_iff A.provider A.definition A.reading A.select x d y)
  have conversion (n : Nat) :
      ConditionalExecution.layer A.result.program n =
        ReferenceStep.EquationClosure.level .schematic A.provider A.definition n :=
    ConditionalExecution.layer_eq A.provider A.definition .schematic n
  unfold program source
  rw [queries,conversion,conversion]

theorem carrySource (e : Event) (proof : source A e) : source B (e.act f) :=
  ⟨f.presentation.stratum _ proof.1,
    proof.2.1.transport f.frames f.proof (fun _ _ _ h => f.step h),
    f.presentation.stratum _ proof.2.2⟩

theorem carryProgram (e : Event) (proof : program A e) : program B (e.act f) := by
  let before := f.conversion (x := e.start) (y := e.before) ⟨e.enter,⟨proof.1⟩⟩
  let after := f.conversion (x := e.after) (y := e.finish) ⟨e.leave,⟨proof.2.2⟩⟩
  exact ⟨before.2.down,proof.2.1.transport f.frames f.proof (fun _ _ _ h => f.fires h),after.2.down⟩

theorem source_iff (A : Stage) (x y : Pattern) :
    (∃ e, source A e ∧ (e.start,e.finish) = (x,y)) ↔ A.source.Step x y := by
  constructor
  · rintro ⟨e,⟨first,main,last⟩,eq⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    refine ⟨⟨e.place,declared A⟩,e.before,e.after,⟨e.enter,first⟩,?_,⟨e.leave,last⟩⟩
    have mapped := (FrameAction.ident A.places).addressed
      (B := ContextualReduction.sourceRoot A.provider A.definition A.reading (declared A))
      (fun a b ⟨d,h⟩ => ⟨d,by simpa using h,by simpa [declared] using h⟩) main.erasure
    simpa using! mapped
  · rintro ⟨a,u,v,⟨i,first⟩,framed,⟨j,last⟩⟩
    have all : FramedAt A.places (Control.enabled (declared A)) u a.address v := by
      have mapped := (FrameAction.ident A.places).addressed
        (A := ContextualReduction.sourceRoot A.provider A.definition A.reading a.event)
        (B := Control.enabled (declared A)) (fun p q ⟨d,_,h⟩ => ⟨d,by simpa [declared] using h⟩) framed
      simpa using! mapped
    obtain ⟨p,selected⟩ := Selected.exists_iff.mpr all
    exact ⟨⟨x,u,a.address,p,v,y,i,j⟩,⟨first,selected,last⟩,rfl⟩

variable (valid : Stage → Event → Prop)
  (carried : ∀ {A B : Stage} (f : A ⟶ B) (e : Event), valid A e → valid B (e.act f))

include carried in
def family : Stage ⥤ Type where
  obj A := {e : Event // valid A e}
  map f := TypeCat.ofHom fun p => ⟨p.val.act f,carried f p.val p.property⟩
  map_id A := ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (act_id A p.val)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (act_comp f g p.val)

def written : EventSpan original where
  events := family source carrySource
  endpoints _ p := (p.val.start,p.val.finish)
  natural _ _ := rfl
  covers A x y := by
    refine Iff.trans ?_ (source_iff A x y)
    exact ⟨fun ⟨p,eq⟩ => ⟨_,p.property,eq⟩,fun ⟨e,h,eq⟩ => ⟨⟨e,h⟩,eq⟩⟩

def executed : EventSpan emitted where
  events := family program carryProgram
  endpoints _ p := (p.val.start,p.val.finish)
  natural _ _ := rfl
  covers A x y := by
    refine Iff.trans ?_ ((source_iff A x y).trans (A.fires_iff _ _).symm)
    exact ⟨fun ⟨p,eq⟩ => ⟨_,(check_iff _ _).mp p.property,eq⟩,
      fun ⟨e,h,eq⟩ => ⟨⟨e,(check_iff _ _).mpr h⟩,eq⟩⟩

def correspondence : written.events ≅ executed.events :=
  NatIso.ofComponents (fun A =>
    { hom := TypeCat.ofHom fun p => ⟨p.val,(check_iff A p.val).mpr p.property⟩
      inv := TypeCat.ofHom fun p => ⟨p.val,(check_iff A p.val).mp p.property⟩
      hom_inv_id := rfl
      inv_hom_id := rfl })
    (fun _ => rfl)

noncomputable def realized (X : IndDiagram Stage) :
    ExactTranslation (written.realized X) (executed.realized X) :=
  written.comparison executed natural correspondence (fun _ _ => rfl) X

#print axioms source_iff
#print axioms check_iff
#print axioms realized

end Event
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Structural
