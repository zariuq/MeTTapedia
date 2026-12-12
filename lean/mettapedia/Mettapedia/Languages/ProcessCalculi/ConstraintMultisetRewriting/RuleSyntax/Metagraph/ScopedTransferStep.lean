module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferBatch
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ScopedPremiseAdmission

/-!
# Joint binder publication is an instance of the contextual Transform step

The standard frame action instantiates the old roots and knowledge in the
firing's extended frame. Typed paths, declared formals and binder contexts
are still native syntax there. One guarded occurrence step publishes all
the replacements, erased occurrences, fresh occurrences and tells.
The rule's ordered selection is retained; the finite effect's projection
checks the identities taken and made, not a reconstruction of their order.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransfers
namespace Step

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily (signature Observation Assignment instantiate)
open Mettapedia.OSLF.Binding.ScopedEncoding (Scope)
open Interface (Frames EffectCore)
open MeTTaCalculus.OccurrenceCommits (fire)
open Batch (Plan)

variable {S : Signature} {O : Type} {region : O → Scope S}

abbrev SignatureAt (frame : Frames.Frame S) := signature S frame.arity
abbrev RootsAt (region : O → Scope S) (frame : Frames.Frame S) :=
  ScopedOccurrences.Roots (S := SignatureAt frame) (fun o => region o)

structure State (S : Signature) (O : Type) (region : O → Scope S) where
  frame : Frames.Frame S
  knowledge : EquationStore (Observation S frame.arity)
  present : Finset O
  roots : RootsAt region frame
  reflects : ∀ o, o ∈ present ↔ (roots o).isSome

def State.extend (s : State S O region) {target : Frames.Frame S}
    (opening : Assignment s.frame.arity target.arity) : RootsAt region target :=
  fun o => (s.roots o).map (instantiate opening)

theorem State.extend_preserves_presence (s : State S O region) {target : Frames.Frame S}
    (opening : Assignment s.frame.arity target.arity) (o : O) :
    o ∈ s.present ↔ (s.extend opening o).isSome := by
  simp [State.reflects, extend]

structure Firing (s : State S O region) where
  target : Frames.Frame S
  opening : Assignment s.frame.arity target.arity
  selects : Selection O
  matching : EquationStore (Observation S target.arity)
  tells : EquationStore (Observation S target.arity)
  edits : Plan (S := SignatureAt target) (fun o => region o) (s.extend opening)
  products : RootsAt region target

abbrev Writer (S : Signature) (O : Type) (region : O → Scope S) :=
  {s : State S O region} → (f : Firing s) →
    (o : O) → Option (ScopedAddress.At (S := SignatureAt f.target) (region o)) → Bool

abbrev Guard (S : Signature) (O : Type) (region : O → Scope S) :=
  {s : State S O region} → (f : Firing s) →
    (b : Frames.Frame S) → Assignment f.target.arity b.arity → Prop

def Firing.information {s : State S O region} (f : Firing s) :
    EquationStore (Observation S f.target.arity) :=
  (Frames.contextual S).applyStore f.opening s.knowledge ++ f.matching ++ f.tells

theorem Firing.transported {s : State S O region} (f : Firing s) (e : Equation (Observation S s.frame.arity))
    (mem : e ∈ s.knowledge) :
    ((Frames.contextual S).act f.opening e.1, (Frames.contextual S).act f.opening e.2) ∈ f.information := by
  unfold information Frames.applyStore
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem mem))

variable [DecidableEq O] [DecidableEq S.Srt]

def Firing.Prepared (writer : Writer S O region) {s : State S O region} (f : Firing s) : Prop :=
  f.selects.taken.toFinset = f.edits.commit.taken ∧
    f.selects.made.toFinset = f.edits.commit.made ∧
    f.edits.publish? (writer f) = some f.products

theorem Firing.prepared_projection {writer : Writer S O region} {s : State S O region} {f : Firing s}
    (chosen : f.Prepared writer) (o : O) :
    o ∈ fire s.present (f.selects.commit (T := Unit)) ↔ (f.products o).isSome := by
  obtain ⟨taken, made, issued⟩ := chosen
  have effect := Plan.present_result issued s.present (s.extend_preserves_presence f.opening) o
  simpa only [Selection.commit, fire, taken, made] using effect

/-- No world store is rebuilt from the rule or from its retained premises.
The published products are the ones checked against the actual cut. -/
def effect (writer : Writer S O region) :
    EffectCore (Frames.contextual S) O (State S O region) Firing where
  frame s := s.frame
  knowledge s := s.knowledge
  present s := s.present
  selection f := f.selects
  target f := f.target
  extension f := f.opening
  information f := f.information
  Shapes f := f.Prepared writer
  information_refines {s} f {later} σ solved :=
    Frames.models_of_transport (Frames.contextual S) (a := s.frame) (m := f.target) (b := later)
      s.knowledge f.information f.opening f.transported σ solved
  preparedResult {s} f p :=
    ⟨f.target, f.information, fire s.present (f.selects.commit (T := Unit)),
      f.products, Firing.prepared_projection p.1⟩
  present_preparedResult _ _ := rfl
  preparedSettle f _ := (Frames.contextual S).id f.target
  result_refines {_} f _ {later} σ solved := by
    change (Frames.contextual S).Models σ f.information at solved
    apply (Frames.models_applyStore (X := Frames.contextual S) (a := f.target)
      (b := f.target) (c := later) ((Frames.contextual S).id f.target) σ f.information).mp
    rwa [(Frames.contextual S).applyStore_id]

abbrev instanceStep (writer : Writer S O region) (guard : Guard S O region) :
    Interface.Step (Frames.contextual S) O (State S O region) Firing :=
  Interface.Step.guarded (effect writer) (fun f b σ => guard f b σ)

theorem admission_exact (writer : Writer S O region) (guard : Guard S O region)
    {s : State S O region} (f : Firing s) :
    (instanceStep writer guard).Admits f ↔
      f.Prepared writer ∧
      MeTTaCalculus.OccurrenceCommits.Enabled (fun _ => ()) s.present (f.selects.commit (T := Unit)) ∧
      (Frames.contextual S).Solvable f.information ∧ (Frames.contextual S).Entails f.information (guard f) :=
  (instanceStep writer guard).admits_iff f

theorem roots_are_exact_products (writer : Writer S O region) (guard : Guard S O region)
    {s : State S O region} (f : Firing s) (allowed : (instanceStep writer guard).Admits f) :
    ((instanceStep writer guard).result f allowed).roots = f.products := rfl

theorem published_knowledge (writer : Writer S O region) (guard : Guard S O region)
    {s : State S O region} (f : Firing s) (allowed : (instanceStep writer guard).Admits f) :
    ((instanceStep writer guard).result f allowed).knowledge = f.information := rfl

section Retained

open Interface.ScopedPremiseContinuation (Judgments OpenScopes Ticket run)

universe c j u v k w
variable {Family : Judgments.{c, j, u}} [DecidableEq Family.Context]
  {K : Type k} {V : Type w} {Witness : {s : State S O region} → Firing s → Type v}
  (writer : Writer S O region) (guard : Guard S O region)
  (scopes : State S O region → OpenScopes Family.Context)
  (observe : State S O region → K → V)
  (tickets : ∀ {s : State S O region}, (f : Firing s) → Ticket Family K V (Witness f))

abbrev withPremises : Interface.Step (Frames.contextual S) O (State S O region) Firing :=
  Interface.ScopedPremiseContinuation.OnStep.restrict (instanceStep writer guard) scopes observe tickets

/-- At the live cut one law accounts for boundary authority, the selected
occurrences, solvability and every-model asks, and the same premise
witness. None of these conditions is silently inherited from the earlier
pause. -/
theorem live_admission_exact {s : State S O region} (f : Firing s) :
    (withPremises writer guard scopes observe tickets).Admits f ↔
      f.Prepared writer ∧
      MeTTaCalculus.OccurrenceCommits.Enabled (fun _ => ()) s.present (f.selects.commit (T := Unit)) ∧
      (Frames.contextual S).Solvable f.information ∧ (Frames.contextual S).Entails f.information (guard f) ∧
      Mettapedia.Machines.ReadOnlyQuery.Agrees (observe s) (tickets f).receipt.reads ∧
      run (scopes s) ((tickets f).receipt.spent + (tickets f).fuel)
        (Mettapedia.Machines.ReadOnlyQuery.run (observe s) (tickets f).query).answer =
          .finished (tickets f).witness := by
  rw [Interface.ScopedPremiseContinuation.OnStep.admits_exact, admission_exact, and_assoc, and_assoc, and_assoc]

theorem live_publication {s : State S O region} (f : Firing s)
    (admitted : (withPremises writer guard scopes observe tickets).Admits f) :
    ((withPremises writer guard scopes observe tickets).result f admitted).roots = f.products ∧
      ((withPremises writer guard scopes observe tickets).result f admitted).knowledge = f.information :=
  ⟨rfl, rfl⟩

end Retained
end Step
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransfers
