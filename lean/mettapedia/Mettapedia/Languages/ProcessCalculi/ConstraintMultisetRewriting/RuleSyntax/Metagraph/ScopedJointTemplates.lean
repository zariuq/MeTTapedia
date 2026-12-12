module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedJointCertificate

/-! # Open constraint templates with the same assignment as the data firing
The matched local denotes the captured body. Other locals denote their
own scoped unknowns and explicit caller captures stay shared. Apply this
assignment to both signs of the theory and to guard operands at the
declared cut; do not freshly rename an already captured body. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Activations.Template
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open ContextualResidual (mapProblem)
open ScopedOpening (Ext Body)
open ScopedOpening.Activation (decl)
open ScopedOpening.Export (action opening)
variable {S : Signature} {L C : Type} {locals : L → MetaArity S} {captures : C → MetaArity S}
local notation "D" => decl locals captures
local notation "T" => ContextualFreshening.declarations locals captures
variable [DecidableEq L] [DecidableEq C]

def binding (k : L) (n : Nat) (body : Body D (locals k)) : Assignment T D :=
  Function.update (ContextualFreshening.assignment locals captures n) (.inl k) body

set_option backward.isDefEq.respectTransparency false in
theorem binding_action (π : Equiv.Perm Nat) (k : L) (n : Nat) (b : Body D (locals k)) :
    Assignment.compose (action π) (binding k n b) = binding k (π n) (instantiate (action π) b) := by
  funext x; by_cases eq : x=Sum.inl k
  · subst x; simp [binding,Assignment.compose]
  · simp only [Assignment.compose,binding,Function.update_of_ne eq,opening]

def emit (k : L) (n : Nat) (b : Body D (locals k)) (q : Query T) : Query D :=
  (instantiateObservation (binding k n b) q.1,instantiateObservation (binding k n b) q.2)
def batch (k : L) (n : Nat) (b : Body D (locals k)) (f : Facts T) : Facts D :=
  ⟨f.equal.map (emit k n b),f.apart.map (emit k n b)⟩
def packet (k : L) (n : Nat) (b : Body D (locals k)) (q : Cut.Request T) : Cut.Request D :=
  ⟨batch k n b q.matching,batch k n b q.tells,q.timing,q.guards.map (fun g => (g.1,emit k n b g.2))⟩

theorem emit_action (π : Equiv.Perm Nat) (k : L) (n : Nat) (b : Body D (locals k)) (q : Query T) :
    renameQuery π (emit k n b q) = emit k (π n) (instantiate (action π) b) q := by
  simp only [emit,renameQuery,instantiateObservation_comp,binding_action]

theorem batch_action (π : Equiv.Perm Nat) (k : L) (n : Nat) (b : Body D (locals k)) (f : Facts T) :
    renameFacts π (batch k n b f) = batch k (π n) (instantiate (action π) b) f := by
  have move (qs : ContextualResidual.Problem T) :
      mapProblem (action π) (qs.map (emit k n b)) = qs.map (emit k (π n) (instantiate (action π) b)) := by
    change (qs.map (emit k n b)).map (renameQuery π) = _
    simp only [List.map_map]; apply List.map_congr_left; intro q _; exact emit_action π k n b q
  exact congrArg₂ Facts.mk (move _) (move _)

theorem packet_action (π : Equiv.Perm Nat) (k : L) (n : Nat) (b : Body D (locals k)) (q : Cut.Request T) :
    Renaming.request π (packet k n b q) = packet k (π n) (instantiate (action π) b) q := by
  simp only [Renaming.request,packet,batch_action,List.map_map,Function.comp_def,emit_action]

open ScopedTransfers.Live (Q Key)
variable {O : Type}

def fromPart (port : Key (Ext S D) O) (f : Observation S D → Cut.Request D) : Q (Ext S D) O (Option (Cut.Request D)) :=
  .read port (fun v => .pure (v.map (f ∘ Publication.asObservation)))

omit [DecidableEq L] [DecidableEq C] in
theorem part_action (π : Equiv.Perm Nat) (port : Key (Ext S D) O) (f g : Observation S D → Cut.Request D)
    (law : ∀ o, g (instantiateObservation (action π) o)=Renaming.request π (f o)) :
    fromPart port g = Mettapedia.Machines.ReadOnlyQuery.map (Option.map (Renaming.request π))
      (ScopedOpening.Export.query π (fromPart port f)) := by
  unfold fromPart Mettapedia.Machines.ReadOnlyQuery.map
  simp only [ScopedOpening.Export.query,Mettapedia.Machines.ReadOnlyQuery.bind]
  congr 1; funext v
  cases v with
  | none => rfl
  | some t =>
    rcases t with ⟨⟨Γ,s⟩,x⟩
    have lifted : instantiateObservation (action π) (observe (instantiate (action π.symm) x))=observe x :=
      congrArg observe (ScopedOpening.Export.inverse π.symm x)
    exact congrArg (fun q => Mettapedia.Machines.ReadOnlyQuery.Program.pure (some q))
      ((congrArg g lifted).symm.trans (law _))

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Activations.Template
