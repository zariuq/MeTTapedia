module

public import Mettapedia.OSLF.Syntax.ScopedMultiPosition

/-!
# A family of contextual firings

The local judgment can retain evidence in Type. Its endpoints are terms in
the actual telescope of the selected occurrence. The operational reading
selects one cut of the entry term; the independent judgment uses unchanged
subtrees, a local firing, and congruence in all the declared arguments.
The equivalence is for this simultaneous contextual action. It neither
licenses sequential exchange of effects nor treats an empty cut as a
nonempty firing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ContextualFiringFamily

open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ScopedMultiPosition
open Mettapedia.OSLF.Binding.ScopedEncoding (argumentsAt assembleArguments)

universe u

variable {S : Signature} {Γ : Ctx S} {s : S.Srt}

/-- Local evidence, not a quotation of a runtime instruction. -/
abbrev Local (S : Signature) :=
  {Γ : Ctx S} → {s : S.Srt} → Term S Γ s → Term S Γ s → Type u

structure Selected (R : Local.{u} S) (t : Term S Γ s) where
  cut : Cut S t
  outputs : cut.Values Γ
  evidence : (p : Site S cut) → R p.entry (outputs p)

def Selected.result {R : Local.{u} S} {t : Term S Γ s} (selected : Selected R t) :
    Term S Γ s :=
  selected.cut.fill selected.outputs

theorem Selected.reads_entry {R : Local.{u} S} {t : Term S Γ s} (selected : Selected R t)
    (p : Site S selected.cut) :
    Cut.atPath? t p.path = some ⟨(p.contextAt Γ, p.sortAt), p.entry⟩ :=
  Cut.entry_at p

theorem Selected.reads_result {R : Local.{u} S} {t : Term S Γ s} (selected : Selected R t)
    (p : Site S selected.cut) :
    Cut.atPath? selected.result p.path =
      some ⟨(p.contextAt Γ, p.sortAt), selected.outputs p⟩ :=
  Cut.fill_at selected.cut selected.outputs p

/-- A congruence judgment over the existing Term and Args. It does not
mention addresses, cuts, or rebuilding. -/
inductive Derivation {S : Signature} (R : Local.{u} S) :
    {Γ : Ctx S} → {s : S.Srt} → Term S Γ s → Term S Γ s → Type u where
  | keep {Γ : Ctx S} {s : S.Srt} (term : Term S Γ s) :
      @Derivation S (@R) Γ s term term
  | fire {Γ : Ctx S} {s : S.Srt} {before after : Term S Γ s} (step : R before after) :
      @Derivation S (@R) Γ s before after
  | arguments {Γ : Ctx S} {s : S.Srt} (op : S.Op s)
      (before after : Args S (S.arity op) Γ)
      (steps : (i : Fin (S.arity op).length) →
        @Derivation S (@R) _ _ (argumentsAt before i) (argumentsAt after i)) :
      @Derivation S (@R) Γ s (.op op before) (.op op after)

variable {R : Local.{u} S}

def derive : {Γ : Ctx S} → {s : S.Srt} → {t : Term S Γ s} →
    (cut : Cut S t) → (v : cut.Values Γ) → ((p : Site S cut) → R p.entry (v p)) →
      Derivation R t (cut.fill v)
  | _, _, _, .keep t, _, _ => .keep t
  | _, _, _, .site t, _, evidence => .fire (evidence (.here t))
  | Γ, _, _, .branch op args cs, v, evidence =>
      let output := assembleArguments Γ (S.arity op)
        (fun i => Cut.fill (cs i) (fun p => v (.child i p)))
      .arguments op args output (fun i => by
        change Derivation R (argumentsAt args i)
          (argumentsAt (assembleArguments Γ (S.arity op)
            (fun j => (cs j).fill (fun p => v (.child j p)))) i)
        rw [ScopedEncoding.argumentsAt_assemble]
        exact derive (cs i) (fun p => v (.child i p)) (fun p => evidence (.child i p)))
termination_by structural _ _ _ cut _ _ => cut

/-- Construct the cut and all its actual local evidence from a derivation.
In particular there is no search for new witnesses after selection. -/
def select : {Γ : Ctx S} → {s : S.Srt} → {before after : Term S Γ s} →
    Derivation R before after → {selected : Selected R before // selected.result = after}
  | _, _, _, _, .keep t => ⟨⟨.keep t, (fun p => nomatch p), (fun p => nomatch p)⟩, rfl⟩
  | _, _, before, after, .fire step =>
      let output : (Cut.site before).Values _ := fun p => by cases p; exact after
      ⟨⟨.site before, output, fun p => by
          cases p
          change R before after
          exact step⟩, rfl⟩
  | Γ, _, _, _, .arguments op before after steps =>
      let children := fun i => select (steps i)
      let cut := Cut.branch op before (fun i => (children i).1.cut)
      let output : cut.Values Γ := fun p => by
        change Site S (Cut.branch op before _) at p
        cases p with
        | child i q => exact (children i).1.outputs q
      ⟨⟨cut, output, fun p => by
          change Site S (Cut.branch op before _) at p
          cases p with
          | child i q => exact (children i).1.evidence q⟩, by
        change Term.op op (assembleArguments Γ (S.arity op)
          (fun i => (children i).1.result)) = Term.op op after
        apply congrArg (Term.op op)
        calc
          _ = assembleArguments Γ (S.arity op) (argumentsAt after) := by
            apply congrArg (assembleArguments Γ (S.arity op))
            funext i
            exact (children i).2
          _ = after := ScopedEncoding.assemble_argumentsAt after⟩
termination_by structural _ _ _ _ step => step

/-- The native form of a simultaneous binder step: ordered constructor
congruence of local judgments is exactly one selection and publication
from the entry term. The equivalence preserves the local evidence in both
constructions. -/
theorem exact {before after : Term S Γ s} :
    Nonempty (Derivation R before after) ↔
      Nonempty {selected : Selected R before // selected.result = after} := by
  constructor
  · intro ⟨derivation⟩
    exact ⟨select derivation⟩
  · intro ⟨selected, reads⟩
    exact ⟨reads ▸ derive selected.cut selected.outputs selected.evidence⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ContextualFiringFamily
