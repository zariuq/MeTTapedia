module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicMarkers
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NoRecordRows

/-!
# The arguments behind an observed record header

Recover the complete list of supplied parameters before inspecting
the row table. An inductive declaration with an explicit feature
policy cannot supply the earlier revision's inferred permission.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.Lean
open FamilyFormation.WrittenOut (T)
open UnseenValues (head level)
open Files (Names)
open QuotientMembers (member)
open Spec

open Spec.Revision
open Spec.Revision.Layout (Request)
open Elimination (block)
open UnseenValues (expr const)
open SelectedSpine (TermAt)
open CodedDerivations (Places)

namespace RecordOrigins

noncomputable section

variable {N : Type} {Γ Δ : List (Ty H Empty)} {d : InductDecl} {j : Nat}
    {mark : Nat → Option Bool} {b : T (Names N) Γ block} {r : Request} {M : Places N}

open GuardedPremises (Facts)
open Articles (Judged)
open DeclarationOrder (Library)
open Files (Issued)
open Ordinary (From)
open ContextualAssumptions (Locals)
open ContainerInstance (Consumes)
open ConstructorLookup (first pos seqTy eta marker ctor)
open CodedDerivations

variable {xs : List (TermAt N Δ)} {h : T (Names N) Δ head} {p : T (Names N) (head :: Δ) expr}
    {rest : T (Names N) Δ block} {cs z : T (Names N) Δ seqTy} {k : T (Names N) Δ pos}
    {w : T (Names N) Δ eta} {v : TermAt N Δ} {hs : Facts Judged (Names N) Δ} {old : Library N}

open ReadbackOrigins (Path)
open InductiveAdmission (declaration)
open ProjectionInputs (earlier)
open ReadbackRecords (Head)
open EquationPermission (elimination)
open ContainerInstance (applyArgs underHead)
open QuotientMembers (member constructorOf)
open JudgmentsWithProofs (exists_interpretation)
open DeclaredFeatures (recTy)
open CodedDerivations

variable {l : T (Names N) Δ level} {mode : T (Names N) Δ elimination} {s a : TermAt N Δ}
    {c : T (Names N) Δ Articles.name} {guard : Option (T (Names N) Δ level)}

inductive Applied (old : Library N) : Introductions.Predicate (Names N) where
  | source {Ω : List (Ty H Empty)} {facts : Facts Judged (Names N) Ω}
      {s h k p b l mode mark initial} (xs : List (TermAt N Ω)) :
      s = applyArgs (const (member h k)) xs → p = underHead xs →
      Path old facts h (declaration l mode mark initial) → Consumes initial xs b →
      Applied old ⟨Ω,facts,ContainerInstance.ask s h k p b⟩

theorem arguments (locals : Locals hs)
    (seen : From (Issued old) ⟨Δ,hs,ContainerInstance.ask s h k p rest⟩) :
    ∃ xs l mode mark initial, s = applyArgs (const (member h k)) xs ∧ p = underHead xs ∧
      Path old hs h (declaration l mode mark initial) ∧ Consumes initial xs rest := by
  have found := ContainerInstance.introductions.induct
    (by rintro _ ⟨_,_,rfl⟩; nofun) (fun q => Locals q.hypotheses → Applied old q) (by
      intro q step quiet _ localFacts
      cases step with
      | start _ line => exact .source [] rfl rfl (DeclarationOrigins.parent localFacts line.1 (by nofun)) rfl
      | next x prior =>
        cases prior.2 quiet rfl localFacts with
        | source xs eq label root consumed =>
          refine .source (xs ++ [x]) ?_ ?_ root ((ContainerInstance.last ..).mpr ⟨_,_,consumed,rfl⟩)
          · rw [ContainerInstance.applied_last,eq]
          · rw [ContainerInstance.head_last,label])
    seen (by intro j mem; cases locals _ mem <;> nofun) rfl locals
  cases found with
  | source xs term params page supplied => exact ⟨xs,_,_,_,_,term,params,page,supplied⟩

def Declared (old : Library N) (hs : Facts Judged (Names N) Δ) :=
  ∀ ⦃h l e r b⦄, Path old hs h (declaration l e r b) →
    ∃ d ty f, Features.Permitted d ty f ∧ e = EquationPermission.policy .v438 f

theorem revised (M : Places N) (locals : Locals hs) (current : Declared old hs)
    {mark : T (Names N) Δ recTy} (issued : Path old hs h (declaration l mode mark rest)) :
    ¬ From (Issued old) ⟨Δ,hs,EliminationTags.ask .earlier mode⟩ := by
  obtain ⟨d,ty,f,ok,rfl⟩ := current issued
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have lines : ∀ j, Issued old j → Isolation.apart EliminationTags.chosen j := by
    rintro _ ⟨_,_,rfl⟩
    rfl
  have localFacts : ∀ j ∈ hs, Isolation.apart EliminationTags.chosen j := by
    intro j h
    cases locals _ h <;> rfl
  intro seen
  exact (EliminationTags.declared_iff noParameters M C lines localFacts ok .earlier).mp
    ((Ordinary.from_iff C _).mp seen)

theorem no_earlier (M : Places N) (locals : Locals hs) (current : Declared old hs) :
    ¬ From (Issued old) ⟨Δ,hs,earlier s c k a v l⟩ := by
  intro seen
  exact RecordSteps.inferred_steps.induct (by rintro _ ⟨_,_,rfl⟩; nofun)
    (fun q => Locals q.hypotheses → Declared old q.hypotheses → False) (by
      intro q step quiet _ facts actual
      cases step with
      | fromBlock _ _ _ _ _ _ _ _ _ _ _ _ _ _ line past _ _ _ =>
        exact revised M facts actual (DeclarationOrigins.parent facts line.1 (by nofun)) past.1
      | index _ _ _ _ _ _ _ prior => exact prior.2 quiet rfl facts actual)
    seen (by intro j mem; cases locals _ mem <;> nofun) rfl locals current

theorem header (M : Places N) (locals : Locals hs) (current : Declared old hs)
    (seen : Head old hs s c k a v guard) :
    guard = none ∧
      ∃ h l e r initial xs b cs w z,
        Path old hs h (declaration l e r initial) ∧ Consumes initial xs b ∧
        s = applyArgs (const (member h k)) xs ∧
        a = applyArgs (const (constructorOf (member h k) first)) xs ∧
        From (Issued old) ⟨Δ,hs,RecordSources.named h c⟩ ∧
        RecordOpening.Opens h (underHead xs) first b cs ∧
        From (Issued old) ⟨Δ,hs,ConstructorLookup.after k cs (marker w (ctor v z))⟩ := by
  cases seen with
  | inferred older => exact (no_earlier M locals current older).elim
  | declared written =>
    cases (RecordSteps.view_steps.recover (by rintro _ ⟨_,_,rfl⟩; nofun)
      (by intro j mem; cases locals _ mem <;> nofun) rfl).mp written with
    | bounded _ _ _ _ _ _ older _ => exact (no_earlier M locals current older).elim
    | explicit _ _ _ _ _ _ _ _ _ _ inst name table selected =>
      obtain ⟨xs,_,_,_,_,term,rfl,origin,applied⟩ := arguments locals inst
      exact ⟨rfl,_,_,_,_,_,xs,_,_,_,_,origin,applied,term,ContainerInstance.specializes _ _,name,
        (MemberBounds.table locals).mp table,selected⟩

end
end RecordOrigins
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
