module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NominalScheduleOpenings
public import Mettapedia.Logic.LP.ContextualGuardVariants

/-! # Resuming two nominal schedules with a new allocator choice
An earlier *total* permutation chose arbitrary values on unused names.
Keep just the correspondence on the reached source world's labels and
knowledge, plus the observations its caller elects to retain. The next
batch may extend that correspondence differently elsewhere. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NominalScheduleResumption
open Mettapedia.Logic.LP
open UnificationRenaming (rename)
open FiniteOpeningObservation (FO Event)
open NominalFiringRuns (Relative EnabledRun finish)
open NominalScheduleOpenings (Request History Earlier Fits actual alignOn)
open OneFrame (Terms)
variable {σ : LPSignature} [DecidableEq σ.vars] {O I : Type} [DecidableEq O] {P : Program (Terms (Term σ))}

omit [DecidableEq O] in
theorem rebase (p q : Equiv.Perm σ.vars) (s t : FiniteOpeningObservation.World σ O)
    (previous : Relative (Scope.permutation p) s t)
    (kept : ∀ x ∈ Scope.stateUnknowns s, q x = p x) : Relative (Scope.permutation q) s t := by
  have terms (term : Term σ) (hit : s.Mentions term) : rename q term = rename p term :=
    Subst.applyTerm_congr (fun x used => congrArg Term.var
      (kept x ((Scope.unknowns_iff_stateUnknowns s x).mp ⟨term,hit,used⟩)))
  have eq : Scope.renameStore (Scope.permutation q) s.knowledge = Scope.renameStore (Scope.permutation p) s.knowledge := by
    apply List.map_congr_left; intro pair member
    exact Prod.ext (terms _ (.inl (List.mem_map.mpr ⟨pair,member,rfl⟩)))
      (terms _ (.inr (.inl (List.mem_map.mpr ⟨pair,member,rfl⟩))))
  exact (show NominalFiringRuns.Same (Scope.renameState (Scope.permutation q) s) (Scope.renameState (Scope.permutation p) s)
      from ⟨List.Perm.of_eq eq,rfl,fun x live => terms _ (.inr (.inr ⟨x,live,rfl⟩))⟩).trans previous

variable [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
variable (events : I → Event σ O P)

/-- Supplying the names avoids requiring any particular enumeration of a
state's finite set. Missing coverage declines; extra supplied names are
additional observer commitments, not assumed unobservable. -/
def resume (from_ : FiniteOpeningObservation.World σ O) (p : Equiv.Perm σ.vars)
    (caller : Finset σ.vars) (retained : History σ) (names : List σ.vars) (rs : List (Request σ I)) :=
  if Scope.stateUnknowns from_ ⊆ names.toFinset then
    alignOn events caller (retained ++ names.map (fun x => (x,p x))) rs
  else none

theorem continued {l r : FiniteOpeningObservation.World σ O} {p : Equiv.Perm σ.vars} {caller old names rs ms}
    (prev : Relative (Scope.permutation p) l r) (ok : resume events l p caller old names rs = some ms) :
    let q := NameAlignment.perm ms
    NameAlignment.Fixes q caller ∧ Earlier q old ∧ Fits events q rs ∧
      (∀ x ∈ Scope.stateUnknowns l, q x=p x) ∧
      (EnabledRun l (NominalScheduleExchange.word events (rs.map Prod.fst)) ↔ EnabledRun r (actual events rs)) ∧
      (EnabledRun l (NominalScheduleExchange.word events (rs.map Prod.fst)) →
        Relative (Scope.permutation q) (finish l (NominalScheduleExchange.word events (rs.map Prod.fst)))
          (finish r (actual events rs))) := by
  unfold resume at ok; split at ok
  · rename_i covered
    obtain ⟨fixed,both,fits⟩ := NominalScheduleOpenings.observes_on events ok
    have old_ : Earlier (NameAlignment.perm ms) old := fun pair member => both pair (List.mem_append_left _ member)
    have kept (x) (hx : x ∈ Scope.stateUnknowns l) : NameAlignment.perm ms x = p x :=
      both (x,p x) (List.mem_append_right _ (List.mem_map.mpr ⟨x,List.mem_toFinset.mp (covered hx),rfl⟩))
    exact ⟨fixed,old_,fits,kept,NominalScheduleOpenings.actual_run events _ _ _ _ (rebase p _ l r prev kept) fits⟩
  · cases ok

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NominalScheduleResumption

