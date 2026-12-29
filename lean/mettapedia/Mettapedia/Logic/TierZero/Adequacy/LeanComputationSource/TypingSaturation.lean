module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingTransfer

/-!
# Saturation at a sort

An application of a symbol with a declared telescope ending at a
sort cannot itself inhabit a sort until the telescope is exhausted.
The proof also rules out extra arguments. It uses generation at the
actual application, so it applies to local family variables as well
as to defined constants.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open ReadbackTerms (Entered)
open Lean4Lean (VLevel)
open _root_.Lean (Name DefinitionSafety)

namespace TypeGeneration

open InertShapeInversion (InertCtx)
open NatWeakHead (TypePath)
open EliminationInversion (toSpecPath)

def SortsApart (t : Theory) (U : Nat) :=
  ∀ {Γ l A B}, InertCtx t U Γ → ¬ TypePath t U .safe Γ (.sort l) (.forallE A B)

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl} {terms : List Expr}
    {P : Name → Prop} {x f B T : Expr} {ds xs : List Expr} {l u : VLevel}

theorem Generation.first_domain (ok : Generation t s) (ctx : Entered .introduced U P t s Γ)
    (typed : Revision.Derives t U s Γ (f.appN (x :: xs)) (f.appN (x :: xs)) T) :
    ∃ a b, Revision.Derives t U s Γ f f (.forallE a b) := by
  induction xs generalizing f x T with
  | nil =>
    obtain ⟨_,_,fn,_⟩ := ok.application ctx typed
    exact ⟨_,_,fn⟩
  | cons y ys ih =>
    obtain ⟨_,_,first⟩ := ih (f := .app f x) (x := y) typed
    obtain ⟨_,_,fn,_⟩ := ok.application ctx first
    exact ⟨_,_,fn⟩

theorem Principal.saturated (ok : Generation t .safe)
    (ctx : Entered .introduced U P t .safe Γ) (sp : Splits t U .safe Γ)
    (apart : SortsApart t U)
    (p : Principal t U .safe Γ f (.forallTel ds (.sort l)))
    (typed : Revision.Derives t U .safe Γ (f.appN xs) (f.appN xs) (.sort u)) :
    xs.length = ds.length := by
  induction xs generalizing ds f with
  | nil =>
    cases ds with
    | nil => rfl
    | cons a ds =>
      rw [Expr.forallTel_cons] at p
      exact (apart (UniverseObservation.entered ok ctx) (toSpecPath (p typed).symm)).elim
  | cons x xs ih =>
    cases ds with
    | nil =>
      obtain ⟨_,_,fn⟩ := ok.first_domain ctx typed
      exact (apart (UniverseObservation.entered ok ctx) (toSpecPath (p fn))).elim
    | cons a ds =>
      rw [Expr.forallTel_cons] at p
      have more := p.apply ok ctx sp x
      rw [Revision.inst_domains] at more
      have size := ih (f := .app f x) (ds := Expr.instTel x 0 ds) more typed
      rw [Expr.length_instTel] at size
      exact congrArg Nat.succ size

theorem Generation.under_telescope (ok : Generation t s)
    (ctx : Entered .introduced U P t s (terms.map LocalDecl.cdecl))
    (typed : Revision.familyJ t s U terms (.forallTel ds B) (.forallTel ds B) (.sort u)) :
    Entered .introduced U P t s ((ds.reverse ++ terms).map LocalDecl.cdecl) ∧
      ∃ v, Revision.familyJ t s U (ds.reverse ++ terms) B B (.sort v) := by
  induction ds generalizing terms u with
  | nil => exact ⟨ctx,u,typed⟩
  | cons a ds ih =>
    rw [Expr.forallTel_cons] at typed
    obtain ⟨_,shape,_⟩ := (ok.recover ctx typed).1
    cases shape with
    | product domain body =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      exact ih (terms := a :: terms) (.formed ctx domain) body

end TypeGeneration
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
