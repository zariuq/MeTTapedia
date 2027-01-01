module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TheoremFile
public import Mettapedia.Logic.TierZero.Adequacy.EliminationInversion
public import Mettapedia.Languages.Lean.Spec.SourceAdmissionControls

/-!
# One theorem with two proposed witnesses

The proposition is true. Both declarations are readable and have
identical names, universe parameters and statements. The identity function
proves it. A sort can be a well-typed expression without
being a proof of any proposition.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TheoremProposals.Controls

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open TypeGeneration
open EliminationInversion (empty_regular emptyInversion empty_product_domain)

def prop := Expr.sort .zero
def statement := Expr.forallE prop (.forallE (.bvar 0) (.bvar 1))
def witness := Expr.lam prop (.lam (.bvar 0) (.bvar 0))

def article (v : _root_.Lean.Expr) : _root_.Lean.TheoremVal where
  name := `identity
  levelParams := []
  type := .forallE `p (.sort .zero) (.forallE `a (.bvar 0) (.bvar 1) .default) .implicit
  value := v

def original : _root_.Lean.Expr :=
  .lam `A (.sort .zero) (.lam `x (.bvar 0) (.bvar 0) .default) .implicit

def altered := article (.sort .zero)
def names (_ : _root_.Lean.Name) : Prop := False

theorem laws : ShapeLaws .empty 0 .safe names :=
  ShapeLaws.inactive empty_regular (emptyInversion 0 names)
    (fun ⦃_ _ _ _ _⦄ seen path => empty_product_domain seen path)

theorem read_both :
    Source.Reading (.thmDecl (article original)) (.thmDecl `identity 0 statement witness) ∧
    Source.Reading (.thmDecl altered) (.thmDecl `identity 0 statement prop) :=
  ⟨Source.read_iff.mp rfl,Source.read_iff.mp rfl⟩

theorem accepted :
    Source.submit false Theory.empty.guard Source.Controls.policy Theory.empty.visible [] [] 24
      (.thmDecl (article original)) = .admitted (.thmDecl `identity 0 statement witness) :=
  Source.Controls.identity_checked

theorem proven :
    Proposition .empty 0 .safe [] statement ∧
      Revision.Derives .empty 0 .safe [] witness witness statement :=
  (questions ..).mp (submitted (d := article original) (A := statement) (v := witness)
    (t := .empty) (eqL := []) empty_regular.generation (fun _ no => nomatch no) rfl rfl accepted)

theorem typed_sort :
    Revision.Derives .empty 0 .safe [] prop prop (.sort (.succ .zero)) :=
  .sortDF trivial trivial rfl

theorem no_proof : ¬ ProvesSome .empty 0 .safe [] prop :=
  sort_excluded empty_regular.generation .initial laws.inversion laws.levels .zero

theorem no_admission (policy : AxiomPolicy) (fuel : Nat) (D : Check.Decl) :
    ¬ Source.submit false Theory.empty.guard policy Theory.empty.visible [] [] fuel
        (.thmDecl altered) = .admitted D :=
  excluded (d := altered) (A := statement) (v := prop) (t := .empty) (eqL := [])
    empty_regular.generation (fun _ no => nomatch no) rfl rfl no_proof

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TheoremProposals.Controls
