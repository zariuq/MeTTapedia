module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LambdaDomainControls
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NamedArticle

/-!
# An annotation change in a closed definition

Both inputs are readable, with the same name, result and body after
the last binder. The only change is the argument to a constant
function in the last domain. The exclusion of the second input
is independent of the allowance for conversion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeGeneration.Domains.Example

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open EliminationInversion (empty_regular emptyInversion empty_product_domain)

def domains : List Expr := [prop,.bvar 0,.bvar 1,.forallE (.bvar 2) one]
def term (u : Expr) := domains.foldr .lam (fn u)
def stated := domains.foldr .forallE target
def question (u : Expr) := PublicArticle.Test.term (.typing 0 (term u) stated)

theorem good : (question p).holds .empty := by
  change Revision.Derives .empty 0 .safe [] (term p) (term p) stated
  have sort : Revision.Derives .empty 0 .safe [] prop prop one := .sortDF trivial trivial rfl
  have a : Revision.Derives .empty 0 .safe [.cdecl prop] (.bvar 0) (.bvar 0) prop := .bvar .zeroC
  have b : Revision.Derives .empty 0 .safe [.cdecl (.bvar 0),.cdecl prop]
      (.bvar 1) (.bvar 1) prop := .bvar (.succ .zeroC)
  have c : Revision.Derives .empty 0 .safe base (.bvar 2) (.bvar 2) prop :=
    .bvar (.succ (.succ .zeroC))
  have top : Revision.Derives .empty 0 .safe (.cdecl (.bvar 2) :: base)
      one one (.sort (.succ (.succ .zero))) := .sortDF (by decide) (by decide) rfl
  exact .lamDF sort (.lamDF a (.lamDF b (.lamDF (.forallEDF c top) accepts)))

theorem bad : ¬ (question prop).holds .empty :=
  wrong_body (P := fun _ => False) empty_regular.generation
    (.inactive empty_regular (emptyInversion 0 _) (fun ⦃_ _ _ _ _⦄ seen path => empty_product_domain seen path))
    domains (fun _ => refuses _ _)

def declaration (u : _root_.Lean.Expr) : _root_.Lean.DefinitionVal :=
  let decls : List (_root_.Lean.Name × _root_.Lean.Expr) :=
    [(`P,.sort .zero),(`p,.bvar 0),(`q,.bvar 1),
     (`F,.forallE `w (.bvar 2) (.sort (.succ .zero)) .default)]
  let apply := _root_.Lean.Expr.app (.lam `w (.bvar 3) (.bvar 2) .default) u
  { name := `selectProof, levelParams := [], hints := .abbrev, safety := .safe
    type := decls.foldr (fun d body => .forallE d.1 d.2 body .default)
      (.forallE `unused (.app (.bvar 0) (.bvar 2)) (.bvar 4) .default)
    value := decls.foldr (fun d body => .lam d.1 d.2 body .default)
      (.lam `unused (.app (.bvar 0) apply) (.bvar 2) .default) }

def entry (u : Expr) : Check.Decl := .defnDecl `selectProof 0 stated (term u) .safe

theorem readable :
    Source.Reading (.defnDecl (declaration (.bvar 2))) (entry p) ∧
    Source.Reading (.defnDecl (declaration (.sort .zero))) (entry prop) :=
  ⟨Source.read_iff.mp rfl,Source.read_iff.mp rfl⟩

theorem supplied (policy : AxiomPolicy) :
    Source.submit false Theory.empty.guard policy Theory.empty.visible [] [] 64
      (.defnDecl (declaration (.bvar 2))) = .admitted (entry p) := by rfl

theorem published (policy : AxiomPolicy) :
    Revision.History policy (Theory.empty.append (entry p).infos) :=
  (Source.revision_history (raw := .defnDecl (declaration (.bvar 2))) (eqL := []) (fuel := 64)
    .empty (fun _ no => nomatch no) (by rfl) (supplied policy)).1

theorem no_admission (policy : AxiomPolicy) (fuel : Nat) (D : Check.Decl) :
    ¬ Source.submit false Theory.empty.guard policy Theory.empty.visible [] [] fuel
        (.defnDecl (declaration (.sort .zero))) = .admitted D :=
  NamedArticle.excluded (d := declaration (.sort .zero)) (A := stated) (v := term prop)
    (t := .empty) (eqL := []) (fun _ no => nomatch no) rfl rfl rfl bad

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeGeneration.Domains.Example
