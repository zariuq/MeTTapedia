module

public import Mettapedia.Languages.Lean.Spec.SourceRevision
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ClosedResult

/-!
# A named Lean declaration and its public article questions

For safe definitions, reading a declaration directly from Lean and
checking the value in the common calculus discharges both public
questions. A mathematical exclusion of a body rules out any successful
submission independent of how much work is allowed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NamedArticle

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open _root_.Lean (Declaration DefinitionVal)
open PublicArticle

variable {p : AxiomPolicy} {t : Theory} {eqL : List Equation} {fuel : Nat}
    {d : DefinitionVal} {A v : Expr} {D : Check.Decl}

theorem questions (rules : ∀ df ∈ eqL, t.equations df) (safe : d.safety = .safe)
    (dom : Source.read d.levelParams 0 d.type = some A)
    (body : Source.read d.levelParams 0 d.value = some v)
    (yes : Source.submit false t.guard p t.visible eqL [] fuel (.defnDecl d) = .admitted D) :
    ∀ q ∈ ordinary p (.constant (.defnInfo d.name d.levelParams.length A v .safe)), q.holds t := by
  obtain ⟨reading,test⟩ := Source.admitted_iff.mp yes
  cases reading with
  | definition unique ty val =>
    obtain rfl := Option.some.inj (ty.symm.trans dom)
    obtain rfl := Option.some.inj (val.symm.trans body)
    rw [safe] at test
    simp only [Check.checkDecl,Bool.and_eq_true] at test
    have result := test.2
    rw [ite_eq_right (by decide),Bool.and_eq_true,Option.isSome_iff_exists] at result
    obtain ⟨⟨u,sort⟩,value⟩ := result
    simp only [ordinary,RawArticle.obligations,RawArticle.terms,List.map_cons,List.map_nil]
    rw [List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨⟨u,Revision.Core.lift (Check.sortChecked_sound (arithL := []) rules
      (fun _ no => nomatch no) sort)⟩,Revision.Core.typed rules value⟩

theorem excluded (rules : ∀ df ∈ eqL, t.equations df) (safe : d.safety = .safe)
    (dom : Source.read d.levelParams 0 d.type = some A)
    (body : Source.read d.levelParams 0 d.value = some v)
    (wrong : ¬ (Test.term (.typing d.levelParams.length v A)).holds t) :
    ¬ Source.submit false t.guard p t.visible eqL [] fuel (.defnDecl d) = .admitted D := by
  intro yes
  exact wrong (questions rules safe dom body yes _ (by simp [ordinary,RawArticle.obligations,RawArticle.terms]))

namespace Example

open TypeGeneration.ResultUniverse

def familyTerm : _root_.Lean.Expr :=
  .forallE `p (.sort .zero)
    (.app (.lam `q (.sort .zero) (.sort (.succ .zero)) .default) (.bvar 0)) .default

def third : _root_.Lean.Expr := .app (.bvar 1) (.bvar 0)

def written (result : _root_.Lean.Expr) : DefinitionVal :=
  { name := `select, levelParams := [], hints := .abbrev, safety := .safe
    type := .forallE `F familyTerm (.forallE `a (.sort .zero)
      (.forallE `x third result .default) .default) .default
    value := .lam `F familyTerm (.lam `a (.sort .zero)
      (.lam `x third (.bvar 0) .default) .default) .default }

def actual := written (.app (.bvar 2) (.bvar 1))
def changed := written (.sort (.succ .zero))

def entry : Check.Decl :=
  .defnDecl `select 0 (domains.foldr .forallE (.app (.bvar 2) (.bvar 1))) term .safe

theorem submitted :
    Source.submit false Theory.empty.guard p Theory.empty.visible [] [] 64 (.defnDecl actual) =
      .admitted entry := by rfl

theorem published :
    Revision.History p (Theory.empty.append entry.infos) :=
  (Source.revision_history (raw := .defnDecl actual) (eqL := []) (fuel := 64)
    .empty (fun _ no => nomatch no) (by rfl) submitted).1

/-- All indices and names in the changed declaration are still in scope.
Its result type, rather than its syntax, prevents admission. -/
theorem readable :
    Source.Reading (.defnDecl changed)
      (.defnDecl `select 0 (domains.foldr .forallE (.sort one)) term .safe) :=
  Source.read_iff.mp rfl

theorem no_admission (p : AxiomPolicy) (fuel : Nat) (D : Check.Decl) :
    ¬ Source.submit false Theory.empty.guard p Theory.empty.visible [] [] fuel
        (.defnDecl changed) = .admitted D :=
  excluded (d := changed) (A := domains.foldr .forallE (.sort one)) (v := term)
    (t := .empty) (eqL := []) (fun _ no => nomatch no) rfl rfl rfl refused

end Example
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NamedArticle
