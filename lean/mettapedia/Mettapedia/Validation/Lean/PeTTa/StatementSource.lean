module

public import Mettapedia.Validation.Lean.PeTTa.StatementText
public import Mettapedia.Validation.Lean.PeTTa.ReservedNames

/-!
# Axiom requests and the quoted declarations

The three rows are interpreted as data. A hit commits to the statement at that name, induces one rendering request and checks every prerequisite.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (form Returns Applies Definition)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

open Serial (Gives Invokes Computes Finishes FunctionAt)
open SpaceSemantics (Cases matchValue matchBinding)
open Serial (casesOn singletonPattern)

namespace StatementSource

open AxiomGate
open StatementText
open LibraryRole.Syntax (declaration spelling)
open _root_.Lean (Name)

namespace Syntax

def offer (r : Standard) :=
  declaration (number r.arity) (Serial.quoteAtom r.phrase.print) (.expression r.requires)

def entry (r : Standard) := (spelling r.name,offer r)
def lookup (otherwise : Atom) := casesOn (.var "name")
  [entry .propext,entry .choice,entry .sound,(otherwise,form "empty" [])]
def result (r : Standard) := declaration (number r.arity) r.phrase.print (.expression r.requires)
def bindings (r : Standard) : Subst := [("name",spelling r.name)]

end Syntax

structure Code (p : Program) : Prop where
  table : ∃ other, Definition p "axiom:statement" [.var "name"] (Syntax.lookup other)
  declarationData : Serial.callable p "Axiom" = false
  inductiveData : Serial.callable p "Inductive" = false
  equalityData : Serial.callable p "Equality" = false
  quotientData : Serial.callable p "Quotient" = false

open Syntax

variable {p : Program} {s u t : State} {b : Subst} {r : Standard} {c ps ty : Atom}

theorem source_occurrence (r : Standard) (other : Atom) :
    SpaceSemantics.selectCase (bindings r) (spelling r.name)
        [entry .propext,entry .choice,entry .sound,(other,form "empty" [])] =
      some (bindings r,offer r) := by
  cases r <;> with_unfolding_all rfl

theorem single_type (code : Code p) (x : String) :
    Returns p s b (form "Inductive" [.expression [text x]]) s [form "Inductive" [.expression [text x]]] :=
  .field rfl code.inductiveData
    (.expression (.cons (.grounded _ _ _ _) (.nil _)) (by intro name xs eq; cases eq))

theorem dependencies (code : Code p) (r : Standard) :
    Returns p s b (.expression r.requires) s [.expression r.requires] := by
  cases r with
  | propext => exact Returns.fields (.cons (single_type code "Iff") (.nil _)) rfl code.equalityData
  | choice =>
    exact Returns.expression (.cons (single_type code "Nonempty") (.nil _))
      (by intro name xs eq; cases eq)
  | sound => exact Returns.fields (.nil _) rfl code.quotientData

theorem quoted (r : Standard) :
    Returns p s (bindings r) (Serial.quoteAtom r.phrase.print) s [r.phrase.print] := by
  have result : Returns p s (bindings r) (Serial.quoteAtom r.phrase.print) s
      [applySubst (bindings r) r.phrase.print] :=
    ⟨Eval.quote_returns _ _ _ _,fun _ _ => .next .quote_enter⟩
  have plain : applySubst (bindings r) r.phrase.print = r.phrase.print := by
    cases r <;> with_unfolding_all rfl
  rw [plain] at result
  exact result

theorem answers (code : Code p) (s : State) (r : Standard) :
    Applies p s "axiom:statement" [spelling r.name] s [result r] := by
  obtain ⟨other,table⟩ := code.table
  apply table.invoke (b := bindings r)
  · simp only [matchValue.matchValues,Serial.match_fresh (b := []) (name := "name") rfl,
      bind,Option.bind,bindings]
  apply Returns.cases (bound := bindings r) (code := offer r)
    (Returns.lookup _ _ (a := spelling r.name) rfl) (source_occurrence r other)
  exact Returns.fields (.cons (.grounded _ _ _ _) (.cons (quoted r)
    (.cons (dependencies code r) (.nil _)))) rfl code.declarationData

/-- A successful lookup fixes the arity, the whole quoted term,
the constant it must produce and all required installations. -/
theorem recognized (code : Code p) (ground : GroundCode p)
    (success : LibraryRole.Recognizes p s r.name c ps ty t) :
    ∃ checked,
      Invokes p s "kernel:from-library" [c,number r.arity,r.phrase.print] checked [constant c ps ty] ∧
      Invokes p checked "kernel:every" [.symbol "Installed",.expression r.requires] t
        [Effects.boolean true] ∧
      ∀ a ∈ r.requires, ∃ before after,
        Invokes p before "kernel:do" [.symbol "Installed",a] after [Effects.boolean true] := by
  obtain ⟨_,_,_,_,_,lookup,exactType,test⟩ := success
  obtain ⟨rfl,same⟩ := lookup.identify (answers code s r)
  cases same
  exact ⟨_,exactType,test,ground.every_true test⟩


/-- Once a table entry has been selected, there is no freedom to
replace its type or to skip one of the installation checks. -/
theorem requests (code : Code p) (formation : CheckedAssumptions.Code p)
    (library : LibraryRole.Code p) (reservations : ReservedNames.Code p)
    (reader : ProofPublication.Code p) {i j ks claims : Atom}
    (pending : s.cells "&kernel:asked" = some (goal c ps ty claims))
    (ok : Invokes p s "kernel:hear-with" [Profile.standard.name,ProofPublication.Syntax.proof i j ks]
      t [accepted]) :
    ∃ checked afterClaims l after receipt cleared,
      Invokes p s "kernel:sort-of" [i,ty] checked [l] ∧
      Gives p checked (("_l",l)::CheckedAssumptions.Syntax.opened c ps ty
        (CheckedAssumptions.Syntax.initial c ps ty claims i j ks))
        CheckedAssumptions.Syntax.obligations afterClaims (Effects.boolean true) ∧
      Invokes p after "kernel:ask" [.symbol "Nothing"] t [cleared] ∧
      ∀ {table name}, Intern.Holds table afterClaims → Intern.Path table (Intern.parts name) c →
        ∃ entry : Standard, ∃ q first mid review,
          name = entry.name ∧ Intern.Extension table afterClaims q first ∧
          Invokes p first "kernel:from-library" [c,number entry.arity,entry.phrase.print] mid
            [constant c ps ty] ∧
          (∀ a ∈ entry.requires, ∃ start finish,
            Invokes p start "kernel:do" [.symbol "Installed",a] finish [Effects.boolean true]) ∧
          Invokes p review "kernel:declare" [batch c ps ty false] after [receipt] := by
  obtain ⟨mid,lookup,l,_,review,after,receipt,cleared,formed,valid,clear,result⟩ :=
    ReservedNames.publication reader formation library reservations pending ok
  refine ⟨mid,lookup,l,after,receipt,cleared,formed,valid,clear,?_⟩
  intro table name holds identified
  obtain ⟨_,declared,required,extra⟩ := result holds identified
  have known : name ∈ official := by
    by_contra absent
    cases extra absent
  obtain ⟨q,first,more,matchResult⟩ := required known
  rw [decide_eq_false (not_not.mpr known)] at declared
  obtain ⟨entry,rfl⟩ := Standard.cover known
  obtain ⟨_,render,_,checks⟩ := recognized (r := entry) code reader.ground matchResult
  exact ⟨entry,q,first,_,review,rfl,more,render,checks,declared⟩

end StatementSource
end Mettapedia.Validation.Lean.PeTTa
