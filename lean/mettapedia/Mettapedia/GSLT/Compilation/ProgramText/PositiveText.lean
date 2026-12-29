module

public import Mettapedia.GSLT.Compilation.ProgramText

/-!
# Presenting a collection of positive transforms

A label is for a caller who wants to observe a particular transform.
It changes neither the order of the fields nor the initial facts.
The suffix can itself contain further transforms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.ProgramText.PositiveText

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open EvaluationLocalWords.Publication (form)

def statement (name : String) (r : Rule) : Atom :=
  form "transform" [.symbol name,form "read" r.reads,form "check" r.checks,form "make" r.makes]

theorem statement_read (name : String) (r : Rule) :
    item (statement name r) = some (.rule r) := by
  rcases r with ⟨reads,checks,makes⟩
  change some (Item.rule ⟨reads ++ [],checks ++ [],makes ++ []⟩) = _
  simp

/-- Prepending one statement preserves the entire parsed suffix. -/
theorem one (name : String) (r : Rule) {rest : List Atom} {p : Program}
    (read : program rest = some p) :
    program (statement name r :: rest) = some ⟨r :: p.rules,p.facts⟩ := by
  unfold program at read ⊢
  obtain ⟨items,parsed,eq⟩ := Option.bind_eq_some_iff.mp read
  cases eq
  simp only [List.mapM_cons, statement_read, parsed, bind, Option.bind, pure, List.filterMap_cons]

def statements (name : Nat → String) (rules : List Rule) : List Atom :=
  rules.mapIdx fun i r => statement (name i) r

/-- Names and arities may vary independently at every position. -/
theorem prepend (name : Nat → String) (rules : List Rule) {rest : List Atom} {p : Program}
    (read : program rest = some p) :
    program (statements name rules ++ rest) = some ⟨rules ++ p.rules,p.facts⟩ := by
  induction rules generalizing name with
  | nil => simpa [statements] using read
  | cons r rs ih =>
    rw [statements,List.mapIdx_cons,List.cons_append,List.cons_append]
    exact one (name 0) r (ih fun i => name (i+1))

/-- The order and multiplicity of the initial atoms are preserved. -/
theorem initial (facts : List Atom) (ok : ∀ a ∈ facts, item a = some (.fact a)) :
    program facts = some ⟨[],facts⟩ := by
  induction facts with
  | nil => rfl
  | cons a rest ih =>
    have read := ih (fun x hx => ok x (List.mem_cons_of_mem _ hx))
    unfold program at read ⊢
    obtain ⟨items,parsed,eq⟩ := Option.bind_eq_some_iff.mp read
    have parts := Program.mk.inj (Option.some.inj eq)
    simp only [List.mapM_cons,ok _ List.mem_cons_self,parsed,bind,Option.bind,pure,List.filterMap_cons]
    rw [parts.1,parts.2]

/-- The two directives select the positive set semantics. -/
theorem settings {rows : List Atom} {p : Program} (read : program rows = some p) :
    program (form "space" [.symbol "set"] :: form "step" [.symbol "every"] :: rows) = some p := by
  have space : item (form "space" [.symbol "set"]) = some .setting := rfl
  have step : item (form "step" [.symbol "every"]) = some .setting := rfl
  unfold program at read ⊢
  obtain ⟨items,parsed,eq⟩ := Option.bind_eq_some_iff.mp read
  simp only [List.mapM_cons, space, step, parsed, bind, Option.bind, pure, List.filterMap_cons]
  exact eq

end Mettapedia.GSLT.Compilation.ProgramText.PositiveText
