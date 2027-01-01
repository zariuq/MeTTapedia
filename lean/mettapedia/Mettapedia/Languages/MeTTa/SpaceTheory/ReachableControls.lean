module

public import Mettapedia.Languages.MeTTa.SpaceTheory.ReachableNames
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaProfiledRuleReads

/-!
# Where reach stops

Examples distinguish a lookup with no answer from no lookup, a new
candidate from a successful new result, and a declared name from a
name that arrives through a variable. In a separate pair of examples,
equivalent classes can have different preferred representatives.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.Reachable

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery (run)
open Atoms (Content)
open PeTTaProfiledRuleReads (plainForms plain_clause_selection)
open AtomEquations (Context Equivalent Generator)

/-- Local protection on the ordinary PeTTa posting list preserves
the actual source binder substitutions and clause bodies. -/
theorem clauses {p a : List Atom} {head : String}
    (no : Outside p a (.rows (.rules plainForms head))) (values : List Atom) :
    PeTTa.Eval.clauses (PeTTaExecution.programAt (p++a)) head values =
      PeTTa.Eval.clauses (PeTTaExecution.programAt p) head values := by
  rw [← plain_clause_selection, ← plain_clause_selection head values p]
  exact congrArg (fun xs => PeTTa.Eval.clauses (PeTTaExecution.programAt xs) head values)
    ((filter_same _ _ _).mpr no)

/-- Any subterm of an old representative is a possible entry point
for an equation. Scan all endpoints, including right-hand members. -/
def Below (program : List Atom) (query part : Atom) :=
  ∃ ctx : Context, Equivalent program query (ctx.fill part)

def Separate (program added : List Atom) (query : Atom) :=
  ∀ x y, Generator added x y → ¬ Below program query x ∧ ¬ Below program query y

theorem Separate.unseen {p a : List Atom} {q : Atom} (no : Separate p a q) :
    Outside p a (.classOf q) := by
  intro ctx x y rule
  obtain ⟨left,right⟩ := no x y rule
  exact iff_of_false (fun h => left ⟨ctx,h⟩) (fun h => right ⟨ctx,h⟩)

namespace Examples

def invoke : Atom := .expression [.symbol "invoke",.var "f"]
def actual (s : String) : Atom := .expression [.symbol "invoke",.symbol s]
def nullary (s : String) : Atom := .expression [.symbol s]
def through : Atom := (Content.definition invoke (.expression [.var "f"])).syntax
def replace (s : String) : Atom := (Content.definition (nullary s)
  (.expression [.symbol "quote",.symbol "hit"])).syntax

def plain : Calls.Primitive := fun _ => .pure none
def unsealed (_ : String) := false

def runAt (p : List Atom) (c : Atom) (n : Nat) :=
  run (Reachable.read p) (Calls.call unsealed plain n c)

/-- The target word occurs only in a value. Both the outer call
and the failed inner call must be retained for later edits. -/
theorem variable_reads (s : String) (different : s ≠ "invoke") (n : Nat) :
    let seen := runAt [through] (actual s) (n+2)
    seen.answer = [nullary s] ∧
    seen.reads.map Prod.fst =
      [.rows (.definitions (some "invoke")), .rows (.definitions (some s))] := by
  have inv : "invoke" ≠ s := Ne.symm different
  simp [runAt,Calls.call,plain,run, Mettapedia.Machines.ReadOnlyQuery.bind,
    Calls.posting,Calls.body,Calls.args, Mettapedia.Machines.ReadOnlyQuery.flatTraverse,
    Mettapedia.Machines.ReadOnlyQuery.map, Reachable.read, Bucket.accepts,
    ModuleNoninterference.Program.uses,ModuleNoninterference.Program.read,
    ModuleNoninterference.Code.read,ModuleNoninterference.Code.readAll,
    through,invoke,actual,nullary,Content.syntax,Atoms.definition?,Atoms.content,Atoms.literalHead,
    Atoms.applicationHead, Mettapedia.Languages.ProcessCalculi.MORK.matchAtom,
    Mettapedia.Languages.ProcessCalculi.MORK.matchAtom.matchAtomList,
    Mettapedia.Languages.ProcessCalculi.MORK.Subst.lookup,inv]

/-- At just two call levels, one new definition changes the result. -/
theorem add_target :
    (runAt [through] (actual "blue") 2).answer = [nullary "blue"] ∧
    (runAt [through,replace "blue"] (actual "blue") 2).answer = [.symbol "hit"] := by
  constructor
  · exact (variable_reads "blue" (by decide) 0).1
  · decide +kernel

/-- A new first rule changes the answer of an old empty lookup.
Reading less because nothing had matched is unsound. -/
theorem empty_lookup :
    (runAt [] (nullary "blue") 1).answer = [nullary "blue"] ∧
    (runAt [replace "blue"] (nullary "blue") 1).answer = [.symbol "hit"] := by
  decide +kernel

theorem duplicate :
    (runAt [replace "blue",replace "blue"] (nullary "blue") 1).answer =
      [.symbol "hit",.symbol "hit"] := by decide +kernel

/-- Same name, wrong arity. A matcher still has one more row to test. -/
theorem missed_candidate :
    let call := nullary "invoke"
    let q := Calls.call unsealed plain 1 call
    (runAt [] call 1).answer = (runAt [through] call 1).answer ∧
    charge q [] indexedPrice = 1 ∧ charge q [through] indexedPrice = 2 := by decide +kernel

/-- Closed syntax and a wildcard rule have different lookup behavior. -/
theorem open_head :
    let any := (Content.definition (.expression [.var "op"])
      (.expression [.symbol "quote",.symbol "found"])).syntax
    (runAt [any] (nullary "anything") 1).answer = [.symbol "found"] ∧
      Bucket.accepts (.definitions (some "anything")) any = true := by decide +kernel

open EquationalLookupProtection in
theorem nested_equation :
    ¬ Outside [] [link] (.classOf (call cold)) ∧
    Equivalent [link] (call cold) (call warm) :=
  ⟨fun no => unchanged_head_does_not_protect_its_equation_class.2
    ((class_append_iff [] _ _).mpr no),unchanged_head_does_not_protect_its_equation_class.1⟩

open EquationalLookupProtection in
theorem orientation :
    let preferred := (Content.equation .rightward cold warm []).syntax
    Outside [link] [preferred] (.classOf (call cold)) ∧
      ¬ Outside [link] [preferred] (.rows (.equation warm)) := by
  refine ⟨(class_append_iff ..).mp changing_the_preference_preserves_the_query_class,?_⟩
  intro h
  have no := h _ List.mem_cons_self
  simp [Bucket.accepts,Content.syntax,Atoms.Preference.symbol,Atoms.content] at no

end Examples
end Mettapedia.Languages.MeTTa.SpaceTheory.Reachable
