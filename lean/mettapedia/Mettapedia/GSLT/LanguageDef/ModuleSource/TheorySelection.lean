module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentOwnership
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricAssembly
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ClauseScope
public import Mettapedia.GSLT.LanguageDef.ModuleSource.LayerSelection

/-!
# The predecessors of a selected theory

An unrelated later declaration can use a different class of judgment.
The body of each selected theory, its formal interfaces and the
arguments of every nested application determine the required local
declarations. Qualified calls retain the module's import environment.

The selection is a subsequence of the original theories. The reader
checks that the selected names contain the requested application and
all references of every retained body.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.TheorySelection

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode node list token)

def localName : Path → List String
  | [x] => [x]
  | _ => []

mutual
def calls : Expr → List String
  | .ref _ => []
  | .apply f args => localName f ++ argumentCalls args
  | .join l r | .letIn _ l r => calls l ++ calls r
  | .extend (some e) _ => calls e
  | .extend none _ => []
termination_by structural e => e

def argumentCalls : List Expr → List String
  | [] => []
  | e :: rest => calls e ++ argumentCalls rest
termination_by structural es => es
end

theorem argumentCalls_eq (xs : List Expr) : argumentCalls xs = xs.flatMap calls := by
  induction xs <;> simp [argumentCalls, *]

def required (t : Theory) := t.params.flatMap (fun p => localName p.theory) ++ calls t.body

structure Slice where
  names : List String
  declarations : List Theory

def select (request : List String) : List Theory → Slice
  | [] => ⟨request,[]⟩
  | t :: ts =>
    let later := select request ts
    if t.name ∈ later.names then
      ⟨required t ++ later.names,t :: later.declarations⟩
    else later

theorem ordered (request : List String) (ts : List Theory) :
    (select request ts).declarations.Sublist ts := by
  induction ts with
  | nil => exact .slnil
  | cons t ts ih =>
    rw [select]
    split
    · exact ih.cons_cons t
    · exact ih.cons t

theorem demanded (request : List String) (ts : List Theory) (x : String) :
    x ∈ (select request ts).names ↔
      x ∈ request ∨ ∃ t ∈ (select request ts).declarations, x ∈ required t := by
  induction ts with
  | nil => simp [select]
  | cons t ts ih =>
    rw [select]
    split
    · simp [List.mem_append,ih,or_left_comm]
    · exact ih

def Slice.covered (s : Slice) : Bool :=
  s.names.all fun x => (s.declarations.map Theory.name).contains x

theorem covers {request : List String} {ts : List Theory}
    (ok : (select request ts).covered) :
    let owners := (select request ts).declarations
    request ⊆ owners.map Theory.name ∧
    ∀ t ∈ owners, required t ⊆ owners.map Theory.name := by
  have every := List.all_eq_true.mp ok
  exact ⟨fun _ h => List.contains_iff_mem.mp (every _ ((demanded ..).mpr (.inl h))),
    fun t seen _ h => List.contains_iff_mem.mp (every _ ((demanded ..).mpr (.inr ⟨t,seen,h⟩)))⟩

/-- Read the dependency spine before elaborating local notation. An
unselected declaration contributes neither errors nor spellings. -/
def retain (tree : Atom) (path : Path) (args : List Expr := []) : Decode Atom := do
  let (kind,im :: name :: items :: rest) ← node tree | throw "missing theory declarations"
  unless kind == "MFile" || kind == "MFileAttached" do throw "expected a module"
  let parts ← (← list items).mapM fun item => do
    -- Resolve the references of the header first. An unrelated body can
    -- contain a deliberately invalid constructor or clause.
    let (t,_) ← ParametricAssembly.theory (← DefinitionSyntax.theory item false)
    return (t,item)
  let theories := parts.map Prod.fst
  unless (theories.map Theory.name).Nodup do throw "duplicate theory"
  let selected := select (calls (.apply path args)) theories
  unless selected.covered do throw "a required local declaration is missing"
  let names := selected.declarations.map Theory.name
  let kept := parts.filter fun p => names.contains p.1.name
  unless kept.map (·.1.name) = names do throw "the selected theory order changed"
  let visible ← ClauseScope.theories (kept.map Prod.snd)
  let smaller ← Judgments.Decode.setItems items (← Layers.selected visible)
  Judgments.Decode.setItems tree (im :: name :: smaller :: rest)

/-- Elaboration still checks every invoked declaration, including
the interfaces of the actual arguments and origin-sensitive joins. -/
def read (tree : Atom) (path : Path) (args : List Expr := []) :
    Decode (Owned.Source Judgments.Blocks) := do
  let selected ← Owned.read (← retain tree path args)
  return selected.select path args

end Mettapedia.GSLT.LanguageDef.ModuleSource.TheorySelection

#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.TheorySelection.ordered
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.TheorySelection.covers
