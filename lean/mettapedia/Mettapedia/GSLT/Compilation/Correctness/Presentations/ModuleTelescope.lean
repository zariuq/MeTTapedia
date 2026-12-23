module

public import Mettapedia.GSLT.Compilation.Correctness.Binding.FormationDepth
public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementBinders
public import Mettapedia.GSLT.Compilation.Correctness.ModuleNotation
public import Mettapedia.GSLT.Compilation.Correctness.ModuleTrees

/-!
# Comparing judgment telescopes at their authored positions

The selected entry can mention earlier fields in the sort of a later
one. Compare the grammar productions and their tokens before resolving
the actual application. Its declarations carry the formation evidence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ModuleTelescope

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open DependentJudgments
open LbnfDecode (Decode)
open ModuleGrammar (Files Reader)

/- The parsers use different spans and internal precedence levels.
Compare productions, list order, token categories and both token fields. -/
mutual
def syntaxData : Atom → Atom
  | .expression [.symbol "LbnfAstNodeV1", _, name, _, xs] =>
    .expression [.symbol "node",name,syntaxData xs]
  | .expression [.symbol "LbnfAstListV1", category, _, xs] =>
    .expression [.symbol "list",category,syntaxData xs]
  | .expression [.symbol "LbnfAstTokenV1", category, _, value, _, _, spelling] =>
    .expression [.symbol "token",category,syntaxData value,syntaxData spelling]
  | .expression [.symbol "bnf-v1:text-nil"] => .symbol "bnf-v1:text-nil"
  | .expression xs => .expression (syntaxChildren xs)
  | other => other
termination_by structural a => a

def syntaxChildren : List Atom → List Atom
  | [] => []
  | a :: xs => syntaxData a :: syntaxChildren xs
termination_by structural xs => xs
end

mutual
def telescopeSyntax : Atom → Bool
  | .expression [.symbol "LbnfAstNodeV1", _, .grounded (.string label), _, xs] =>
    label.startsWith "JTelescope" || label.startsWith "ITelescope" || telescopeSyntax xs
  | .expression xs => telescopeChildren xs
  | _ => false
termination_by structural a => a

def telescopeChildren : List Atom → Bool
  | [] => false
  | a :: xs => telescopeSyntax a || telescopeChildren xs
termination_by structural xs => xs
end

def compare (reader : Reader) (input : Files String) (raw : Files Atom) (rounds : Nat) :
    Decode (List (Reader.Parse × Files Atom)) := do
  let some alternatives := reader.packed input rounds some | throw "incomplete judgment chart"
  unless !alternatives.isEmpty do throw "the grammar has no reading of the selected theory"
  let normalize := fun (x : Files Atom) =>
    (x.library.map (fun p => (p.1,syntaxData p.2)),syntaxData x.main)
  let reference := normalize raw
  unless alternatives.all fun alt => normalize alt.2 == reference do
    throw "the two readers give different productions or tokens for the selected declarations"
  return alternatives

theorem coverage {reader : Reader} {input raw rounds batch}
    (issued : compare reader input raw rounds = .ok batch) (docs : Files Atom) :
    (∃ p, (p,docs) ∈ batch) ↔ reader.Parses input docs := by
  unfold compare at issued
  split at issued
  · rename_i alternatives done
    split at issued
    · dsimp only at issued
      split at issued
      · cases issued
        simp only [reader.packed_at input rounds done]
        rw [reader.interpret_iff]
        simp
      · contradiction
    · contradiction
  · contradiction

structure Checked (raw : Files Atom) (pick : Option String) where
  theory : Motion.Theory
  selected : Motion.read raw.library raw.main pick Motion.Binders.advise = .ok theory
  certificate : Receipts theory.declarations
  registered : replay theory.entry theory.declarations certificate

theorem Checked.formed {raw pick} (ok : Checked raw pick) : ok.theory.Formed :=
  ok.theory.verified.mp ⟨ok.certificate,ok.registered⟩

def issue (raw : Files Atom) (pick : Option String) : Decode (Checked raw pick) := do
  match checked : Motion.read raw.library raw.main pick Motion.Binders.advise with
  | .error msg => throw msg
  | .ok t =>
    let some h := propose t.entry (Motion.allowanceFor t.entry t.declarations) t.declarations
      | throw "incomplete dependent formation search"
    if ok : replay t.entry t.declarations h then return ⟨t,checked,h,ok⟩
    else throw "dependent formation did not replay"

#print axioms coverage
#print axioms Checked.formed

end Mettapedia.GSLT.Compilation.Correctness.ModuleTelescope
