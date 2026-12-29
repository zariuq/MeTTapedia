module

public import Mettapedia.GSLT.Compilation.Correctness.PositionalReplacementBlocks
public import Mettapedia.GSLT.Compilation.Correctness.ModuleNotation
public import Mettapedia.GSLT.Compilation.Correctness.ModuleTrees

/-!
# Typed interpretations from replacement source text

A client with a theory in hand can read an individual declaration
block using the same productions as a whole module. Every successful
interpretation belongs to an actual full-input reading, and every
accepted reading occurs when the chart is complete. A chart that has
not settled supplies no negative information.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Mixed

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LanguageDef.ModuleSource LanguageDef.WellSorted ModuleGrammar
open ModuleGrammar.Reader (Parse)
open LanguageDef.ModuleSource.ReplacementTransport (TermLabelsCoherent)

/-- Change the start category only. Lexical classes, alternatives
and the positions of productions come from the module grammar. -/
def reader : Option ModuleGrammar.Reader := do
  let fmt ← Notation.readFormat Notation.source
  Notation.reader? {fmt with start := "Block"}

def consume (s : Scope) (trees : Files Atom) := compileBlock s trees.main

def alternatives (R : ModuleGrammar.Reader) (s : Scope) (text : String) (rounds : Nat) :=
  R.packed ⟨[],text⟩ rounds (consume s)

variable {R : ModuleGrammar.Reader} {s final : Scope} {text : String} {rounds : Nat}
  {results : List (Parse × Scope × List Operation)}

theorem reading {ops : List Operation}
    (finished : alternatives R s text rounds = some results) :
    (∃ p, (p,final,ops) ∈ results) ↔
      ∃ tree, R.Generates text tree ∧ compileBlock s tree = some (final,ops) := by
  rw [R.packed_iff ⟨[],text⟩ rounds (read := consume s) finished (final,ops)]
  constructor
  · rintro ⟨d,⟨_,grammar⟩,ok⟩
    exact ⟨d.main,grammar,ok⟩
  · rintro ⟨tree,grammar,ok⟩
    exact ⟨⟨[],tree⟩,⟨.nil,grammar⟩,ok⟩

/-- An accepted reading denotes a result of the ordinary replacement
algebra with each later row resolved in its own scope. -/
theorem target_iff
    (finished : alternatives R s text rounds = some results)
    (coherent : TermLabelsCoherent s.grammar)
    (valid : LanguageDef.ModuleAlgebra.Valid s.grammar.entries.toFinset) :
    (∃ ops p, (p,final,ops) ∈ results) ↔
      ∃ tree rs rows, R.Generates text tree ∧ readBlock tree = .ok rs ∧
        lower s rs = some (final,rows) := by
  constructor
  · rintro ⟨ops,p,member⟩
    obtain ⟨tree,generated,success⟩ := (reading finished).mp ⟨p,member⟩
    obtain ⟨rs,decoded,ok⟩ := Option.bind_eq_some_iff.mp success
    obtain ⟨rows,checked,_⟩ := emitted ok
    refine ⟨tree,rs,rows,generated,?_,checked⟩
    cases h : readBlock tree <;> simp [h,Except.toOption] at decoded ⊢
    exact decoded
  · rintro ⟨tree,rs,rows,grammar,decoded,ok⟩
    obtain ⟨ops,issued,_⟩ := (emit_iff s rs final coherent valid "").mp ⟨rows,ok⟩
    exact ⟨ops,(reading finished).mpr ⟨tree,grammar,by rw [compileBlock,decoded]; exact issued⟩⟩

theorem typed_reading {p : Parse} {ops : List Operation}
    (finished : alternatives R s text rounds = some results)
    (answer : (p,final,ops) ∈ results)
    (coherent : TermLabelsCoherent s.grammar)
    (valid : LanguageDef.ModuleAlgebra.Valid s.grammar.entries.toFinset)
    (name : String) :
    ∃ tree rs, R.fileTrees ⟨[],text⟩ p = some tree ∧
      readBlock tree.main = .ok rs ∧ ops.length = rs.length ∧
      ∀ {F Γ x T}, HasType (flattenRaw name s.grammar) F Γ x T →
        HasType (flattenRaw name final.grammar) F Γ (transfer ops x) T := by
  have ok := (R.packed_at ⟨[],text⟩ rounds (read := consume s) finished p _).mp answer
  obtain ⟨tree,fromInput,made⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨rs,decoded,n,valid⟩ := typed_block (a := tree.main) made coherent valid name
  exact ⟨tree,rs,fromInput,decoded,n,valid⟩

#print axioms target_iff
#print axioms typed_reading

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Mixed
