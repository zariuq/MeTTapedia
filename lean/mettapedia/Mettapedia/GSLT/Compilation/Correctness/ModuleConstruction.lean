module

public import Mettapedia.GSLT.Compilation.Correctness.ModuleNotation
public meta import Mettapedia.GSLT.Compilation.Correctness.ModuleNotation

/-!
# From a module grammar to its reader

Every field of a production has its own parameter, even when two fields
have the same sort. Every terminal has a literal code. These two facts
suffice for the structural parser and the lexical layer to compile together.
No determinism or bound on the height of derivations is required.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Notation

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.GrammarDerives (paramSort?)
open Mettapedia.GSLT.Parsing
open LanguageDefSyntaxCompiler ClassAwareParserPackCorrespondence

private theorem traversed {α β : Type} (f : α → Option β) (xs : List α)
    (ok : ∀ a ∈ xs, ∃ b, f a = some b) :
    ∃ ys, xs.mapM f = some ys ∧ ∀ b ∈ ys, ∃ a ∈ xs, f a = some b := by
  induction xs with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons a xs ih =>
    obtain ⟨b,h⟩ := ok a (by simp)
    obtain ⟨ys,e,sound⟩ := ih (fun x hx => ok x (List.mem_cons_of_mem _ hx))
    refine ⟨b :: ys,by simp [e,h],?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨a,by simp,h⟩
    · obtain ⟨x,hx,hf⟩ := sound w hw
      exact ⟨x,List.mem_cons_of_mem _ hx,hf⟩

private theorem original {α : Type} {x : α} {i : Nat} {xs : List α}
    (here : (x,i) ∈ xs.zipIdx) : x ∈ xs := by
  have h := List.mem_map_of_mem (f := Prod.fst) here
  simpa only [List.zipIdx_map_fst] using h

private theorem field_known (p : Production) (label sort : String) (i : Nat)
    (here : (Part.field sort,i) ∈ p.rhs.zipIdx) :
    ∃ s, paramSort? {p.rule with label} (toString i) = some s := by
  cases h : paramSort? {p.rule with label} (toString i) with
  | some s => exact ⟨s,rfl⟩
  | none =>
    unfold paramSort? at h
    have e := (List.findSome?_eq_none_iff.mp h) (.simple (toString i) (.base sort))
      (List.mem_filterMap.mpr ⟨(.field sort,i),here,rfl⟩)
    simp at e

private theorem items_total (fmt : Format) (p : Production) (label : String) :
    ∃ atoms, compileItems? fmt.grammar.binding {p.rule with label} = some atoms := by
  refine (traversed _ _ ?_).imp fun _ h => h.1
  intro item hi
  obtain ⟨⟨part,i⟩,atPos,rfl⟩ := List.mem_map.mp hi
  cases part with
  | literal text => exact ⟨.terminal text text,rfl⟩
  | field sort =>
    obtain ⟨s,h⟩ := field_known p label sort i atPos
    change ∃ a, compileItem? _ {p.rule with label} (.nonTerminal (toString i)) = some a
    simp only [compileItem?, h]; exact ⟨_,rfl⟩

private theorem rule_total (fmt : Format) (r : GrammarRule) (hr : r ∈ fmt.occurrences) :
    ∃ cr, compileRule? fmt.grammar.binding r = some cr := by
  obtain ⟨⟨p,i⟩,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨atoms,e⟩ := items_total fmt p (ScopedString.encode i p.name)
  simp [compileRule?,e]

private theorem literal_total (fmt : Format) (r : GrammarRule) (hr : r ∈ fmt.occurrences)
    (text : String) (hi : SyntaxItem.terminal text ∈ r.syntaxPattern) :
    ∃ codes, fmt.grammar.literal text = some codes := by
  obtain ⟨⟨p,i⟩,hp,rfl⟩ := List.mem_map.mp hr
  obtain ⟨⟨part,j⟩,hj,e⟩ := List.mem_map.mp hi
  have occurs : text ∈ fmt.literals := by
    refine List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨p,original hp,?_⟩)
    refine List.mem_filterMap.mpr ⟨part,original hj,?_⟩
    cases part <;> simp_all
  simp [Format.grammar,occurs]

private theorem machine_total (fmt : Format) (r : GrammarRule) (hr : r ∈ fmt.occurrences)
    (cr : CompiledRule) (e : compileRule? fmt.grammar.binding r = some cr) :
    ∃ row, compileStructuralRule? fmt.grammar.literal fmt.start cr = some row := by
  have syntax' := compileRule_sourceSyntax _ _ _ e
  have each : ∀ a ∈ cr.atoms, ∃ xs, compileStructuralAtomItems? fmt.grammar.literal a = some xs := by
    intro a ha
    cases a with
    | nonterminal _ _ _ => exact ⟨_,rfl⟩
    | terminal text literalName =>
      obtain ⟨codes,h⟩ := literal_total fmt r hr text (by
        rw [← syntax']
        exact List.mem_map.mpr ⟨_,ha,rfl⟩)
      simp [compileStructuralAtomItems?,h]
  obtain ⟨_,done,_⟩ := traversed _ _ each
  simp [compileStructuralRule?,compileStructuralItems?,done]

/-- Every grammar in this notation has a compiled reader. Each declaration
retains its position, source syntax and action by `Format.compiled_rules`. -/
theorem Format.plan (fmt : Format) : Nonempty (Plan fmt.grammar) := by
  obtain ⟨rules,h,source⟩ := traversed _ _ (rule_total fmt)
  have each : ∀ cr ∈ rules,
      ∃ item, compileStructuralRule? fmt.grammar.literal fmt.start cr = some item := by
    intro cr member
    obtain ⟨r,hr,e⟩ := source cr member
    exact machine_total fmt r hr cr e
  obtain ⟨built,hb,_⟩ := traversed _ _ each
  have structs : compileStructuralProductions? fmt.grammar.literal fmt.grammar.profile.startSort
      rules = some built := hb
  refine ⟨⟨rules,⟨compileLexicalPack fmt.grammar.profile,built⟩,h,?_⟩⟩
  simp [compileParserPackPlan?,structs]

def Format.machine (fmt : Format) : Plan fmt.grammar :=
  (build fmt.grammar).get (by
    obtain ⟨p⟩ := fmt.plan
    exact Option.isSome_of_eq_some (build_exact p))

/-- The scanner uses exactly the vocabulary with which the chart was
compiled. The scanner and the actions are fixed before reading a file. -/
def Format.parser (fmt : Format) : Reader :=
  ⟨fmt.grammar,fmt.machine,fun s => scan fmt.literals s.toList⟩

theorem Format.reader (fmt : Format) : reader? fmt = some fmt.parser := by
  simp [reader?, build_exact fmt.machine, parser]

def readGrammar (specification : String) : Option Reader :=
  (readFormat specification).bind reader?

theorem readGrammar_iff (specification : String) (R : Reader) :
    readGrammar specification = some R ↔ ∃ fmt, readFormat specification = some fmt ∧ fmt.parser = R := by
  simp only [readGrammar,Option.bind_eq_some_iff,Format.reader,Option.some.injEq]

theorem readGrammar_defined (specification : String) :
    (readGrammar specification).isSome = (readFormat specification).isSome := by
  unfold readGrammar
  cases readFormat specification <;> simp [Format.reader]

theorem moduleReader_iff (R : Reader) :
    moduleReader = some R ↔ ∃ fmt, readFormat source = some fmt ∧ fmt.parser = R :=
  readGrammar_iff _ _

/-- No parser can be obtained from a rejected notation. -/
theorem invalid_format {specification : String} (h : readFormat specification = none) :
    readGrammar specification = none := by
  simp [readGrammar,h]

#guard moduleReader.isSome
#guard (readGrammar "entrypoints File").isNone
#guard (readGrammar (source ++ "\nUnknownDeclaration ;")).isNone

end Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Notation
