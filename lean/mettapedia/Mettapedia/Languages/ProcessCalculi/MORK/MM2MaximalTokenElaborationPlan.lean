module

public import Mettapedia.Languages.ProcessCalculi.MORK.MM2MaximalTokenSemantics

@[expose] public section

/-!
# Finite elaboration plan for generated MM2 syntax trees

The parser grammar determines the possible labelled CST nodes.  This module
assigns each such constructor one operation from a small, serializable fold
algebra.  The resulting compiler is therefore driven by finite authored data,
while the independent structural elaborator remains the correctness oracle.

## References

- D. E. Knuth, *Semantics of Context-Free Languages*, Mathematical Systems
  Theory 2(2):127–145, 1968 (synthesized attribute grammars as catamorphisms
  over concrete syntax trees).
- X. Leroy, *Formal Verification of a Realistic Compiler*, CACM 52(7):107–115,
  2009 (semantic equivalence between table-driven lowering and reference
  elaboration).
-/

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MORK.MM2MaximalTokenElaborationPlan

open Mettapedia.GSLT.Parsing.PresentationExprSemantics
open Mettapedia.Languages.MeTTa.OSLFCore
open Mettapedia.Languages.ProcessCalculi.MORK.MM2MaximalTokenSemantics
open Mettapedia.Languages.ProcessCalculi.MORK.MM2MaximalTokenSyntax
open Mettapedia.Languages.ProcessCalculi.MORK.MM2Surface
open Mettapedia.Languages.ProcessCalculi.MORK.MM2SyntaxNTT

/-- Closed instruction set for the CST fold.  No instruction contains an
arbitrary host callback. -/
inductive Instruction where
  | lexicalScalar
  | programEmpty
  | programDropScalar
  | programDropUnit
  | programCons
  | programFromUnit
  | atomsEmpty
  | atomsDropScalar
  | atomsDropUnit
  | atomsCons
  | atomExpression
  | atomIdentity
  | atomSymbolHeadTail
  | atomSymbolCodepoints
  | atomVariableCodepoints
  | commentLine
  | commentEOF
  | codepointsEmpty
  | codepointsCons
  | codepointsIdentity
  | codepointsQuote
  | codepointsEscape
  deriving Repr, DecidableEq

/-- One constructor-local instruction.  Arity is explicit so a malformed CST
cannot select an operation merely by reusing a valid label. -/
structure PlanRow where
  label : String
  arity : Nat
  instruction : Instruction
  deriving Repr, DecidableEq

def row (label : String) (arity : Nat)
    (instruction : Instruction) : PlanRow :=
  { label, arity, instruction }

/-- The complete lexical and structural plan, in source inventory order. -/
def rows : List PlanRow := [
  row "mm2:lex-whitespace" 1 .lexicalScalar,
  row "mm2:lex-bare-head" 1 .lexicalScalar,
  row "mm2:lex-bare-char" 1 .lexicalScalar,
  row "mm2:lex-variable-char" 1 .lexicalScalar,
  row "mm2:lex-comment-char" 1 .lexicalScalar,
  row "mm2:lex-quoted-char" 1 .lexicalScalar,
  row "mm2:lex-escaped-char" 1 .lexicalScalar,
  row "mm2:lex-line-feed" 1 .lexicalScalar,

  row "mm2:program-empty" 0 .programEmpty,
  row "mm2:program-whitespace" 2 .programDropScalar,
  row "mm2:program-line-comment" 2 .programDropUnit,
  row "mm2:program-eof-comment" 1 .programFromUnit,
  row "mm2:program-closed" 2 .programCons,
  row "mm2:program-open" 2 .programCons,
  row "mm2:program-after-open-end" 0 .programEmpty,
  row "mm2:program-after-open-whitespace" 2 .programDropScalar,
  row "mm2:program-after-open-expression" 2 .programCons,

  row "mm2:expression" 1 .atomExpression,
  row "mm2:atoms-empty" 0 .atomsEmpty,
  row "mm2:atoms-whitespace" 2 .atomsDropScalar,
  row "mm2:atoms-line-comment" 2 .atomsDropUnit,
  row "mm2:atoms-closed" 2 .atomsCons,
  row "mm2:atoms-open" 2 .atomsCons,
  row "mm2:atoms-after-open-end" 0 .atomsEmpty,
  row "mm2:atoms-after-open-whitespace" 2 .atomsDropScalar,
  row "mm2:atoms-after-open-expression" 2 .atomsCons,

  row "mm2:closed-atom-quoted" 1 .atomSymbolCodepoints,
  row "mm2:closed-atom-expression" 1 .atomIdentity,
  row "mm2:open-atom-bare" 2 .atomSymbolHeadTail,
  row "mm2:open-atom-variable" 1 .atomVariableCodepoints,

  row "mm2:line-comment" 2 .commentLine,
  row "mm2:eof-comment" 1 .commentEOF,
  row "mm2:comment-tail-empty" 0 .codepointsEmpty,
  row "mm2:comment-tail-cons" 2 .codepointsCons,
  row "mm2:bare-tail-empty" 0 .codepointsEmpty,
  row "mm2:bare-tail-cons" 2 .codepointsCons,
  row "mm2:variable" 1 .codepointsIdentity,
  row "mm2:variable-chars-empty" 0 .codepointsEmpty,
  row "mm2:variable-chars-cons" 2 .codepointsCons,
  row "mm2:quoted-symbol" 1 .codepointsQuote,
  row "mm2:quoted-chars-empty" 0 .codepointsEmpty,
  row "mm2:quoted-chars-plain" 2 .codepointsCons,
  row "mm2:quoted-chars-escaped" 2 .codepointsEscape
]

def PlanRow.key (planRow : PlanRow) : String × Nat :=
  (planRow.label, planRow.arity)

/-- The source constructors are read from the actual syntax and lexical
definitions, rather than repeated as a second expected-key list. -/
def sourceKeys : List (String × Nat) :=
  mm2ParserProfile.states.map (fun state => (state.ruleLabel, 1)) ++
    language.terms.map (fun term => (term.label, term.params.length))

theorem rows_cover_source_exactly : rows.map PlanRow.key = sourceKeys := by
  decide +kernel

theorem row_keys_nodup : (rows.map PlanRow.key).Nodup := by
  decide +kernel

theorem row_inventory : rows.length = 43 := by
  decide

/-- Interpret one closed fold instruction.  Every constructor checks the
exact attribute kinds it consumes. -/
def execute : Instruction -> List Attribute -> Option Attribute
  | .lexicalScalar, [.terminal [codepoint]] => some (.scalar codepoint)
  | .programEmpty, [] => some (.program [])
  | .programDropScalar, [.scalar _, .program rest] => some (.program rest)
  | .programDropUnit, [.unit, .program rest] => some (.program rest)
  | .programCons, [.atom head, .program rest] => some (.program (head :: rest))
  | .programFromUnit, [.unit] => some (.program [])
  | .atomsEmpty, [] => some (.atoms [])
  | .atomsDropScalar, [.scalar _, .atoms rest] => some (.atoms rest)
  | .atomsDropUnit, [.unit, .atoms rest] => some (.atoms rest)
  | .atomsCons, [.atom head, .atoms rest] => some (.atoms (head :: rest))
  | .atomExpression, [.atoms atoms] => some (.atom (.expression atoms))
  | .atomIdentity, [.atom atom] => some (.atom atom)
  | .atomSymbolHeadTail, [.scalar head, .codepoints tail] =>
      some (.atom (.symbol (codepointsToString (head :: tail))))
  | .atomSymbolCodepoints, [.codepoints codepoints] =>
      some (.atom (.symbol (codepointsToString codepoints)))
  | .atomVariableCodepoints, [.codepoints codepoints] =>
      some (.atom (.var (codepointsToString codepoints)))
  | .commentLine, [.codepoints _, .scalar 10] => some .unit
  | .commentEOF, [.codepoints _] => some .unit
  | .codepointsEmpty, [] => some (.codepoints [])
  | .codepointsCons, [.scalar head, .codepoints tail] =>
      some (.codepoints (head :: tail))
  | .codepointsIdentity, [.codepoints codepoints] => some (.codepoints codepoints)
  | .codepointsQuote, [.codepoints codepoints] =>
      some (.codepoints (34 :: codepoints ++ [34]))
  | .codepointsEscape, [.scalar head, .codepoints tail] =>
      some (.codepoints (92 :: head :: tail))
  | _, _ => none

def lookup? (label : String) (arity : Nat) : Option PlanRow :=
  rows.find? fun planRow => planRow.label == label && planRow.arity == arity

def compileNode (label : String) (children : List Attribute) :
    Except ElaborationError Attribute :=
  match lookup? label children.length with
  | some planRow =>
      match execute planRow.instruction children with
      | some result => .ok result
      | none => .error .malformedCST
  | none => .error .malformedCST

mutual
  def compileTrees : List CST -> Except ElaborationError (List Attribute)
    | [] => .ok []
    | tree :: trees =>
        match compileTree tree with
        | .error error => .error error
        | .ok head =>
            match compileTrees trees with
            | .error error => .error error
            | .ok tail => .ok (head :: tail)

  def compileTree : CST -> Except ElaborationError Attribute
    | .terminal codepoints _ _ => .ok (.terminal codepoints)
    | .node label _ _ children =>
        match compileTrees children with
        | .error error => .error error
        | .ok attributes => compileNode label attributes
end

def compileRoot (tree : CST) : ElaborationOutcome :=
  finishElaboration (compileTree tree)

/-! ## Universal equivalence with the structural elaborator -/

private theorem elaborateNode_of_compileNode_ok {label : String} {children : List Attribute}
    {val : Attribute} (h : compileNode label children = .ok val) :
    elaborateNode label children = .ok val := by
  unfold compileNode at h
  cases hfind : lookup? label children.length with
  | none => simp [hfind] at h
  | some r =>
    simp only [hfind] at h
    have hr := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    rcases hpred with ⟨rfl, _⟩
    cases hexec : execute r.instruction children with
    | none => simp [hexec] at h
    | some v =>
      simp only [hexec, Except.ok.injEq] at h
      subst h
      simp only [rows, row, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · dsimp only [execute] at hexec ⊢
        split at hexec <;> first | contradiction | (cases hexec; rfl)

private theorem compileNode_of_elaborateNode_ok {label : String} {children : List Attribute}
    {val : Attribute} (h : elaborateNode label children = .ok val) :
    compileNode label children = .ok val := by
  unfold elaborateNode at h
  cases hlex : elaborateLexicalNode? label children with
  | some lex =>
    rw [hlex] at h; cases h
    unfold elaborateLexicalNode? at hlex
    split at hlex <;> dsimp only at hlex
    all_goals
      first
      | cases hlex
      | (rcases Option.map_eq_some_iff.mp hlex with ⟨cp, hsc, rfl⟩
         unfold lexicalScalar? at hsc
         split at hsc <;> cases hsc
         rfl)
  | none =>
    rw [hlex] at h; dsimp only at h
    by_cases hmem : label ∈ (rows.drop 8).map PlanRow.label
    · simp only [rows, row, List.drop, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hmem
      rcases hmem with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only at h
        split at h <;> (cases h; try rfl)
    · simp only [rows, row, List.drop, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false, not_or] at hmem
      simp [hmem] at h

/-- The finite table-driven fold agrees with `elaborateNode` on every label and
child-attribute list, including malformed arities and unknown labels. -/
theorem compileNode_eq_elaborateNode (label : String) (children : List Attribute) :
    compileNode label children = elaborateNode label children := by
  cases hc : compileNode label children with
  | error e₁ =>
    cases he : elaborateNode label children with
    | error e₂ => cases e₁; cases e₂; rfl
    | ok v =>
      have := compileNode_of_elaborateNode_ok he
      rw [hc] at this; cases this
  | ok v => exact (elaborateNode_of_compileNode_ok hc).symm

mutual
  theorem compileTrees_eq_elaborateTrees :
      ∀ trees : List CST, compileTrees trees = elaborateTrees trees
    | [] => rfl
    | tree :: trees => by
        rw [compileTrees, elaborateTrees,
          compileTree_eq_elaborateTree tree,
          compileTrees_eq_elaborateTrees trees]
        rfl

  theorem compileTree_eq_elaborateTree :
      ∀ tree : CST, compileTree tree = elaborateTree tree
    | .terminal _ _ _ => rfl
    | .node label _ _ children => by
        rw [compileTree, elaborateTree,
          compileTrees_eq_elaborateTrees children]
        cases elaborateTrees children with
        | error _ => rfl
        | ok attrs => exact compileNode_eq_elaborateNode label attrs
end

/-- Unconditional equivalence between the finite plan compiler and the
independent structural elaborator across all CSTs. -/
theorem compileRoot_eq_elaborateRootCST (tree : CST) :
    compileRoot tree = elaborateRootCST tree :=
  congrArg finishElaboration (compileTree_eq_elaborateTree tree)

/-- The finite plan exactly lowers every program in the canonical renderer
image.  This is the source-to-target bridge used by the MM-to-MM2 exporter. -/
theorem compileCanonicalProgram
    (program : List Atom) (cursor : Nat) (safe : programSafe program = true) :
    compileRoot (canonicalProgramCST program cursor) = .program program :=
  (compileRoot_eq_elaborateRootCST _).trans
    (elaborateCanonicalProgram program cursor safe)

/-- One generated parse whose independent elaboration and finite-plan
elaboration agree on the exact ordered atom program. -/
structure PlannedProgram (input : List Nat) extends ParsedProgram input where
  compiledLowering : compileRoot tree = .program atoms

/-- Every successfully rendered MM2 program has a generated parse accepted by
both the independent elaborator and the finite source-derived plan. -/
theorem successful_render_has_planned_parser_square
    {program : List Atom} {rendered : String}
    (renderedExact : renderProgram? program = some rendered) :
    ∃ parsed : PlannedProgram (stringScalars rendered),
      parsed.atoms = program := by
  obtain ⟨parsed, hEq⟩ := successful_render_has_exact_parser_square renderedExact
  exact ⟨{ parsed with compiledLowering := (compileRoot_eq_elaborateRootCST _).trans parsed.lowering }, hEq⟩

/-! ## Source coverage and behavioral controls -/

theorem lexical_row_is_source_owned :
    ("mm2:lex-bare-head", 1) ∈ sourceKeys := by
  decide

theorem invented_row_is_not_source_owned :
    ("mm2:invented-exec", 2) ∉ sourceKeys := by
  decide

def emptyTree : CST :=
  .node "mm2:program-empty" 0 0 []

def malformedTree : CST :=
  .node "mm2:program-open" 0 1 []

theorem compiled_empty_tree : compileRoot emptyTree = .program [] := by
  decide +kernel

theorem compiled_malformed_tree : compileRoot malformedTree = .malformedCST := by
  decide +kernel

#print axioms rows_cover_source_exactly
#print axioms row_keys_nodup
#print axioms lexical_row_is_source_owned
#print axioms invented_row_is_not_source_owned
#print axioms compiled_empty_tree
#print axioms compiled_malformed_tree
#print axioms compileCanonicalProgram
#print axioms successful_render_has_planned_parser_square

end Mettapedia.Languages.ProcessCalculi.MORK.MM2MaximalTokenElaborationPlan

end
