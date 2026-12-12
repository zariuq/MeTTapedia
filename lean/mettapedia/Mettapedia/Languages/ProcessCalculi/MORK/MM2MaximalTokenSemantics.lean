module

public import Mettapedia.GSLT.Parsing.ClassAwareParserPackEnumeration
public import Mettapedia.Languages.ProcessCalculi.MORK.MM2MaximalTokenHeightBound
public import Mettapedia.Languages.ProcessCalculi.MORK.MM2MaximalTokenSyntax
public import Mettapedia.Languages.ProcessCalculi.MORK.MM2Surface

@[expose] public section

/-!
# Exact semantics of maximal-token MM2 syntax trees

The generated parser returns occurrence-preserving CSTs.  This module lowers
the maximal-token grammar directly to the ordinary MM2 atom carrier.  Token
boundary correctness is carried by the grammar's program and atom-list
states, so lowering needs no branch filter and no independent reader test.

## References

- D. E. Knuth, *Semantics of Context-Free Languages*, Mathematical Systems
  Theory 2(2):127–145, 1968 (synthesized attribute evaluation as a fold over
  concrete syntax trees).
- E. Visser, *Syntax Definition for Language Prototyping*, PhD thesis,
  University of Amsterdam, 1997 (scannerless parsing with maximal-munch token
  boundaries encoded directly in lexical/structural grammar states).
- D. Grune & C. J. H. Jacobs, *Parsing Techniques: A Practical Guide*,
  2nd ed., Springer, 2008 (derivation-tree semantics for factored grammars).
-/

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MORK.MM2MaximalTokenSemantics

open Mettapedia.GSLT.Parsing.ClassAwareParserPackCorrespondence
open Mettapedia.GSLT.Parsing.ClassAwareParserPackEnumeration
open Mettapedia.GSLT.Parsing.ParserProfileSemantics
open Mettapedia.GSLT.Parsing.PresentationExprSemantics
open Mettapedia.Languages.MeTTa.OSLFCore
open Mettapedia.Languages.ProcessCalculi.MORK.MM2MaximalTokenSyntax
open Mettapedia.Languages.ProcessCalculi.MORK.MM2Surface
open Mettapedia.Languages.ProcessCalculi.MORK.MM2SyntaxNTT

inductive ElaborationOutcome where
  | program (atoms : List Atom)
  | malformedCST
  deriving Repr, DecidableEq

inductive ElaborationError where
  | malformedCST
  deriving Repr, DecidableEq

inductive Attribute where
  | terminal (codepoints : List Nat)
  | unit
  | scalar (codepoint : Nat)
  | codepoints (values : List Nat)
  | atom (value : Atom)
  | atoms (values : List Atom)
  | program (values : List Atom)
  deriving Repr

def codepointsToString (codepoints : List Nat) : String :=
  String.ofList (codepoints.map Char.ofNat)

def lexicalScalar? (children : List Attribute) : Option Nat :=
  match children with
  | [.terminal [codepoint]] => some codepoint
  | _ => none

def elaborateLexicalNode? (label : String)
    (children : List Attribute) : Option Attribute :=
  let className? :=
    match label with
    | "mm2:lex-whitespace" => some "MM2WhitespaceClass"
    | "mm2:lex-bare-head" => some "MM2BareHeadClass"
    | "mm2:lex-bare-char" => some "MM2BareCharClass"
    | "mm2:lex-variable-char" => some "MM2VariableCharClass"
    | "mm2:lex-comment-char" => some "MM2CommentCharClass"
    | "mm2:lex-quoted-char" => some "MM2QuotedCharClass"
    | "mm2:lex-escaped-char" => some "MM2EscapedCharClass"
    | "mm2:lex-line-feed" => some "MM2LineFeedClass"
    | _ => none
  match className? with
  | none => none
  | some _ => (lexicalScalar? children).map .scalar

def elaborateNode (label : String)
    (children : List Attribute) : Except ElaborationError Attribute :=
  match elaborateLexicalNode? label children with
  | some lexical => .ok lexical
  | none =>
    match label with
    | "mm2:program-empty" | "mm2:program-after-open-end" =>
        match children with
        | [] => .ok (.program [])
        | _ => .error .malformedCST
    | "mm2:program-whitespace" | "mm2:program-after-open-whitespace" =>
        match children with
        | [.scalar _, .program rest] => .ok (.program rest)
        | _ => .error .malformedCST
    | "mm2:program-line-comment" =>
        match children with
        | [.unit, .program rest] => .ok (.program rest)
        | _ => .error .malformedCST
    | "mm2:program-eof-comment" =>
        match children with
        | [.unit] => .ok (.program [])
        | _ => .error .malformedCST
    | "mm2:program-closed" | "mm2:program-open" | "mm2:program-after-open-expression" =>
        match children with
        | [.atom atom, .program rest] => .ok (.program (atom :: rest))
        | _ => .error .malformedCST
    | "mm2:expression" =>
        match children with
        | [.atoms atoms] => .ok (.atom (.expression atoms))
        | _ => .error .malformedCST
    | "mm2:atoms-empty" | "mm2:atoms-after-open-end" =>
        match children with
        | [] => .ok (.atoms [])
        | _ => .error .malformedCST
    | "mm2:atoms-whitespace" | "mm2:atoms-after-open-whitespace" =>
        match children with
        | [.scalar _, .atoms rest] => .ok (.atoms rest)
        | _ => .error .malformedCST
    | "mm2:atoms-line-comment" =>
        match children with
        | [.unit, .atoms rest] => .ok (.atoms rest)
        | _ => .error .malformedCST
    | "mm2:atoms-closed" | "mm2:atoms-open" | "mm2:atoms-after-open-expression" =>
        match children with
        | [.atom atom, .atoms rest] => .ok (.atoms (atom :: rest))
        | _ => .error .malformedCST
    | "mm2:closed-atom-quoted" =>
        match children with
        | [.codepoints codepoints] =>
            .ok (.atom (.symbol (codepointsToString codepoints)))
        | _ => .error .malformedCST
    | "mm2:closed-atom-expression" =>
        match children with
        | [.atom atom] => .ok (.atom atom)
        | _ => .error .malformedCST
    | "mm2:open-atom-bare" =>
        match children with
        | [.scalar head, .codepoints tail] =>
            .ok (.atom (.symbol (codepointsToString (head :: tail))))
        | _ => .error .malformedCST
    | "mm2:open-atom-variable" =>
        match children with
        | [.codepoints codepoints] =>
            .ok (.atom (.var (codepointsToString codepoints)))
        | _ => .error .malformedCST
    | "mm2:line-comment" =>
        match children with
        | [.codepoints _, .scalar 10] => .ok .unit
        | _ => .error .malformedCST
    | "mm2:eof-comment" =>
        match children with
        | [.codepoints _] => .ok .unit
        | _ => .error .malformedCST
    | "mm2:comment-tail-empty" | "mm2:bare-tail-empty"
    | "mm2:variable-chars-empty" | "mm2:quoted-chars-empty" =>
        match children with
        | [] => .ok (.codepoints [])
        | _ => .error .malformedCST
    | "mm2:comment-tail-cons" | "mm2:bare-tail-cons"
    | "mm2:variable-chars-cons" | "mm2:quoted-chars-plain" =>
        match children with
        | [.scalar head, .codepoints tail] => .ok (.codepoints (head :: tail))
        | _ => .error .malformedCST
    | "mm2:variable" =>
        match children with
        | [.codepoints codepoints] => .ok (.codepoints codepoints)
        | _ => .error .malformedCST
    | "mm2:quoted-symbol" =>
        match children with
        | [.codepoints codepoints] => .ok (.codepoints (34 :: codepoints ++ [34]))
        | _ => .error .malformedCST
    | "mm2:quoted-chars-escaped" =>
        match children with
        | [.scalar head, .codepoints tail] =>
            .ok (.codepoints (92 :: head :: tail))
        | _ => .error .malformedCST
    | _ => .error .malformedCST

mutual
  def elaborateTrees :
      List CST -> Except ElaborationError (List Attribute)
    | [] => .ok []
    | tree :: trees =>
        match elaborateTree tree with
        | .error error => .error error
        | .ok head =>
            match elaborateTrees trees with
            | .error error => .error error
            | .ok tail => .ok (head :: tail)

  def elaborateTree : CST -> Except ElaborationError Attribute
    | .terminal codepoints _ _ => .ok (.terminal codepoints)
    | .node label _ _ children =>
        match elaborateTrees children with
        | .error error => .error error
        | .ok attributes => elaborateNode label attributes
end

def finishAttribute : Attribute -> ElaborationOutcome
  | .program atoms => .program atoms
  | _ => .malformedCST

def finishElaboration :
    Except ElaborationError Attribute -> ElaborationOutcome
  | .ok result => finishAttribute result
  | .error _ => .malformedCST

def elaborateRootCST (tree : CST) : ElaborationOutcome :=
  finishElaboration (elaborateTree tree)

def stringScalars (value : String) : List Nat :=
  value.toList.map Char.toNat

mutual
  def canonicalAtomScalars : Atom -> List Nat
    | .symbol value => stringScalars value
    | .var name => 36 :: stringScalars name
    | .grounded _ => []
    | .expression atoms => 40 :: canonicalAtomsScalars atoms ++ [41]

  def canonicalAtomsScalars : List Atom -> List Nat
    | [] => []
    | atom :: rest =>
        canonicalAtomScalars atom ++
          match rest with
          | [] => []
          | _ :: _ => 32 :: canonicalAtomsScalars rest
end

def canonicalProgramScalars : List Atom -> List Nat
  | [] => []
  | atom :: rest => canonicalAtomScalars atom ++ 10 ::
      canonicalProgramScalars rest

def node (label : String) (start stop : Nat)
    (children : List CST := []) : CST :=
  .node label start stop children

def lexical (label : String) (character : Char)
    (start : Nat) : CST :=
  node label start (start + 1)
    [.terminal [character.toNat] start (start + 1)]

def canonicalBareTail : List Char -> Nat -> CST
  | [], cursor => node "mm2:bare-tail-empty" cursor cursor
  | character :: rest, cursor =>
      node "mm2:bare-tail-cons" cursor (cursor + (character :: rest).length)
        [lexical "mm2:lex-bare-char" character cursor,
         canonicalBareTail rest (cursor + 1)]

def canonicalVariableChars : List Char -> Nat -> CST
  | [], cursor => node "mm2:variable-chars-empty" cursor cursor
  | character :: rest, cursor =>
      node "mm2:variable-chars-cons" cursor
        (cursor + (character :: rest).length)
        [lexical "mm2:lex-variable-char" character cursor,
         canonicalVariableChars rest (cursor + 1)]

def canonicalOpenAtom : Atom -> Nat -> CST
  | .symbol value, cursor =>
      match value.toList with
      | [] => node "mm2:unsupported-empty-symbol" cursor cursor
      | head :: tail =>
          let stop := cursor + (head :: tail).length
          node "mm2:open-atom-bare" cursor stop
            [lexical "mm2:lex-bare-head" head cursor,
             canonicalBareTail tail (cursor + 1)]
  | .var name, cursor =>
      let characters := name.toList
      let stop := cursor + 1 + characters.length
      node "mm2:open-atom-variable" cursor stop
        [node "mm2:variable" cursor stop
          [canonicalVariableChars characters (cursor + 1)]]
  | _, cursor => node "mm2:not-open-atom" cursor cursor

mutual
  def canonicalClosedAtom : Atom -> Nat -> CST
    | .expression atoms, cursor =>
        let stop := cursor + (canonicalAtomsScalars atoms).length + 2
        node "mm2:closed-atom-expression" cursor stop
          [node "mm2:expression" cursor stop
            [canonicalAtoms atoms (cursor + 1)]]
    | _, cursor => node "mm2:not-closed-atom" cursor cursor

  def canonicalAtoms : List Atom -> Nat -> CST
    | [], cursor => node "mm2:atoms-empty" cursor cursor
    | atom :: rest, cursor =>
        let atomStop := cursor + (canonicalAtomScalars atom).length
        match atom with
        | .expression _ =>
            let restTree :=
              match rest with
              | [] => node "mm2:atoms-empty" atomStop atomStop
              | _ :: _ =>
                  node "mm2:atoms-whitespace" atomStop
                    (atomStop + 1 + (canonicalAtomsScalars rest).length)
                    [lexical "mm2:lex-whitespace" ' ' atomStop,
                     canonicalAtoms rest (atomStop + 1)]
            node "mm2:atoms-closed" cursor
              (cursor + (canonicalAtomsScalars (atom :: rest)).length)
              [canonicalClosedAtom atom cursor,
               restTree]
        | .symbol _ | .var _ =>
            let restTree :=
              match rest with
              | [] => node "mm2:atoms-after-open-end" atomStop atomStop
              | _ :: _ =>
                  node "mm2:atoms-after-open-whitespace" atomStop
                    (atomStop + 1 + (canonicalAtomsScalars rest).length)
                    [lexical "mm2:lex-whitespace" ' ' atomStop,
                     canonicalAtoms rest (atomStop + 1)]
            node "mm2:atoms-open" cursor
              (cursor + (canonicalAtomsScalars (atom :: rest)).length)
              [canonicalOpenAtom atom cursor,
               restTree]
        | .grounded _ => node "mm2:unsupported-grounded" cursor cursor
end

def canonicalProgramCST : List Atom -> Nat -> CST
  | [], cursor => node "mm2:program-empty" cursor cursor
  | atom :: rest, cursor =>
      let atomStop := cursor + (canonicalAtomScalars atom).length
      let stop := cursor + (canonicalProgramScalars (atom :: rest)).length
      let restTree := canonicalProgramCST rest (atomStop + 1)
      match atom with
      | .expression _ =>
          node "mm2:program-closed" cursor stop
            [canonicalClosedAtom atom cursor,
             node "mm2:program-whitespace" atomStop stop
               [lexical "mm2:lex-whitespace" '\n' atomStop, restTree]]
      | .symbol _ | .var _ =>
          node "mm2:program-open" cursor stop
            [canonicalOpenAtom atom cursor,
             node "mm2:program-after-open-whitespace" atomStop stop
               [lexical "mm2:lex-whitespace" '\n' atomStop, restTree]]
      | .grounded _ => node "mm2:unsupported-grounded" cursor cursor

theorem codepointsToString_stringScalars (value : String) :
    codepointsToString (stringScalars value) = value := by
  apply String.toList_injective
  simp [codepointsToString, stringScalars, Function.comp_def,
    Char.ofNat_toNat]

mutual
  theorem canonicalAtomScalars_eq_rendererScalars
      (atom : Atom) (safe : atomSafe atom = true) :
      canonicalAtomScalars atom = stringScalars (ordinaryAtomString atom) := by
    cases atom with
    | symbol value =>
        rw [canonicalAtomScalars, ordinaryAtomString.eq_1]
    | var name =>
        rw [canonicalAtomScalars, ordinaryAtomString.eq_2]
        simp [stringScalars, String.toList_append]
    | grounded _ =>
        simp [atomSafe] at safe
    | expression atoms =>
        simp only [atomSafe, Bool.and_eq_true] at safe
        cases atoms with
        | nil =>
            rw [canonicalAtomScalars, ordinaryAtomString.eq_4,
              ordinaryAtomString.renderAtoms.eq_1]
            simp [stringScalars]; rfl
        | cons atom rest =>
            rw [canonicalAtomScalars, ordinaryAtomString.eq_4,
              canonicalAtomsScalars_eq_rendererScalars (atom :: rest) safe.2]
            simp [stringScalars, String.toList_append]

  theorem canonicalAtomsScalars_eq_rendererScalars
      (atoms : List Atom) (safe : atomsSafe atoms = true) :
      canonicalAtomsScalars atoms =
        stringScalars (ordinaryAtomString.renderAtoms atoms) := by
    cases atoms with
    | nil =>
        rw [canonicalAtomsScalars, ordinaryAtomString.renderAtoms.eq_1]
        simp [stringScalars]
    | cons atom rest =>
        simp only [atomsSafe, Bool.and_eq_true] at safe
        cases rest with
        | nil =>
            rw [canonicalAtomsScalars, ordinaryAtomString.renderAtoms.eq_2]
            simpa using canonicalAtomScalars_eq_rendererScalars atom safe.1
        | cons next tail =>
            rw [canonicalAtomsScalars,
              ordinaryAtomString.renderAtoms.eq_3 atom (next :: tail) (by simp),
              canonicalAtomScalars_eq_rendererScalars atom safe.1,
              canonicalAtomsScalars_eq_rendererScalars (next :: tail) safe.2]
            simp [stringScalars, String.toList_append]
end

theorem canonicalProgramScalars_eq_rendererScalars
    (program : List Atom) (safe : atomsSafe program = true) :
    canonicalProgramScalars program =
      stringScalars (ordinaryProgramString program) := by
  induction program with
  | nil =>
      simp [canonicalProgramScalars, ordinaryProgramString, stringScalars]
  | cons atom rest ih =>
      simp only [atomsSafe, Bool.and_eq_true] at safe
      rw [canonicalProgramScalars, ordinaryProgramString,
        canonicalAtomScalars_eq_rendererScalars atom safe.1, ih safe.2]
      simp [stringScalars, String.toList_append]

/-! ## Canonical CST lowering -/

private theorem elaborateTree_node0 {label : String} {start stop : Nat}
    {val : Attribute} (hn : elaborateNode label [] = .ok val) :
    elaborateTree (node label start stop []) = .ok val := by
  simp [node, elaborateTree, elaborateTrees, hn]

private theorem elaborateTree_node1 {label : String} {start stop : Nat}
    {t : CST} {a val : Attribute}
    (ht : elaborateTree t = .ok a) (hn : elaborateNode label [a] = .ok val) :
    elaborateTree (node label start stop [t]) = .ok val := by
  simp [node, elaborateTree, elaborateTrees, ht, hn]

private theorem elaborateTree_node2 {label : String} {start stop : Nat}
    {t₁ t₂ : CST} {a₁ a₂ val : Attribute}
    (ht₁ : elaborateTree t₁ = .ok a₁) (ht₂ : elaborateTree t₂ = .ok a₂)
    (hn : elaborateNode label [a₁, a₂] = .ok val) :
    elaborateTree (node label start stop [t₁, t₂]) = .ok val := by
  simp [node, elaborateTree, elaborateTrees, ht₁, ht₂, hn]

private theorem elaborateCharList
    (tree : List Char -> Nat -> CST)
    (emptyLabel consLabel lexLabel : String)
    (hEmpty : ∀ cursor, tree [] cursor = node emptyLabel cursor cursor)
    (hCons : ∀ ch rest cursor,
      tree (ch :: rest) cursor =
        node consLabel cursor (cursor + (ch :: rest).length)
          [lexical lexLabel ch cursor, tree rest (cursor + 1)])
    (hEmptyElab : elaborateNode emptyLabel [] = .ok (.codepoints []))
    (hConsElab : ∀ h t,
      elaborateNode consLabel [.scalar h, .codepoints t] =
        .ok (.codepoints (h :: t)))
    (hLexElab : ∀ ch : Char,
      elaborateNode lexLabel [.terminal [ch.toNat]] = .ok (.scalar ch.toNat)) :
    ∀ characters cursor,
      elaborateTree (tree characters cursor) =
        .ok (.codepoints (characters.map Char.toNat))
  | [], cursor => by
      rw [hEmpty]; exact elaborateTree_node0 hEmptyElab
  | ch :: rest, cursor => by
      rw [hCons]
      have hLex : elaborateTree (lexical lexLabel ch cursor) = .ok (.scalar ch.toNat) :=
        elaborateTree_node1 rfl (hLexElab ch)
      have hRec := elaborateCharList tree emptyLabel consLabel lexLabel
        hEmpty hCons hEmptyElab hConsElab hLexElab rest (cursor + 1)
      exact elaborateTree_node2 hLex hRec (hConsElab _ _)

private theorem elaborateBareTail (characters : List Char) (cursor : Nat) :
    elaborateTree (canonicalBareTail characters cursor) =
      .ok (.codepoints (characters.map Char.toNat)) :=
  elaborateCharList canonicalBareTail "mm2:bare-tail-empty" "mm2:bare-tail-cons"
    "mm2:lex-bare-char" (fun _ => rfl) (fun _ _ _ => rfl) rfl (fun _ _ => rfl)
    (fun _ => rfl) characters cursor

private theorem elaborateVariableChars (characters : List Char) (cursor : Nat) :
    elaborateTree (canonicalVariableChars characters cursor) =
      .ok (.codepoints (characters.map Char.toNat)) :=
  elaborateCharList canonicalVariableChars "mm2:variable-chars-empty"
    "mm2:variable-chars-cons" "mm2:lex-variable-char" (fun _ => rfl)
    (fun _ _ _ => rfl) rfl (fun _ _ => rfl) (fun _ => rfl) characters cursor

private theorem elaborateCanonicalSymbol
    (value : String) (cursor : Nat)
    (safe : atomSafe (.symbol value) = true) :
    elaborateTree (canonicalOpenAtom (.symbol value) cursor) =
      .ok (.atom (.symbol value)) := by
  simp only [atomSafe] at safe
  cases characters : value.toList with
  | nil => simp [bareSymbolSafe, characters] at safe
  | cons head tail =>
      have decoded : codepointsToString (head.toNat :: tail.map Char.toNat) = value := by
        simpa [stringScalars, characters] using codepointsToString_stringScalars value
      rw [canonicalOpenAtom, characters]
      have hHead : elaborateTree (lexical "mm2:lex-bare-head" head cursor) =
          .ok (.scalar head.toNat) := elaborateTree_node1 rfl rfl
      have hStep := elaborateTree_node2 (label := "mm2:open-atom-bare")
        (start := cursor) (stop := cursor + (head :: tail).length)
        hHead (elaborateBareTail tail (cursor + 1)) rfl
      simpa [decoded] using hStep

private theorem elaborateCanonicalVariable (name : String) (cursor : Nat) :
    elaborateTree (canonicalOpenAtom (.var name) cursor) =
      .ok (.atom (.var name)) := by
  rw [canonicalOpenAtom]
  have hVar : elaborateTree (node "mm2:variable" cursor (cursor + 1 + name.toList.length)
      [canonicalVariableChars name.toList (cursor + 1)]) =
      .ok (.codepoints (name.toList.map Char.toNat)) :=
    elaborateTree_node1 (elaborateVariableChars name.toList (cursor + 1)) rfl
  have hOpen := elaborateTree_node1 (label := "mm2:open-atom-variable")
    (start := cursor) (stop := cursor + 1 + name.toList.length) hVar rfl
  have hDec : codepointsToString (name.toList.map Char.toNat) = name := by
    simpa [stringScalars] using codepointsToString_stringScalars name
  simpa [hDec] using hOpen

private theorem elaborateCanonicalOpenAtom
    {atom : Atom} (cursor : Nat)
    (hOpen : (∃ v, atom = .symbol v) ∨ (∃ n, atom = .var n))
    (safe : atomSafe atom = true) :
    elaborateTree (canonicalOpenAtom atom cursor) = .ok (.atom atom) := by
  rcases hOpen with ⟨v, rfl⟩ | ⟨n, rfl⟩
  · exact elaborateCanonicalSymbol v cursor safe
  · exact elaborateCanonicalVariable n cursor

mutual
  private theorem elaborateCanonicalExpression
      (atoms : List Atom) (cursor : Nat)
      (safe : atomSafe (.expression atoms) = true) :
      elaborateTree (canonicalClosedAtom (.expression atoms) cursor) =
        .ok (.atom (.expression atoms)) := by
    simp only [atomSafe, Bool.and_eq_true] at safe
    rw [canonicalClosedAtom]
    have hExpr : elaborateTree (node "mm2:expression" cursor
        (cursor + (canonicalAtomsScalars atoms).length + 2)
        [canonicalAtoms atoms (cursor + 1)]) = .ok (.atom (.expression atoms)) :=
      elaborateTree_node1 (elaborateCanonicalAtoms atoms (cursor + 1) safe.2) rfl
    exact elaborateTree_node1 hExpr rfl

  private theorem elaborateCanonicalAtoms
      (atoms : List Atom) (cursor : Nat) (safe : atomsSafe atoms = true) :
      elaborateTree (canonicalAtoms atoms cursor) = .ok (.atoms atoms) := by
    cases atoms with
    | nil => rfl
    | cons atom rest =>
        simp only [atomsSafe, Bool.and_eq_true] at safe
        have hSpace : ∀ c, elaborateTree (lexical "mm2:lex-whitespace" ' ' c) =
            .ok (.scalar 32) := fun _ => elaborateTree_node1 rfl rfl
        cases atom with
        | grounded _ => simp [atomSafe] at safe
        | symbol _ | var _ =>
            have hAtom : elaborateTree (canonicalOpenAtom _ cursor) = .ok (.atom _) :=
              elaborateCanonicalOpenAtom cursor (by first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩) safe.1
            cases rest with
            | nil =>
                rw [canonicalAtoms]
                exact elaborateTree_node2 hAtom (elaborateTree_node0 rfl) rfl
            | cons next tail =>
                rw [canonicalAtoms]
                exact elaborateTree_node2 hAtom
                  (elaborateTree_node2 (hSpace _) (elaborateCanonicalAtoms (next :: tail) _ safe.2) rfl) rfl
        | expression children =>
            have hAtom := elaborateCanonicalExpression children cursor safe.1
            cases rest with
            | nil =>
                rw [canonicalAtoms]
                exact elaborateTree_node2 hAtom (elaborateTree_node0 rfl) rfl
            | cons next tail =>
                rw [canonicalAtoms]
                exact elaborateTree_node2 hAtom
                  (elaborateTree_node2 (hSpace _) (elaborateCanonicalAtoms (next :: tail) _ safe.2) rfl) rfl
end

private theorem programAtomsSafe (program : List Atom)
    (safe : programSafe program = true) : program.all atomSafe = true := by
  simp only [programSafe, Bool.and_eq_true] at safe
  exact safe.1

theorem atomsSafe_eq_all (atoms : List Atom) :
    atomsSafe atoms = atoms.all atomSafe := by
  induction atoms with
  | nil => rfl
  | cons atom rest ih => simp [atomsSafe, ih]

private theorem elaborateCanonicalProgramTree :
    forall program cursor,
      program.all atomSafe = true ->
        elaborateTree (canonicalProgramCST program cursor) =
          .ok (.program program)
  | [], _, _ => rfl
  | atom :: rest, cursor, safe => by
      simp only [List.all_cons, Bool.and_eq_true] at safe
      have hTail := elaborateCanonicalProgramTree rest
        (cursor + (canonicalAtomScalars atom).length + 1) safe.2
      have hLf : elaborateTree (lexical "mm2:lex-whitespace" '\n'
          (cursor + (canonicalAtomScalars atom).length)) = .ok (.scalar 10) :=
        elaborateTree_node1 rfl rfl
      cases atom with
      | grounded _ => simp [atomSafe] at safe
      | symbol _ | var _ =>
          have hAtom : elaborateTree (canonicalOpenAtom _ cursor) = .ok (.atom _) :=
            elaborateCanonicalOpenAtom cursor (by first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩) safe.1
          rw [canonicalProgramCST]
          exact elaborateTree_node2 hAtom (elaborateTree_node2 hLf hTail rfl) rfl
      | expression atoms =>
          have hAtom := elaborateCanonicalExpression atoms cursor safe.1
          rw [canonicalProgramCST]
          exact elaborateTree_node2 hAtom (elaborateTree_node2 hLf hTail rfl) rfl

/-- Canonical lowering is exact for every program admitted by the compact
MM2 representation boundary. -/
theorem elaborateCanonicalProgram
    (program : List Atom) (cursor : Nat) (safe : programSafe program = true) :
    elaborateRootCST (canonicalProgramCST program cursor) =
      .program program := by
  have atomsSafe := programAtomsSafe program safe
  simp [elaborateRootCST, finishElaboration,
    elaborateCanonicalProgramTree program cursor atomsSafe, finishAttribute]

/-! ## Canonical derivations in the generated ParserPack -/

private theorem lexicalPositionValid
    (position : Nat) (within : position < 8) :
    position < parserPackPlan.lexical.productions.length := by
  rw [parser_pack_inventory.1]; exact within

private theorem structuralPositionValid
    (position : Nat) (within : position < 35) :
    position < parserPackPlan.structural.length := by
  rw [parser_pack_inventory.2]; exact within

private theorem lexicalSignatureAt
    (position : Nat) (within : position < 8)
    (expected : String × String × TerminalMatcher)
    (expectedAt : lexicalSignatures[position]? = some expected) :
    let valid := lexicalPositionValid position within
    let row := parserPackPlan.lexical.productions.get ⟨position, valid⟩
    row.resultSort = expected.1 ∧
      row.label = expected.2.1 ∧ row.matcher = expected.2.2 := by
  have signatures := congrArg (fun rows => rows[position]?)
    parser_pack_signatures_exact.1
  rw [expectedAt] at signatures
  simp only [List.getElem?_map, Option.map_eq_some_iff] at signatures
  rcases signatures with ⟨row, rowAt, fields⟩
  have valid := lexicalPositionValid position within
  rw [List.getElem?_eq_getElem valid] at rowAt
  have := Option.some.inj rowAt
  subst row
  exact ⟨congrArg Prod.fst fields, congrArg (fun s => s.2.1) fields,
    congrArg (fun s => s.2.2) fields⟩

private theorem structuralSignatureAt
    (position : Nat) (within : position < 35)
    (expected : String × String × List PackItem)
    (expectedAt : structuralSignatures[position]? = some expected) :
    let valid := structuralPositionValid position within
    let row := parserPackPlan.structural.get ⟨position, valid⟩
    row.resultSort = expected.1 ∧
      row.label = expected.2.1 ∧ row.items = expected.2.2 := by
  have signatures := congrArg (fun rows => rows[position]?)
    parser_pack_signatures_exact.2
  rw [expectedAt] at signatures
  simp only [List.getElem?_map, Option.map_eq_some_iff] at signatures
  rcases signatures with ⟨row, rowAt, fields⟩
  have valid := structuralPositionValid position within
  rw [List.getElem?_eq_getElem valid] at rowAt
  have := Option.some.inj rowAt
  subst row
  exact ⟨congrArg Prod.fst fields, congrArg (fun s => s.2.1) fields,
    congrArg (fun s => s.2.2) fields⟩

private def mkLexical
    (pos : Nat) (within : pos < 8)
    (sort label className : String)
    (hSig : lexicalSignatures[pos]? = some (sort, label, .class className))
    (before after : List Nat) (character : Char)
    (hClass : mm2ParserProfile.classAccepts? className character.toNat = some true) :
    ParserPackDerivesAt mm2ParserProfile parserPackPlan
      (before ++ character.toNat :: after) sort
      before.length (before.length + 1)
      (lexical label character before.length) := by
  have sig := lexicalSignatureAt pos within (sort, label, .class className) hSig
  exact ParserPackDerivesAt.lexical
    (matcher := .class className) (resultSort := sort) (ruleLabel := label)
    (children := [.terminal [character.toNat] before.length (before.length + 1)])
    pos (lexicalPositionValid pos within) sig.2.2 sig.1 sig.2.1
    ⟨.classMember (codepoint := character.toNat) (by simp) hClass, rfl⟩

private def mkStructural
    (pos : Nat) (within : pos < 35)
    {input : List Nat} {start stop : Nat} {children : List CST}
    (sort label : String) (items : List PackItem)
    (hSig : structuralSignatures[pos]? = some (sort, label, items))
    (hItems : ParserPackItemsDeriveAt mm2ParserProfile parserPackPlan
      input items start stop children) :
    ParserPackDerivesAt mm2ParserProfile parserPackPlan
      input sort start stop (node label start stop children) := by
  have sig := structuralSignatureAt pos within (sort, label, items) hSig
  refine ParserPackDerivesAt.structural
    (resultSort := sort) (ruleLabel := label)
    pos (structuralPositionValid pos within) sig.1 sig.2.1 ?_
  rwa [sig.2.2]

private def bareHeadDerivation (before after : List Nat) (character : Char)
    (safe : isBareSymbolHead character = true) :=
  mkLexical 1 (by decide) "MM2BareHead" "mm2:lex-bare-head" "MM2BareHeadClass"
    (by decide) before after character ((isBareSymbolHead_eq_true_iff_class character).mp safe)

private def bareCharDerivation (before after : List Nat) (character : Char)
    (safe : isBareSymbolChar character = true) :=
  mkLexical 2 (by decide) "MM2BareChar" "mm2:lex-bare-char" "MM2BareCharClass"
    (by decide) before after character ((isBareSymbolChar_eq_true_iff_class character).mp safe)

private def variableCharDerivation (before after : List Nat) (character : Char)
    (safe : isVariableChar character = true) :=
  mkLexical 3 (by decide) "MM2VariableChar" "mm2:lex-variable-char" "MM2VariableCharClass"
    (by decide) before after character ((isVariableChar_eq_true_iff_class character).mp safe)

private def whitespaceDerivation (before after : List Nat) (character : Char)
    (safe : isWhitespace character = true) :=
  mkLexical 0 (by decide) "MM2Whitespace" "mm2:lex-whitespace" "MM2WhitespaceClass"
    (by decide) before after character ((isWhitespace_eq_true_iff_class character).mp safe)

private def mkCharListDerivation
    (pred : Char -> Bool) (tree : List Char -> Nat -> CST)
    (listSort charSort emptyLabel consLabel lexLabel : String)
    (emptyPos consPos : Nat) (hEmptyLt : emptyPos < 35) (hConsLt : consPos < 35)
    (hEmptySig : structuralSignatures[emptyPos]? = some (listSort, emptyLabel, []))
    (hConsSig : structuralSignatures[consPos]? =
      some (listSort, consLabel, [.nonterminal charSort, .nonterminal listSort]))
    (hEmptyTree : ∀ c, tree [] c = node emptyLabel c c)
    (hConsTree : ∀ ch r c,
      tree (ch :: r) c = node consLabel c (c + (ch :: r).length) [lexical lexLabel ch c, tree r (c + 1)])
    (hCharDeriv : ∀ before after ch, pred ch = true ->
      ParserPackDerivesAt mm2ParserProfile parserPackPlan
        (before ++ ch.toNat :: after) charSort before.length (before.length + 1)
        (lexical lexLabel ch before.length)) :
    ∀ (before after : List Nat) (characters : List Char),
      characters.all pred = true ->
      ParserPackDerivesAt mm2ParserProfile parserPackPlan
        (before ++ characters.map Char.toNat ++ after) listSort
        before.length (before.length + characters.length)
        (tree characters before.length)
  | before, after, [], _ => by
      rw [hEmptyTree]
      exact mkStructural emptyPos hEmptyLt listSort emptyLabel [] hEmptySig .nil
  | before, after, ch :: rest, safe => by
      simp only [List.all_cons, Bool.and_eq_true] at safe
      have headExact :
          ParserPackDerivesAt mm2ParserProfile parserPackPlan
            (before ++ (ch :: rest).map Char.toNat ++ after) charSort
            before.length (before.length + 1) (lexical lexLabel ch before.length) := by
        simpa [List.append_assoc] using
          hCharDeriv before (rest.map Char.toNat ++ after) ch safe.1
      have tailExact :
          ParserPackDerivesAt mm2ParserProfile parserPackPlan
            (before ++ (ch :: rest).map Char.toNat ++ after) listSort
            (before.length + 1) (before.length + (ch :: rest).length)
            (tree rest (before.length + 1)) := by
        simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          mkCharListDerivation pred tree listSort charSort emptyLabel consLabel lexLabel
            emptyPos consPos hEmptyLt hConsLt hEmptySig hConsSig hEmptyTree hConsTree
            hCharDeriv (before ++ [ch.toNat]) after rest safe.2
      rw [hConsTree]
      exact mkStructural consPos hConsLt listSort consLabel
        [.nonterminal charSort, .nonterminal listSort] hConsSig
        (.nonterminal headExact (.nonterminal tailExact .nil))

private def bareTailDerivation :=
  mkCharListDerivation isBareSymbolChar canonicalBareTail "MM2BareTail" "MM2BareChar"
    "mm2:bare-tail-empty" "mm2:bare-tail-cons" "mm2:lex-bare-char"
    26 27 (by decide) (by decide) (by decide) (by decide)
    (fun _ => rfl) (fun _ _ _ => rfl) bareCharDerivation

private def variableCharsDerivation :=
  mkCharListDerivation isVariableChar canonicalVariableChars "MM2VariableChars"
    "MM2VariableChar" "mm2:variable-chars-empty" "mm2:variable-chars-cons"
    "mm2:lex-variable-char" 29 30 (by decide) (by decide) (by decide) (by decide)
    (fun _ => rfl) (fun _ _ _ => rfl) variableCharDerivation

private def charMatch (before after : List Nat) (codepoint : Nat) :
    TerminalMatchesAt mm2ParserProfile (before ++ codepoint :: after)
      (.char codepoint) before.length (before.length + 1) :=
  .char (codepoint := codepoint) (by simp)

private def symbolDerivation
    (before after : List Nat) (value : String)
    (safe : atomSafe (.symbol value) = true) :
    ParserPackDerivesAt mm2ParserProfile parserPackPlan
      (before ++ canonicalAtomScalars (.symbol value) ++ after)
      "MM2OpenAtom" before.length
      (before.length + (canonicalAtomScalars (.symbol value)).length)
      (canonicalOpenAtom (.symbol value) before.length) := by
  simp only [atomSafe] at safe
  cases characters : value.toList with
  | nil => simp [bareSymbolSafe, characters] at safe
  | cons head tail =>
      simp only [bareSymbolSafe, characters, Bool.and_eq_true] at safe
      have headExact :
          ParserPackDerivesAt mm2ParserProfile parserPackPlan
            (before ++ (head :: tail).map Char.toNat ++ after) "MM2BareHead"
            before.length (before.length + 1)
            (lexical "mm2:lex-bare-head" head before.length) := by
        simpa [List.append_assoc] using
          bareHeadDerivation before (tail.map Char.toNat ++ after) head safe.1.2
      have tailExact :
          ParserPackDerivesAt mm2ParserProfile parserPackPlan
            (before ++ (head :: tail).map Char.toNat ++ after) "MM2BareTail"
            (before.length + 1) (before.length + (head :: tail).length)
            (canonicalBareTail tail (before.length + 1)) := by
        simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          bareTailDerivation (before ++ [head.toNat]) after tail safe.2
      have result := mkStructural 20 (by decide) "MM2OpenAtom" "mm2:open-atom-bare"
        [.nonterminal "MM2BareHead", .nonterminal "MM2BareTail"] (by decide)
        (.nonterminal headExact (.nonterminal tailExact .nil))
      simpa [canonicalAtomScalars, stringScalars, characters, canonicalOpenAtom] using result

private def variableDerivation
    (before after : List Nat) (name : String)
    (safe : atomSafe (.var name) = true) :
    ParserPackDerivesAt mm2ParserProfile parserPackPlan
      (before ++ canonicalAtomScalars (.var name) ++ after)
      "MM2OpenAtom" before.length
      (before.length + (canonicalAtomScalars (.var name)).length)
      (canonicalOpenAtom (.var name) before.length) := by
  simp only [atomSafe, variableNameSafe] at safe
  let characters := name.toList
  have hChars := variableCharsDerivation (before ++ [36]) after characters safe
  have charactersExact :
      ParserPackDerivesAt mm2ParserProfile parserPackPlan
        (before ++ (36 :: characters.map Char.toNat) ++ after) "MM2VariableChars"
        (before.length + 1) (before.length + 1 + characters.length)
        (canonicalVariableChars characters (before.length + 1)) := by
    simpa [List.append_assoc] using hChars
  have dollarExact :
      TerminalMatchesAt mm2ParserProfile
        (before ++ (36 :: characters.map Char.toNat) ++ after)
        (.char 36) before.length (before.length + 1) := by
    simpa [List.append_assoc] using charMatch before (characters.map Char.toNat ++ after) 36
  have variableExact := mkStructural 28 (by decide) "MM2Variable" "mm2:variable"
    [.terminal (.char 36), .nonterminal "MM2VariableChars"] (by decide)
    (.terminal dollarExact (.nonterminal charactersExact .nil))
  have result := mkStructural 21 (by decide) "MM2OpenAtom" "mm2:open-atom-variable"
    [.nonterminal "MM2Variable"] (by decide) (.nonterminal variableExact .nil)
  simpa [characters, canonicalAtomScalars, stringScalars, canonicalOpenAtom,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using result

private def canonicalAtomSort : Atom -> String
  | .expression _ => "MM2ClosedAtom"
  | _ => "MM2OpenAtom"

private def canonicalClassifiedAtom : Atom -> Nat -> CST
  | .expression children, cursor => canonicalClosedAtom (.expression children) cursor
  | atom, cursor => canonicalOpenAtom atom cursor

private def emptyAtomsDerivation (input : List Nat) (cursor : Nat) :=
  mkStructural (input := input) (start := cursor) (stop := cursor)
    10 (by decide) "MM2Atoms" "mm2:atoms-empty" [] (by decide) .nil

private def emptyAtomsAfterOpenDerivation (input : List Nat) (cursor : Nat) :=
  mkStructural (input := input) (start := cursor) (stop := cursor)
    15 (by decide) "MM2AtomsAfterOpen" "mm2:atoms-after-open-end" [] (by decide) .nil

mutual
  private def canonicalAtomDerivation
      (before after : List Nat) (atom : Atom)
      (safe : atomSafe atom = true) :
      ParserPackDerivesAt mm2ParserProfile parserPackPlan
        (before ++ canonicalAtomScalars atom ++ after)
        (canonicalAtomSort atom) before.length
        (before.length + (canonicalAtomScalars atom).length)
        (canonicalClassifiedAtom atom before.length) := by
    cases atom with
    | symbol value =>
        simpa [canonicalAtomSort, canonicalClassifiedAtom] using
          symbolDerivation before after value safe
    | var name =>
        simpa [canonicalAtomSort, canonicalClassifiedAtom] using
          variableDerivation before after name safe
    | grounded _ => simp [atomSafe] at safe
    | expression children =>
        simp only [atomSafe, Bool.and_eq_true] at safe
        let body := canonicalAtomsScalars children
        have leftExact :
            TerminalMatchesAt mm2ParserProfile
              (before ++ (40 :: body ++ 41 :: after)) (.char 40)
              before.length (before.length + 1) := by
          simpa [List.append_assoc] using charMatch before (body ++ 41 :: after) 40
        have hChildren := canonicalAtomsDerivation (before ++ [40]) (41 :: after) children safe.2
        have childrenExact :
            ParserPackDerivesAt mm2ParserProfile parserPackPlan
              (before ++ (40 :: body ++ 41 :: after)) "MM2Atoms"
              (before.length + 1) (before.length + 1 + body.length)
              (canonicalAtoms children (before.length + 1)) := by
          simpa [body, List.append_assoc] using hChildren
        have rightExact :
            TerminalMatchesAt mm2ParserProfile
              (before ++ (40 :: body ++ 41 :: after)) (.char 41)
              (before.length + 1 + body.length) (before.length + body.length + 2) := by
          have right := charMatch (before ++ [40] ++ body) after 41
          convert right using 1 <;> simp [List.append_assoc] <;> omega
        have expressionExact := mkStructural 9 (by decide) "MM2Expression" "mm2:expression"
          [.terminal (.char 40), .nonterminal "MM2Atoms", .terminal (.char 41)] (by decide)
          (.terminal leftExact (.nonterminal childrenExact (.terminal rightExact .nil)))
        have result := mkStructural 19 (by decide) "MM2ClosedAtom" "mm2:closed-atom-expression"
          [.nonterminal "MM2Expression"] (by decide) (.nonterminal expressionExact .nil)
        convert result using 1 <;>
          simp [body, canonicalAtomScalars, canonicalAtomSort,
            canonicalClassifiedAtom, canonicalClosedAtom, List.append_assoc]
        all_goals omega

  private def canonicalAtomsDerivation
      (before after : List Nat) (atoms : List Atom)
      (safe : atomsSafe atoms = true) :
      ParserPackDerivesAt mm2ParserProfile parserPackPlan
        (before ++ canonicalAtomsScalars atoms ++ after) "MM2Atoms"
        before.length (before.length + (canonicalAtomsScalars atoms).length)
        (canonicalAtoms atoms before.length) := by
    cases atoms with
    | nil =>
        simpa [canonicalAtomsScalars, canonicalAtoms] using
          emptyAtomsDerivation (before ++ after) before.length
    | cons atom rest =>
        simp only [atomsSafe, Bool.and_eq_true] at safe
        cases rest with
        | nil =>
            let atomScalars := canonicalAtomScalars atom
            have atomExact := canonicalAtomDerivation before after atom safe.1
            cases atom with
            | grounded _ => simp [atomSafe] at safe
            | expression _ =>
                have tailExact := emptyAtomsDerivation
                  (before ++ atomScalars ++ after) (before.length + atomScalars.length)
                rw [canonicalAtomsScalars, canonicalAtoms]
                simp only [canonicalAtomsScalars, List.append_nil]
                exact mkStructural 13 (by decide) "MM2Atoms" "mm2:atoms-closed"
                  [.nonterminal "MM2ClosedAtom", .nonterminal "MM2Atoms"] (by decide)
                  (.nonterminal atomExact (.nonterminal tailExact .nil))
            | symbol _ | var _ =>
                have tailExact := emptyAtomsAfterOpenDerivation
                  (before ++ atomScalars ++ after) (before.length + atomScalars.length)
                rw [canonicalAtomsScalars, canonicalAtoms]
                simp only [canonicalAtomsScalars, List.append_nil]
                exact mkStructural 14 (by decide) "MM2Atoms" "mm2:atoms-open"
                  [.nonterminal "MM2OpenAtom", .nonterminal "MM2AtomsAfterOpen"] (by decide)
                  (.nonterminal atomExact (.nonterminal tailExact .nil))
        | cons next tail =>
            let atomScalars := canonicalAtomScalars atom
            let restScalars := canonicalAtomsScalars (next :: tail)
            have atomForBody :
                ParserPackDerivesAt mm2ParserProfile parserPackPlan
                  (before ++ atomScalars ++ 32 :: restScalars ++ after)
                  (canonicalAtomSort atom) before.length
                  (before.length + atomScalars.length)
                  (canonicalClassifiedAtom atom before.length) := by
              simpa [atomScalars, restScalars, List.append_assoc] using
                canonicalAtomDerivation before (32 :: restScalars ++ after) atom safe.1
            have spaceForBody :
                ParserPackDerivesAt mm2ParserProfile parserPackPlan
                  (before ++ atomScalars ++ 32 :: restScalars ++ after)
                  "MM2Whitespace" (before.length + atomScalars.length)
                  (before.length + atomScalars.length + 1)
                  (lexical "mm2:lex-whitespace" ' ' (before.length + atomScalars.length)) := by
              simpa [atomScalars, restScalars, List.append_assoc] using
                whitespaceDerivation (before ++ atomScalars) (restScalars ++ after) ' ' (by decide)
            have hRest := canonicalAtomsDerivation (before ++ atomScalars ++ [32]) after (next :: tail) safe.2
            have restForBody :
                ParserPackDerivesAt mm2ParserProfile parserPackPlan
                  (before ++ atomScalars ++ 32 :: restScalars ++ after)
                  "MM2Atoms" (before.length + atomScalars.length + 1)
                  (before.length + atomScalars.length + 1 + restScalars.length)
                  (canonicalAtoms (next :: tail) (before.length + atomScalars.length + 1)) := by
              simpa [atomScalars, restScalars, List.append_assoc, Nat.add_assoc] using hRest
            cases atom with
            | grounded _ => simp [atomSafe] at safe
            | expression _ =>
                have tailExact := mkStructural 11 (by decide) "MM2Atoms" "mm2:atoms-whitespace"
                  [.nonterminal "MM2Whitespace", .nonterminal "MM2Atoms"] (by decide)
                  (.nonterminal spaceForBody (.nonterminal restForBody .nil))
                have res := mkStructural 13 (by decide) "MM2Atoms" "mm2:atoms-closed"
                  [.nonterminal "MM2ClosedAtom", .nonterminal "MM2Atoms"] (by decide)
                  (.nonterminal atomForBody (.nonterminal tailExact .nil))
                simpa [canonicalAtomsScalars, canonicalAtoms, atomScalars, restScalars,
                  canonicalAtomSort, canonicalClassifiedAtom,
                  List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
            | symbol _ | var _ =>
                have tailExact := mkStructural 16 (by decide) "MM2AtomsAfterOpen"
                  "mm2:atoms-after-open-whitespace"
                  [.nonterminal "MM2Whitespace", .nonterminal "MM2Atoms"] (by decide)
                  (.nonterminal spaceForBody (.nonterminal restForBody .nil))
                have res := mkStructural 14 (by decide) "MM2Atoms" "mm2:atoms-open"
                  [.nonterminal "MM2OpenAtom", .nonterminal "MM2AtomsAfterOpen"] (by decide)
                  (.nonterminal atomForBody (.nonterminal tailExact .nil))
                simpa [canonicalAtomsScalars, canonicalAtoms, atomScalars, restScalars,
                  canonicalAtomSort, canonicalClassifiedAtom,
                  List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
end

private def canonicalProgramDerivation :
    forall (before : List Nat) (program : List Atom),
      program.all atomSafe = true ->
      ParserPackDerivesAt mm2ParserProfile parserPackPlan
        (before ++ canonicalProgramScalars program) "MM2Program"
        before.length
        (before.length + (canonicalProgramScalars program).length)
        (canonicalProgramCST program before.length)
  | before, [], _ => by
      rw [canonicalProgramScalars, canonicalProgramCST]
      exact mkStructural 0 (by decide) "MM2Program" "mm2:program-empty" [] (by decide) .nil
  | before, atom :: rest, safe => by
      simp only [List.all_cons, Bool.and_eq_true] at safe
      let atomScalars := canonicalAtomScalars atom
      let restScalars := canonicalProgramScalars rest
      have atomExact :
          ParserPackDerivesAt mm2ParserProfile parserPackPlan
            (before ++ atomScalars ++ 10 :: restScalars)
            (canonicalAtomSort atom) before.length
            (before.length + atomScalars.length)
            (canonicalClassifiedAtom atom before.length) := by
        simpa [atomScalars, restScalars, List.append_assoc] using
          canonicalAtomDerivation before (10 :: restScalars) atom safe.1
      have lineFeedExact :
          ParserPackDerivesAt mm2ParserProfile parserPackPlan
            (before ++ atomScalars ++ 10 :: restScalars)
            "MM2Whitespace" (before.length + atomScalars.length)
            (before.length + atomScalars.length + 1)
            (lexical "mm2:lex-whitespace" '\n' (before.length + atomScalars.length)) := by
        simpa [atomScalars, restScalars, List.append_assoc] using
          whitespaceDerivation (before ++ atomScalars) restScalars '\n' (by decide)
      have hRest := canonicalProgramDerivation (before ++ atomScalars ++ [10]) rest safe.2
      have restExact :
          ParserPackDerivesAt mm2ParserProfile parserPackPlan
            (before ++ atomScalars ++ 10 :: restScalars)
            "MM2Program" (before.length + atomScalars.length + 1)
            (before.length + atomScalars.length + 1 + restScalars.length)
            (canonicalProgramCST rest (before.length + atomScalars.length + 1)) := by
        simpa [atomScalars, restScalars, List.append_assoc, Nat.add_assoc] using hRest
      cases atom with
      | grounded _ => simp [atomSafe] at safe
      | expression _ =>
          have tailExact := mkStructural 1 (by decide) "MM2Program" "mm2:program-whitespace"
            [.nonterminal "MM2Whitespace", .nonterminal "MM2Program"] (by decide)
            (.nonterminal lineFeedExact (.nonterminal restExact .nil))
          have res := mkStructural 4 (by decide) "MM2Program" "mm2:program-closed"
            [.nonterminal "MM2ClosedAtom", .nonterminal "MM2Program"] (by decide)
            (.nonterminal atomExact (.nonterminal tailExact .nil))
          simpa [canonicalProgramScalars, canonicalProgramCST, atomScalars, restScalars,
            canonicalAtomSort, canonicalClassifiedAtom,
            List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
      | symbol _ | var _ =>
          have tailExact := mkStructural 7 (by decide) "MM2ProgramAfterOpen"
            "mm2:program-after-open-whitespace"
            [.nonterminal "MM2Whitespace", .nonterminal "MM2Program"] (by decide)
            (.nonterminal lineFeedExact (.nonterminal restExact .nil))
          have res := mkStructural 5 (by decide) "MM2Program" "mm2:program-open"
            [.nonterminal "MM2OpenAtom", .nonterminal "MM2ProgramAfterOpen"] (by decide)
            (.nonterminal atomExact (.nonterminal tailExact .nil))
          simpa [canonicalProgramScalars, canonicalProgramCST, atomScalars, restScalars,
            canonicalAtomSort, canonicalClassifiedAtom,
            List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res

/-- Every canonically rendered ordinary MM2 program has a whole-input
derivation in the ParserPack generated from the authored maximal-token
language. -/
theorem canonical_program_has_parser_derivation
    (program : List Atom) (safe : programSafe program = true) :
    Nonempty (ParserPackRootDerives mm2ParserProfile parserPackPlan
      (canonicalProgramScalars program) (canonicalProgramCST program 0)) := by
  have atomsSafe := programAtomsSafe program safe
  refine ⟨?_⟩
  change ParserPackDerivesAt mm2ParserProfile parserPackPlan
    (canonicalProgramScalars program) parserPackPlan.lexical.startSort
    0 (canonicalProgramScalars program).length
    (canonicalProgramCST program 0)
  rw [ParserPackPlanAgreement.startSort_eq parserPackAgreement]
  simpa [mm2ParserProfile] using
    canonicalProgramDerivation [] program atomsSafe

/-- Exhaustive reference enumeration contains the exact canonical parse. -/
theorem canonical_program_is_enumerated
    (program : List Atom) (safe : programSafe program = true) :
    ∃ row ∈ enumerateRootWithin
        (1000 * (canonicalProgramScalars program).length + 9)
        mm2ParserProfile parserPackPlan (canonicalProgramScalars program),
      row.tree = canonicalProgramCST program 0 := by
  obtain ⟨derivation⟩ := canonical_program_has_parser_derivation program safe
  exact MM2MaximalTokenHeightBound.root_enumeration_complete derivation

/-- Authoritative admission joins a generated parser derivation to the
independently defined CST elaboration. -/
structure ParsedProgram (input : List Nat) where
  tree : CST
  atoms : List Atom
  derivation :
    ParserPackRootDerives mm2ParserProfile parserPackPlan input tree
  lowering : elaborateRootCST tree = .program atoms

/-- The generated parser and independent elaborator commute on every
canonically represented ordinary MM2 program. -/
theorem canonical_program_parser_square
    (program : List Atom) (safe : programSafe program = true) :
    Nonempty (ParsedProgram (canonicalProgramScalars program)) := by
  obtain ⟨derivation⟩ := canonical_program_has_parser_derivation program safe
  exact ⟨{
    tree := canonicalProgramCST program 0
    atoms := program
    derivation := derivation
    lowering := elaborateCanonicalProgram program 0 safe }⟩

/-- A successful target-owned rendering is parsed by the generated
ParserPack and elaborates to the exact source atom occurrences. -/
theorem successful_render_has_exact_parser_square
    {program : List Atom} {rendered : String}
    (renderedExact : renderProgram? program = some rendered) :
    ∃ parsed : ParsedProgram (stringScalars rendered),
      parsed.atoms = program := by
  rcases (renderProgram?_eq_some_iff program rendered).mp renderedExact with
    ⟨safe, rfl⟩
  have safeParts :
      program.all atomSafe = true ∧ programVariableBudget program = true := by
    simpa only [programSafe, Bool.and_eq_true] using safe
  have recursiveSafe : atomsSafe program = true := by
    rw [atomsSafe_eq_all]; exact safeParts.1
  obtain ⟨derivation⟩ := canonical_program_has_parser_derivation program safe
  rw [canonicalProgramScalars_eq_rendererScalars
    program recursiveSafe] at derivation
  exact ⟨{
    tree := canonicalProgramCST program 0
    atoms := program
    derivation := derivation
    lowering := elaborateCanonicalProgram program 0 safe }, rfl⟩

def pDollarXTree : CST :=
  node "mm2:program-open" 0 3
    [node "mm2:open-atom-bare" 0 3
      [lexical "mm2:lex-bare-head" 'p' 0,
       node "mm2:bare-tail-cons" 1 3
        [lexical "mm2:lex-bare-char" '$' 1,
         node "mm2:bare-tail-cons" 2 3
          [lexical "mm2:lex-bare-char" 'x' 2,
           node "mm2:bare-tail-empty" 3 3]]],
     node "mm2:program-after-open-end" 3 3]

theorem pDollarX_is_one_symbol :
    elaborateRootCST pDollarXTree = .program [.symbol "p$x"] := by
  decide +kernel

def quotedRawTree : CST :=
  node "mm2:program-closed" 0 6
    [node "mm2:closed-atom-quoted" 0 6
      [node "mm2:quoted-symbol" 0 6
        [node "mm2:quoted-chars-plain" 1 5
          [lexical "mm2:lex-quoted-char" 'a' 1,
           node "mm2:quoted-chars-escaped" 2 5
            [lexical "mm2:lex-escaped-char" '"' 3,
             node "mm2:quoted-chars-plain" 4 5
              [lexical "mm2:lex-quoted-char" 'b' 4,
               node "mm2:quoted-chars-empty" 5 5]]]]],
     node "mm2:program-empty" 6 6]

/-- Quoted MM2 tokens preserve their exact quote and escape bytes.  They are
symbols in the reader carrier, not host string literals. -/
theorem quoted_token_preserves_raw_spelling :
    elaborateRootCST quotedRawTree =
      .program [.symbol "\"a\\\"b\""] := by
  decide +kernel

def malformedOpenAtomTree : CST :=
  node "mm2:program-open" 0 3
    [node "mm2:open-atom-bare" 0 1 [],
     node "mm2:program-after-open-end" 1 1]

/-- Lowering rejects a tree whose constructor is missing its required
lexical children. -/
theorem malformed_open_atom_tree_rejected :
    elaborateRootCST malformedOpenAtomTree = .malformedCST := by
  decide +kernel

#print axioms codepointsToString_stringScalars
#print axioms canonicalProgramScalars_eq_rendererScalars
#print axioms elaborateCanonicalProgram
#print axioms canonical_program_has_parser_derivation
#print axioms canonical_program_is_enumerated
#print axioms canonical_program_parser_square
#print axioms successful_render_has_exact_parser_square
#print axioms pDollarX_is_one_symbol
#print axioms quoted_token_preserves_raw_spelling
#print axioms malformed_open_atom_tree_rejected

end Mettapedia.Languages.ProcessCalculi.MORK.MM2MaximalTokenSemantics

end
