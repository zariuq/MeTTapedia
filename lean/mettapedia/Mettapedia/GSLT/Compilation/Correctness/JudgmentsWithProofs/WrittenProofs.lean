module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ComputedStatements
public meta import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ComputedStatements

/-!
# Judgments and proofs written with names

The programs of `ComputedStatements` get a judgment and a proof as terms. Here they are written with names, as on a
page: an operation with its parts, or a variable. The operation of a proof is the name of an inference. Its parts are
what the proof records of this inference, in the order of `recordedNames`, and then the proofs of the premises:

  `written% (Lam (SortEq u) [h x] (Var h))`

* A part that binds variables starts with names for them, the innermost first.
* A name that is not bound is an operation without parts.
* If an operation or an inference has sort parameters, their sorts are given by name: `(REFL {A := bool} t)`.
* `!t` stands for what the term `t` of Lean says.

`WrittenTerm.judgment` and `WrittenTerm.proof` look the names up in a definition and check the sorts. A
`WrittenSequent` is a judgment with the variables and the hypotheses that it stands under. `WrittenSequent.answer` is
what the program says to a written proof of it: `some true` if it approves the proof, `some false` if it refuses it,
and `none` if the text is no sequent of the definition or no proof of its checker. `derivesOf_of_answer` says what the
first answer means for a definition that asks for no equation.

`proofInSteps` reads a proof that shows its equalities. In such a proof the inferences of equality have the names of
`EqualityForm.label`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query)
open ParametricDecode (Declarations)
open ParametricSource (constructors objects position ParameterTerms)
open RecordedProofs (Known)
open FamilyFormation

/-! ## What is written -/

mutual
/-- A term, a judgment or a proof written with names. `T` is the type of the sorts. -/
inductive WrittenTerm (T : Type) where
  | name (x : String)
  | node (label : String) (sorts : List (String × T)) (parts : WrittenParts T)

/-- The parts of an operation, each with names for the variables that it binds. -/
inductive WrittenParts (T : Type) where
  | nil
  | cons (binders : List String) (part : WrittenTerm T) (rest : WrittenParts T)
end

/-- A sequent written with names: the variables of its context with their sorts, its hypotheses with names for their
proofs, and its judgment. -/
structure WrittenSequent (T : Type) where
  context : List (String × T) := []
  hypotheses : List (String × WrittenTerm T) := []
  judgment : WrittenTerm T

section Reading
variable {S : Signature} [DecidableEq S.Srt] {T : Type}
  (find : String → List (String × T) → (s : S.Srt) → Option (S.Op s))

/-- No parts, if none are expected. -/
def noParts {Γ : Ctx S} : (as : List (MetaArity S)) → Option (Args S as Γ)
  | [] => some .nil
  | _ :: _ => none

mutual
/-- The term of the sort `s` that is written, over variables with the given names. `find` gives the operations. -/
def WrittenTerm.read : WrittenTerm T → (Γ : Ctx S) → List String → (s : S.Srt) → Option (Term S Γ s)
  | .name x, Γ, names, s =>
      if x ∈ names then (CommonABT.readVariable Γ s (names.idxOf x)).map .var
      else (find x [] s).bind fun o => (noParts (S.arity o)).map (.op o)
  | .node label sorts parts, Γ, names, s =>
      (find label sorts s).bind fun o => (parts.read Γ names (S.arity o)).map (.op o)

/-- The parts that are written, for an operation of the given arity. -/
def WrittenParts.read :
    WrittenParts T → (Γ : Ctx S) → List String → (as : List (MetaArity S)) → Option (Args S as Γ)
  | .nil, _, _, [] => some .nil
  | .cons binders part rest, Γ, names, (bs, s) :: as =>
      if binders.length = bs.length then
        (part.read (bs ++ Γ) (binders ++ names) s).bind fun t => (rest.read Γ names as).map (.cons t)
      else none
  | .nil, _, _, _ :: _ => none
  | .cons .., _, _, [] => none
end
end Reading

/-! ## The operations of a definition -/

/-- The sorts for the parameters `names`, if all of them are given. -/
def sortsFor {T : Type} (names : List String) (sorts : List (String × T)) : Option (Parameter names → T) :=
  if all : ∀ x ∈ names, (sorts.lookup x).isSome = true then some fun x => (sorts.lookup x.1).get (all x.1 x.2)
  else none

section Definition
set_option smartUnfolding false

variable {H : Sorts} {name : String} (d : Declarations H) {V : Type} [DecidableEq V]

section Judgment
variable (B : Frame (objects d V))

/-- The operation of the definition with this label and with the result `s`. -/
def operationNamed (label : String) (sorts : List (String × Ty H V)) (s : Ty H V) :
    Option ((ParameterTerms (constructors d) B).Op s) :=
  (position (·.body.label == label) d.constructors).bind fun i =>
    (sortsFor (d.constructors.get i).names sorts).bind fun σ =>
      let o : Constructor.Operator (constructors d) V := .declared ⟨.inl i, σ⟩
      if same : o.result = s then some (.inl ⟨o, same⟩) else none

/-- **The judgment of the definition that is written**, over variables with the given names. -/
def WrittenTerm.judgment (Γ : List (Ty H V)) (names : List String) : WrittenTerm (Ty H V) → Option (DeclaredAt d B Γ)
  | .name _ => none
  | .node label sorts parts =>
      (position (·.body.form.label == label) d.judgments).bind fun i =>
        (sortsFor (d.judgments.get i).names sorts).bind fun σ =>
          let head : Occurrence (declared d.judgments) V := ⟨i, σ⟩
          (parts.read (S := ParameterTerms (constructors d) B) (operationNamed d B) Γ names
            (head.arity Relation.fields)).map fun xs => ⟨head, xs⟩

/-- **The sequent of the definition that is written.** -/
def WrittenSequent.query (w : WrittenSequent (Ty H V)) : Option (Query (ParametricSource.relations d) B) :=
  let read := WrittenTerm.judgment d B (w.context.map Prod.snd) (w.context.map Prod.fst)
  (w.hypotheses.mapM fun h => read h.2).bind fun hs =>
    (read w.judgment).map fun j => ⟨w.context.map Prod.snd, hs.map stated, stated j⟩

theorem WrittenSequent.query_declared {w : WrittenSequent (Ty H V)} {q : Query (ParametricSource.relations d) B}
    (read : w.query d B = some q) : q.conclusion.head.index.isLeft = true := by
  obtain ⟨hs, _, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨j, _, rfl⟩ := Option.map_eq_some_iff.mp read
  rfl
end Judgment

/-! ## The operations of its checkers -/

/-- The inference with this label. -/
def inferenceNamed (label : String) : Option (pageOf d).Site :=
  (position (·.body.label == label) d.rules).bind fun i => (siteAt d i).toOption

/-- The inference of equality with this label: reflexivity, symmetry, transitivity, or the congruence of an
operation. -/
def equalityNamed (label : String) : Option (EqualityForm (.ofList d.constructors)) :=
  let laws : List (EqualityForm (.ofList d.constructors)) := [.refl, .symm, .trans, .congr .lambda, .congr .substitute]
  let congruences := (List.finRange d.constructors.length).map fun i => EqualityForm.congr (.declared (.inl i))
  (laws ++ congruences).find? (·.label == label)

section Page
variable {d} {decl tests : Schemes H Relation} (L : Page (.ofList d.constructors) decl tests)
  (fresh : H name = none) [∀ s, DecidableEq (L.Parameters s)] [∀ s, DecidableEq (L.frame s).Names]
  (rest : ∀ s, Known (L.Parameters s) (L.frame s).Names) (N : L.Spelling)

/-- The operation of a checker with this label and with the result `s`: for a proof, the inference that `find` gives,
and an operation of the definition elsewhere. -/
def Page.operationNamed (find : String → Option L.Site)
    (B : Frame (Constructor.signature (CollectionSplices.extend (L.vocabulary fresh rest N)) V)) (label : String)
    (sorts : List (String × Ty (withSort H name) V)) (s : Ty (withSort H name) V) :
    Option ((ParameterTerms (CollectionSplices.extend (L.vocabulary fresh rest N)) B).Op s) :=
  let found : Option (Constructor.Operator (CollectionSplices.extend (L.vocabulary fresh rest N)) V) :=
    if s = (Page.proofSort H name).at V then
      (find label).bind fun i =>
        if proved : (L.conclusion i).head.index.isLeft = true then
          (sortsFor (N.names i) sorts).map fun σ =>
            .declared ((L.useAt fresh rest N i proved).subst fun u => σ (N.write i u))
        else none
    else
      (position (·.body.label == label) d.constructors).bind fun i =>
        (sortsFor (d.constructors.get i).names sorts).map fun σ => .declared ⟨.inl (.inl i), σ⟩
  found.bind fun o => if same : o.result = s then some (.inl ⟨o, same⟩) else none
end Page

/-! ## The proofs -/

variable {d} (fresh : H name = none) {B : Frame (objects d V)}

/-- **The proof of a sequent that is written.** The names are those of the proofs of the hypotheses, and then those of
the variables of the context. -/
def WrittenTerm.proof (w : WrittenTerm (Ty (withSort H name) V)) (q : Query (ParametricSource.relations d) B)
    (names : List String) : Option (ProofIn fresh q) :=
  w.read (S := ParameterTerms _ (checkerFrame d fresh B))
    ((pageOf d).operationNamed fresh (shownOf d) (spelling d) (inferenceNamed d) (checkerFrame d fresh B)) _ names _

/-- **The proof that is written and shows its equalities.** -/
def WrittenTerm.proofInSteps (w : WrittenTerm (Ty (withSort H name) V)) (q : Query (ParametricSource.relations d) B)
    (names : List String) : Option (ProofInSteps fresh q) :=
  w.read (S := ParameterTerms _ (stepFrame d fresh B))
    ((pageOf d).withEqualities.operationNamed fresh (shownInSteps d) (spellingInSteps d)
      (fun label => ((inferenceNamed d label).map .inl).or ((equalityNamed d label).map .inr)) (stepFrame d fresh B)) _
    names _

variable (B) [DecidableEq B.Names]

/-- **What the program says to a written proof of a written sequent.** -/
def WrittenSequent.answer (w : WrittenSequent (Ty H V)) (proof : WrittenTerm (Ty (withSort H name) V)) : Option Bool :=
  (w.query d B).bind fun q =>
    (proof.proof fresh q (w.hypotheses.map Prod.fst ++ w.context.map Prod.fst)).map (approves fresh q)

/-- **If the program approves a written proof, then a definition that asks for no equation derives the sequent.** -/
theorem derivesOf_of_answer (fit : fits d = true) (none : untested d = true) (a : Ty H V)
    (C : GuardedPremises.Interpretation B) {w : WrittenSequent (Ty H V)} {proof : WrittenTerm (Ty (withSort H name) V)}
    (approved : w.answer fresh B proof = some true) :
    ∃ q, w.query d B = some q ∧ DerivesOf (reconstructed d) B C q := by
  obtain ⟨q, read, approved⟩ := Option.bind_eq_some_iff.mp approved
  obtain ⟨p, _, yes⟩ := Option.map_eq_some_iff.mp approved
  exact ⟨q, read, (derivesOf_iff_approves fresh fit none a C q (w.query_declared d B read)).mpr ⟨p, yes⟩⟩

end Definition

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

end

/-! ## The notation -/

public meta section

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.WrittenNotation

open Lean

declare_syntax_cat writtenLabel
declare_syntax_cat writtenSort
declare_syntax_cat writtenTerm
declare_syntax_cat writtenPart

scoped syntax ident : writtenLabel
scoped syntax str : writtenLabel
scoped syntax ident " := " term : writtenSort
scoped syntax writtenLabel : writtenTerm
scoped syntax "!" term:max : writtenTerm
scoped syntax "(" writtenLabel (" {" writtenSort,+ "}")? (ppSpace writtenPart)* ")" : writtenTerm
scoped syntax writtenTerm : writtenPart
scoped syntax "[" ident* "] " writtenTerm : writtenPart

/-- A term, a judgment or a proof written with names. -/
scoped syntax "written% " writtenTerm : term

/-- The text of a label. -/
def labelText : TSyntax `writtenLabel → MacroM StrLit
  | `(writtenLabel| $x:ident) => return Syntax.mkStrLit x.getId.toString
  | `(writtenLabel| $s:str) => return s
  | _ => Macro.throwUnsupported

mutual
/-- A written term as a value of `WrittenTerm`. -/
partial def quoteTerm : TSyntax `writtenTerm → MacroM Term
  | `(writtenTerm| $l:writtenLabel) => do `(WrittenTerm.name $(← labelText l))
  | `(writtenTerm| ! $t) => return t
  | `(writtenTerm| ($l:writtenLabel $[{ $sorts,* }]? $parts*)) => do
      let pairs ← match sorts with
        | some sorts => sorts.getElems.mapM fun
            | `(writtenSort| $x:ident := $t) => `(($(Syntax.mkStrLit x.getId.toString), $t))
            | _ => Macro.throwUnsupported
        | none => pure #[]
      `(WrittenTerm.node $(← labelText l) [$pairs,*] $(← quoteParts parts.toList))
  | _ => Macro.throwUnsupported

/-- Written parts as a value of `WrittenParts`. -/
partial def quoteParts : List (TSyntax `writtenPart) → MacroM Term
  | [] => `(WrittenParts.nil)
  | p :: ps => do
      let rest ← quoteParts ps
      match p with
      | `(writtenPart| $t:writtenTerm) => do `(WrittenParts.cons [] $(← quoteTerm t) $rest)
      | `(writtenPart| [$xs*] $t:writtenTerm) => do
          let names := xs.map fun x => Syntax.mkStrLit x.getId.toString
          `(WrittenParts.cons [$names,*] $(← quoteTerm t) $rest)
      | _ => Macro.throwUnsupported
end

macro_rules
  | `(written% $t) => quoteTerm t

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.WrittenNotation

end
