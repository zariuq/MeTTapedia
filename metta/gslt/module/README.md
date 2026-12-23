# Languages as definitions

A file in this folder defines a language: the sorts of its expressions, the
forms of expression with their binders, its equations, and what holds or
happens in it, as judgments with inferences or as steps of computation.

## Logics and their proofs

Two short files describe a system of logic. The first says what holds in it.
Someone who knows the system should recognise it there. The second says what
checking a proof involves, with one clause for each form of proof.

| System | What holds | What checking a proof involves |
| --- | --- | --- |
| HOL Light | [HOLLogic](HOLLogic.module) | [HOLProofs](HOLProofs.module) |
| Megalodon | [MegalodonLogic](MegalodonLogic.module) | [MegalodonProofs](MegalodonProofs.module) |
| Metamath Zero | [MM0Logic](MM0Logic.module) | [MM0Proofs](MM0Proofs.module) |
| Dedukti | [DeduktiLogic](DeduktiLogic.module) | [DeduktiProofs](DeduktiProofs.module) |
| Lean | [LeanLogic](LeanLogic.module) | [LeanProofs](LeanProofs.module), [LeanConversion](LeanConversion.module), [LeanLevels](LeanLevels.module) |

MM0 and Dedukti are frames for other logics. Their first files show how a
logic is added: Peano arithmetic to MM0, simple type theory to Dedukti.

Lean's first file says when two terms are equal at a type. It is the beginning
of a chain, in which each file adds to the one before it what Lean 4.38 has in
addition:

| File | What it adds |
| --- | --- |
| [LeanLevelEquality](LeanLevelEquality.module) | When two universe levels are equal |
| [LeanConstants](LeanConstants.module) | Constants with universe parameters, and what definitions, theorems and axioms say |
| [LeanInductive](LeanInductive.module) | Inductive types, also mutual and nested ones, with their recursors, and structures with their projections |
| [LeanQuotients](LeanQuotients.module) | The types of classes of a relation |
| [LeanLiterals](LeanLiterals.module) | Numbers and texts, and the arithmetic that Lean's kernel computes by itself |

`Lean438()` in the last file is the whole. [LeanFiles](LeanFiles.module) adds what
a file of declarations says about them besides, such as how a recursor computes.
[LeanStructures](LeanStructures.module) is a page of examples: what the declaration
of a structure adds.

### Reading the first file

This is the inference of HOL Light for equality of functions:

```text
ABS[A,B] . s:A -> B, t:A -> B |
  fresh x:A in { ?s[x] ≡ ?t[x] } |- (Abs ^x.?s[x]) ≡ (Abs ^x.?t[x]);
```

It holds for all types `A` and `B`. Before the first `|` are its unknowns: `s`
and `t` are terms of type `B` in which a variable of type `A` may occur, and
`?s[x]` is `s` at `x`. The premises stand between `|` and `|-`, the conclusion
after `|-`. The premise `fresh x:A in {…}` is to be proved for a new variable
`x`, and `^x.t` binds `x` in `t`. In `with J in {…}` the judgment `J` may be
assumed.

Conditions on variables need no words of their own. HOL Light demands that `x`
occurs in no hypothesis, and here it cannot, because it is new. An unknown that
must not mention `x` is written without it. In `(Lam ^x.(Ap f x)) = f`, one of
Megalodon's two equations, `f` cannot depend on `x`. Written `?f[x]`, it could.

### Reading the second file

This is the clause for the same inference:

```text
Abstraction . v:Term, p:Theorem |- (derive (Abs v p)) ~>
  (Require (Variable v)
    (Require (Equation p)
      (Require (Fresh v (Hypotheses p))
        (Sequent (Hypotheses p)
          (Equal (Lambda v (Left p)) (Lambda v (Right p)))))));
```

`derive` asks what an inference establishes. The answer is an expression over
operations on terms, contexts and theorems, such as `Fresh` and `Left`. The
program that checks proofs supplies these operations, with its own
representation of terms. Which parts of a proof it looks at, and which
conditions it tests, is all in the clauses.

A checker can also be
[computed from the first file](../../../lean/mettapedia/Mettapedia/Logic/TierZero/README.md#a-checker-computed-from-the-page)
alone.

### What is proved about them

Theorems in Lean compare the first files with independent accounts of the
systems, the second files with what the systems prove, and the two files of a
system with each other. They are listed with their exact scope in
[Inference, reconstruction and rechecking](../../../lean/mettapedia/Mettapedia/Logic/TierZero/README.md#two-different-gslt-judgments).

## Other files

| Files | Contents |
| --- | --- |
| `LeanKernel`, `HOLLightKernel`, `MegalodonKernel`, `MM0Kernel`, `DeduktiKernel` | Programs of proof checkers step by step, with the operations on terms written out |
| [LeanLogicFixtures](LeanLogicFixtures.module), [LeanLogicFormationBlindWitness](LeanLogicFormationBlindWitness.module) | A small environment for Lean's logic, and a wrong presentation of its conversion |
| [OpenTheory](OpenTheory.module) | The inferences and articles of OpenTheory |
| `…To…`, [LeanExport](LeanExport.module), [Lean](Lean.module), [MeTTaCore](MeTTaCore.module) | Translations between languages, and the languages that they connect |
| `MeTTa…Presentation` | Several notations for the atoms of MeTTa |
| `CHR…`, `Datalog…`, `Erlang…`, `OCaml…`, [gold](gold), [prolog](prolog) | Programming languages: syntax, intermediate languages and machines |
| `Collection…`, `Indexed…` | Examples of collections with a remainder, and of indexed inductive types |
| [readers](readers) | File formats of proof checkers |
| [module_v1.cf](module_v1.cf) | The grammar of these files |
