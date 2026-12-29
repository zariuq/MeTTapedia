module

public import Mettapedia.Validation.Lean.PeTTa.LibraryRole
public import Mettapedia.Languages.Lean.Spec.Versions.RevisionHistory

/-!
# Reading the three quoted declarations of the standard library

The written forms use named variables. Read each under its own binders and compare to the kernel signature at the selected revision.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (form Returns Applies Definition)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

open Serial (Gives Invokes Computes Finishes FunctionAt)
open SpaceSemantics (Cases matchValue matchBinding)
open Serial (casesOn singletonPattern)

namespace StatementText

open _root_.Lean (Name)
open Mettapedia.Languages.Lean
open Lean4Lean (VLevel)

inductive UniverseWord
  | prop
  | one
  | parameter
  | quotient

def UniverseWord.read (v : Spec.Revision) : UniverseWord → VLevel
  | .prop => .zero
  | .one => .succ .zero
  | .parameter => .param 0
  | .quotient => v.quotSort (.param 0)

def UniverseWord.print : UniverseWord → Atom
  | .prop => number 0
  | .one => number 1
  | .parameter => .symbol "u"
  | .quotient => .symbol "QuotLevel"

/-- Global symbols of the three statements. These statements use
distinct names for the locally bound variables. -/
inductive Head
  | iff
  | eq
  | nonempty
  | quot
  | make

def Head.name : Head → Name
  | .iff => Spec.iffName
  | .eq => Spec.eqName
  | .nonempty => Spec.nonemptyName
  | .quot => Spec.quotName
  | .make => Spec.quotMkName

def Head.print : Head → Atom
  | .iff => .symbol "Iff"
  | .eq => .symbol "Eq"
  | .nonempty => .symbol "Nonempty"
  | .quot => .symbol "Quot"
  | .make => .symbol "Quot.mk"

inductive Term
  | localRef (name : String)
  | global (name : Head) (levels : List UniverseWord)
  | sort (u : UniverseWord)
  | all (name : String) (domain body : Term)
  | app (fn arg : Term)

/-- The textual format puts an application spine into one list. -/
def Term.print : Term → Atom
  | .localRef x => .symbol x
  | .global head [] => head.print
  | .global head (l::ls) => form "at" [head.print,.expression ((l::ls).map UniverseWord.print)]
  | .sort .prop => .symbol "Prop"
  | .sort u => form "Sort" [u.print]
  | .all x d b => form "all" [.symbol x,d.print,b.print]
  | .app f x =>
    match f, f.print with
    | .app .., .expression es => .expression (es ++ [x.print])
    | _, g => .expression [g,x.print]

/-- At each product the domain sees the previous context. Only the
body sees the new binder. An unbound local has no interpretation. -/
def Term.read (v : Spec.Revision) : Term → List String → Option Spec.Expr
  | .localRef x, ctx => (ctx.idxOf? x).map Spec.Expr.bvar
  | .global h ls, _ => some (.const h.name (ls.map (UniverseWord.read v)))
  | .sort u, _ => some (.sort (u.read v))
  | .all x d b, ctx => do
    let A ← d.read v ctx
    let B ← b.read v (x::ctx)
    return .forallE A B
  | .app f x, ctx => do
    let F ← f.read v ctx
    let X ← x.read v ctx
    return .app F X

namespace Formulas

open Term (localRef app global)

/-- Fully applied binary and ternary functions. -/
def two (f a b : Term) := app (app f a) b
def three (f a b c : Term) := app (two f a b) c

def extensionality : Term :=
  let a := localRef "a"
  let b := localRef "b"
  .all "a" (.sort .prop) (.all "b" (.sort .prop)
    (.all "h" (two (global .iff []) a b) (three (global .eq [.one]) (.sort .prop) a b)))

def selection : Term :=
  let A := localRef "A"
  .all "A" (.sort .parameter) (.all "h" (app (global .nonempty [.parameter]) A) A)

def identify : Term :=
  let A := localRef "A"
  let r := localRef "r"
  let a := localRef "a"
  let b := localRef "b"
  let rel := Term.all "x" A (.all "y" A (.sort .prop))
  let q := two (global .quot [.parameter]) A r
  let mk := two (global .make [.parameter]) A r
  .all "A" (.sort .parameter) (.all "r" rel (.all "a" A (.all "b" A
    (.all "h" (two r a b) (three (global .eq [.quotient]) q (app mk a) (app mk b))))))

end Formulas

inductive Standard
  | propext
  | choice
  | sound
  deriving DecidableEq

namespace Standard

def name : Standard → Name
  | .propext => Spec.propextName
  | .choice => Spec.choiceName
  | .sound => Spec.quotSoundName

def arity : Standard → Nat
  | .propext => 0
  | .choice | .sound => 1

def phrase : Standard → Term
  | .propext => Formulas.extensionality
  | .choice => Formulas.selection
  | .sound => Formulas.identify

def statement (v : Spec.Revision) : Standard → Spec.Expr
  | .propext => Spec.canonicalPropextType
  | .choice => Spec.canonicalChoiceType
  | .sound => v.soundType

def requires : Standard → List Atom
  | .propext => [.symbol "Equality",form "Inductive" [.expression [text "Iff"]]]
  | .choice => [form "Inductive" [.expression [text "Nonempty"]]]
  | .sound => [.symbol "Quotient"]

def installed (v : Spec.Revision) (E : Spec.Env) : Standard → Prop
  | .propext => Spec.EqInstalled E ∧ Spec.IffInstalled E
  | .choice => Spec.NonemptyInstalled E
  | .sound => v.Installed E

variable {v : Spec.Revision} {E : Spec.Env} {U : Nat} {e : Spec.Expr}

/-- Interpreting the named statements gives the independent
specification, including the revised universe under five binders. -/
theorem read (r : Standard) (rev : Spec.Revision) :
    r.phrase.read rev [] = some (statement rev r) := by
  cases r <;> rfl

theorem canonical (r : Standard) :
    v.canonical E r.name U e ↔
      U = r.arity ∧ r.phrase.read v [] = some e ∧ installed v E r := by
  rw [read,Option.some.injEq,eq_comm (a := statement v r)]
  cases r <;>
    simp [Spec.Revision.canonical,Spec.Revision.SoundStatement,Spec.StdAxiomCanonical,
      name,arity,statement,installed,Spec.propextName,Spec.choiceName,Spec.quotSoundName]

theorem occurs (r : Standard) : r.name ∈ AxiomGate.official := by
  cases r <;> simp [name,AxiomGate.official]

theorem cover {n : Name} (hit : n ∈ AxiomGate.official) : ∃ r : Standard, n = r.name := by
  simp only [AxiomGate.official,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with h|h|h
  · exact ⟨.propext,h⟩
  · exact ⟨.choice,h⟩
  · exact ⟨.sound,h⟩

end Standard

theorem free_local (v : Spec.Revision) : (Term.localRef "A").read v [] = none := by rfl

theorem shadowing (v : Spec.Revision) :
    (Term.all "A" (.localRef "A") (.localRef "A")).read v ["b","A"] =
      some (.forallE (.bvar 1) (.bvar 0)) := by rfl

end StatementText
end Mettapedia.Validation.Lean.PeTTa
