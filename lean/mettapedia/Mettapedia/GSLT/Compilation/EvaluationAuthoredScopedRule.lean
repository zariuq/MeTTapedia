module

public import Mettapedia.GSLT.Compilation.EvaluationScopedSchemaHeads
public import Mettapedia.GSLT.Compilation.EvaluationScopedExtraction
public import Mettapedia.GSLT.Compilation.ModuleProgram
public import Mettapedia.GSLT.Compilation.EvaluationImplicitCapture
public import Mettapedia.GSLT.LanguageDef.ScopedBindingElaboration

/-! # Deriving an addressed contextual rule from a public module entry

Selection is by source ordinal and source result sort. The input elaborator
reads the matched occurrence under its declared binders and the output
elaborator computes its use arguments. The addressed path and right-hand
context are then derived from these actual terms.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.MeTTaIL
open Syntax
open LanguageDef.BindingSyntax
open ScopedElaboration (metaArities)
open ScopedElaboration.SchemaElaboration
open EvaluationScopedSchemaTerms (toFamily toListSchema)
open EvaluationScopedExtraction (Generated)

variable {l : LanguageDef.Source} {n : Fin l.rewrites.length} {ty : TypeExpr}

/-- The original produced schema after its two reader receipts agree on the installed declaration. -/
def outputTerm (a : AuthoredSchema l n .left ty) (b : AuthoredOutputSchema l n .right ty) :
    Term (SchemaSignature l (l.rewrites.get n) a.spec) [] ty := by
  have same := Option.some.inj (b.attached.symm.trans a.attached)
  have noBinders : b.locals = [] := Option.some.inj b.atBinders.symm
  have term := b.compiled.term
  rw [same,noBinders] at term
  exact term

structure Program (l : LanguageDef.Source) (n : Fin l.rewrites.length) (ty : TypeExpr) where
  input : AuthoredSchema l n .left ty
  output : AuthoredOutputSchema l n .right ty
  generated : Generated (metaArities (language := l) (l.rewrites.get n) input.spec).get [] ty
  extraction : EvaluationScopedExtraction.extract? (toFamily input.compiled.term) (toFamily (outputTerm input output)) = some generated

inductive Refusal where
  | premises
  | inputSchema
  | outputSchema
  | contextualShape
  deriving BEq, Repr

def fromSides (a : AuthoredSchema l n .left ty) (b : AuthoredOutputSchema l n .right ty) : Except Refusal (Program l n ty) :=
  match h : EvaluationScopedExtraction.extract? (toFamily a.compiled.term) (toFamily (outputTerm a b)) with
  | none => .error .contextualShape
  | some g => .ok ⟨a,b,g,h⟩

/-- Distinguish a missing scope or typing on either side from a well-read
rule with several holes or a non-pattern capture. -/
def prepare (l : LanguageDef.Source) (n : Fin l.rewrites.length) (ty : TypeExpr) : Except Refusal (Program l n ty) :=
  if (l.rewrites.get n).premises = [] then
    match elaborateAuthoredSchema? l n .left ty, elaborateAuthoredOutput? l n .right ty with
    | none,_ => .error .inputSchema
    | some _,none => .error .outputSchema
    | some a,some b => fromSides a b
  else .error .premises

def derive? (l : LanguageDef.Source) (n : Fin l.rewrites.length) (ty : TypeExpr) : Option (Program l n ty) :=
  (prepare l n ty).toOption

abbrev Selected (l : LanguageDef.Source) (ty : TypeExpr) := (n : Fin l.rewrites.length) × Program l n ty

def row? (l : LanguageDef.Source) (i : Nat) (ty : TypeExpr) : Option (Selected l ty) :=
  if h : i < l.rewrites.length then (derive? l ⟨i,h⟩ ty).map (fun c => ⟨⟨i,h⟩,c⟩) else none

/-- The compiler reads ordinary objects with canonical binder displays and
materializes a redundant capture spec only when the reference matches and
reducts agree. Witness ordinals are preserved on the premise-free class. -/
def effective (l : LanguageDef.Source) := EvaluationImplicitCapture.language l.eraseBinderMetadata

/-- The selected entry is the ordinary reader's entry, with its installed
dependency declaration. Quotienting binder displays preserves that declaration. -/
def fromModule (lib : ModuleProgram.Library) (src : LanguageDef.ModuleSource.Module) (i : Nat) (ty : TypeExpr)
    (policy : LanguageDef.ModuleSource.ApplicationPolicy := .nominal) :
    Except LanguageDef.ModuleSource.Error ((e : ModuleProgram.Entry) × Option (Selected (effective e.language) ty)) := do
  let e ← ModuleProgram.read lib src policy
  return ⟨e,row? (effective e.language) i ty⟩

/-- The selected clause and the supplied subject share one symbol table
throughout this firing. The table is part of the representation of the
store. Its indices are meaningful only with that table. -/
def Program.table (c : Program l n ty)
    (t : Term (SchemaSignature l (l.rewrites.get n) c.input.spec) [] ty) : List Nat :=
  (EvaluationScopedSchemaTerms.symbols c.generated.rule.left ++
    EvaluationScopedSchemaTerms.symbols (toFamily (outputTerm c.input c.output)) ++
    EvaluationScopedSchemaTerms.symbols (toFamily t)).eraseDups

def Program.presentation (c : Program l n ty) (t : Term (SchemaSignature l (l.rewrites.get n) c.input.spec) [] ty) :=
  EvaluationScopedSchemaTerms.headsWith l (metaArities (language := l) (l.rewrites.get n) c.input.spec) (c.table t)

def Program.run? (c : Program l n ty) (s : Pattern) : Option Pattern := do
  let t ← ScopedElaboration.TargetReification.reifyTarget? l (l.rewrites.get n) c.input.spec [] s ty
  let q ← EvaluationScopedRootRule.issue? (c.presentation t.compiled.term) c.generated.rule (toFamily t.compiled.term)
  return readback (toListSchema q.result)

/-- Every returned syntax tree is the readback of an independently
admitted scoped source contraction on the reified input. Conversely each
such source result is returned by the generated rule. -/
theorem Program.run_exact (c : Program l n ty) (s v : Pattern) :
    c.run? s = some v ↔ ∃ t, ScopedElaboration.TargetReification.reifyTarget? l (l.rewrites.get n) c.input.spec [] s ty = some t ∧
      ∃ u, EvaluationScopedRootRule.Contracts c.generated.rule (toFamily t.compiled.term) u ∧ readback (toListSchema u) = v := by
  constructor
  · intro yes
    obtain ⟨t,reified,next⟩ := Option.bind_eq_some_iff.mp yes
    obtain ⟨q,issued,last⟩ := Option.bind_eq_some_iff.mp next
    have result := Option.some.inj last
    refine ⟨t,reified,q.result,?_,result⟩
    exact (EvaluationScopedRootRule.results_exact (c.presentation t.compiled.term) c.generated.rule _ _).mp ⟨q,issued,rfl⟩
  · rintro ⟨t,parsed,u,source,rfl⟩
    obtain ⟨q,issued,rfl⟩ := (EvaluationScopedRootRule.results_exact (c.presentation t.compiled.term) c.generated.rule _ _).mpr source
    exact Option.bind_eq_some_iff.mpr ⟨t,parsed,Option.bind_eq_some_iff.mpr ⟨q,issued,rfl⟩⟩

end Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
