module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BinderPositions
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ValueTransitions
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.PresentationPayloads
public import Mettapedia.GSLT.Compilation.EvaluationMetagraphValues

/-! # A scoped field edit on a shared metagraph

The syntax of the binding-tree presentation gives an independent, reversible
encoding. Only field terms are editable here; constructor codes and binding
arities are not semantic child positions. This layout witnesses the laws,
rather than prescribing a physical layout for an implementation. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BinderHeap
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Position (Context prepend)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Term (supportedAt)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.GSLT.Compilation.EvaluationMetagraphValues (tree trees tag tree_injective)
open Presentation.Payloads

def encode (t : Term) : Tree := tree (termPattern t)

theorem faithful : Function.Injective encode := tree_injective.comp termPattern_injective

def fieldShell (xs : List (Nat × Term)) (d : Nat) (c : Shell) (ys : Fields) : Shell :=
  match xs with
  | [] => .underLink (tag "TcFieldsCons") [tree (indexPattern d)] c [tree (fieldsPattern ys)]
  | (n,t)::rest => .underLink (tag "TcFieldsCons") [tree (indexPattern n),encode t]
      (fieldShell rest d c ys) []

private theorem field_fill (xs : List (Nat × Term)) (d : Nat) (c : Shell) (ys : Fields)
    (t : Term) (v : Tree) (eq : c.fill v = encode t) :
    (fieldShell xs d c ys).fill v = tree (fieldsPattern (prepend xs (.cons d t ys))) := by
  induction xs with
  | nil => simp [fieldShell,Shell.fill,eq,prepend,fieldsPattern,tree,trees,encode]
  | cons x xs ih =>
    rcases x with ⟨k,s⟩
    simp [fieldShell,Shell.fill,ih,prepend,fieldsPattern,tree,trees,encode]

def shell : Context Head → Shell
  | .hole => .hole
  | .child h xs d c ys => .underLink (tag "TcNode") [tree (headPattern h)]
      (fieldShell xs d (shell c) ys) []

/-- The selected field in this particular storage witness is reached
through the tails of the preceding fields, then the field term. -/
def fieldPath : Nat → Path → Path
  | 0,rest => 1::rest
  | n+1,rest => 2::fieldPath n rest

private theorem field_path (xs : List (Nat × Term)) (d : Nat) (c : Shell) (ys : Fields) :
    (fieldShell xs d c ys).path = fieldPath xs.length c.path := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x; simp [fieldShell,Shell.path,fieldPath,ih]

theorem child_path (h : Head) (xs : List (Nat × Term)) (d : Nat) (c : Context Head) (ys : Fields) :
    (shell (.child h xs d c ys)).path = 1::fieldPath xs.length (shell c).path := by
  change 1::(fieldShell xs d (shell c) ys).path = _
  rw [field_path]

theorem fill_exact (c : Context Head) (t : Term) : (shell c).fill (encode t) = encode (c.fill t) := by
  induction c with
  | hole => rfl
  | child h xs d c ys ih =>
    simp [shell, Shell.fill, Context.fill,encode,termPattern,tree,trees]
    exact field_fill xs d (shell c) ys (c.fill t) (encode t) ih

theorem focus_exact (c : Context Head) (t : Term) :
    part? (encode (c.fill t)) (shell c).path = some (encode t) := by
  rw [← fill_exact]; exact Shell.focus ..

theorem edit_exact (c : Context Head) (t v : Term) :
    Edit (encode (c.fill t)) (shell c).path (encode v) (encode (c.fill v)) := by
  rw [← fill_exact, ← fill_exact]; exact Shell.put ..

variable {O : Type*} [DecidableEq O]

/-- At this particular root and binding position, the physical update exists,
and every successful update there has the indicated observations. -/
theorem physical_exact (w : World O) (o : O) (c : Context Head) (old v : Term)
    (start : w.sees o = some (encode (c.fill old))) :
    (∃ next, Changes w o (shell c).path (encode v) next) ∧
    ∀ next, Changes w o (shell c).path (encode v) next →
      next.roots.live = w.roots.live ∧
      ∀ q, next.sees q = if q = o then some (encode (c.fill v)) else w.sees q := by
  have edit := edit_exact c old v
  obtain ⟨out,step,_,_⟩ := realize_edit start edit
  refine ⟨⟨out,step⟩,?_⟩
  intro next run
  obtain ⟨s,t,read,wrote,live,obs⟩ := reflect_edit run
  rw [start, Option.some.injEq] at read
  subst s
  have eq := ((replace_exact ..).mpr wrote).symm.trans ((replace_exact ..).mpr edit)
  cases Option.some.inj eq
  exact ⟨live,obs⟩

/-- A root-relative replacement may be shared outside this occurrence:
only the selected path receives its lifted interpretation. -/
theorem import_exact (w : World O) (o : O) (c : Context Head) (old rhs : Term) (n : Nat)
    (start : w.sees o = some (encode (c.fill old)))
    (oldScope : supportedAt n (c.fill old) = true) (ok : supportedAt n rhs = true) :
    supportedAt n (c.fill (c.importTerm rhs)) = true ∧
    ∃ next, Changes w o (shell c).path (encode (c.importTerm rhs)) next ∧
      ∀ q, next.sees q = if q = o then some (encode (c.fill (c.importTerm rhs))) else w.sees q := by
  rw [c.scope_fill, Bool.and_eq_true] at oldScope
  rw [c.import_scope,oldScope.1,ok]
  obtain ⟨⟨next,step⟩,all⟩ := physical_exact w o c old (c.importTerm rhs) start
  exact ⟨rfl,next,step,(all next step).2⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BinderHeap
