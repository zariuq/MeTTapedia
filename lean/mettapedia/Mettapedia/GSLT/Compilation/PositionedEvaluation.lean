module

public import Mettapedia.GSLT.Compilation.EvaluationMetagraphValues
public import Mettapedia.GSLT.Control.ReferenceEvaluationMachine
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LocatedStep

/-! # Evaluation at a licensed port of a live occurrence

The authored declaration determines which operand may be reduced. The
positioned graph relation supplies the edit at that port. The root occurrence
and path remain explicit throughout realization and reflection.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.PositionedEvaluation
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.Machines.Refocusing (Context)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Control (Declaration TermView)
open Control.AuthoredEvaluation (Spec Root SourceStep)
open EvaluationMetagraphValues (tree trees tag tree_injective)
variable (d : Declaration TermView.ofPattern)

def surround {k : d.signature.Kind} : Context d.signature () k → Shell → Shell
  | .nil,inner => inner
  | .cons rest f,inner => surround rest (.underLink (tag f.1.con) (trees f.1.before) inner (trees f.1.after))

private theorem fill_surround {k : d.signature.Kind} (c : Context d.signature () k) :
    ∀ (inner : Shell) (a : Tree) (r : Pattern), inner.fill a = tree r →
      (surround d c inner).fill a = tree (c.plug r) := by
  induction c with
  | nil => exact fun _ _ _ h => h
  | cons rest f ih =>
    intro inner a r fits
    change (surround d rest _).fill a = tree (Context.plug (g := d.signature) rest (Declaration.Slot.plug (V := TermView.ofPattern) f.1 r))
    apply ih
    simp [Shell.fill,fits,Declaration.Slot.plug,TermView.ofPattern,tree,EvaluationMetagraphValues.trees_eq]

def shell {k : d.signature.Kind} (c : Context d.signature () k) : Shell := surround d c .hole
theorem fill_shell {k : d.signature.Kind} (c : Context d.signature () k) (p : Pattern) :
    (shell d c).fill (tree p) = tree (c.plug p) := fill_surround d c .hole (tree p) p rfl

def licensed (s : Pattern) (p : Path) : Prop :=
  ∃ (k : d.signature.Kind) (c : Context d.signature () k) (r : Pattern), c.plug r = s ∧ (shell d c).path = p

def sourceAt (root : Pattern → Pattern → Prop) (s : Pattern) (p : Path) (v : Pattern) : Prop :=
  ∃ (k : d.signature.Kind) (c : Context d.signature () k) (r u : Pattern), c.plug r = s ∧ (shell d c).path = p ∧
    d.Ready r ∧ root r u ∧ c.plug u = v

def reaction (root : Pattern → Pattern → Prop) (a b : Tree) : Prop :=
  ∃ r u, a = tree r ∧ b = tree u ∧ d.Ready r ∧ root r u

theorem erase_path (wf : d.WellFormed) (root : Pattern → Pattern → Prop) (s v : Pattern) :
    (∃ p, sourceAt d root s p v) ↔ d.Lowered root s v := by
  rw [Declaration.lowered_iff_closure wf ()]
  constructor
  · rintro ⟨_,k,c,r,u,rfl,_,ready,rule,rfl⟩
    exact ⟨k,c,r,u,ready,rule,rfl,rfl⟩
  · rintro ⟨k,c,r,u,ready,rule,rfl,rfl⟩
    exact ⟨(shell d c).path,k,c,r,u,rfl,rfl,ready,rule,rfl⟩

/-- Every target value is read back, even when it was not supplied as an
encoded source endpoint. A path license inspects only the evaluation context,
independently of the root reaction or proposed replacement. -/
theorem position_exact (root : Pattern → Pattern → Prop) (s : Pattern) (p : Path) (z : Tree) :
    licensed d s p ∧ permitted (reaction d root) (tree s) p z ↔
      ∃ v, sourceAt d root s p v ∧ tree v = z := by
  constructor
  · rintro ⟨⟨k,c,r,rfl,rfl⟩,a,b,part,⟨r',u,rfl,rfl,ready,rule⟩,edit⟩
    have focus := (shell d c).focus (tree r)
    rw [fill_shell] at focus
    obtain rfl : r' = r := tree_injective (Option.some.inj (part.symm.trans focus))
    have prescribed := (shell d c).put (tree r') (tree u)
    rw [fill_shell,fill_shell] at prescribed
    exact ⟨c.plug u,⟨k,c,r',u,rfl,rfl,ready,rule,rfl⟩,
      Option.some.inj (((replace_exact ..).mpr prescribed).symm.trans ((replace_exact ..).mpr edit))⟩
  · rintro ⟨_,⟨k,c,r,u,rfl,rfl,ready,rule,rfl⟩,rfl⟩
    refine ⟨⟨k,c,r,rfl,rfl⟩,tree r,tree u,?_,⟨r,u,rfl,rfl,ready,rule⟩,?_⟩
    · rw [← fill_shell d c r]; exact (shell d c).focus _
    · rw [← fill_shell d c r,← fill_shell d c u]; exact (shell d c).put _ _

variable {O : Type*} [DecidableEq O]

def physical (root : Pattern → Pattern → Prop) (w : World O) (o : O) (p : Path) (out : World O) : Prop :=
  ∃ s r u, w.sees o = some (tree s) ∧ licensed d s p ∧ part? (tree s) p = some (tree r) ∧
    d.Ready r ∧ root r u ∧ Changes w o p (tree u) out

theorem physical_exact (root : Pattern → Pattern → Prop) (w : World O) (o : O) (p : Path) (s v : Pattern)
    (start : w.sees o = some (tree s)) :
    (∃ out, physical d root w o p out ∧ out.sees o = some (tree v)) ↔ sourceAt d root s p v := by
  constructor
  · rintro ⟨out,⟨t,r,u,atT,allowed,focus,ready,rule,change⟩,published⟩
    obtain rfl : t = s := tree_injective (Option.some.inj (atT.symm.trans start))
    obtain ⟨before,after,old,edit,_,seen⟩ := reflect_edit change
    obtain rfl : before = tree t := Option.some.inj (old.symm.trans start)
    have final : after = tree v := Option.some.inj (by simpa using (seen o).symm.trans published)
    obtain ⟨v',move,eq⟩ := (position_exact d root t p after).mp ⟨allowed,tree r,tree u,focus,⟨r,u,rfl,rfl,ready,rule⟩,edit⟩
    exact tree_injective (eq.trans final) ▸ move
  · intro step
    obtain ⟨allowed,a,b,focus,⟨r,u,rfl,rfl,ready,rule⟩,edit⟩ := (position_exact d root s p (tree v)).mpr ⟨v,step,rfl⟩
    obtain ⟨out,change,_,same⟩ := realize_edit start edit
    exact ⟨out,⟨s,r,u,start,allowed,focus,ready,rule,change⟩,by simpa using same o⟩

theorem other_roots {root : Pattern → Pattern → Prop} {w out : World O} {o : O} {p : Path}
    (step : physical d root w o p out) : out.roots.live = w.roots.live ∧ ∀ q ≠ o, out.sees q = w.sees q := by
  obtain ⟨_,_,_,_,_,_,_,_,changed⟩ := step
  obtain ⟨_,_,_,_,live,view⟩ := reflect_edit changed
  exact ⟨live,fun q h => by simpa [h] using view q⟩

/-- One source contraction has a selected-occurrence value edit. At a proper
port this is the graph's inside operation. At the empty path this theorem
concerns a root value update; a rule-level root commit has its own admission. -/
theorem authored_step_iff (env : RelationEnv) (lang : LanguageDef.Source) (spec : Spec) (wf : spec.declaration.WellFormed)
    (w : World O) (o : O) (s v : Pattern) (start : w.sees o = some (tree s)) :
    SourceStep env lang spec s v ↔ ∃ p out, physical spec.declaration (Root env lang spec) w o p out ∧
      out.sees o = some (tree v) := by
  rw [SourceStep,← erase_path spec.declaration wf]
  exact exists_congr fun p => (physical_exact _ _ _ _ p _ _ start).symm
end Mettapedia.GSLT.Compilation.PositionedEvaluation
