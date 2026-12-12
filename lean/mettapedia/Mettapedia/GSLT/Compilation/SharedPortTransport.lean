module

public import Mettapedia.GSLT.Compilation.EvaluationMetagraphRuns

/-! # Reusing a table through a committed persistent edit

Physical edits may stage new values and then copy a path. Both operations
preserve the interpretation of every older handle. After any finite run
the same matcher table is valid for the new world. Roots and permissions
are read from the new world. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.PositionedEvaluation
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Control.AuthoredEvaluation (Machine)
variable {O : Type} [DecidableEq O] {w out : World O}

theorem values_prefix {o : O} {p : Path} {u : Tree} (change : Changes w o p u out) :
    w.values <+: out.values := by
  obtain ⟨more,vs,dst,layout,rep,h⟩ := change
  by_cases live : o ∈ w.roots.live
  · have old := List.getElem?_eq_getElem (l := w.values) (w.valid o live)
    have entry := (List.getElem?_append_left (l₂ := vs) (w.valid o live)).trans old
    have sim := copy_exact layout entry rep p
    cases run : copy? (w.heap ++ more) (w.roots.target o) p dst with
    | none => simp [replaceRoot?,live,run] at h
    | some result =>
      obtain ⟨heap,i⟩ := result
      have same : heap = out.heap := (by simpa only [replaceRoot?,live,not_true_eq_false,ite_false,run,
        Option.some.injEq,Prod.mk.injEq] using h : _ ∧ _).1
      cases put : replace? (w.values[w.roots.target o]'(w.valid o live)) p u with
      | none => simp [put,run] at sim
      | some v =>
        simp only [put,run] at sim
        obtain ⟨_,extra,_,_,valid,_⟩ := sim
        have canon := valid.unfolds
        rw [same,out.layout.unfolds,Option.some.injEq] at canon
        exact ⟨vs ++ extra,by rw [canon,List.append_assoc]⟩
  · simp [replaceRoot?,live] at h

theorem values_prefix_run {m : Machine} {env : RelationEnv} (trace : Relation.ReflTransGen (worldStep m env) w out) :
    w.values <+: out.values := by
  induction trace with
  | refl => exact List.prefix_refl _
  | tail _ change ih =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,actual⟩ := change
    exact ih.trans (values_prefix actual)

def Memo.afterChange {A : Type} {compute : Tree → List (A × Pattern)} (c : Memo compute w.values)
    {o : O} {p : Path} {u : Tree} (change : Changes w o p u out) : Memo compute out.values :=
  c.ofPrefix (values_prefix change)

/-- Transport retains the existing table; a proof of an actual run
supplies the validity of previously recorded entries in the new arena. -/
def Memo.afterRun {A : Type} {compute : Tree → List (A × Pattern)} (c : Memo compute w.values)
    {m : Machine} {env : RelationEnv} (trace : Relation.ReflTransGen (worldStep m env) w out) :
    Memo compute out.values := c.ofPrefix (values_prefix_run trace)

end Mettapedia.GSLT.Compilation.PositionedEvaluation
