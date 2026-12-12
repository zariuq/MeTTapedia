module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedKnowledgeFirings

/-! # Finite successful schedules while live contextual knowledge changes
An adjacent exchange is checked at its actual prefix. A witnessed joint
model is necessary: two individually consistent constraints can clash.
After exchange the remaining run sees equivalent theories, not an
assumption that a prior finite-budget solver must take the same route. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Firings
open Mettapedia.OSLF.Binding
open ContextualFamily
open ScopedOpening (Ext)
open ScopedEncoding (Scope)
open Cut (Request Licensed full ask Equivalent Refines)
variable {S : Signature} {V O I : Type} {d : V → MetaArity S} {outer : O → Scope (Ext S d)}
local notation "R" => ScopedOccurrences.Roots (S:=Ext S d) outer
local notation "W" => Witness d O

private theorem eqv_refl (K : Facts d) : Equivalent K K := ⟨fun _ _ h => h,fun _ _ h => h⟩
private theorem eqv_trans {a b c : Facts d} (ab : Equivalent a b) (bc : Equivalent b c) : Equivalent a c :=
  ⟨fun t h ok => bc.1 t h (ab.1 t h ok),fun t h ok => ab.2 t h (bc.2 t h ok)⟩

private theorem add_refines {K L : Facts d} (relation : Refines K L) (extra : Facts d) :
    Refines (K.add extra) (L.add extra) := by
  intro Y t h ok; obtain ⟨base,added⟩ := (holds_add ..).mp ok; exact (holds_add ..).mpr ⟨relation t h base,added⟩

theorem rebase_full {K L : Facts d} (rel : Equivalent K L) (req : Request d) : Equivalent (full K req) (full L req) :=
  ⟨add_refines (add_refines rel.1 _) _,add_refines (add_refines rel.2 _) _⟩

theorem rebase_guard {K L : Facts d} (rel : Equivalent K L) (req : Request d) (ok : Licensed K req) : Licensed L req := by
  have fullLive := Cut.feasible_under (rebase_full rel req).1 ok.1
  refine ⟨fullLive,fun g mem => Cut.granted_under ?_ g.2 g.1 (ok.2 g mem) (Cut.feasible_under (Cut.full_refines_ask L req) fullLive)⟩
  rcases req with ⟨m,t,when_,gs⟩
  cases when_
  · exact add_refines (add_refines rel.2 _) _
  · exact add_refines rel.2 _

variable [DecidableEq S.Srt] [DecidableEq V] [DecidableEq O] (ops : I → Event d O)
inductive Execution : R → Facts d → List (I × W) → R → Facts d → Prop where
  | nil (s : R) (k : Facts d) : Execution s k [] s k
  | cons {r mid out k last i w rest} : Admitted r mid k (ops i) w →
      Execution mid (full k w.request) rest out last → Execution r k ((i,w)::rest) out last

theorem rebase {r out : R} {K L last} {word} (run_ : Execution ops r K word out last) (rel : Equivalent K L) :
    ∃ target, Execution ops r L word out target ∧ Equivalent last target := by
  induction run_ generalizing L with
  | nil => exact ⟨_,.nil ..,rel⟩
  | cons step _ ih =>
    obtain ⟨target,rest,final⟩ := ih (rebase_full rel _)
    exact ⟨target,.cons ⟨step.committed,step.consulted,rebase_guard rel _ step.authorized⟩ rest,final⟩

/-- Only the earlier readiness of B is additional evidence. The common
model comes from the successful original A-then-B run, not from endpoints.
A missing certificate is not a guard failure. -/
inductive Swap : R → Facts d → List (I × W) → List (I × W) → Prop where
  | here {r t k i j x y rest} : Admitted r t k (ops j) y → compatible (ops i) (ops j) x y = true →
      Swap r k ((i,x)::(j,y)::rest) ((j,y)::(i,x)::rest)
  | later {r mid k i w a b} : Admitted r mid k (ops i) w → Swap mid (full k w.request) a b →
      Swap r k ((i,w)::a) ((i,w)::b)

private theorem data_deterministic {r l t : R} {op : Event d O} {K} {w : W}
    (a : Admitted r l K op w) (b : Admitted r t K op w) : l=t := by
  have one := (ScopedTransfers.Live.attempt_exact ..).mpr a.committed
  have two := (ScopedTransfers.Live.attempt_exact ..).mpr b.committed
  exact (Prod.mk.inj (Option.some.inj (one.symm.trans two))).2

theorem exchange {r out : R} {K last a b} (leg : Swap ops r K a b) (source : Execution ops r K a out last) :
    ∃ target, Execution ops r K b out target ∧ Equivalent last target ∧ a.Perm b := by
  induction leg generalizing out last with
  | @here r t k i j x y rest early ok =>
    cases source with | cons a tail =>
      cases tail with | cons afterB suffix =>
        obtain ⟨common,laterB,laterA,same⟩ := diamond a early ok afterB.authorized.1
        obtain rfl := data_deterministic (op:=ops j) laterB afterB
        obtain ⟨target,rebased,final⟩ := rebase ops suffix same
        exact ⟨target,.cons early (.cons laterA rebased),final,List.Perm.swap _ _ _⟩
  | later head _ ih =>
    cases source with | cons original tail =>
      obtain rfl := data_deterministic original head
      obtain ⟨target,newTail,final,order⟩ := ih tail
      exact ⟨target,.cons head newTail,final,order.cons _⟩

theorem exchanges {r out : R} {K last a b} (path : Relation.ReflTransGen (Swap ops r K) a b)
    (source : Execution ops r K a out last) :
    ∃ target, Execution ops r K b out target ∧ Equivalent last target ∧ a.Perm b := by
  induction path with
  | refl => exact ⟨last,source,eqv_refl _,List.Perm.refl _⟩
  | tail _ leg ih =>
    obtain ⟨mid,passed,one,order⟩ := ih
    obtain ⟨target,done_,two,later⟩ := exchange ops leg passed
    exact ⟨target,done_,eqv_trans one two,order.trans later⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Firings
