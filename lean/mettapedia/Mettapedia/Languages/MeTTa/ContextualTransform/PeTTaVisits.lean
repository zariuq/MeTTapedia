module

public import Mettapedia.Languages.MeTTa.ContextualTransform.PeTTaPremiseCuts
public import Mettapedia.Machines.Cursor.LetSelectedReplay

/-!
# Visiting a reply and continuing its producer

At one cut a producer can be drained into a list. A client may observe the
world at an answer, change it and request the next one. This makes the
validity of eager collection a property of the residual search. In the
example, visiting the first reply enables another answer to the same
invocation. The update needs no parallel worker.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.ContextualTransform.PeTTaVisits

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Bindings
open Mettapedia.Languages.MeTTa.PeTTa.LibTransform (Search Trace)
open PeTTaWorldSemantics.Search (pure)
open Interpretation (Handler)
open PeTTaPremiseCuts (invoke)
open PeTTaBoundPremises (perform)

variable {S A B G R : Type} {Op : Type → Type → Type 1}

def buffer (t : Trace S A) : Trace S A :=
  Search.superpose t.drain.1 t.drain.2

/-- A producer's final store and answers are always preserved when the
only observation is exhaustive collection with no intervening consumer. -/
theorem end_only (t : Trace S A) : (buffer t).drain = t.drain :=
  Search.drain_superpose _ _

/-- After the first answer, the remaining answers must be independent of
the state supplied by the consumer, with each state returned unchanged. -/
def Detached : Trace S A → Prop
  | .done _ => True
  | .answer _ s next => ∀ u, next u = Search.superpose (next s).drain.1 u

theorem buffer_iff (t : Trace S A) : buffer t = t ↔ Detached t := by
  cases t with
  | done s => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | answer x s next =>
    change Trace.answer x (next s).drain.2 (Search.superpose (next s).drain.1) =
      Trace.answer x s next ↔ _
    rw [Trace.answer.injEq]
    constructor
    · rintro ⟨_,_,eq⟩
      exact fun u => congrFun eq.symm u
    · intro detached
      have tail : next = Search.superpose (next s).drain.1 := funext detached
      refine ⟨rfl,?_,tail.symm⟩
      have same := congrArg (fun r : Trace S A => r.drain.2) (congrFun tail s)
      exact same.trans (congrArg Prod.snd (Search.drain_superpose _ _))

theorem all_clients (t : Trace S A) :
    (∀ (C : Type) (k : A → Search S C), (buffer t).bind k = t.bind k) ↔ Detached t := by
  constructor
  · intro clients
    apply (buffer_iff t).mp
    have same := clients A pure
    unfold PeTTaWorldSemantics.Search.pure at same
    rw [PeTTaWorldSemantics.Trace.bind_pure, PeTTaWorldSemantics.Trace.bind_pure] at same
    exact same
  · intro ok _ _
    rw [(buffer_iff _).mpr ok]

/-- At the level of the ordered body, interpreting a branch runs only
the continuation selected by its bound input. -/
theorem branch (H : Handler Op (Search S)) (e : Expr G (A ⊕ B))
    (l : Body Op (G × A) R) (r : Body Op (G × B) R) (g : G) :
    invoke H (.branch e l r) g =
      Sum.elim (fun a => invoke H l (g,a)) (fun b => invoke H r (g,b)) (e.get g) := by
  unfold invoke perform
  simp only [Interpretation.run]
  cases e.get g with
  | inl a =>
    change ((perform H l (g,a)).bind (fun t => pure
      (Sum.inl (a,t) : RuleSyntax.Bindings.Search.Trace (.branch e l r)))).bind _ =
      invoke H l (g,a)
    erw [PeTTaWorldSemantics.Search.bind_assoc]
    congr 1
  | inr b =>
    change ((perform H r (g,b)).bind (fun t => pure
      (Sum.inr (b,t) : RuleSyntax.Bindings.Search.Trace (.branch e l r)))).bind _ =
      invoke H r (g,b)
    erw [PeTTaWorldSemantics.Search.bind_assoc]
    congr 1

namespace Example

inductive Name | a | b
  deriving DecidableEq, Repr

abbrev World := List Name

def offer : Search World Name := fun w =>
  .answer .a w (fun u => if Name.a ∈ u then .answer .b u .done else .done u)

def record (n : Name) : Search World Name :=
  fun w => .answer n (w ++ [n]) .done

inductive Service : Type → Type → Type 1
  | offer : Service Unit Name
  | record : Service Name Name

def handler (eager : Bool) : Handler Service (Search World) := fun op =>
  match op with
  | .offer => fun _ w => if eager then buffer (offer w) else offer w
  | .record => record

def rule : Body Service Unit Name :=
  .bind .offer .here <| .bind .record (.snd .here) <| .ret (.snd .here)

theorem one_question :
    (offer []).drain = ([.a],[]) ∧
    (invoke (handler false) rule () []).drain = ([.a,.b],[.a,.b]) ∧
    (invoke (handler true) rule () []).drain = ([.a],[.a]) := by
  exact ⟨rfl,rfl,rfl⟩

theorem attached : ¬ Detached (offer []) := by
  intro frozen
  have wrong := (all_clients _).mpr frozen Name record
  have eq := congrArg (fun t => t.drain.1) wrong
  exact (by decide : [Name.a] ≠ [Name.a,Name.b]) eq

/-- A proposal phase followed by one live visit per selected reply.
Each replay enumerates current replies, retaining only the recorded key. -/
def episode (eager : Bool) (start : World) : List Name × World :=
  let entry := (invoke (handler eager) rule () start).drain
  let tickets := Mettapedia.Machines.Cursor.RankedReplies.issue id entry.1
  let fire := fun t => fun w : World =>
    let now := (offer w).drain
    match Mettapedia.Machines.Cursor.RankedReplies.fetch id now.1 t with
    | none => Trace.done now.2
    | some n => record n now.2
  ((Search.superpose tickets).bind fire entry.2).drain

theorem two_cuts :
    episode false [] = ([.a,.b],[.a,.b,.a,.b]) ∧
    episode true [] = ([.a],[.a,.a]) := by decide +kernel

/-- A new visit can change the world even if validation later refuses
the result. This computation has no data race. -/
def tick (n : ℕ) : Trace ℕ ℕ := .answer (n+1) (n+1) .done

theorem double_effect (n : ℕ) :
    let first := (tick n).drain
    let later := (tick first.2).drain
    first = ([n+1],n+1) ∧ later = ([n+2],n+2) ∧
      Mettapedia.Machines.Cursor.RankedReplies.replay id first.1 later.1 = [] := by
  refine ⟨rfl,rfl,?_⟩
  change Mettapedia.Machines.Cursor.RankedReplies.replay id [n+1] [n+2] = []
  simp [Mettapedia.Machines.Cursor.RankedReplies.replay,
    Mettapedia.Machines.Cursor.RankedReplies.issue,Mettapedia.Machines.Cursor.RankedReplies.issueFrom,
    Mettapedia.Machines.Cursor.RankedReplies.fetch,Mettapedia.Machines.Cursor.RankedReplies.fiber]

end Example
end Mettapedia.Languages.MeTTa.ContextualTransform.PeTTaVisits
