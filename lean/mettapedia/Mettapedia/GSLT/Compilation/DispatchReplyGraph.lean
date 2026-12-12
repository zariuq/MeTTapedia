module

public import Mettapedia.GSLT.Compilation.DispatchBranchingRefinement
public import Mettapedia.GSLT.Compilation.ServiceReplyGraph

/-! # Dispatch by composition of first-reply graphs

Summarize each guard and trial reachable under the declared arm order.
The inventory contains every possible publication. A second bit records
whether all maximal executions publish. An arm may contribute a publication
while also having a path that never returns.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ServiceReplyGraph
variable {A B : Type} [DecidableEq A] [DecidableEq B]

def Summary.single (a : A) : Summary A := ⟨{a},true⟩

def available (o : Option (Summary A)) : Summary A := o.getD ⟨∅,false⟩

def Summary.bind? (s : Summary A) (k : A → Option (Summary B)) : Option (Summary B) :=
  if ∀ a ∈ s.replies, (k a).isSome then
    some ⟨s.replies.biUnion (fun a => (available (k a)).replies),
      s.total && decide (∀ a ∈ s.replies, (available (k a)).total = true)⟩
  else none

structure Describes (s : Summary A) (may : A → Prop) (must : (A → Prop) → Prop) : Prop where
  possible : ∀ a, a ∈ s.replies ↔ may a
  universal : ∀ p, s.accepts p ↔ must p

theorem single_describes (a : A) : Describes (Summary.single a) (· = a) (fun p => p a) :=
  ⟨fun _ => Finset.mem_singleton,fun _ => by simp [Summary.single,Summary.accepts]⟩

theorem bind_describes {s : Summary A} {may : A → Prop} {must : (A → Prop) → Prop}
    (parent : Describes s may must) (k : A → Option (Summary B)) {t : Summary B}
    (done_ : s.bind? k = some t) (cm : A → B → Prop) (cu : A → (B → Prop) → Prop)
    (children : ∀ a, may a → ∀ u, k a = some u → Describes u (cm a) (cu a)) :
    Describes t (fun b => ∃ a, may a ∧ cm a b) (fun p => must (fun a => cu a p)) := by
  unfold Summary.bind? at done_
  split at done_
  next complete =>
    obtain rfl := Option.some.inj done_
    have child (a : A) (mem : a ∈ s.replies) : Describes (available (k a)) (cm a) (cu a) := by
      obtain ⟨u,h⟩ := Option.isSome_iff_exists.mp (complete a mem)
      simpa [available,h] using children a ((parent.possible a).mp mem) u h
    constructor
    · intro b
      constructor
      · intro hit
        obtain ⟨a,ma,mb⟩ := Finset.mem_biUnion.mp hit
        exact ⟨a,(parent.possible a).mp ma,((child a ma).possible b).mp mb⟩
      · rintro ⟨a,ha,hb⟩
        have ma := (parent.possible a).mpr ha
        exact Finset.mem_biUnion.mpr ⟨a,ma,((child a ma).possible b).mpr hb⟩
    · intro p
      rw [← parent.universal]
      simp only [Summary.accepts,Bool.and_eq_true,decide_eq_true_eq,Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨total,childrenTotal⟩,all⟩
        exact ⟨total,fun a ma => ((child a ma).universal p).mp
          ⟨childrenTotal a ma,fun b mb => all b ⟨a,ma,mb⟩⟩⟩
      · rintro ⟨total,all⟩
        have each := fun a ma => ((child a ma).universal p).mpr (all a ma)
        exact ⟨⟨total,fun a ma => (each a ma).1⟩,fun b ⟨a,ma,mb⟩ => (each a ma).2 b mb⟩
  next => contradiction

end Mettapedia.GSLT.Compilation.ServiceReplyGraph

namespace Mettapedia.GSLT.Compilation.DispatchReplyGraph
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Step)
open ServiceReplyGraph
open DispatchSourceResolution (Source Result Resolves MustResolve)
open DispatchRunRefinement (Budget)
open DeterministicSegments (successors successors_exact firstReply)
open FiniteServiceReplies (EveryReply)
variable {A : Type} [DecidableEq A]

def service (s : Source) (b : Budget) (read : Pattern → Option A) (term : Pattern) : Option (Summary A) :=
  summarize (successors s.env s.language b.premiseDepth) read b.serviceSteps term

private theorem service_law (s : Source) (b : Budget) (read : Pattern → Option A) (term : Pattern)
    {q : Summary A} (ok : service s b read term = some q) :
    Describes q (firstReply (Step s.env s.language) read term) (EveryReply (Step s.env s.language) read term) := by
  obtain ⟨m,u⟩ := exact_summary (fun _ _ h => successors_exact h) read _ term ok
  exact ⟨m,u⟩

def resolve (s : Source) (b : Budget) : List String → Pattern → Option (Summary Result)
  | [],w => some (.single (.exhausted,w))
  | arm::rest,w => do
    let guardReplies ← service s b s.guardReply (s.guardTerm arm w)
    guardReplies.bind? fun
      | .pending => some (.single (.pending arm,w))
      | .no => resolve s b rest w
      | .yes => do
        let trials ← service s b s.trialReply (s.trialTerm arm w)
        trials.bind? fun
          | (none,v) => resolve s b rest (s.mode.isolation.afterFailure w v)
          | (some a,v) => some (.single (.commit arm a,s.mode.afterSuccess w v))

theorem resolve_exact (s : Source) (b : Budget) (arms : List String) (w : Pattern) {q : Summary Result}
    (ok : resolve s b arms w = some q) : Describes q (Resolves s arms w) (MustResolve s arms w) := by
  induction arms generalizing w q with
  | nil => obtain rfl := Option.some.inj ok; exact single_describes _
  | cons arm rest ih =>
    rw [resolve] at ok
    obtain ⟨guards,hg,assembled⟩ := Option.bind_eq_some_iff.mp ok
    apply bind_describes (service_law s b _ _ hg) _ assembled
    rintro verdict _ child selected
    cases verdict with
    | pending => obtain rfl := Option.some.inj selected; exact single_describes _
    | no => exact ih _ selected
    | yes =>
      obtain ⟨trials,ht,joined⟩ := Option.bind_eq_some_iff.mp selected
      apply bind_describes (service_law s b _ _ ht) _ joined
      rintro ⟨result,v⟩ _ reply got
      cases result with
      | none => exact ih _ got
      | some a => obtain rfl := Option.some.inj got; exact single_describes _

end Mettapedia.GSLT.Compilation.DispatchReplyGraph
