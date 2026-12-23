module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedPortChecks

/-!
# The complete path through the intermediate typed query

All three applications use the same parsed file. The receiving
extension is recovered from Pair and retained through Box. The
composite action checks the same final formation and computes the
same exact final record as the two successive transports.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.QueryPorts

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native.Copying (Phase)
open Native.Copying.Converting (Accepted)
open Native.Converted (a b c d obj)
open Native.Receipts (index)
open TypedConversion renaming Tree → Receipt
open AuthoredCompilation (Declaration)
open ModuleGrammar

open Native.Copying.Fields (Carried)
open Native.Copying.Converting (Request)

theorem present :
    (selected "Caller").isSome ∧ (selected "Receiver").isSome ∧ (selected "Published").isSome := by
  have observed := tested
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff] at observed
  obtain ⟨_,l,_,k,_,m,_⟩ := observed
  rw [← agrees] at l k m
  have a := congrArg Option.isSome l
  have b := congrArg Option.isSome k
  have c := congrArg Option.isSome m
  rw [Option.isSome_map] at a b c
  exact ⟨a,b,c⟩

def caller := (selected "Caller").get present.1
def receiver := (selected "Receiver").get present.2.1
def published := (selected "Published").get present.2.2

theorem caller_eq : picked "Caller" = some caller.entry := by
  rw [← agrees,show selected "Caller" = some caller from (Option.some_get _).symm];rfl

theorem receiver_eq : picked "Receiver" = some receiver.entry := by
  rw [← agrees,show selected "Receiver" = some receiver from (Option.some_get _).symm];rfl

theorem published_eq : picked "Published" = some published.entry := by
  rw [← agrees,show selected "Published" = some published from (Option.some_get _).symm];rfl

theorem obtained :
    (choose caller.entry receiver.entry published.entry).map readings = some verdicts := by
  have ok := tested
  simp only [inspect,caller_eq,receiver_eq,published_eq,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def,Option.some.injEq] at ok
  exact ok

theorem chosen : (choose caller.entry receiver.entry published.entry).isSome := by
  have yes := congrArg Option.isSome obtained
  rw [Option.isSome_map] at yes
  exact yes

def picks := (choose caller.entry receiver.entry published.entry).get chosen

theorem observed :
    (first picks false).isSome ∧ (first picks true).isSome ∧
    (second picks false).isSome ∧ (second picks true).isSome ∧
    (direct picks false).isSome ∧ (direct picks true).isSome ∧
    (literal picks).isSome ∧ ¬unrepaired picks ∧
    ¬(tryWith picks d skipRight).isSome ∧ ¬(tryWith picks d wrongScope).isSome ∧
    ¬(tryWith picks c (newProof false)).isSome ∧ exactFields picks false ∧ exactFields picks true ∧
    index (sites caller.entry) picks.grant = 1 ∧ index (sites receiver.entry) picks.issued = 1 ∧
    index (sites published.entry) picks.publish = 2 := by
  have seen := obtained
  rw [show choose caller.entry receiver.entry published.entry = some picks from
    (Option.some_get _).symm,Option.map_some,Option.some.injEq] at seen
  simp only [readings,verdicts,List.cons.injEq,and_true,decide_eq_true_eq] at seen
  simp only [Bool.not_eq_true]
  exact seen

variable (n : Bool)

def sourceJob := original picks.grant (under n a) (under n b)
theorem start_ok : (first picks n).isSome := by cases n <;> first | exact observed.1 | exact observed.2.1
theorem next_ok : (second picks n).isSome := by
  cases n
  · exact observed.2.2.1
  · exact observed.2.2.2.1

theorem direct_ok : (direct picks n).isSome := by
  cases n
  · exact observed.2.2.2.2.1
  · exact observed.2.2.2.2.2.1

def received := (first picks n).get (start_ok n)
def finalJob := (second picks n).get (next_ok n)
def directJob := (direct picks n).get (direct_ok n)

theorem first_eq : first picks n = some (received n) := (Option.some_get _).symm
theorem final_eq : second picks n = some (finalJob n) := (Option.some_get _).symm
theorem direct_eq : direct picks n = some (directJob n) := (Option.some_get _).symm

theorem initial_link :
    Carried (input (under n b)) (sites caller.entry) (middle (under n d)) (sites receiver.entry)
      many (fun _ => picks.issued) (sourceJob n) question (received n) :=
  Native.Copying.Fields.sound (first_eq n)

theorem next_link :
    Carried (middle (under n d)) (sites receiver.entry) (finalProvider (under n d)) (sites published.entry)
      dropFields (fun _ => picks.publish) (received n) question (finalJob n) := by
  have seen := final_eq n
  rw [second,first_eq,Option.bind_some] at seen
  exact Native.Copying.Fields.sound seen

theorem composite :
    Carried (input (under n b)) (sites caller.entry) (finalProvider (under n d))
      (sites published.entry) (many.comp dropFields) (fun _ => picks.publish)
      (sourceJob n) question (finalJob n) :=
  (initial_link n).compose (next_link n)

theorem identical : directJob n = finalJob n := by
  have sent : Carried (input (under n b)) (sites caller.entry) (finalProvider (under n d))
      (sites published.entry) (many.comp dropFields) (fun _ => picks.publish)
      (sourceJob n) question (directJob n) := Native.Copying.Fields.sound (direct_eq n)
  exact Option.some.inj (sent.1.symm.trans (composite n).1)

theorem fields :
    ∃ q, Native.Copying.Fields.Action.queries (received n).proof = [q] ∧
      q.use = RelationReads.Use.mk "got" (outputs (under n c)) (outputs (under n d)) ∧
      q.shown = outputs (under n c) ∧ q.filled = outputs (under n c) ∧
      q.extra = [("x",under n c)] := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,flat,nested,_⟩ := observed
  have ok : exactFields picks n := by cases n <;> assumption
  rw [exactFields,first_eq] at ok
  simp only at ok
  split at ok
  · exact ⟨_,by assumption,of_decide_eq_true ok⟩
  · contradiction

theorem emitted (order : Nat → Bool) :
    let a := sourceJob n
    let m := received n
    let z := finalJob n
    ScopedContexts.fires .equational order (caller.result (input (under n b))).program
      a.start (a.proof.witness (index (sites caller.entry))) a.finish ∧
    ScopedContexts.fires .equational order (receiver.result (middle (under n d))).program
      m.start (m.proof.witness (index (sites receiver.entry))) m.finish ∧
    ScopedContexts.fires .equational order (published.result (finalProvider (under n d))).program
      z.start (z.proof.witness (index (sites published.entry))) z.finish := by
  obtain ⟨old,mid,_⟩ := (initial_link n).emitted (fun _ => rfl) (fun _ => rfl) order
  exact ⟨old,mid,((next_link n).emitted (fun _ => rfl) (fun _ => rfl) order).2.1⟩

#print axioms observed
#print axioms composite
#print axioms identical
#print axioms fields
#print axioms emitted

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.QueryPorts
