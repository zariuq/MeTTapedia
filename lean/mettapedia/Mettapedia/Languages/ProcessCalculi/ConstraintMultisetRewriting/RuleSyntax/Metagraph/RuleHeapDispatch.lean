module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleHandleReuse

/-! # Code cache hits and misses preserve dispatch on a shared heap
The cache contains decoded syntax, never a saved firing or an entitlement
to a code occurrence. On a hit no subtree decoder is called. The value
table is the model's interpretation of immutable heap records; no native
implementation or complexity bound is assumed by this comparison. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleHeapDispatch
open Publication RulePositions RuleDomains RuleData LiveRuleDispatch RuleHandleReuse
open GroundLiveDispatcher RuleDomains.ClosedValues
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
variable {C O Obj : Type} [DecidableEq C] [DecidableEq O]

def ValidCache (frames : Codec Obj) (w : World C) (cache : Nat → Option (Clause Obj)) :=
  ∀ i c, cache i = some c → w.values[i]? = some ((clause frames).write c)

def lookup? (frames : Codec Obj) (w : World C) (cache : Nat → Option (Clause Obj)) (access : Address C → Bool) (a : Address C) :=
  if access a then (handle? w a).bind (fun i =>
    match cache i with
    | some c => some c
    | none => w.values[i]?.bind (clause frames).read) else none

theorem lookup_exact (frames : Codec Obj) {initial current : World C} {s : Store C} {edits : List (Write C)}
    {grants : Write C → Bool} (history : Staged grants initial edits current) (rep : Represents current s)
    (cache : Nat → Option (Clause Obj)) (valid : ValidCache frames initial cache) (access : Address C → Bool) (a : Address C) :
    lookup? frames current cache access a = read? frames s access a := by
  cases auth : access a with
  | false => simp [lookup?,read?,auth]
  | true =>
    have image := image_exact rep a
    cases handle : handle? current a with
    | none =>
      have miss : s.read a = none := by simpa [handle] using image.symm
      simp [lookup?,read?,auth,handle,miss]
    | some i =>
      cases entry : cache i with
      | none =>
        have same : current.values[i]? = s.read a := by simpa [handle] using image
        simp [lookup?,read?,auth,handle,entry,same]
      | some c =>
        have actual := reuse frames c i history (valid i c entry) rep a handle access auth
        simp [lookup?,auth,handle,entry,actual]

theorem execution_exact {before current : World C} {bank : Store C} {edits : List (Write C)} {grants}
    (steps : Staged grants before edits current) (rep : Represents current bank)
    (cache : Nat → Option (Clause Unit)) (valid : ValidCache unit before cache) (access : Address C → Bool) (addr : Address C)
    (m : Policy) (sym : Option SymbolCodec) (can : Write O → Bool) (s : State T O) (r : Request O) :
    (lookup? unit current cache access addr).bind (fun c => issueClause? m sym can s c r) =
      run? bank access addr m sym can s r := by rw [lookup_exact unit steps rep cache valid]; rfl

/-- A successful interpreted firing can publish its actual physical batch
from any representation of the current data state, including when the same
heap also holds the selected code. -/
theorem physical_commit {bank : Store C} {access : Address C → Bool} {site : Address C} {m : Policy}
    {sym : Option SymbolCodec} {can : Write O → Bool} {s t : State T O} {r : Request O}
    (ok : run? bank access site m sym can s r = some t) (w : World O) (rep : Represents w (RuleHistory.self s)) :
    ∃ (edits : List (Write O)) (next : World O), Staged can w edits next ∧ Represents next (RuleHistory.self t) := by
  obtain ⟨c,_,committed⟩ := Option.bind_eq_some_iff.mp ok
  unfold issueClause? at committed; split at committed
  · unfold RuleDispatch.issue? at committed; split at committed
    · contradiction
    · obtain ⟨es,_,rest⟩ := Option.bind_eq_some_iff.mp committed
      obtain ⟨out,finish,same⟩ := Option.bind_eq_some_iff.mp rest
      have batch : stage can (RuleHistory.self s) es = some out := finish
      obtain ⟨result,physical,rep'⟩ := realize_batch batch w rep
      cases same; exact ⟨es,result,physical,rep'⟩
  · contradiction

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleHeapDispatch
