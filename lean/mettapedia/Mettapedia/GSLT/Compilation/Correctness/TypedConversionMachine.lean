module

public import Mettapedia.GSLT.Compilation.Correctness.TypedConversionIdentity

/-! # Exact ports on the existing conditional call machine

A record specifies the ordered reads and pairs of the evaluation.
The two pairs of a passage are read at entry. The separate comparison
used to match its reply is read after the child returns. This order
matters when a call contains other calls or repeats a query.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.Correctness.TypedConversion

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep Engine
open Hosting.Premises.CallReturn (Control Evaluation)
open ScopedPremiseCorrespondence
open ScopedPremiseCorrespondence.ToTransform (Input bindingsAt)
open EquationClosure (Theory)
open RelationReads (image EventAt reads uses)
open ConversionReads (Ports changes pairs)
open CallConversion (RequestAt Block calls Read)

def Recorded (env : RelationEnv) (lang : LanguageDef.Source) (T : Theory)
    (focus : Control RequestAt Response Empty) (result : Response) (p : Ports) :=
  ∃ trace : List (EventAt T env lang), Evaluation (calls T (image env lang)) focus result trace ∧
    reads trace = p.queries ∧ changes trace = p.equalities

abbrev Resumes (env : RelationEnv) (lang : LanguageDef.Source) (T : Theory)
    (k : Continuation) (result : Response) (p : Ports) :=
  Recorded env lang T (.run (CallConversion.nested k)) result p

variable {env : RelationEnv} {l : LanguageDef.Source} {T : Theory} {v : Response} {p rest : Ports}

namespace Recorded

/-- Keeping just these occurrences gives a trace over their finite
presentation. Replaying a second branch is unnecessary. -/
theorem trace_iff {focus} : Recorded env l T focus v p ↔
    Nonempty (ConversionReads.Trace l focus v p) ∧ p.available env l T := by
  constructor
  · rintro ⟨events,run,read,eq⟩
    obtain ⟨other,localRun,q,e⟩ := ConversionReads.replay
      (U := ConversionReads.generated p.equalities) (dst := RelationReads.extend .empty p.queries) run
      (fun x m => Relation.EqvGen.rel _ _ (eq ▸ m))
      (fun _ m => (RelationReads.extend_iff _ _).mpr (.inr (read ▸ m)))
    obtain ⟨valid,allowed⟩ := ConversionReads.used run
    exact ⟨⟨⟨other,localRun,q.trans read,e.trans eq⟩⟩,read ▸ allowed,eq ▸ valid⟩
  · rintro ⟨⟨t⟩,queries,converted⟩
    obtain ⟨events,run,q,e⟩ := ConversionReads.replay t.run (U := T) (dst := env)
      (by rw [t.pairs]; exact converted) (by rw [t.records]; exact queries)
    exact ⟨events,run,q.trans t.records,e.trans t.pairs⟩

theorem done (reply : Response) : Recorded env l T (.run (.yield reply)) reply .nil :=
  ⟨_,.yield reply,rfl,rfl⟩

theorem enter {q label block} (issued : (calls T (image env l)).entry q label block)
    (next : Recorded env l T (.run block) v p) :
    Recorded env l T (.call q) v (Tree.join ⟨uses label,pairs label⟩ p) := by
  obtain ⟨events,run,seen,eq⟩ := next
  exact ⟨_,.enter issued run,by rw [reads,seen]; rfl,by rw [changes,eq]; rfl⟩

theorem invoke {q r} {k : Response → Block}
    (call : Recorded env l T (.call q) r p)
    (next : Recorded env l T (.run (k r)) v rest) :
    Recorded env l T (.run (.invoke q k)) v (Tree.join p rest) := by
  obtain ⟨first,run,q,e⟩ := call
  obtain ⟨later,tail,q',e'⟩ := next
  refine ⟨_,.invoke run tail,?_,?_⟩
  · simp only [reads,RelationReads.reads_append,q,q',Tree.join]
  · simp only [changes,ConversionReads.changes_append,e,e',Tree.join]

theorem resume {q r} {k : Response → Continuation}
    (call : Recorded env l T (.call (.inr q)) r p)
    (next : Resumes env l T (k r) v rest) :
    Resumes env l T (.invoke q k) v (Tree.join p rest) :=
  invoke (k := fun x => CallConversion.nested (k x)) call next

theorem read {q} {k : Response → Continuation} (r : Read T (image env l))
    (same : r.question = q) (next : Resumes env l T (k r.response) v rest) :
    Resumes env l T (.invoke q k) v (Tree.join ⟨uses (.read r),pairs (.read r)⟩ rest) := by
  apply resume (r := r.response) _ next
  have issued : (calls T (image env l)).entry (.inr q) (.read r) (.yield r.response) :=
    ⟨.read,r,congrArg Sum.inr same,rfl,rfl⟩
  simpa only [Tree.join_empty] using enter issued (done r.response)

theorem child (a : Passage) (w : Witness)
    (left : T.r a.input a.redex) (right : T.r a.contractum a.output)
    (called : Recorded env l T (.call (.inl a.redex)) (answer (w,a.contractum)) p) :
    Recorded env l T (.call (.inr (.inl (.step a.input)))) (answer (w,a.output))
      (Tree.join ⟨[],[(a.input,a.redex),(a.contractum,a.output)]⟩ p) := by
  let pass : CallConversion.Passage T := ⟨_,_,_,_,left,right⟩
  have issued : (calls T (image env l)).entry (.inr (.inl (.step a.input))) (.change pass)
      (.invoke (.inl a.redex) (CallConversion.acceptReturn pass)) := ⟨.child,pass,rfl,rfl,rfl⟩
  have returned : Recorded env l T
      (.run (CallConversion.acceptReturn pass (answer (w,a.contractum)))) (answer (w,a.output)) .nil := by
    simp only [answer,CallConversion.acceptReturn,pass,ite_true]
    exact done _
  have sub := invoke (k := CallConversion.acceptReturn pass) called returned
  rw [Tree.join_empty] at sub
  exact enter issued sub

theorem rule (i : Fin l.rewrites.length) {s : Pattern} {initial : Bindings}
    (hit : initial ∈ Inputs.schematic.matchLeft (l.rewrites.get i) s)
    (body : Resumes env l T (RequestInputs.enter .schematic (l.rewrites.get i) i.val initial) v p) :
    Recorded env l T (.call (.inl s)) v p := by
  let code := (image env l).rules.get i
  have found : initial ∈ ScopedPatterns.run code.left s := by
    simp only [code,RequestInputs.rule_at,RequestInputs.encode,ScopedPatterns.entry_exact]
    exact hit
  obtain ⟨j,atIndex⟩ := List.mem_iff_get.mp found
  let arg : Input code := ⟨s,j⟩
  have same : bindingsAt (code := code) arg = initial := atIndex
  have issued : (calls T (image env l)).entry (.inl s) (.select i j.val)
      (CallConversion.nested (code.start i.val initial)) := by
    refine ⟨.root i,arg,rfl,rfl,?_⟩
    change CallConversion.nested (code.start i.val (bindingsAt (code := code) arg)) = _
    rw [same]
  have resumed : Resumes env l T (code.start i.val initial) v p := by
    unfold code image
    rw [RequestInputs.rule_at,RequestInputs.start]
    exact body
  exact enter issued resumed

theorem fresh {site before final c} (next : Witness → Bindings → Continuation)
    (ok : final ∈ Guard.observe (some site) env l before (.freshness c))
    (tail : Resumes env l T (next (.base final) final) v rest) :
    Resumes env l T (RequestInputs.readPort .schematic site before (.freshness c) next) v rest := by
  rw [RequestInputs.readPort, readCall, inspect]
  rw [Guard.read_fresh,← fresh_exact] at ok
  exact read (.fresh before _ _ final ok) rfl tail

theorem query {site : Frame} {before final j args} {policy judge Γ ts} (q : Query)
    (ok : Query.accepts policy judge T Γ ts before final j (fun bs => site.offer bs 0 args)
      (fun bs => Guard.provided (some site) env l bs j args)
      (fun bs => Guard.accept (some site) bs args) q)
    (next : Witness → Bindings → Continuation)
    (tail : Resumes env l T (next (.base final) final) v rest) :
    Resumes env l T (RequestInputs.readPort .schematic site before (.relationQuery j args) next)
      v (Tree.join ⟨[q.use],q.use.result.zip q.shown⟩ rest) := by
  obtain ⟨same,request,found,converted,matched,merged,_⟩ := ok
  dsimp only at matched found request
  rw [← ScopedPatterns.accept_exact] at matched
  rw [← ScopedPatterns.provided_exact] at found
  let op : Read T (image env l) :=
    .relation j before (ScopedPatterns.columns (some site) args)
      q.use.result q.shown found converted q.extra final matched merged
  have sent : uses (.read op) = [q.use] := by
    simp only [op,uses,ScopedPatterns.offer_exact,Guard.offer,request,Option.getD_some,← same]
  rw [RequestInputs.readPort]
  change Resumes env l T _
    v (Tree.join ⟨[q.use],pairs (.read op)⟩ rest)
  rw [← sent]
  exact read op rfl tail

theorem ask {site before pr s t matched final w}
    (ends : stepEndpoints pr = some (s,t)) (a : Passage)
    (sent : Inputs.schematic.request? site before (Inputs.schematic.level site pr) s final = some a.input)
    (left : T.r a.input a.redex) (right : T.r a.contractum a.output) (chosen : T.r a.output a.shown)
    (called : Recorded env l T (.call (.inl a.redex)) (answer (w,a.contractum)) p)
    (found : matched ∈ Inputs.schematic.outputs site (Inputs.schematic.level site pr)
      t a.shown (Inputs.schematic.enter? before s final))
    (merged : Inputs.schematic.resolve? before s matched final = some final)
    (next : Witness → Bindings → Continuation)
    (tail : Resumes env l T (next (.premiseStep w a.output matched final) final) v rest) :
    Resumes env l T (RequestInputs.ask .schematic site before pr next) v
      (Tree.join (Tree.join ⟨[],[(a.input,a.redex),(a.contractum,a.output)]⟩
        (Tree.join p ⟨[],[(a.output,a.shown)]⟩)) rest) := by
  obtain ⟨proposal,known,entered,built,continued⟩ :=
    (ScopedInputs.solve_iff .schematic site before (Inputs.schematic.level site pr)
      s a.input matched final).mpr ⟨sent,merged⟩
  rw [ScopedInputs.recover entered continued,← ScopedPatterns.reply_entered] at found
  rw [← Tree.join_assoc _ p,Tree.join_assoc,RequestInputs.ask,ends]
  simp only [RequestInputs.choose,inspect]
  refine read (env := env) (l := l) (T := T)
    (rest := Tree.join (Tree.join ⟨[],[(a.input,a.redex),(a.contractum,a.output)]⟩ p)
      (Tree.join ⟨[],[(a.output,a.shown)]⟩ rest))
    (.supply before (Inputs.missing before s) known ⟨proposal,entered⟩) rfl ?_
  simp only [Read.response,RequestInputs.send,built]
  apply resume (child a w left right called)
  change Resumes env l T (onReply known _ (w,a.output) next) _ _
  rw [onReply,inspect]
  refine read (env := env) (l := l) (T := T) (rest := rest)
    (.capture _ a.output a.shown chosen matched found) rfl ?_
  simpa only [Read.response,ScopedPatterns.ReturnPattern.mode_ready,ScopedPatterns.reply_mode,
    continued] using tail

end Recorded
end Mettapedia.GSLT.Compilation.Correctness.TypedConversion
