module

public import Mettapedia.GSLT.Compilation.Correctness.PresentedCalls

/-!
# Coverage of presented calls

A child can be known up to its result only, or with each individual
derivation. Either observation is sufficient for a caller to produce
the same contractum using the same rule position. When the children
retain individual proofs, the entire resulting derivation is preserved.

The proof follows continuations reached by an actual response. It
requires no Cartesian product of speculative, incompatible calls.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedCalls

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open ScopedPremiseCorrespondence
open ScopedPremiseCorrespondence.ToTransform
open Hosting.Premises.CallReturn
open Hosting.Premises.CallReturn.Enumeration (bodyAnswers traverse)
open PatternEnumeration (initial)
open scoped PatternEnumeration

inductive Reaches (read : Replies) : Continuation → Continuation → Prop where
  | refl (b : Continuation) : Reaches read b b
  | call {q : Question} {k : Response → Continuation} {r : Response} :
      r ∈ read q → Reaches read (.invoke q k) (k r)
  | trans {a b c} : Reaches read a b → Reaches read b c → Reaches read a c

variable {read : Replies} {a b : Continuation} {present : Present}

theorem Reaches.outputs (h : Reaches read a b) :
    bodyAnswers read b ⊆ bodyAnswers read a := by
  induction h with
  | refl => exact List.Subset.refl _
  | call m => exact fun _ seen => PresentedCalls.call.mpr ⟨_,m,seen⟩
  | trans _ _ left right => exact List.Subset.trans right left

theorem Reaches.demands (h : Reaches read a b) :
    asked present read b ⊆ asked present read a := by
  induction h with
  | refl => exact List.Subset.refl _
  | call m =>
    rw [asked]
    exact fun _ seen => List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,m,seen⟩)
  | trans _ _ left right => exact List.Subset.trans right left

variable {env : Engine.RelationEnv} {lang : LanguageDef.Source}
  {hints : List Pattern} {rank : Nat} {step : Stepper} {full : Bool} {bound : Nat}

mutual
/-- A sufficient search level for one finite derivation. At a call the
final assignment contains every input requested by the caller. The
child proof is one call lower. Siblings share the same level. -/
def depth : Witness → Nat
  | .base _ => 0
  | .premiseStep w _ _ final => max (Encodable.encode final) (depth w + 1)
  | .rule _ _ ws | .forAll ws => depths ws

def depths : List Witness → Nat
  | [] => 0
  | w :: ws => max (depth w) (depths ws)
end

/-- A table can discard child proofs with identical endpoints. Full
enumeration keeps every selected child, including repeated uses. -/
def Supplied (env : Engine.RelationEnv) (lang : LanguageDef.Source) (present : Present) (step : Stepper)
    (rank : Nat) (full : Bool) (bound : Nat) : Option Pattern → Prop
  | none => bound ≤ rank
  | some s => ∀ w t, depth w < bound → StepValid env lang s w t (.presented present) →
      ∃ other, (other,t) ∈ step s ∧ (full → other = w)

def Ready (env : Engine.RelationEnv) (lang : LanguageDef.Source) (present : Present)
    (hints : List Pattern) (rank : Nat) (step : Stepper) (full : Bool) (bound : Nat)
    (b : Continuation) : Prop :=
  ∀ d ∈ asked present (ask env lang present hints rank step) b,
    Supplied env lang present step rank full bound d

theorem Ready.rest (ready : Ready env lang present hints rank step full bound a)
    (h : Reaches (ask env lang present hints rank step) a b) :
    Ready env lang present hints rank step full bound b :=
  fun _ m => ready _ (h.demands m)

theorem Ready.first {q : Question} {k : Response → Continuation}
    (ready : Ready env lang present hints rank step full bound (.invoke q k)) :
    ∀ d ∈ requests present q, Supplied env lang present step rank full bound d := by
  intro d m
  apply ready
  rw [asked]
  exact List.mem_append_left _ m

variable (hints : List Pattern) (rank : Nat) (step : Stepper)

theorem resume_step {sites : Frame} {bs matched final : Bindings} {p : Premise}
    {s t actual u y z : Pattern} {w : Witness}
    (endpoints : stepEndpoints p = some (s,t))
    (input : Inputs.schematic.request? sites bs (Inputs.schematic.level sites p) s final = some actual)
    (before : u ∈ present actual) (child : StepValid env lang u w y (.presented present))
    (after : z ∈ present y)
    (selected : matched ∈ Inputs.schematic.outputs sites (Inputs.schematic.level sites p) t z
      (Inputs.schematic.enter? bs s final))
    (merged : Inputs.schematic.resolve? bs s matched final = some final)
    (next : Witness → Bindings → Continuation)
    (funded : Encodable.encode final ≤ bound) (smaller : depth w < bound)
    (ready : Ready env lang present hints rank step full bound (RequestInputs.ask .schematic sites bs p next)) :
    ∃ other, (full → other = w) ∧ Reaches (ask env lang present hints rank step)
      (RequestInputs.ask .schematic sites bs p next) (next (.premiseStep other z matched final) final) := by
  obtain ⟨proposal,known,entered,built,continued⟩ :=
    (ScopedInputs.solve_iff .schematic sites bs (Inputs.schematic.level sites p) s actual matched final).mpr
      ⟨input, merged⟩
  simp only [RequestInputs.ask,endpoints,RequestInputs.choose,inspect] at ready ⊢
  have chosen : Sum.inr known ∈ ask env lang present hints rank step (.inr (.supply bs (Inputs.missing bs s))) := by
    rw [ask,replies,proposals]
    split
    next filled =>
      rw [Inputs.enter?,List.isEmpty_iff.mp filled] at entered
      have same := Option.some.inj (show some bs = some known from entered)
      simp [same]
    next unfilled =>
      have enough : bound ≤ rank := ready.first none (by simp [requests,unfilled])
      exact List.mem_map.mpr ⟨known,List.mem_eraseDups.mpr (List.mem_filterMap.mpr
        ⟨final,List.mem_append_right _ (PatternEnumeration.covered final (funded.trans enough)),
          ScopedInputs.recover entered continued⟩),rfl⟩
  have enter : Reaches (ask env lang present hints rank step)
      (inspect (.supply bs (Inputs.missing bs s))
        (fun a => RequestInputs.send .schematic sites (Inputs.schematic.level sites p) s t a next))
      (RequestInputs.send .schematic sites (Inputs.schematic.level sites p) s t known next) :=
    .call chosen
  have waiting := ready.rest enter
  rw [RequestInputs.send,built] at waiting
  have demand := waiting.first (some u) (by exact List.mem_map.mpr ⟨_,before,rfl⟩)
  obtain ⟨other,used,same⟩ := demand w y smaller child
  refine ⟨other,same,enter.trans ?_⟩
  rw [RequestInputs.send,built]
  have received : answer (other,z) ∈ ask env lang present hints rank step (.inl (.step actual)) := by
    rw [ask,replies]
    exact List.mem_flatMap.mpr ⟨_,before,List.mem_flatMap.mpr ⟨_,used,List.mem_map.mpr ⟨_,after,rfl⟩⟩⟩
  apply Reaches.trans (Reaches.call received)
  change Reaches _ (onReply known _ (other,z) next) _
  rw [onReply,inspect]
  rw [ScopedInputs.recover entered continued,← ScopedPatterns.reply_entered] at selected
  have matchHit : Sum.inr matched ∈ ask env lang present hints rank step
      (.inr (.capture ((ScopedPatterns.replyPattern .schematic sites (Inputs.schematic.level sites p) t).ready known) z)) :=
    List.mem_map.mpr ⟨_,selected,rfl⟩
  apply Reaches.trans (Reaches.call matchHit)
  simp only [ScopedPatterns.ReturnPattern.mode_ready,ScopedPatterns.reply_mode,continued]
  exact .refl _

/- A local premise can be continued using exactly the original
assignment. Only its child witness can change. -/
mutual
theorem resume_port {sites : Frame} {bs final : Bindings} {p : Premise}
    (w : Witness) (valid : PremiseValid env lang sites bs p w final (.presented present))
    (next : Witness → Bindings → Continuation) (smaller : depth w ≤ bound)
    (ready : Ready env lang present hints rank step full bound
      (RequestInputs.readPort .schematic sites bs p next)) :
    ∃ other, (full → other = w) ∧ Reaches (ask env lang present hints rank step)
      (RequestInputs.readPort .schematic sites bs p next) (next other final) := by
  cases valid with
  | @presentedFreshness _ _ _ _ c found =>
    rw [RequestInputs.readPort, readCall, inspect]
    rw [Guard.read_fresh,← fresh_exact] at found
    have m : Sum.inr final ∈ ask env lang present hints rank step
        (.inr (.fresh bs (ScopedPatterns.nameOperand (Inputs.schematic.scope sites) c.varName)
          (ScopedPatterns.subject (Inputs.schematic.scope sites) c.term))) := List.mem_map.mpr ⟨_,found,rfl⟩
    exact ⟨.base final,fun _ => rfl,.call m⟩
  | @presentedQuery _ _ _ _ n args found =>
    obtain ⟨tuple, m⟩ := (query_iff env lang present hints rank step (sites := sites) (name := n)
      (bs := bs) (args := args) (final := final)).mpr found
    rw [RequestInputs.readPort]
    exact ⟨.base final,fun _ => rfl,.call m⟩
  | @presentedStep _ _ _ matched _ _ _ _ _ _ _ candidate child endpoints moved before inner after seen merged =>
    have same : RequestInputs.readPort .schematic sites bs p next =
        RequestInputs.ask .schematic sites bs p next := by
      cases p <;> first | rfl | cases endpoints
    rw [same] at ready ⊢
    simp only [depth,max_le_iff] at smaller
    obtain ⟨other,equal,rest⟩ := resume_step hints rank step endpoints moved before inner after seen merged next
      smaller.1 smaller.2 ready
    exact ⟨.premiseStep other candidate matched final,fun isFull => by rw [equal isFull],rest⟩
  | presentedForAll selected proofs =>
    rw [RequestInputs.readPort,selected] at ready ⊢
    obtain ⟨other,equal,rest⟩ := resume_each _ proofs
      (fun bodies => next (.forAll bodies) bs)
      (by simpa only [depth] using smaller) ready
    exact ⟨.forAll other,fun isFull => by rw [equal isFull],rest⟩
termination_by sizeOf w

theorem resume_each {sites : Frame} {bs : Bindings} {x : String} {p : Premise}
    {items : List Pattern} (ws : List Witness)
    (valid : ForAllValid env lang sites bs x p items ws (.presented present))
    (next : List Witness → Continuation) (smaller : depths ws ≤ bound)
    (ready : Ready env lang present hints rank step full bound
      (traverse (fun item more => RequestInputs.readPort .schematic sites (bindParameter bs x item) p fun w _ => more w)
        items next)) :
    ∃ other, (full → other = ws) ∧ Reaches (ask env lang present hints rank step)
      (traverse (fun item more => RequestInputs.readPort .schematic sites (bindParameter bs x item) p fun w _ => more w)
        items next) (next other) := by
  cases valid with
  | presentedNil => exact ⟨[],fun _ => rfl,.refl _⟩
  | presentedCons first later =>
    rw [Enumeration.traverse] at ready ⊢
    simp only [depths,max_le_iff] at smaller
    obtain ⟨w,hw,path⟩ := resume_port _ first _ smaller.1 ready
    obtain ⟨tail,ht,end_⟩ := resume_each _ later (fun ts => next (w::ts))
      smaller.2 (ready.rest path)
    exact ⟨w::tail,fun isFull => by rw [hw isFull,ht isFull],path.trans end_⟩
termination_by sizeOf ws
end

theorem resume_ports {sites : Frame} {bs final : Bindings} {ps : List Premise}
    (ws : List Witness) (valid : PremisesValid env lang sites bs ps ws final (.presented present))
    (next : List Witness → Bindings → Continuation) (smaller : depths ws ≤ bound)
    (ready : Ready env lang present hints rank step full bound
      (RequestInputs.readPorts .schematic sites ps bs next)) :
    ∃ other, (full → other = ws) ∧ Reaches (ask env lang present hints rank step)
      (RequestInputs.readPorts .schematic sites ps bs next) (next other final) := by
  induction ps generalizing sites bs ws next with
  | nil => cases valid; exact ⟨[],fun _ => rfl,.refl _⟩
  | cons p ps ih =>
    cases valid with
    | presentedCons first later =>
      rw [RequestInputs.readPorts] at ready ⊢
      simp only [depths,max_le_iff] at smaller
      obtain ⟨w,hw,path⟩ := resume_port hints rank step _ first _ smaller.1 ready
      obtain ⟨tail,ht,end_⟩ := ih _ later (fun ts => next (w :: ts)) smaller.2 (ready.rest path)
      exact ⟨w::tail,fun isFull => by rw [hw isFull,ht isFull],path.trans end_⟩

theorem round_complete {s t : Pattern} {w : Witness}
    (valid : StepValid env lang s w t (.presented present))
    (cover : ∀ d ∈ needs (code env lang) present (ask env lang present hints rank step) s,
      Supplied env lang present step rank full (depth w) d) :
    ∃ other, (other,t) ∈ round (code env lang) (ask env lang present hints rank step) s ∧
      other.ruleIndex = w.ruleIndex ∧ (full → other = w) := by
  cases valid with
  | @presentedRule _ _ _ i r initial final ws decl hit checked result =>
    have start := (started env lang).mpr ⟨i,r,initial,decl,hit,rfl⟩
    have ready : Ready env lang present hints rank step full (depth (Witness.rule i initial ws))
        (RequestInputs.enter .schematic r i initial) :=
      fun d m => cover _ (List.mem_flatMap.mpr ⟨_,start,m⟩)
    rw [RequestInputs.enter] at ready
    obtain ⟨other,eq,rest⟩ := resume_ports hints rank step ws checked _
      (by simp only [depth,le_refl]) ready
    refine ⟨.rule i initial other,List.mem_flatMap.mpr ⟨_,start,outputs_iff.mpr ?_⟩,rfl,
      fun isFull => by rw [eq isFull]⟩
    rw [RequestInputs.enter]
    apply rest.outputs
    rw [result]
    exact List.mem_singleton_self _

#print axioms round_complete

end Mettapedia.GSLT.Compilation.Correctness.PresentedCalls
