module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressedInterchange
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GroundLiveDispatcher

/-! # Check a selected addressed firing under its actual strategy and writer
The checked structural instance does not select a rule, simulate the
guest's effects, or infer authority. It uses the original body checker
and stages the whole physical batch only after the writer grants it. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressed.Checked
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Machines.ReadOnlyQuery hiding Program
open Publication RulePositions RuleDomains RuleDomains.Interchange RuleDomains.ClosedValues StrategyReads
variable {I C : Type} {ds : Rules Unit}

abbrev Item (ds : Rules Unit) (C : Type) := Choice ground ds Nat () C
abbrev Word := Reads (Key Nat) (Option Datum)

structure World (I : Type) where
  knowledge : EquationStore Tree
  storage : Store Nat
  log : List (I × Word)

def ready? (m : Policy) (k : EquationStore Tree) (s : Store Nat) (p : Prepared ground ds Nat ()) :=
  let view := entered m () k s
  RuleRouteAdmission.checked m ds.symbols (state () k s) p.event.selection p.clause p.captures &&
    (GroundRuleAdmission.shape view p.event &&
      Ground.validateAt m s p.event.selection &&
      Ground.consistent (p.event.information ground view) &&
      GroundRuleAdmission.holds view p.event)

theorem ready_reference (m : Policy) (k : EquationStore Tree) (s : Store Nat) (p : Prepared ground ds Nat ()) :
    ready? m k s p =
      (RuleRouteAdmission.checked m ds.symbols (state () k s) p.event.selection p.clause p.captures &&
        GroundRuleAdmission.accepts (entered m () k s) p.event) := by
  rw [ready?,Ground.validateAt_exact]
  rfl

theorem ready_exact (m : Policy) (k : EquationStore Tree) (s : Store Nat) (p : Prepared ground ds Nat ()) :
    ready? m k s p = true ↔ Ready ground m k s p := by
  simp only [ready_reference,Bool.and_eq_true,Ready,RuleRouteAdmission.checked_exact,GroundRuleAdmission.accepts_exact]

def publishUsing (f : Item ds C) (i : I) (s : World I)
    (gate : Observation (Key Nat) (Option Datum) (C × Option Tree)) : Option (World I) := do
  let m := TracedFiringPolicy.mode f.policy gate.answer.1
  if Slot.site f.site ∈ f.plan.event.selection.taken ++ f.plan.event.selection.read ∧
      gate.answer.2.isSome ∧ ready? m s.knowledge s.storage f.plan then
    let permissions := run (store s.storage) (checks f.writer f.plan.edits)
    if permissions.answer then
      let out ← stage (fun _ => true) s.storage f.plan.edits
      return ⟨s.knowledge ++ contribution ground m s.storage f.plan.event,out,
        (i,gate.reads ++ permissions.reads)::s.log⟩
    else none
  else none

def fire (f : Item ds C) (i : I) (s : World I) : Option (World I) :=
  publishUsing f i s (TracedFiringPolicy.decision f.policy s.storage f.site)

/-- A decision from the original candidate, not an unauthenticated log. -/
structure Saved (f : Item ds C) (s : Store Nat) where
  gate : Observation (Key Nat) (Option Datum) (C × Option Tree)
  observed : gate = TracedFiringPolicy.decision f.policy s f.site

def remember (f : Item ds C) (s : Store Nat) : Saved f s := ⟨_,rfl⟩

/-- Reuse an authentic observation or ask the original pure strategy again.
A stale demand decision is not a refused guest step. -/
def refresh {origin : Store Nat} (f : Item ds C) (s : Store Nat) (saved : Saved f origin)
    {can es} (_batch : Batch can origin es s) :=
  if validate s saved.gate.reads es then saved.gate else TracedFiringPolicy.decision f.policy s f.site

theorem refresh_exact {origin : Store Nat} (f : Item ds C) (s : Store Nat) (saved : Saved f origin)
    {can es} (batch : Batch can origin es s) : refresh f s saved batch = TracedFiringPolicy.decision f.policy s f.site := by
  rcases saved with ⟨_,rfl⟩
  unfold refresh
  split
  · rename_i valid
    exact (run_eq_of_agrees _ _ _ ((validate_iff batch _
      (run_agrees _ (TracedFiringPolicy.program f.policy f.site))).mp valid)).symm
  · rfl

local instance : DecidableEq Tree := Ground.structuralEq

/-- Only the pure demand observation can be reused. Even on a hit the
actual rule checks and writer for the proposed output run in the current
store. An exact packet comparison is used for control-state replay. -/
def resumeAt {origin : Store Nat} (f : Item ds C) (i : I) (s : World I) (saved : Saved f origin)
    {can es} (batch : Batch can origin es s.storage) (expected : Tree) : Option (World I) :=
  let gate := refresh f s.storage saved batch
  if gate.answer.2 = some expected then publishUsing f i s gate else none

theorem resumeAt_exact {origin : Store Nat} (f : Item ds C) (i : I) (s : World I) (saved : Saved f origin)
    {can es} (batch : Batch can origin es s.storage) (expected : Tree) :
    resumeAt f i s saved batch expected =
      (if (TracedFiringPolicy.decision f.policy s.storage f.site).answer.2 = some expected then
        fire f i s else none) := by
  unfold resumeAt
  rw [refresh_exact]; rfl

structure Transition (f : Item ds C) (i : I) (s t : World I) : Prop where
  commit : Commit s.storage s.knowledge f t.storage
  knowledge : t.knowledge = s.knowledge ++ delta s.storage f
  observations : t.log = (i,reads s.storage f)::s.log

theorem fire_exact (f : Item ds C) (i : I) (s t : World I) :
    fire f i s = some t ↔ Transition f i s t := by
  have cfg : (TracedFiringPolicy.decision f.policy s.storage f.site).answer.1 =
      TracedFiringPolicy.configuration f.policy s.storage := by rw [TracedFiringPolicy.decision_exact]
  constructor
  · intro yes
    unfold fire publishUsing at yes; dsimp only at yes
    split at yes
    · rename_i eligible
      obtain ⟨sel,demand,rule⟩ := eligible
      split at yes
      · rename_i grants
        cases st : stage (fun _ => true) s.storage f.plan.edits <;> simp [st] at yes
        subst t
        have ready := (ready_exact ..).mp rule
        rw [cfg] at ready
        refine ⟨⟨sel,demand,ready,(batch_permissions ..).mpr ⟨?_,(batch_exact ..).mp st⟩⟩,?_,rfl⟩
        · exact (checks_exact s.storage f.writer f.plan.edits).symm.trans grants
        · simp only [cfg,delta,policyAt,TracedFiringPolicy.placement]
      · cases yes
    · cases yes
  · rintro ⟨go,k,log⟩
    obtain ⟨grants,batch⟩ := (batch_permissions ..).mp go.writes
    have ok : ready? (TracedFiringPolicy.mode f.policy (TracedFiringPolicy.decision f.policy s.storage f.site).answer.1)
        s.knowledge s.storage f.plan = true := by rw [cfg]; exact (ready_exact ..).mpr go.ready
    have allow := (checks_exact s.storage f.writer f.plan.edits).trans grants
    have st := (batch_exact ..).mpr batch
    rcases t with ⟨kt,st_,lt⟩
    simp only at k log st; subst kt; subst lt
    rw [cfg] at ok
    simp [fire,publishUsing,go.selected,go.demanded,ok,allow,st,reads,delta,policyAt,TracedFiringPolicy.placement,cfg]

theorem Transition.fires {f : Item ds C} {i : I} {s t : World I} (run : Transition f i s t) :
    Fires (E:=Extensions.identity.{0,0,0,0} ground) (.parts (policyAt s.storage f) ds) ground
      (state () s.knowledge s.storage) (state () t.knowledge t.storage) (grant s.storage f) := by
  rw [run.knowledge]; exact run.commit.fires

/-- Storage is the persistent addressed result. Both knowledge and the list
of labelled read words are compared as multisets, not ordered effect logs. -/
def observation (s : World I) : Store Nat × Multiset (Tree × Tree) × Multiset (I × Word) :=
  (s.storage,s.knowledge,s.log)

theorem observation_iff (s t : World I) : observation s = observation t ↔
    s.storage=t.storage ∧ s.knowledge.Perm t.knowledge ∧ s.log.Perm t.log := by
  simp [observation,Multiset.coe_eq_coe]

private theorem transfer (f : Item ds C) (i : I) (s t u : World I) (same : observation s = observation t)
    (left : fire f i s = some u) : ∃ v, fire f i t = some v ∧ observation u = observation v := by
  obtain ⟨step,knowledge,word⟩ := (fire_exact ..).mp left
  obtain ⟨data,kn,lg⟩ := (observation_iff ..).mp same
  let v : World I := ⟨t.knowledge ++ delta t.storage f,u.storage,(i,reads t.storage f)::t.log⟩
  refine ⟨v,(fire_exact ..).mpr ⟨?_,rfl,rfl⟩,(observation_iff ..).mpr ⟨rfl,?_,?_⟩⟩
  · rw [← data]
    exact ⟨step.selected,step.demanded,TraceInterchange.ready_perm ground _ kn s.storage _ step.ready,step.writes⟩
  · change u.knowledge.Perm (t.knowledge ++ delta t.storage f)
    rw [knowledge,← data]; exact kn.append_right _
  · change u.log.Perm ((i,reads t.storage f)::t.log)
    rw [word,← data]; exact .cons _ lg

theorem predicts (f : Item ds C) (i : I) (s t : World I) (same : observation s = observation t) :
    (fire f i s).map observation = (fire f i t).map observation := by
  cases h : fire f i s with
  | none =>
    cases ht : fire f i t with
    | none => rfl
    | some out =>
      obtain ⟨_,bad,_⟩ := transfer f i t s out same.symm ht
      rw [h] at bad; cases bad
  | some out =>
    obtain ⟨v,good,equal⟩ := transfer f i s t out same h
    simp [good,equal]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressed.Checked

