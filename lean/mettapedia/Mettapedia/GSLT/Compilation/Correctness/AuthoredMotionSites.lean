module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion

/-!
# One joint system for opened inferences and conditional movement

An inference instance names a declaration position or a local hypothesis.
It checks all the slots at the actual substitution and reads the child
ports in order. A judgment used by a conditional equation or a contraction
is another request to the same system in the same scope.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion.Program

open Mettapedia.OSLF.MeTTaIL Syntax
open DependentJudgments
open Motion (Endpoint Sequent Scheme)
open JointDerivation (Goal System)

variable (P : Program)

abbrev Index := Fin P.schemes.length

abbrev Action (γ : P.Caller) :=
  Fin γ.assumptions.length ⊕ Σ i : P.Index, Assignment (P.schemes.get i).size γ.depth

structure Invocation where
  scope : P.Caller
  action : P.Action scope

def origin (i : P.Invocation) : Nat ⊕ P.Index :=
  match i.action with
  | .inl j => .inl j.val
  | .inr ⟨j,_⟩ => .inr j

def fire (i : P.Invocation) : Motion.Firing P.ordinary.judgments :=
  let γ := i.scope
  match i.action with
  | .inl j =>
    let q : P.Child := ⟨_,γ.context,γ.assumptions,.judgment (γ.assumptions.get j)⟩
    Motion.Firing.mk q ⟨q.requirements,[],[]⟩
  | .inr ⟨j,σ⟩ => Motion.applyAt (P.schemes.get j) γ.context γ.assumptions σ

def claim (q : P.Child) : Option P.Claim :=
  match q.goal with
  | .judgment j => some ⟨_,q.context,q.assumptions,j⟩
  | _ => none

theorem claim_iff (q : P.Child) (j : P.Claim) :
    P.claim q = some j ↔ q = Motion.ask j := by
  obtain ⟨n,Γ,hs,g⟩ := q
  cases g with
  | judgment x =>
    change some (Request.mk n Γ hs x) = some j ↔ Motion.ask (Request.mk n Γ hs x) = _
    rw [Option.some.injEq,Motion.ask_injective.eq_iff]
  | _ => cases j; constructor <;> intro bad <;> cases bad

structure Ticket where
  invocation : P.Invocation
  proof : Receipts (P.fire invocation).obligations.checks
  hints : List P.Hint

structure Site extends P.Ticket where
  head : P.Claim
  body : List P.Question
  resolved : (P.fire invocation).obligations.waiting = []
  checked : replay P.ordinary.entry (P.fire invocation).obligations.checks proof
  named : P.claim (P.fire invocation).result = some head
  displayed : P.ports (P.fire invocation).obligations.children hints = some body

def issue (t : P.Ticket) : Option P.Site :=
  if checked : (P.fire t.invocation).obligations.waiting.isEmpty ∧
      replay P.ordinary.entry (P.fire t.invocation).obligations.checks t.proof then
    match named : P.claim (P.fire t.invocation).result,
        displayed : P.ports (P.fire t.invocation).obligations.children t.hints with
    | some j,some body => some ⟨t,j,body,List.isEmpty_iff.mp checked.1,checked.2,named,displayed⟩
    | _,_ => none
  else none

theorem issued (s : P.Site) : P.issue s.toTicket = some s := by
  obtain ⟨t,j,body,resolved,checked,named,displayed⟩ := s
  unfold issue
  simp only [dite_eq_left (And.intro (List.isEmpty_iff.mpr resolved) checked)]
  split
  · rename_i head goals h g
    cases Option.some.inj (named.symm.trans h)
    cases Option.some.inj (displayed.symm.trans g)
    rfl
  · grind

variable (host : LanguageDef.Source) (env : Engine.RelationEnv)

def joint : System P.Caller P.Claim P.Site (Nat ⊕ P.Index) where
  language _ := host
  ambient _ := env
  requests γ u j := Guards.request γ u = some j
  origin s := P.origin s.invocation
  conclusion s := s.head
  premises s := s.body

variable (D : P.Claim → Prop)

def supply (γ : P.Caller) : ConversionReads.Supply where
  language := host
  ambient := env
  grant u := ∃ j, Guards.request γ u = some j ∧ D j

theorem port_iff (q : P.Child) :
    (∃ h gs, P.port q h = some gs ∧ ∀ g ∈ gs, (P.joint host env).holds D g) ↔
      P.satisfied D (P.supply host env D) q := by
  obtain ⟨n,Γ,hs,g⟩ := q
  cases g with
  | judgment j =>
    simp [port,satisfied,System.holds]
  | step x y => exact P.compare_iff Γ x y (.step _) _
  | path x y => exact P.compare_iff Γ x y (.path _) _
  | equation a x y => exact P.compare_iff Γ ⟨a,x⟩ ⟨a,y⟩ (.equal _) _
  | apart | absent =>
    simp [port,satisfied,ite_eq_iff]

theorem ports_iff (qs : List P.Child) :
    (∃ hs gs, P.ports qs hs = some gs ∧ ∀ g ∈ gs, (P.joint host env).holds D g) ↔
      ∀ q ∈ qs, P.satisfied D (P.supply host env D) q := by
  induction qs with
  | nil => exact ⟨fun _ => by simp,fun _ => ⟨[],[],rfl,by simp⟩⟩
  | cons q qs ih =>
    rw [List.forall_mem_cons,← ih,← P.port_iff host env D]
    constructor
    · rintro ⟨_ | ⟨h,hs⟩,gs,read,valid⟩
      · contradiction
      obtain ⟨a,b,left,right,rfl⟩ := (P.ports_cons ..).mp read
      obtain ⟨l,r⟩ := List.forall_mem_append.mp valid
      exact ⟨⟨h,a,left,l⟩,⟨hs,b,right,r⟩⟩
    · rintro ⟨⟨h,a,left,l⟩,⟨hs,b,right,r⟩⟩
      exact ⟨h :: hs,a ++ b,(P.ports_cons ..).mpr ⟨a,b,left,right,rfl⟩,
        List.forall_mem_append.mpr ⟨l,r⟩⟩

/-- This condition is on the opened source declaration. No proof of a
conclusion or of any premise is part of an invocation. -/
def ready (i : P.Invocation) (q : P.Claim) :=
  let f := P.fire i
  f.result = Motion.ask q ∧ Valid P.ordinary.entry f.obligations.checks ∧
    f.obligations.waiting = [] ∧
    ∀ x ∈ f.obligations.children, P.satisfied D (P.supply host env D) x

theorem ready_iff (i : P.Invocation) (q : P.Claim) :
    P.ready host env D i q ↔
      ∃ s : P.Site, s.invocation = i ∧ s.head = q ∧
        ∀ g ∈ s.body, (P.joint host env).holds D g := by
  unfold ready
  dsimp only
  rw [← P.claim_iff,← replay_iff,← P.ports_iff]
  constructor
  · rintro ⟨named,⟨e,good⟩,resolved,hs,gs,read,valid⟩
    exact ⟨⟨⟨i,e,hs⟩,q,gs,resolved,good,named,read⟩,rfl,rfl,valid⟩
  · rintro ⟨s,rfl,rfl,valid⟩
    exact ⟨s.named,⟨s.proof,s.checked⟩,s.resolved,s.hints,s.body,s.displayed,valid⟩

/-- A model supplies its own judgments to every child computation.
Each operation can use only a finite list of such replies. -/
def Closed := ∀ i q, P.ready host env D i q → D q

theorem model_iff : (P.joint host env).Model D ↔ P.Closed host env D := by
  constructor
  · intro model i q ready
    obtain ⟨s,_,rfl,valid⟩ := (P.ready_iff host env D i q).mp ready
    exact model s valid
  · intro closed s valid
    exact closed s.invocation s.head ((P.ready_iff ..).mpr ⟨s,rfl,rfl,valid⟩)

def Derives (q : P.Claim) := ∀ D, P.Closed host env D → D q

/-- Every derivable claim has a valid dependent substitution for its
conclusion, including the assumptions carried by the invocation. -/
theorem subject {q : P.Claim} (h : P.Derives host env q) :
    Valid P.ordinary.entry q.guards := by
  apply h (fun j => Valid P.ordinary.entry j.guards)
  intro i j ready
  have checks : (P.fire i).result.requirements ⊆ (P.fire i).obligations.checks := by
    obtain ⟨γ,pos | ⟨index,σ⟩⟩ := i
    · exact List.Subset.refl _
    · exact fun _ mem => List.mem_append_left _ (List.mem_append_right _ mem)
  rw [ready.1] at checks
  exact fun _ mem => ready.2.1 _ (checks mem)

theorem claim_valid (q : P.Claim) :
    (P.joint host env).established q ↔ P.Derives host env q :=
  forall_congr' fun D => imp_congr_left (P.model_iff host env D)

/-- The derivation belongs to the displayed inference, even when
another instance has the same head and a different proof. -/
theorem inference_iff (i : P.Invocation) (q : P.Claim) :
    let G := P.joint host env
    P.ready host env G.established i q ↔
      ∃ s : P.Site, s.invocation = i ∧ s.head = q ∧
        ∃ cs, JudgmentCalls.returns G.layout (.claim s.head)
          (.node (.claim s.head) (.inference s) cs) := by
  let G := P.joint host env
  refine (P.ready_iff host env G.established i q).trans ?_
  refine exists_congr fun s => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine Iff.trans ?_ (DependentFormation.answers_node G.layout (j := .claim s.head) (.inference s)).symm
  have proof (j : P.Question) := (JudgmentCalls.answers_iff G.layout j).symm.trans (G.answers_iff j)
  constructor
  · intro all k
    exact (proof _).mpr ((G.valid_at _).mpr (all _ (List.get_mem s.body k)))
  · intro all g mem
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp mem
    exact (G.valid_at _).mp ((proof _).mp (all k))

#print axioms issued
#print axioms ports_iff
#print axioms ready_iff
#print axioms model_iff
#print axioms subject
#print axioms claim_valid
#print axioms inference_iff

end Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion.Program
