module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiNativeConversion
public import Mettapedia.GSLT.Dedukti.TypePreservation

/-! A resident Dedukti signature, context store and chronological occurrence
log. A context is extended using a previously issued sort judgment. A term
and a proof address have different roles. Different proof steps may issue
the same typing judgment and retain distinct occurrence identities. -/

public section

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiNative
open Mettapedia.GSLT.LanguageDef LF LFTyping
open Mettapedia.GSLT.Dedukti (Theory HasType Conv WellFormedCtx)

inductive Op where
  | sort (ctx : Nat)
  | var (ctx idx : Nat)
  | const (ctx : Nat) (name : String)
  | product | abs | apply | conv
  | eq (rule : EqOp)
  deriving Repr, DecidableEq

structure Call where
  op : Op
  parents : List Nat
  origin : String := ""
  deriving Repr, DecidableEq

structure Occurrence where
  call : Call
  claim : Judgment
  deriving Repr, DecidableEq

structure ScopeOK (θ : Theory) (g : Arena) (ctx : List Nat) : Prop where
  live : Alive g ctx
  formed : WellFormedCtx profile θ (ctx.map (den g))

private theorem ctx_mono {θ θ' : Theory} (larger : θ.Extends θ') (h : WellFormedCtx profile θ cx) :
    WellFormedCtx profile θ' cx := by
  induction h with
  | nil => exact .nil
  | cons _ typed ih => exact .cons ih (typed.mono (LFProfile.Subsumed.refl _) larger)

theorem ScopeOK.later (c : ScopeOK θ g ctx) (grow : Extends g h) (extend : Theory.Extends θ θ') : ScopeOK θ' h ctx :=
  ⟨c.live.later grow,by rw [c.live.den_eq grow]; exact ctx_mono extend c.formed⟩

structure Session where
  mk ::
  arena : Arena
  world : World
  scopes : Array (List Nat)
  proofs : Array Occurrence
  registryLive : world.Live arena
  unique : world.Unique
  localOK : ∀ (i : Nat) ctx, scopes[i]? = some ctx → ScopeOK (world.source arena) arena ctx
  legal : ∀ (i : Nat) r, proofs[i]? = some r → Valid (world.source arena) arena r.claim
  chronology : ∀ (i : Nat) r, proofs[i]? = some r → ∀ j ∈ r.call.parents, j < i

@[expose] def start : Session :=
  ⟨{}, {}, #[[]], #[], ⟨by simp,by simp⟩,by simp [World.Unique],by
    intro i ctx seen
    cases i <;> simp at seen
    subst ctx
    exact ⟨by simp [Alive],.nil⟩,
    by simp,by simp⟩

theorem Session.reachable_row (s : Session) {i : Nat} {n} (found : s.proofs[i]? = some n) :
    n.claim.Holds (s.world.source s.arena) s.arena ∧ (∀ j ∈ n.call.parents, j < i) :=
  ⟨(s.legal _ _ found).holds,s.chronology _ _ found⟩

@[expose] def Session.grow (s : Session) (g : Arena) (e : Extends s.arena g) : Session :=
  ⟨g,s.world,s.scopes,s.proofs,s.registryLive.later e,s.unique,
    fun i ctx rd => (s.localOK i ctx rd).later e (s.registryLive.meaning e ▸ Theory.Extends.refl _),
    fun i row rd => (s.legal i row rd).later e (s.registryLive.meaning e ▸ Theory.Extends.refl _),s.chronology⟩

@[expose] def Session.syntax (s : Session) (n : Node) : Option (Session × Nat) := do
  let b ← make s.arena n
  return (s.grow b.arena b.grows,b.addr)

def Session.encode (s : Session) (t : Term) : Option (Session × Nat) := do
  let b ← emit t s.arena
  return (s.grow b.arena b.grows,b.addr)

@[expose] def Session.parent (s : Session) (i : Nat) : Option (Signed (s.world.source s.arena) s.arena) := do
  let ⟨row,found⟩ ← observed s.proofs[i]?
  return ⟨row.claim,s.legal _ _ found⟩

theorem Session.parent_found {s : Session} {v : Signed (s.world.source s.arena) s.arena} (h : s.parent i = some v) :
    ∃ r, s.proofs[i]? = some r ∧ r.claim = v.statement := by
  obtain ⟨⟨r,read⟩,_,eq⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj eq; exact ⟨r,read,rfl⟩

theorem Session.parents_live {s : Session} {ps : List (Signed (s.world.source s.arena) s.arena)} (parents : List Nat) (found : parents.mapM s.parent = some ps) :
    ∀ j ∈ parents, j < s.proofs.size := by
  induction parents generalizing ps with
  | nil => simp
  | cons i rest ih =>
    obtain ⟨v,head,tail,read,_⟩ := (by simpa [List.mapM_cons,Option.bind_eq_some_iff] using found)
    obtain ⟨r,atR,_⟩ := s.parent_found head
    simpa using And.intro (Array.getElem?_eq_some_iff.mp atR).1 (ih read)

@[expose] def prepare (s : Session) (op : Op) (ps : List (Signed (s.world.source s.arena) s.arena)) :
    Option (Issued s.arena (s.world.source s.arena)) := do
  match op with
  | .sort c => typing s.world s.arena s.registryLive (.sort (← s.scopes[c]?)) ps
  | .const c n => typing s.world s.arena s.registryLive (.const (← s.scopes[c]?) n) ps
  | .var c i => typing s.world s.arena s.registryLive (.var (← s.scopes[c]?) i) ps
  | .product => typing s.world s.arena s.registryLive .product ps
  | .abs => typing s.world s.arena s.registryLive .abs ps
  | .apply => typing s.world s.arena s.registryLive .apply ps
  | .conv => typing s.world s.arena s.registryLive .conv ps
  | .eq e => equality s.world s.arena s.registryLive e ps

@[expose] def publish (s : Session) (call : Call) (p : Issued s.arena (s.world.source s.arena))
    (prior : ∀ i ∈ call.parents, i < s.proofs.size) : Session :=
  let next := s.grow p.arena p.grows
  let record : Occurrence := ⟨call,p.fact.statement⟩
  let meaning := s.registryLive.meaning p.grows
  { next with
    proofs := s.proofs.push record
    legal := by
      intro i row rd
      by_cases endId : i = s.proofs.size
      · subst i; cases Option.some.inj (Array.getElem?_push_size.symm.trans rd)
        exact meaning ▸ p.fact.valid
      · exact next.legal i row (by simpa [next,Session.grow,Array.getElem?_push,endId] using rd)
    chronology := by
      intro i row rd
      by_cases endId : i = s.proofs.size
      · subst i; cases Option.some.inj (Array.getElem?_push_size.symm.trans rd); exact prior
      · exact next.chronology i row (by simpa [next,Session.grow,Array.getElem?_push,endId] using rd) }

@[expose] def Session.issue (s : Session) (c : Call) : Option (Session × Nat) := do
  let ⟨ps,read⟩ ← observed (c.parents.mapM s.parent)
  let result ← prepare s c.op ps
  return (publish s c result (s.parents_live _ read),s.proofs.size)

theorem issued {s next : Session} {id : Nat} (call : Call) (ok : s.issue call = some (next,id)) :
    id = s.proofs.size ∧ next.proofs.size = id+1 ∧
    ∃ j, next.proofs[id]? = some ⟨call,j⟩ ∧ Valid (next.world.source next.arena) next.arena j ∧
      (∀ k ∈ call.parents, k < id) := by
  obtain ⟨⟨ps,read⟩,_,tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨result,_,done⟩ := Option.bind_eq_some_iff.mp tail
  cases Option.some.inj done
  have found : (publish s call result (s.parents_live _ read)).proofs[s.proofs.size]? =
      some ⟨call,result.fact.statement⟩ := Array.getElem?_push_size
  exact ⟨rfl,by simp [publish],_,found,(publish s call result _).legal _ _ found,s.parents_live _ read⟩

def Session.attempt (s : Session) (c : Call) : Session × Option Nat :=
  match s.issue c with | none => (s,none) | some (t,id) => (t,some id)

theorem refusal_atomic {s : Session} (declined : s.issue c = none) : s.attempt c = (s,none) := by
  simp [Session.attempt,declined]

def insertScope (s : Session) (ctx : List Nat) (valid : ScopeOK (s.world.source s.arena) s.arena ctx) :
    Session × Nat :=
  match s.scopes.findIdx? (fun xs => decide (xs=ctx)) with
  | some i => (s,i)
  | none =>
    let next : Session := {s with
      scopes := s.scopes.push ctx
      localOK := by
        intro i v read
        by_cases last : i = s.scopes.size
        · subst i; cases Option.some.inj (Array.getElem?_push_size.symm.trans read); exact valid
        · exact s.localOK i v (by simpa [Array.getElem?_push,last] using read) }
    (next,s.scopes.size)

def Session.extend (s : Session) (domain : Nat) : Option (Session × Nat) := do
  let judgment ← s.parent domain
  match judgment with
  | ⟨.typing ctx t a,v⟩ =>
    let ⟨sort,hasSort⟩ ← observed (sortAt s.arena a)
    let ⟨parent,found⟩ ← observed (s.scopes.findIdx? (fun xs => decide (xs=ctx)))
    have eq := Array.findIdx?_eq_some_iff_getElem.mp found
    have old : ScopeOK (s.world.source s.arena) s.arena ctx := by
      apply s.localOK parent ctx
      exact Array.getElem?_eq_some_iff.mpr ⟨eq.1,by simpa using eq.2.1⟩
    have typed := v.holds
    have dom : HasType profile (s.world.source s.arena) (ctx.map (den s.arena)) (den s.arena t) (.srt sort) := by
      simpa only [Judgment.Holds,((sortAt_iff ..).mp hasSort).den_eq] using typed
    return insertScope s (t::ctx) ⟨by simpa [Alive] using And.intro v.live.2.1 old.live,
      by simpa using WellFormedCtx.cons old.formed dom⟩
  | _ => none

/-- The declarations and rewrite rows can grow while old issued handles,
contexts and their provenance stay resident. -/
def Session.installWorld (s : Session) (w : World) (well : w.Live s.arena) (unique : w.Unique)
    (e : (s.world.source s.arena).Extends (w.source s.arena)) : Session :=
  ⟨s.arena,w,s.scopes,s.proofs,well,unique,fun i c r => (s.localOK i c r).later (.refl _) e,
    fun i j r => (s.legal i j r).later (.refl _) e,s.chronology⟩

theorem Session.installWorld_world (s : Session) (w : World) (well : w.Live s.arena) (unique : w.Unique)
    (e : (s.world.source s.arena).Extends (w.source s.arena)) :
    (s.installWorld w well unique e).world = w := by
  unfold Session.installWorld; rfl

theorem Session.installWorld_arena (s : Session) (w : World) (well : w.Live s.arena) (unique : w.Unique)
    (e : (s.world.source s.arena).Extends (w.source s.arena)) :
    (s.installWorld w well unique e).arena = s.arena := by
  unfold Session.installWorld; rfl

theorem Session.installWorld_proofs (s : Session) (w : World) (well : w.Live s.arena) (unique : w.Unique)
    (e : (s.world.source s.arena).Extends (w.source s.arena)) :
    (s.installWorld w well unique e).proofs = s.proofs := by
  unfold Session.installWorld; rfl

end Mettapedia.Logic.TierZero.Adequacy.DeduktiNative
