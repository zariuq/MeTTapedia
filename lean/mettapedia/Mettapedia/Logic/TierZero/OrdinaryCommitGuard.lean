module

public import Mettapedia.Logic.TierZero.DependencyPublication

/-! # The ordinary-space machine guard at resumed publication

The word tests are the return condition of SPACE_TOKEN_COMMIT_GUARD_ORDINARY.
A read pins a nonzero address and lifetime. For an ordinary space its overlay
stamp is zero. The bridge exposes the relation required between the physical
fields and the versioned model; it does not interpret an allocator or a lock. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.TransactionalControl.Resumable.OrdinaryCommitGuard
open DependencyPublication
universe u v w
variable {I : Type u} [DecidableEq I] {J : Type v} [DecidableEq J] {A : Type w}

structure Saved where
  address : UInt64
  instanceId : UInt64
  revision : UInt64
  baseEpoch : UInt64

structure Live where
  address : UInt64
  instanceId : UInt64
  revision : UInt64

def accepts (s : Saved) (l : Live) : Bool :=
  decide (l.address ≠ 0 ∧ s.address = l.address ∧ s.instanceId ≠ 0 ∧
          s.instanceId = l.instanceId ∧ s.revision = l.revision ∧ s.baseEpoch = 0)

/-- Coupling at the captured and publication cuts. A retained instance keeps
its address. Different lifetimes may reuse one address. -/
structure Represents (s : Saved) (l : Live) (base live : Cell J) : Prop where
  liveAddress : l.address ≠ 0
  issued : s.instanceId ≠ 0
  stable : s.instanceId = l.instanceId → s.address = l.address
  savedToken : base.token = ⟨s.instanceId.toNat,s.revision.toNat,s.baseEpoch.toNat⟩
  liveToken : live.token = ⟨l.instanceId.toNat,l.revision.toNat,0⟩

omit [DecidableEq J] in
theorem word_iff {s : Saved} {l : Live} {base live : Cell J} (h : Represents s l base live) :
    accepts s l = true ↔ base.token = live.token := by
  obtain ⟨active,issued,stable,savedToken,liveToken⟩ := h
  rw [savedToken,liveToken]
  simp only [accepts,decide_eq_true_eq,Token.mk.injEq,UInt64.toNat_inj]
  constructor
  · rintro ⟨_,_,_,id,rev,epoch⟩; exact ⟨id,rev,by simp [epoch]⟩
  · rintro ⟨id,rev,epoch⟩
    exact ⟨active,stable id,issued,id,rev,UInt64.toNat_inj.mp (show s.baseEpoch.toNat = (0 : UInt64).toNat from epoch)⟩

def ready (ports : Finset I) (captured : I → Saved) (now : I → Live) : Bool :=
  decide (∀ i ∈ ports, accepts (captured i) (now i) = true)

omit [DecidableEq I] [DecidableEq J] in
theorem ready_eq (ports : Finset I) (captured : I → Saved) (now : I → Live)
    (base live : World I J) (h : ∀ i ∈ ports, Represents (captured i) (now i) (base i) (live i)) :
    ready ports captured now = current ports base live := by
  apply Bool.eq_iff_iff.mpr
  simpa only [ready,current,decide_eq_true_eq] using
    (show (∀ i ∈ ports, accepts (captured i) (now i) = true) ↔ _ from
      ⟨fun all i m => (word_iff (h i m)).mp (all i m),
       fun all i m => (word_iff (h i m)).mpr (all i m)⟩)

theorem validated_resume (ports : Finset I) (captured : I → Saved) (now : I → Live)
    (base live : World I J) (h : ∀ i ∈ ports, Represents (captured i) (now i) (base i) (live i))
    (history : Relation.ReflTransGen Batch base live) (matched : ready ports captured now = true)
    (order : Order (Row ports J)) (covers : Covers order) (p : Plan (Row ports J) A)
    (m n : Nat) (answer : A) (rows : Store (Row ports J))
    (finished : advance order n (advance order m (start p (project ports base))) = .done (some (answer,rows))) :
    Succeeds p (project ports live) answer (project ports (install ports rows live)) ∧
      ∀ i ∉ ports, install ports rows live i = live i := by
  have auth : current ports base live = true := (ready_eq ports captured now base live h) ▸ matched
  apply resumed_commit ports order covers base live _ p m n answer history
  simp [DependencyPublication.publish,auth,finished]

theorem reused_address_refused : accepts ⟨55,3,7,0⟩ ⟨55,4,7⟩ = false := by decide
theorem stale_revision_refused : accepts ⟨55,3,7,0⟩ ⟨55,3,8⟩ = false := by decide
theorem stable_address_accepted : accepts ⟨55,3,7,0⟩ ⟨55,3,7⟩ = true := by decide

#print axioms validated_resume
end Mettapedia.Logic.TierZero.TransactionalControl.Resumable.OrdinaryCommitGuard
