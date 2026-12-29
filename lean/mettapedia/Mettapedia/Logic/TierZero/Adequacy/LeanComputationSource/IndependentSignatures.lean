module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingTransfer

/-!
# Joining independent ranked signatures

The two visible parts have disjoint names. An activated single
constructor and its family must come from the same part, with
projection permission already present there. Component ranks can
then be used unchanged. The bound is the larger of the two bounds.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open InertShapeInversion (PropStructTheory belowTheory)
open InversionTransfer (ConservativeRetraction)
open TypeGeneration (Generation ProofRecords ShapeLaws)
open _root_.Lean (Name)

namespace IndependentSignatures

def ClosedRows (part whole : Theory) :=
  ∀ ⦃n iu T np ni nn all ctor recFlag reflFlag risk⦄,
    part.visible.lookup n = some (.inductInfo n iu T np ni nn all [ctor] recFlag reflFlag risk) →
    whole.allow Features.projections n = true →
    part.allow Features.projections n = true ∧
      ∀ ⦃ci⦄, whole.visible.lookup ctor = some ci → part.visible.lookup ctor = some ci

structure Join (a b t : Theory) : Prop where
  left : Grows a t
  right : Grows b t
  cover : ∀ ⦃n ci⦄, t.visible.lookup n = some ci →
    a.visible.lookup n = some ci ∨ b.visible.lookup n = some ci
  apart : ∀ ⦃n ci⦄, b.visible.lookup n = some ci → a.visible.lookup n = none
  first : ClosedRows a t
  second : ClosedRows b t
  equations : ∀ ⦃df⦄, t.equations df → a.equations df ∨ b.equations df

variable {a b t u : Theory} {r q : Name → Nat}

theorem ranked (incl : Grows a t) (edition : a.revision = .v438)
    (compatible : ∀ ⦃c info⦄, a.visible.lookup c = some info → q c ≤ r c) (k : Nat) :
    Grows (belowTheory a r k) (belowTheory t q k) where
  revision := incl.revision
  projection := incl.projection
  features := incl.features
  equations := incl.equations
  names := {
    lookup := by
      intro c info hit
      change (if decide (r c < k) then a.env.lookup c else none) = some info at hit
      split at hit
      next small =>
        have seen : a.visible.lookup c = some info.hideProof := by
          rw [Theory.visible,edition]
          exact Env.lookup_hideProofs hit
        have lower := Nat.lt_of_le_of_lt (compatible seen) (of_decide_eq_true small)
        change (if decide (q c < k) then t.env.lookup c else none) = some info
        simpa only [decide_eq_true lower,ite_true] using incl.names.lookup hit
      next => cases hit
    quotInit := incl.names.quotInit }

theorem Join.proofs (parts : Join a b t) (l : ProofRecords a) (r : ProofRecords b) :
    ProofRecords t := by
  intro _ _ _ _ _ _ _ _ _ _ _ head grant _ _ arity
  rcases parts.cover head with first | second
  · exact l first (parts.first first grant).1 arity
  · exact r second (parts.second second grant).1 arity

theorem Join.closed (parts : Join a b t) (l : EnvClosed a.visible a.equations)
    (r : EnvClosed b.visible b.equations) : EnvClosed t.visible t.equations where
  type_closed hit := (parts.cover hit).elim l.type_closed r.type_closed
  value_closed hit value := (parts.cover hit).elim (fun h => l.value_closed h value)
    (fun h => r.value_closed h value)
  eqn_closed law := (parts.equations law).elim l.eqn_closed r.eqn_closed

theorem Join.ranked (parts : Join a b t) (l : PropStructTheory a) (r : PropStructTheory b) :
    PropStructTheory t := by
  obtain ⟨ra,na,boundA,typesA,fieldsA⟩ := l.ranked
  obtain ⟨rb,nb,boundB,typesB,fieldsB⟩ := r.ranked
  let rank := fun n => if (a.visible.lookup n).isSome then ra n else rb n
  have one : ∀ ⦃n ci⦄, a.visible.lookup n = some ci → rank n = ra n := by
    intro n ci hit
    simp [rank,hit]
  have two : ∀ ⦃n ci⦄, b.visible.lookup n = some ci → rank n = rb n := by
    intro n ci hit
    simp [rank,parts.apart hit]
  have growA := IndependentSignatures.ranked (q := rank) (r := ra) parts.left l.revision
    (fun ⦃_ _⦄ hit => Nat.le_of_eq (one hit))
  have growB := IndependentSignatures.ranked (q := rank) (r := rb) parts.right r.revision
    (fun ⦃_ _⦄ hit => Nat.le_of_eq (two hit))
  have quiet : ∀ df, ¬ t.equations df :=
    fun df seen => (parts.equations seen).elim (l.no_equations df) (r.no_equations df)
  refine ⟨parts.left.revision.symm.trans l.revision,parts.closed l.closed r.closed,?_,quiet,
    rank,max na nb,?_,?_,?_⟩
  · intro _ _ hit
    exact (parts.cover hit).elim (fun h => l.no_delta h) (fun h => r.no_delta h)
  · intro n ci hit
    rcases parts.cover hit with seen | seen
    · rw [one seen]
      exact Nat.lt_of_lt_of_le (boundA seen) (Nat.le_max_left _ _)
    · rw [two seen]
      exact Nat.lt_of_lt_of_le (boundB seen) (Nat.le_max_right _ _)
  · intro n ci U ls hit safe wf size
    rcases parts.cover hit with seen | seen
    · rw [one seen]
      obtain ⟨_,kind⟩ := typesA seen safe wf size
      exact ⟨_,kind.weakenTheory (growA _)⟩
    · rw [two seen]
      obtain ⟨_,kind⟩ := typesB seen safe wf size
      exact ⟨_,kind.weakenTheory (growB _)⟩
  · intro n _ _ _ _ _ _ _ _ _ ctor _ _ _ _ _ _ _ _ grant head make width i wf size
    rcases parts.cover head with seen | seen
    · obtain ⟨enabled,found⟩ := parts.first seen grant
      have stored := found make
      obtain ⟨scope,kind⟩ := fieldsA enabled seen stored width i wf size
      rw [one stored]
      exact ⟨scope,kind.weakenTheory (growA _)⟩
    · obtain ⟨enabled,found⟩ := parts.second seen grant
      have stored := found make
      obtain ⟨scope,kind⟩ := fieldsB enabled seen stored width i wf size
      rw [two stored]
      exact ⟨scope,kind.weakenTheory (growB _)⟩

theorem Join.pullback {U : Nat} {P : Name → Prop} {τ : Expr → Expr}
    (parts : Join a b t) (l : PropStructTheory a) (r : PropStructTheory b)
    (left : ProofRecords a) (right : ProofRecords b)
    (map : ConservativeRetraction u t U τ) (source : Generation u .safe) :
    ShapeLaws u U .safe P :=
  .pullback map source (.records (parts.ranked l r) (parts.proofs left right) U P)

end IndependentSignatures
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
