module

public import Mettapedia.Logic.TierZero.Adequacy.MicromathFrames

/-! A change of Micromath symbol and declaration addresses preserves and
reflects replay on the selected grant vocabulary. Extra authorities of a
larger profile are outside this comparison. Occurrence addresses inside the
proof remain ordered and can be repeated; import origins can be relabelled. -/

@[expose] public section
namespace Mettapedia.Logic.TierZero.Adequacy.MicromathProfileMap

open Mettapedia.Languages.Micromath MicromathTransport DerivationGraph

structure Names where
  name : Symbol → Symbol
  injective : Function.Injective name
  first : name 0 = 0
  second : name 1 = 1

variable (f : Names)

def claim (c : Claim) : Claim := ⟨f.name c.out, f.name c.f, f.name c.x, f.name c.y⟩

theorem claim_inj : Function.Injective (claim f) := by
  rintro ⟨o,g,x,y⟩ ⟨o',g',x',y'⟩
  simp [claim, f.injective.eq_iff]

def witness (decl : Nat → Nat) : RuleRequest → RuleRequest
  | .assumption c => .assumption (claim f c)
  | .proj1 x y => .proj1 (f.name x) (f.name y)
  | .proj2 x y => .proj2 (f.name x) (f.name y)
  | .refl x => .refl (f.name x)
  | .sub1 m l r z => .sub1 (claim f m) (claim f l) (claim f r) (claim f z)
  | .sub2 m l r z => .sub2 (claim f m) (claim f l) (claim f r) (claim f z)
  | .definition i => .definition (decl i)

theorem sub1 (m l r z : Claim) :
    substitute1? (claim f m) (claim f l) (claim f r) (claim f z) =
      (substitute1? m l r z).map (claim f) := by
  have test : Substitute1Guard (claim f m) (claim f l) (claim f r) (claim f z) ↔
      Substitute1Guard m l r z := by simp [Substitute1Guard, claim, f.injective.eq_iff]
  simp only [substitute1?, test]
  split <;> rfl

theorem sub2 (m l r z : Claim) :
    substitute2? (claim f m) (claim f l) (claim f r) (claim f z) =
      (substitute2? m l r z).map (claim f) := by
  have test : Substitute2Guard (claim f m) (claim f l) (claim f r) (claim f z) ↔
      Substitute2Guard m l r z := by simp [Substitute2Guard, claim, f.injective.eq_iff]
  simp only [substitute2?, test]
  split <;> rfl

variable (decl : Nat → Nat) (src dst : DeclHistory)
variable (scope : ∀ i, dst.definedAt? (decl i) = (src.definedAt? i).map (claim f))
include scope

theorem output (grants : List Claim) (r : RuleRequest) :
    (witness f decl r).output? dst (grants.map (claim f)) =
      (r.output? src grants).map (claim f) := by
  cases r with
  | assumption q =>
    have same : claim f q ∈ grants.map (claim f) ↔ q ∈ grants := by
      simp [(claim_inj f).eq_iff]
    by_cases h : q ∈ grants <;> simp [witness, RuleRequest.output?, same, h]
  | proj1 x y => simp [witness, RuleRequest.output?, claim, projectionFirst, f.first]
  | proj2 x y => simp [witness, RuleRequest.output?, claim, projectionSecond, f.second]
  | refl x => simp [witness, RuleRequest.output?, claim, reflexivity, f.first, f.second]
  | sub1 m l r z => exact sub1 f m l r z
  | sub2 m l r z => exact sub2 f m l r z
  | definition i => exact scope i

theorem licensed (grants : List Claim) (ps : List Claim) (r : RuleRequest) (c : Claim) :
    (witness f decl r).isInstance dst (grants.map (claim f)) (ps.map (claim f)) (claim f c) =
      r.isInstance src grants ps c := by
  have parents : (witness f decl r).premises = r.premises.map (claim f) := by
    cases r <;> rfl
  apply Bool.eq_iff_iff.mpr
  rw [RuleRequest.isInstance_eq_true_iff, RuleRequest.isInstance_eq_true_iff, parents, output f decl src dst scope]
  have inject := List.map_injective_iff.mpr (claim_inj f)
  cases q : r.output? src grants <;> simp [inject.eq_iff, (claim_inj f).eq_iff]

omit scope in
private theorem readParents (cache : Array Claim) (ids : List Nat) :
    lookupPremises (cache.map (claim f)) ids = (lookupPremises cache ids).map (List.map (claim f)) := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    cases h : cache[i]? <;> cases t : lookupPremises cache ids <;> simp [lookupPremises,ih,h,t,Option.bind]

theorem replay (grants : List Claim) (origin : Origin → Origin) (rows : List Receipt) (cache : Array Claim) :
    replayFrom (ruleWitness dst (grants.map (claim f))) (cache.map (claim f))
      (rows.map (Node.map (claim f) (witness f decl) origin)) =
    (replayFrom (ruleWitness src grants) cache rows).map (Array.map (claim f)) := by
  induction rows generalizing cache with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons,replayFrom,Node.map,Node.replay,readParents]
    cases h : lookupPremises cache r.parents with
    | none => rfl
    | some ps =>
      cases ok : r.witness.isInstance src grants ps r.conclusion <;>
        simp [ruleWitness,Option.bind,licensed f decl src dst scope,ok]
      simpa [ruleWitness] using ih (cache.push r.conclusion)

#print axioms licensed
#print axioms replay
end Mettapedia.Logic.TierZero.Adequacy.MicromathProfileMap
