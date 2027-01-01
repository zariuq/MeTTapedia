module

public import Mettapedia.OSLF.MeTTaIL.LinearReading

/-!
# Congruence by a scoped call

A rule can step a child in place and use the returned child in the surrounding
constructor. At a full binder spine, sending and receiving each restore the
same open value. The derivation below retains the child witness and the
caller's complete assignment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep

open Syntax Match RuleBinding CaptureBindingSpec

/-- At the full spine, abstraction followed by application recovers an
open term at its own position, for any number of ambient binders. -/
theorem Passage.at_spine (ds : List TypeExpr) (outer : Nat) (t : Pattern) :
    let d := ds.length
    let vector := captureSpine d d
    (Passage.apply ds d vector d vector outer).act t = some t := by
  let n := max outer (t.looseBVarRange - ds.length)
  have read := recoverValue?_captureSpine (dependencies := ds) (ambient := n) (value := t)
    rfl ((Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mpr (by unfold n; omega))
  exact Option.bind_eq_some_iff.mpr ⟨_,read,recoverValue?_forward _ _ _ _ _ _ read⟩

/-- Only names mentioned at one of the two sets of binding sites can
have a capture depth. Their union suffices for checking all names. -/
def coincidentDepths (s a : Pattern) : Bool :=
  let names := fun t => spineOccurrences (fun _ => 0) .left [] 0 t
  (names s ++ names a).all fun o =>
    captureDepth o.occurrence.name 0 s == captureDepth o.occurrence.name 0 a

theorem sameDepths {s a : Pattern} (ok : coincidentDepths s a) : Fixed.SameDepths s a := by
  intro x
  have one {t : Pattern} (mem : t = s ∨ t = a)
      {path : List Nat} (first : DeclaredInstantiation.firstOccurrence? x t = some path) :
      captureDepth x 0 s = captureDepth x 0 a := by
    obtain ⟨entry,occ,named,_⟩ :=
      DeclaredInstantiation.firstOccurrence?_entry (fun _ => 0) .left x [] 0 t first
    rw [← named]
    refine beq_iff_eq.mp (List.all_eq_true.mp ok entry (List.mem_append.mpr ?_))
    rcases mem with rfl | rfl
    · exact .inl occ
    · exact .inr occ
  cases hs : DeclaredInstantiation.firstOccurrence? x s with
  | some _ => exact one (.inl rfl) hs
  | none =>
    cases ha : DeclaredInstantiation.firstOccurrence? x a with
    | some _ => exact one (.inr rfl) ha
    | none =>
      rw [DeclaredInstantiation.captureDepth_of_firstOccurrence?_none x 0 s hs,
        DeclaredInstantiation.captureDepth_of_firstOccurrence?_none x 0 a ha]

/-- At result occurrences without collection splicing it is enough
to check the presence of the output variables. -/
def boundResult (r : RewriteRule) (bs : Bindings) : Bool :=
  (spineOccurrences (captureOf r) .right [] 0 r.right).all fun o =>
    o.restKind.isNone && (bs.lookup o.occurrence.name).isSome

theorem capturedResult {r : RewriteRule} {bs : Bindings}
    (depths : coincidentDepths (captureSites r) (Inputs.schematic.sites r))
    (reads : readsByCapture r) (bound : boundResult r bs) :
    ruleReduct? r bs .schematic = some (applyBindingsScoped (captureSites r) bs 0 r.right) := by
  have cover : CoverRight r bs := by
    intro o member
    have ⟨absent,found⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp bound o member)
    obtain ⟨value,atKey⟩ := Option.isSome_iff_exists.mp found
    exact ⟨value,atKey,fun _ h => by simp [h] at absent⟩
  rw [← Fixed.reduct (sameDepths depths) (fun _ _ => ⟨by simp [computedResult,reads],fun _ => cover⟩)]
  exact ruleReduct?_of_readsByCapture reads _

/-- A scoped child rule declares a use of the input and a place for a
new output. Either side may carry a nonempty local telescope. -/
structure InPlace (r : RewriteRule) (p : ScopedStepPremise) (x y : String) : Prop where
  single : r.premises = [.scopedStep p]
  source : p.source = .fvar x
  target : p.target = .fvar y
  addressed : (Inputs.schematic.start r).address.isSome
  send : ∀ bs t, let f := Inputs.schematic.start r
    (f.sending bs 0 x [] (Inputs.schematic.level f (.scopedStep p))).act t = some t
  receive : ∀ t, let f := Inputs.schematic.start r
    (f.backward 1 y [] (Inputs.schematic.level f (.scopedStep p))).act t = some t

namespace InPlace

variable {r : RewriteRule} {p : ScopedStepPremise} {x y : String} {initial : Bindings}
  {s : Pattern} {L : LanguageDef.Source} {env : Engine.RelationEnv}

theorem calls (here : InPlace r p x y)
    (given : initial.find? (·.1 == x) = some (x,s)) (fresh : initial.find? (·.1 == y) = none)
    (result : Bindings) (t : Pattern) :
    let f := Inputs.schematic.start r
    let d := Inputs.schematic.level f (.scopedStep p)
    Inputs.schematic.request? f initial d p.source result = some s ∧
    Inputs.schematic.outputs f d p.target t (Inputs.schematic.enter? initial p.source result) = [[(y,t)]] ∧
    Inputs.schematic.resolve? initial p.source [(y,t)] result = some ((y,t) :: initial) := by
  have filled : Inputs.missing initial (.fvar x) = [] := by
    simp [Inputs.missing,Pattern.freeFvarNames,Bindings.lookup,given]
  have supplied := Fixed.supplied filled result
  obtain ⟨a,addr⟩ := Option.isSome_iff_exists.mp here.addressed
  dsimp only
  rw [here.source,here.target]
  refine ⟨?_,?_,?_⟩
  · rw [Inputs.request?, supplied]
    simp only [Inputs.send,addr,Option.bind_eq_bind,Option.bind_some,Frame.instantiate,given]
    exact here.send initial s
  · simp [Inputs.outputs,addr,supplied,matchPatternReading,readBinding,Frame.compareAt,
      Bindings.lookup,fresh,here.receive t]
  · simp [Inputs.resolve?,supplied,Inputs.combine,mergeBindingsWith,fresh]

/-- The order and content of the assignment in the parent and the
witness in the child are both fixed by the scoped call. -/
theorem premises_iff (here : InPlace r p x y)
    (given : initial.find? (·.1 == x) = some (x,s)) (fresh : initial.find? (·.1 == y) = none)
    {final : Bindings} {ws : List Witness} :
    PremisesValid env L (Inputs.schematic.start r) initial r.premises ws final ↔
      ∃ w t, StepValid env L s w t ∧ final = (y,t) :: initial ∧
        ws = [.premiseStep w t [(y,t)] final] := by
  rw [here.single]
  constructor
  · intro valid
    cases valid with
    | cons h tail =>
      cases tail
      cases h with
      | base kind _ => simp [isBase] at kind
      | @step _ _ _ _ _ _ _ _ candidate _ ends request child output resolved =>
        simp only [stepEndpoints,Option.some.injEq,Prod.mk.injEq] at ends
        obtain ⟨rfl,rfl⟩ := ends
        obtain ⟨ask,reply,done⟩ := here.calls given fresh final candidate
        rw [ask] at request
        cases request
        rw [reply,List.mem_singleton] at output
        subst output
        exact ⟨_,_,child,(Option.some.inj (resolved.symm.trans done)),rfl⟩
  · rintro ⟨w,t,child,rfl,rfl⟩
    obtain ⟨ask,reply,done⟩ := here.calls given fresh ((y,t) :: initial) t
    exact .cons (.step rfl ask child (reply.symm ▸ List.mem_singleton_self _) done) (.nil _)

/-- Place a witnessed child in the surrounding constructor. -/
theorem step (here : InPlace r p x y) {index : Nat} {subject t target : Pattern} {w : Witness}
    (found : L.rewrites[index]? = some r)
    (matched : initial ∈ Inputs.schematic.matchLeft r subject)
    (given : initial.find? (·.1 == x) = some (x,s)) (fresh : initial.find? (·.1 == y) = none)
    (child : StepValid env L s w t)
    (reduced : ruleReduct? r ((y,t) :: initial) .schematic = some target) :
    Step env L subject target :=
  ⟨_, .rule found matched ((here.premises_iff given fresh).mpr ⟨_,_,child,rfl,rfl⟩) reduced⟩

end InPlace

#print axioms capturedResult
#print axioms Passage.at_spine
#print axioms InPlace.premises_iff

end Mettapedia.OSLF.MeTTaIL.ReferenceStep
