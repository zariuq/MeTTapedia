module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativePrimitiveLicensingSteps
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeDemandFormationSession

/-! # Every fired primitive preserves a fixed registered HOL world

One initially licensed, cold-checked graph supplies the entire history of
code-level arity and constant-instance checks. This includes every new
equality head, every intermediate substitution row, and rows contributed
by abstraction, independent of proof scheduling or search.
-/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativePrimitiveLicensing
open HOLNativeTermGraph HOLNativeSignature HOLNativeInference HOLNativeCompleteness
open HOLNativeHosted HOLNativeDemandFormation HOLNativeSessionCompleteness

private theorem eqEnds {finish : Id → Parts} (b : Bank reg g) (basis : Basis reg g)
    (run : (do
      let (out,k) ← mkEq g x y
      return (out,finish k)) = some (h,p)) : Bank reg h := by
  obtain ⟨⟨j,i⟩,built,done⟩ := Option.bind_eq_some_iff.mp run
  cases Option.some.inj done
  exact b.equality basis built

/-- All ten primitive constructors and the separate selected-grant operation
preserve every licensed row. No source receipt or future check is assumed. -/
theorem fire_licensed (b : Bank reg g) (basis : Basis reg g)
    (run : fireWith graphBinding grants g op ps = some (out,result)) : Bank reg out := by
  cases ps with
  | nil =>
    cases op with
    | refl t => exact eqEnds (x := t) (y := t) (finish := fun k => ⟨[],k,[]⟩) b basis run
    | assume =>
      obtain ⟨_,_,endp⟩ := Option.bind_eq_some_iff.mp run
      cases Option.some.inj endp; exact b
    | «axiom» =>
      obtain ⟨_,_,r1⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨_,_,endp⟩ := Option.bind_eq_some_iff.mp r1
      cases Option.some.inj endp; exact b
    | beta =>
      obtain ⟨⟨g',orig,rhs⟩,br,last⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨⟨u,v⟩,_,eq⟩ := Option.bind_eq_some_iff.mp br
      cases Option.some.inj eq
      exact eqEnds (x := orig) (y := rhs) (finish := fun k => ⟨[],k,[]⟩) b basis last
    | _ => contradiction
  | cons p ps =>
    cases ps with
    | nil =>
      cases op with
      | abs n d =>
        obtain ⟨_,_,r1⟩ := Option.bind_eq_some_iff.mp run
        obtain ⟨⟨l,r⟩,_,r2⟩ := Option.bind_eq_some_iff.mp r1
        obtain ⟨⟨g1,x⟩,a1,r3⟩ := Option.bind_eq_some_iff.mp r2
        obtain ⟨⟨g2,y⟩,a2,last⟩ := Option.bind_eq_some_iff.mp r3
        have e1 := (HOLNativePreservation.intern_abstract a1).grows
        have e2 := (HOLNativePreservation.intern_abstract a2).grows
        have here := (b.abstract basis.fn a1).abstract (basis.later e1).fn a2
        exact eqEnds (x := x) (y := y) (finish := fun k => ⟨p.hypotheses,k,p.grants⟩) here (basis.later (e1.trans e2)) last
      | inst es | instType es =>
        obtain ⟨⟨h,rs⟩,sub,ret⟩ := Option.bind_eq_some_iff.mp run
        cases rs with
        | nil => contradiction
        | cons i hs =>
          cases Option.some.inj ret
          first | exact b.substituteTerms basis sub | exact b.substituteTypes basis sub
      | _ => contradiction
    | cons q qs =>
      cases qs with
      | cons => cases op <;> contradiction
      | nil =>
        cases op with
        | eqMp =>
          obtain ⟨⟨_,_⟩,_,r1⟩ := Option.bind_eq_some_iff.mp run
          obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp r1
          cases Option.some.inj done; exact b
        | trans =>
          obtain ⟨⟨_,_⟩,_,r1⟩ := Option.bind_eq_some_iff.mp run
          obtain ⟨⟨_,_⟩,_,r2⟩ := Option.bind_eq_some_iff.mp r1
          obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp r2
          exact eqEnds b basis last
        | deductAntisym => exact eqEnds b basis run
        | mkComb =>
          obtain ⟨⟨_,_⟩,_,r1⟩ := Option.bind_eq_some_iff.mp run
          obtain ⟨⟨_,_⟩,_,r2⟩ := Option.bind_eq_some_iff.mp r1
          obtain ⟨⟨g1,x⟩,app1,r3⟩ := Option.bind_eq_some_iff.mp r2
          obtain ⟨⟨g2,y⟩,app2,last⟩ := Option.bind_eq_some_iff.mp r3
          exact eqEnds ((b.mkApp app1).mkApp app2) (basis.later ((intern_mkApp app1).trans (intern_mkApp app2)).grows) last
        | _ => contradiction

theorem registered_history {w : World} (codes : List Instruction) (s : State) (b : Bank w.registry s.graph)
    (basis : Basis w.registry s.graph) : RegisteredHistory w s codes := by
  induction codes generalizing s with
  | nil => trivial
  | cons c cs ih =>
    intro ps out p lookup fired
    have result := fire_licensed b basis fired
    exact ⟨⟨fun i row _ seen => result.arities i row seen,fun i row _ seen => result.terms i row seen⟩,
      ih (publish s out p c) result (basis.later (fire_growth fired).grows)⟩

private theorem someTrue (o : Option Bool) : o.getD false = true ↔ o = some true := by
  cases o <;> simp

private theorem eqSchema_later (e : Extends g h) (eq : equalitySchema g reg = true) : equalitySchema h reg = true := by
  unfold equalitySchema at eq ⊢
  rw [someTrue] at eq ⊢
  obtain ⟨s,rs,r1⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨k,top,r2⟩ := Option.bind_eq_some_iff.mp r1
  split at r2 <;> try contradiction
  obtain ⟨_,mid,r3⟩ := Option.bind_eq_some_iff.mp r2
  split at r3 <;> try contradiction
  obtain ⟨_,parm,r4⟩ := Option.bind_eq_some_iff.mp r3
  split at r4 <;> try contradiction
  obtain ⟨_,bo,ret⟩ := Option.bind_eq_some_iff.mp r4
  split at ret <;> try contradiction
  simpa [←e.ops,rs,e.types top,e.types mid,e.types parm,e.types bo] using ret

/-- The receiver's initialized graph suffices for arbitrary instruction
histories. Every intermediate formation and registration fact is derived
from execution. No unused instruction has to succeed. -/
theorem registered_history_of_licensedGraph {w : World} (s : State) (codes : List Instruction)
    (cold : checkTerms s.graph = some summaries) (licenses : licensedGraph w.registry s.graph = true) :
    RegisteredHistory w s codes := by
  have healthy := (checked_healthy cold).1
  obtain ⟨_,guarded,_⟩ := Option.bind_eq_some_iff.mp cold
  have keys := (Bool.and_eq_true_iff.mp (SummaryChecker.guard_true guarded)).1
  obtain ⟨head,installed⟩ := Bool.and_eq_true_iff.mp licenses
  obtain ⟨both,eq⟩ := Bool.and_eq_true_iff.mp head
  obtain ⟨arities,_⟩ := Bool.and_eq_true_iff.mp both
  have ⟨funArity,boolArity⟩ := Bool.and_eq_true_iff.mp arities
  let basis : Basis w.registry s.graph := ⟨beq_iff_eq.mp funArity,beq_iff_eq.mp boolArity,fun _ e => eqSchema_later e eq⟩
  have scans := Bool.and_eq_true_iff.mp installed
  have typeRows := ((segment_iff ..).mp scans.1).2
  have termRows := ((segment_iff ..).mp scans.2).2
  refine registered_history codes s ⟨healthy,keys,?_,?_⟩ basis
  · intro i row seen
    simpa [seen] using typeRows i (Nat.zero_le i) (Array.getElem?_eq_some_iff.mp seen).1
  · intro i row seen
    simpa [seen] using termRows i (Nat.zero_le i) (Array.getElem?_eq_some_iff.mp seen).1

end Mettapedia.Logic.TierZero.Adequacy.HOLNativePrimitiveLicensing
