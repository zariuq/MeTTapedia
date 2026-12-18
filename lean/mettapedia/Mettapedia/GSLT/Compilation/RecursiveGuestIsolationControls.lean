module

public import Mettapedia.GSLT.Compilation.RecursiveGuestContraction
public import Mettapedia.OSLF.MeTTaIL.LinearCongruence
public import Mettapedia.GSLT.Compilation.RecursiveGuestReading
public meta import Mettapedia.GSLT.Compilation.RecursiveGuestReading
-- Kernel evaluation in this file needs these upstream bodies (found by the hidden-body walk).
import all Init.Data.ByteArray.Lex
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Order.Factories
import all Init.Data.Repr
public meta import Mettapedia.GSLT.Compilation.RecursiveGuestContraction

/-! # Nested guest calls and a control term injected into a guest request -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.RecursiveGuestLowering.Isolation.Controls
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open EvaluationMachineLowering.RootExecution (alphabet Ground)
open EvaluationMachineLowering.Administration (possibleHead possibleHead_of_matchRule)

protected abbrev names := alphabet written "Term"
open Mettapedia.GSLT.Compilation.RecursiveGuestLowering.Isolation.Controls (names)

protected theorem checked : check names guest target = true := by decide +kernel
open Mettapedia.GSLT.Compilation.RecursiveGuestLowering.Isolation.Controls (checked)
protected def leaf := Pattern.apply "Leaf" []
open Mettapedia.GSLT.Compilation.RecursiveGuestLowering.Isolation.Controls (leaf)
protected def okTerm := Pattern.apply "Ok" []
open Mettapedia.GSLT.Compilation.RecursiveGuestLowering.Isolation.Controls (okTerm)
protected def wrap (p : Pattern) := Pattern.apply "Wrap" [p]
open Mettapedia.GSLT.Compilation.RecursiveGuestLowering.Isolation.Controls (wrap)
protected def twice (p : Pattern) := wrap (wrap p)
open Mettapedia.GSLT.Compilation.RecursiveGuestLowering.Isolation.Controls (twice)
protected def evalLeaf := Pattern.apply "CekEval_Term" [leaf,.apply "CekHalt_Term" []]
open Mettapedia.GSLT.Compilation.RecursiveGuestLowering.Isolation.Controls (evalLeaf)
protected def retLeaf := Pattern.apply "CekApply_Term" [leaf,.apply "CekHalt_Term" []]
open Mettapedia.GSLT.Compilation.RecursiveGuestLowering.Isolation.Controls (retLeaf)

/-- The semantics of the read table coincide at all proof depths and on arbitrarily nested pure guest objects. -/
theorem pure_steps (fuel : Nat) (s : Pattern) (pure_ : Ground names s) :
    stepsAt RelationEnv.empty target fuel s = stepsAt RelationEnv.empty guest fuel s := (steps checked _ _ _ pure_).1

/-- At depth two even this closed request is still waiting for its nested witness. -/
theorem nested_proof :
    (stepsAt RelationEnv.empty target 2 (twice leaf)).isEmpty = true ∧
    (stepsAt RelationEnv.empty target 3 (twice leaf)).map Prod.snd = [twice okTerm] := by
  rw [pure_steps 2 _ (by decide),pure_steps 3 _ (by decide)]
  decide +kernel

/-- Both the guest and its generated evaluator preserve exact
witnesses for every term, including the injected control term below. -/
private theorem receiver : LinearCongruence.enabled target := by decide +kernel
private theorem original : LinearCongruence.enabled guest := by decide +kernel

private theorem wrapping_port : Unary.checkPort {stem := "Cek"} target "Term" "Wrap" "Wrap" 1 = true := by decide +kernel

/-- On every actual successful return of the public generator, every ranked operand
and every continuation use exactly the guest step in this control contraction. -/
theorem public_contraction {out : DerivedEvaluator.Output} (returned : installed = .ok out) (env : RelationEnv)
    (x k endpoint : Pattern) (ground : Ground names x) :
    Step env out.entry.language.eraseBinderMetadata (.apply (out.code.layout.reduce "Term") [wrap x,k]) endpoint ↔
      ∃ y, Step env guest x y ∧ endpoint = .apply (out.code.layout.eval "Term") [wrap y,k] := by
  obtain ⟨layout,language⟩ := generated_table returned
  rw [layout,language,← LinearCongruence.steps_eq env receiver,← LinearCongruence.steps_eq env original]
  exact Unary.contraction checked _ _ _ _ _ wrapping_port env x k endpoint ground

private theorem wrapping_source : Unary.checkRoot guest "InWrap" "Wrap" "Wrap" = true := by decide +kernel

theorem public_source_move {out : DerivedEvaluator.Output} (returned : installed = .ok out) (env : RelationEnv)
    (x k endpoint : Pattern) (ground : Ground names x) :
    Step env out.entry.language.eraseBinderMetadata (.apply (out.code.layout.reduce "Term") [wrap x,k]) endpoint ↔
      ∃ t, Step env guest (wrap x) t ∧ endpoint = .apply (out.code.layout.eval "Term") [t,k] := by
  rw [public_contraction returned env x k endpoint ground]
  have wrapped (t : Pattern) : Step env guest (wrap x) t ↔ ∃ y, Step env guest x y ∧ t = wrap y := by
    rw [← LinearCongruence.steps_eq env original]
    exact Unary.guest_root guest "InWrap" "Wrap" "Wrap" wrapping_source env x t
  constructor
  · rintro ⟨y,step,rfl⟩
    exact ⟨_,(wrapped _).mpr ⟨y,step,rfl⟩,rfl⟩
  · rintro ⟨t,step,rfl⟩
    obtain ⟨y,child,rfl⟩ := (wrapped _).mp step
    exact ⟨y,child,rfl⟩

/-- No guest proof at any depth can step the smuggled control term. -/
theorem injected_guest_stuck (env : RelationEnv) (t : Pattern) : ¬ Step env guest (wrap evalLeaf) t := by
  rw [← LinearCongruence.steps_eq env original]
  intro attempt
  obtain ⟨u,⟨w,child⟩,_⟩ := (Unary.guest_root guest "InWrap" "Wrap" "Wrap" wrapping_source env evalLeaf t).mp attempt
  cases child with
  | rule found matched _ _ =>
    have impossible : guest.rewrites.all (fun r => !(possibleHead "CekEval_Term" r.left)) = true := by decide +kernel
    have no := List.all_eq_true.mp impossible _ (List.mem_of_getElem? found)
    have yes := possibleHead_of_matchRule (head := "CekEval_Term") (xs := [leaf,.apply "CekHalt_Term" []]) matched
    simp [yes] at no

/-- A control term smuggled inside Wrap makes a real new derivation. Its
outer rule is a guest rule, so checking only the outer ordinal misses it. -/
protected def badEvents := stepsAt RelationEnv.empty target 2 (wrap evalLeaf)
open Mettapedia.GSLT.Compilation.RecursiveGuestLowering.Isolation.Controls (badEvents)

theorem injected_control : ∃ w, (w,wrap retLeaf) ∈ badEvents ∧
    StepValid RelationEnv.empty target (wrap evalLeaf) w (wrap retLeaf) ∧
    ¬ StepValid RelationEnv.empty guest (wrap evalLeaf) w (wrap retLeaf) ∧
    (∃ i b children, w = .rule i b children ∧ i < guest.rewrites.length) ∧
    insideRows guest.rewrites.length w = false := by
  let w := (badEvents[0]'(by decide +kernel)).1
  have pair : badEvents[0]'(by decide +kernel) = (w,wrap retLeaf) := Prod.ext rfl (by decide +kernel)
  have actual : (w,wrap retLeaf) ∈ badEvents := pair ▸ List.getElem_mem (l := badEvents) (n := 0) (by decide +kernel)
  have tagged : insideRows guest.rewrites.length w = false := by decide +kernel
  have prefix_ : guest.rewrites <+: target.rewrites := by decide +kernel
  obtain ⟨suffix,rows⟩ := prefix_
  have carried := LinearCongruence.witness_iff RelationEnv.empty (LinearCongruence.profile receiver)
    (LinearCongruence.enabled_iff.mp receiver).2 (w := w) (s := wrap evalLeaf) (t := wrap retLeaf)
  refine ⟨w,actual,carried.mp (stepValid_of_mem_stepsAt _ _ actual),?_,?_,tagged⟩
  · intro h
    have fixed := (LinearCongruence.witness_iff RelationEnv.empty (LinearCongruence.profile original)
      (LinearCongruence.enabled_iff.mp original).2).mpr h
    have inside := ((guest_witness_iff rows.symm w).mp fixed).2
    rw [tagged] at inside
    contradiction
  · have outer : (match w with | .rule i _ _ => some i | _ => none) = some 1 := by decide +kernel
    cases hw : w <;> rw [hw] at outer <;> try contradiction
    case rule i b children =>
      obtain rfl : i = 1 := Option.some.inj outer
      exact ⟨1,b,children,rfl,by decide +kernel⟩

#print axioms public_contraction
#print axioms injected_control

/-- Public requests distinguish the recursive guest port and outer evaluation strategy.
The declared value Leaf returns immediately at the latter port. -/
private def observations : Option (Bool × Bool × Bool × List PrefixVerdicts.Verdict) := do
  let out ← installed.toOption
  let actual := out.entry.language.eraseBinderMetadata
  let sort := TypeExpr.base "Term"
  let port := atSort out sort
  let run := fun start goal => port.reach RelationEnv.empty [] start goal 50 5
  let outer := fun term => EvaluationMachineLowering.load out.code.layout "Term" term
  return (out.installed.backend == .uniform && actual == target,check names guest actual,Uniform.CompiledGSLT.sortChecks out.entry.signatures actual sort,
    [run (twice leaf) (twice okTerm),run (twice leaf) okTerm,run leaf okTerm,
     out.target.reach RelationEnv.empty [] (outer leaf) (outer okTerm) 50 5,
     out.target.reach RelationEnv.empty [] (outer (twice leaf)) (outer (twice okTerm)) 60 5])

#guard observations == some (true,true,true,[.yes,.no,.yes,.no,.yes])

end Mettapedia.GSLT.Compilation.RecursiveGuestLowering.Isolation.Controls
