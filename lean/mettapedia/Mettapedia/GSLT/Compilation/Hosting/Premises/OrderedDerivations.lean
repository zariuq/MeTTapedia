module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.LeastModel
public import Mettapedia.TypeTheory.IndexedPolynomial

/-!
# Ordered inference and call traces

A rule witness determines an ordered list of premises and a rule site. Its
indexed derivation keeps the witness and has a recursive child at each premise
position. The corresponding call walk preserves the site and the order of the
child computations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn

open Mettapedia.TypeTheory (IndexedPolynomial)

universe u v
variable {Request Value RuleId : Type u}

section RequestBodies

variable [DecidableEq Value]

def requestBody (premises : List (Request × Value)) (result : Value) :
    Body Request Value (PEmpty.{u+1}) :=
  require (.yield result) (premises.map (fun (q, v) => .reply q v))

theorem withoutFresh_requestBody (premises : List (Request × Value)) (result : Value) :
    withoutFresh (requestBody premises result) = requestBody premises result := by
  induction premises with
  | nil => rfl
  | cons claim rest ih =>
    rcases claim with ⟨q, v⟩
    simp only [requestBody, List.map_cons, require, requireOne, withoutFresh] at ih ⊢
    congr
    funext found
    split <;> simp [withoutFresh, ih]

theorem requestBody_holds (premises : List (Request × Value)) (result value : Value)
    (answers : Answers Request Value) :
    (requestBody premises result).holdsIn PEmpty.elim answers value ↔
      (∀ claim ∈ premises, answers claim.1 claim.2) ∧ result = value := by
  rw [requestBody, require_holds]
  simp only [List.forall_mem_map, Premise.holdsIn, Body.holdsIn]

end RequestBodies

/-- The nonrecursive witness of an inference supplies its ordered premises
and the site it selects. Witness data may be richer than the site label. -/
structure OrderedRuleSystem (Request Value RuleId : Type u) where
  Rule : Request × Value → Type v
  premises : ∀ {answer}, Rule answer → List (Request × Value)
  site : ∀ {answer}, Rule answer → RuleId

namespace OrderedRuleSystem

variable (system : OrderedRuleSystem.{u, v} Request Value RuleId)

def signature : IndexedPolynomial.{0, u, v, 0} Unit (fun _ => Request × Value) where
  Shape _ answer := system.Rule answer
  Position rule := Fin (system.premises rule).length
  next rule position := (system.premises rule)[position]

abbrev Derivation (q : Request) (v : Value) := system.signature.Fix () (q, v)

/-- Interpret an inference by asking for its premises in order. -/
def calls [DecidableEq Value] : Program Request Value (PEmpty.{u+1}) RuleId where
  entry q site body := ∃ (value : Value) (rule : system.Rule (q, value)),
    system.site rule = site ∧ body = requestBody (system.premises rule) value
  holds := PEmpty.elim

abbrev Trace (Request Value RuleId : Type u) :=
  List (Event Request Value (PEmpty.{u+1}) RuleId)

def premiseTrace {RuleId : Type u} (premises : List (Request × Value))
    (logs : Fin premises.length → Trace Request Value RuleId) (result : Value) :
    Trace Request Value RuleId :=
  (List.ofFn fun i => .push premises[i].1 :: logs i ++ [.pop premises[i].2]).flatten ++ [.yield result]

theorem premiseTrace_cons {RuleId : Type u} (premise : Request × Value)
    (rest : List (Request × Value)) (logs : Fin (premise :: rest).length → Trace Request Value RuleId)
    (result : Value) :
    premiseTrace (premise :: rest) logs result =
      .push premise.1 :: logs 0 ++ .pop premise.2 :: premiseTrace rest (fun i => logs i.succ) result := by
  simp [premiseTrace, List.ofFn_succ, List.append_assoc]

section Evaluation

variable [DecidableEq Value]

private theorem evaluation_requestBody {R : Type u}
    (machine : Program Request Value (PEmpty.{u+1}) R)
    (premises : List (Request × Value)) (result : Value)
    (logs : Fin premises.length → Trace Request Value R)
    (children : ∀ i : Fin premises.length,
      Evaluation machine (.call premises[i].1) premises[i].2 (logs i)) :
    Evaluation machine (.run (requestBody premises result)) result (premiseTrace premises logs result) := by
  induction premises with
  | nil => exact .yield _
  | cons premise rest ih =>
    rw [premiseTrace_cons]
    have first := children 0
    have later := ih (fun i => logs i.succ) (fun i => children i.succ)
    exact .invoke first (by simpa [requestBody, require, requireOne] using later)

/-- Read the ordered call trace of a derivation. -/
noncomputable def Derivation.trace {q : Request} {value : Value}
    (proof : system.Derivation q value) : Trace Request Value RuleId :=
  IndexedPolynomial.Fix.fold system.signature (fun _ answer ⟨rule, children⟩ =>
    Event.enter (system.site rule) :: premiseTrace (system.premises rule) children answer.2) () (q, value) proof

theorem Derivation.evaluation {q : Request} {value : Value}
    (proof : system.Derivation q value) :
    Evaluation system.calls (.call q) value (Derivation.trace system proof) := by
  have sound (j : Request × Value) (d : system.signature.Fix () j) :
      Evaluation system.calls (.call j.1) j.2 (Derivation.trace system (q := j.1) (value := j.2) d) := by
    refine IndexedPolynomial.Fix.eliminate system.signature
      (fun _ j proof => Evaluation system.calls (.call j.1) j.2
        (Derivation.trace system (q := j.1) (value := j.2) proof)) ?_ () j d
    intro _ j rule children ih
    change Evaluation system.calls (.call j.1) j.2
      (.enter (system.site rule) :: premiseTrace (system.premises rule) (fun i =>
        Derivation.trace system (children i)) j.2)
    exact .enter ⟨j.2, rule, rfl, rfl⟩ (evaluation_requestBody system.calls (system.premises rule) j.2 _ ih)
  exact sound (q, value) proof

private def Readback (value : Value) (path : Trace Request Value RuleId) :
    Control Request Value (PEmpty.{u+1}) → Prop
  | .call request =>
      ∃ proof : system.Derivation request value, Derivation.trace system proof = path
  | .run body =>
      ∀ (premises : List (Request × Value)) (result : Value), body = requestBody premises result →
        value = result ∧ ∃ children : ∀ i : Fin premises.length,
          system.Derivation premises[i].1 premises[i].2,
          premiseTrace premises (fun i => Derivation.trace system (children i)) result = path
  | .returned result => value = result ∧ path = []

private theorem evaluation_readback {focus : Control Request Value (PEmpty.{u+1})}
    {value : Value} {path : Trace Request Value RuleId}
    (run : Evaluation system.calls focus value path) : Readback system value path focus := by
  induction run with
  | @enter request rule body value path entered _ ih =>
    obtain ⟨result, witness, rfl, rfl⟩ := entered
    obtain ⟨rfl, proof, same⟩ := ih _ _ rfl
    refine ⟨.roll witness proof, ?_⟩
    change Event.enter (system.site witness) ::
        premiseTrace (system.premises witness) (fun i => Derivation.trace system (proof i)) value = _
    rw [same]
  | @check guard _ _ _ _ _ _ => exact guard.elim
  | @invoke request resume reply value first rest _ later ihFirst ihLater =>
    intro premises result body
    cases premises with
    | nil => cases body
    | cons premise remaining =>
      rcases premise with ⟨wanted, expected⟩
      change Body.invoke request resume =
        Body.invoke wanted (fun got => if got = expected then requestBody remaining result else .refuse) at body
      injection body with sameRequest sameResume
      subst wanted
      by_cases agrees : reply = expected
      · subst expected
        obtain ⟨child, before⟩ := ihFirst
        have resumed : resume reply = requestBody remaining result := by simp [sameResume]
        obtain ⟨rfl, children, after⟩ := ihLater _ _ resumed
        refine ⟨rfl, Fin.cases child children, ?_⟩
        rw [premiseTrace_cons]
        change Event.push request :: Derivation.trace system child ++ Event.pop reply ::
          premiseTrace remaining (fun i => Derivation.trace system (children i)) value = _
        rw [before, after]
      · have stuck : Evaluation system.calls (.run .refuse) value rest := by
          simpa only [sameResume, agrees, ite_false] using later
        cases stuck
  | fresh enabled _ _ _ _ _ => cases enabled
  | yield output =>
    intro premises result body
    cases premises with
    | nil =>
      obtain rfl : output = result := Body.yield.inj body
      exact ⟨rfl, fun i => Fin.elim0 i, rfl⟩
    | cons premise remaining =>
      cases premise
      cases body
  | returned => exact ⟨rfl, rfl⟩

/-- A completed walk projects an ordered derivation with the same rule sites. -/
theorem walk_iff_derivation_trace (q : Request) (value : Value) (path : Trace Request Value RuleId) :
    Walk system.calls ⟨.call q, []⟩ path ⟨.returned value, []⟩ ↔
      ∃ proof : system.Derivation q value, Derivation.trace system proof = path := by
  constructor
  · intro walked
    exact evaluation_readback system ((walk_iff _).mp walked)
  · rintro ⟨proof, rfl⟩
    exact (walk_iff _).mpr (Derivation.evaluation system proof)

theorem nonempty_derivation_iff_leastModel (q : Request) (value : Value) :
    Nonempty (system.Derivation q value) ↔ system.calls.leastModel q value := by
  rw [Program.leastModel_iff_derivable, Program.derivable]
  constructor
  · rintro ⟨proof⟩
    exact ⟨_, Derivation.evaluation system proof⟩
  · rintro ⟨path, evaluated⟩
    obtain ⟨proof, _⟩ := evaluation_readback system evaluated
    exact ⟨proof⟩

end Evaluation

end OrderedRuleSystem

#print axioms OrderedRuleSystem.walk_iff_derivation_trace

end Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn
