module

public import Mettapedia.GSLT.Compilation.Correctness.Extensions

/-!
# What a choice of calls preserves

A fixed predicate can prune Transform calls. The remaining system has
the same answers exactly when they are closed under every
source inference. This permits dropping redundant alternatives. To
recover the ordered traces too, it suffices to retain one call at each
observable site, result and ordered list of premises.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.Extensions.CallPruning

open Mettapedia.OSLF.Binding (Signature Ctx)
open Mettapedia.OSLF.Binding.ContextualFamily (Judgment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Hosting.Premises.CallReturn

section

variable {S : Signature} {Head : Type} {arity : Head → List (Ctx S × S.Srt)}
  (G : Presentation arity) {B : Frame S} {Request Value : Type} [DecidableEq Value]
  (label : Request → Value → Judgment arity B)
  (keep : ∀ {q : Request} {v : Value}, G.Call label q v → Prop)

theorem one_inference {Site : Type} (system : OrderedRuleSystem Request Value Site)
    (A : Answers Request Value) (q : Request) (v : Value) :
    system.calls.consequence A q v ↔
      ∃ r : system.Rule (q,v), ∀ p ∈ system.premises r, A p.1 p.2 := by
  change (∃ site body,
      (∃ (result : Value) (r : system.Rule (q, result)),
        system.site r = site ∧ body = requestBody (system.premises r) result) ∧
      (withoutFresh body).holdsIn PEmpty.elim A v) ↔ _
  constructor
  · rintro ⟨_, _, ⟨result, r, _, rfl⟩, waited⟩
    rw [withoutFresh_requestBody, requestBody_holds] at waited
    obtain ⟨h, rfl⟩ := waited
    exact ⟨r,h⟩
  · rintro ⟨r,h⟩
    refine ⟨system.site r, _, ⟨v,r,rfl,rfl⟩, ?_⟩
    rw [withoutFresh_requestBody, requestBody_holds]
    exact ⟨h,rfl⟩

abbrev answers := (keptFirings G label keep).calls.leastModel

/-- The retained calls need only recover a conclusion when its premises
are actually answerable. Unreachable calls contribute no obligation. -/
theorem answers_iff :
    answers G label keep = (G.inferences label).calls.leastModel ↔
    ∀ q v (r : G.Instance label q v),
      (∀ p ∈ r.premises, answers G label keep p.1 p.2) → answers G label keep q v := by
  constructor
  · intro equality q v r
    rw [equality]
    intro h
    rw [← Program.consequence_leastModel, one_inference]
    exact ⟨r,h⟩
  · intro closed
    apply le_antisymm
    · rw [← G.leastModel_eq label]
      exact kept_le G label keep
    · apply Program.leastModel_le
      intro q v h
      obtain ⟨r, given⟩ := (one_inference _ _ _ _).mp h
      exact closed q v r given

/-- A replacement may have a different site and use any subset of the
available premises, even in a different order. -/
theorem answers_of_replacements
    (replace : ∀ q v (r : G.Instance label q v),
      ∃ c : G.Call label q v, keep c ∧ ∀ p ∈ c.choice.premises, p ∈ r.premises) :
    answers G label keep = (G.inferences label).calls.leastModel := by
  apply (answers_iff G label keep).mpr
  intro q v r h
  obtain ⟨c, selected, subset⟩ := replace q v r
  unfold answers
  rw [← Program.consequence_leastModel, one_inference]
  exact ⟨⟨c, selected⟩, fun p m => h p (subset p m)⟩

/-- An observation retaining the selected occurrence and the full list
of citations also remembers their order and any duplicates. -/
def Covers : Prop :=
  ∀ q v (r : G.Instance label q v), ∃ c : G.Call label q v,
    keep c ∧ c.site = r.site ∧ c.choice.premises = r.premises

theorem calls_eq (covers : Covers G label keep) :
    (keptFirings G label keep).calls = (G.inferences label).calls := by
  have entries : ∀ q site body,
      (keptFirings G label keep).calls.entry q site body ↔
      (G.inferences label).calls.entry q site body := by
    intro q site body
    constructor
    · rintro ⟨v, ⟨c,_⟩, rfl, rfl⟩
      rw [← G.calls_eq label]
      exact ⟨v,c,rfl,rfl⟩
    · rintro ⟨v,r,rfl,rfl⟩
      obtain ⟨c, selected, same, order⟩ := covers q v r
      exact ⟨v, ⟨c,selected⟩, same, congrArg (fun l => requestBody l v) order.symm⟩
  change Program.mk _ _ _ = Program.mk _ _ _
  congr 1
  funext q s b
  exact propext (entries q s b)

theorem traces_iff (covers : Covers G label keep) (q : Request) (v : Value)
    (path : OrderedRuleSystem.Trace Request Value G.Site) :
    (∃ d : (keptFirings G label keep).Derivation q v, OrderedRuleSystem.Derivation.trace _ d = path) ↔
      ∃ d : (G.inferences label).Derivation q v, OrderedRuleSystem.Derivation.trace _ d = path := by
  rw [← OrderedRuleSystem.walk_iff_derivation_trace, ← OrderedRuleSystem.walk_iff_derivation_trace,
    calls_eq G label keep covers]

end

namespace Duplicate

/-- Two occurrences of the same fact. -/
abbrev sig : Signature := ⟨Unit, fun _ => Empty, fun _ => []⟩
abbrev closed : Frame sig := ⟨Empty, Empty.elim⟩
abbrev arity : Unit → List (Ctx sig × sig.Srt) := fun _ => []
def ask (_ _ : Unit) : Judgment arity closed := ⟨(), [], .nil⟩
def facts : Presentation arity := ⟨Bool, fun _ => ⟨closed, [], ask () ()⟩⟩

def fact (k : Bool) : facts.Instance ask () () :=
  ⟨k, fun x => Empty.elim x, [], rfl, .nil⟩

def first {q v : Unit} (c : facts.Call ask q v) := c.site = false

theorem same_answers : answers facts ask first = (facts.inferences ask).calls.leastModel := by
  apply answers_of_replacements
  rintro ⟨⟩ ⟨⟩ r
  obtain ⟨c,site,h⟩ := Presentation.call_of_instance (fact false)
  exact ⟨c,site,fun p m => by rw [h] at m; cases m⟩

theorem lost_trace :
    let path : OrderedRuleSystem.Trace Unit Unit Bool := [.enter true, .yield ()]
    (∃ d : (facts.inferences ask).Derivation () (), OrderedRuleSystem.Derivation.trace _ d = path) ∧
    ¬ ∃ d : (keptFirings facts ask first).Derivation () (), OrderedRuleSystem.Derivation.trace _ d = path := by
  intro path
  constructor
  · exact ⟨.roll (fact true) (fun i => Fin.elim0 i), rfl⟩
  · rintro ⟨d,h⟩
    let system := keptFirings facts ask first
    rw [← Mettapedia.TypeTheory.IndexedPolynomial.Fix.rollExtension_out system.signature d] at h
    generalize Mettapedia.TypeTheory.IndexedPolynomial.Fix.out system.signature d = layer at h
    obtain ⟨⟨c, selected⟩, ds⟩ := layer
    have same := congrArg List.head? h
    change some (Event.enter (Request := Unit) (Value := Unit) (Test := PEmpty) c.site) =
      some (Event.enter true) at same
    rw [show c.site = false from selected] at same
    cases same

theorem loss_of_answer :
    (facts.inferences ask).calls.leastModel () () ∧ ¬ answers facts ask (fun _ => False) () () := by
  constructor
  · rw [← Program.consequence_leastModel, one_inference]
    exact ⟨fact true,fun _ m => nomatch m⟩
  · unfold answers
    rw [← Program.consequence_leastModel, one_inference]
    rintro ⟨⟨_,impossible⟩,_⟩
    exact impossible

end Duplicate

end Mettapedia.GSLT.Compilation.Correctness.Extensions.CallPruning
