module

public import Mettapedia.GSLT.Compilation.Correctness.Extensions
public import Mettapedia.GSLT.Dynamics.IndexedEventValuation

/-!
# What a choice of calls preserves

A fixed predicate can prune Transform calls. The remaining system has
the same answers exactly when they are closed under every
source inference. This permits dropping redundant alternatives. To
recover the ordered traces too, it suffices to retain one call at each
observable site, result and ordered list of premises.

A site can issue a tag on those fields. Withholding every tag for a
call has exactly the effect of removing that call. `account_iff` compares
one annotated execution with its source derivation under an independent
valuation of the recorded events.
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

/-- A declaration may emit several annotations or refuse an instance.
A tag can depend on the request, result, site and each ordered premise.
It cannot depend on private data discarded by the call observation. -/
abbrev Issuance (Q V Site Tag : Type) := Q × V → Site → List (Q × V) → Tag → Prop

variable {Tag : Type} (issue : Issuance Request Value G.Site Tag)

def annotate {Q V Site T : Type} (M : OrderedRuleSystem Q V Site)
    (send : Issuance Q V Site T) : OrderedRuleSystem Q V (Site × T) where
  Rule x := Σ r : M.Rule x, {t : T // send x (M.site r) (M.premises r) t}
  premises r := M.premises r.1
  site r := (M.site r.1, r.2.val)

/-- An issued label cannot license a call absent from the source. When
observing only answers, the sole extra requirement is the existence
of a permitted tag at each actual use. -/
theorem answers_annotated :
    (annotate (G.firings label) issue).calls.leastModel =
      answers G label (fun {q v} c => ∃ t, issue (q,v) c.site c.choice.premises t) := by
  apply congrArg OrderHom.lfp
  ext A q v
  rw [one_inference, one_inference]
  constructor
  · rintro ⟨⟨c, note⟩, ready⟩
    exact ⟨⟨c, note.val, note.property⟩, ready⟩
  · rintro ⟨⟨c, permitted⟩, ready⟩
    obtain ⟨t, yes⟩ := permitted
    exact ⟨⟨c, t, yes⟩, ready⟩

/-- The compiler and its source expose the same choices of site,
annotation, result and ordered requests. -/
theorem annotate_calls_eq :
    (annotate (G.firings label) issue).calls = (annotate (G.inferences label) issue).calls := by
  change Program.mk _ _ _ = Program.mk _ _ _
  congr 1
  funext q s b
  apply propext
  constructor
  · rintro ⟨v, ⟨c,t,ok⟩, rfl, rfl⟩
    obtain ⟨r, site, ps⟩ := Presentation.instance_of_call c
    change issue (q,v) c.site c.choice.premises t at ok
    exact ⟨v, ⟨r,t, by change issue (q,v) r.site r.premises t; rwa [ps, site]⟩,
      Prod.ext site rfl, congrArg (fun l => requestBody l v) ps.symm⟩
  · rintro ⟨v, ⟨r,t,ok⟩, rfl, rfl⟩
    obtain ⟨c, site, ps⟩ := Presentation.call_of_instance r
    change issue (q,v) r.site r.premises t at ok
    exact ⟨v, ⟨c,t, by change issue (q,v) c.site c.choice.premises t; rwa [ps, site]⟩,
      Prod.ext site rfl, congrArg (fun l => requestBody l v) ps.symm⟩

/-- Providing at least one tag per source instance preserves all answers. -/
theorem annotate_total
    (total : ∀ q v (r : G.Instance label q v), ∃ t, issue (q,v) r.site r.premises t) :
    (annotate (G.firings label) issue).calls.leastModel = (G.inferences label).calls.leastModel := by
  rw [answers_annotated]
  apply answers_of_replacements
  intro q v r
  obtain ⟨c,site,ps⟩ := Presentation.call_of_instance r
  refine ⟨c, ?_, ?_⟩
  · rw [ps,site]
    exact total q v r
  · rw [ps]
    exact fun _ mem => mem

open Mettapedia.GSLT.Dynamics.IndexedEventValuation (Valuation)
open Mettapedia.GSLT.Distinction.CausalGluing (TraceEquiv)

/-- Each successful annotated run has the same source history and
conversely. In a separate, concurrent observation of that history,
exchanging declared independent events preserves an account
to the extent licensed by its local partial products. The reordered
events need not themselves form a sequential call-stack execution. -/
theorem account_iff (q : Request) (v : Value)
    (price : Valuation (Event Request Value PEmpty (G.Site × Tag)))
    (apart : Event Request Value PEmpty (G.Site × Tag) → Event Request Value PEmpty (G.Site × Tag) → Prop)
    (law : ∀ e f, apart e f → price.combine? e f = price.combine? f e)
    {path view : OrderedRuleSystem.Trace Request Value (G.Site × Tag)}
    (same : TraceEquiv apart path view) (result : Option price.Grade) :
    (Walk (annotate (G.firings label) issue).calls ⟨.call q, []⟩ path ⟨.returned v, []⟩ ∧
      price.historyGrade view = result) ↔
      ∃ d : (annotate (G.inferences label) issue).Derivation q v,
        OrderedRuleSystem.Derivation.trace _ d = path ∧
        price.historyGrade (OrderedRuleSystem.Derivation.trace _ d) = result := by
  rw [annotate_calls_eq, OrderedRuleSystem.walk_iff_derivation_trace,
    ← price.historyGrade_traceEquiv apart law same]
  constructor
  · rintro ⟨⟨d,rfl⟩, h⟩
    exact ⟨d,rfl,h⟩
  · rintro ⟨d,rfl,h⟩
    exact ⟨⟨d,rfl⟩,h⟩

#print axioms answers_annotated
#print axioms annotate_calls_eq
#print axioms annotate_total
#print axioms account_iff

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

open Mettapedia.GSLT.Dynamics.IndexedEventValuation (additive chronological)

/-- The two sites answer the same question at different costs. -/
def price (site : Bool) : ℕ := if site then 5 else 2

def issue : Issuance Unit Unit Bool ℕ := fun _ site _ n => n = price site

abbrev Logged := Event Unit Unit PEmpty (Bool × ℕ)

def debit : Logged → ℕ
  | .enter (_,n) => n
  | _ => 0

def receipt (s : Bool) (n : ℕ) : List Logged := [.enter (s,n), .yield ()]

/-- Every issued price can run. A ticket carrying the other site's
price fails even though the site and the answer are both valid. -/
theorem billed_iff (s : Bool) (n : ℕ) :
    Walk (annotate (facts.firings ask) issue).calls
        ⟨.call (), []⟩ (receipt s n) ⟨.returned (), []⟩ ↔ n = price s := by
  erw [annotate_calls_eq facts ask issue, walk_iff]
  constructor
  · intro run
    cases run with
    | enter enabled _ =>
      obtain ⟨_,⟨r,t,ok⟩,site,_⟩ := enabled
      change (r.site,t) = (s,n) at site
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj site
      exact ok
  · rintro rfl
    exact .enter ⟨(),⟨fact s, price s, rfl⟩,rfl,rfl⟩ (.yield _)

/-- Exchanging the two complete call records preserves the amount
charged and changes the chronology. -/
theorem two_orders :
    let a := receipt false 2
    let b := receipt true 5
    let P := (annotate (facts.firings ask) issue).calls
    Walk P ⟨.call (), []⟩ a ⟨.returned (), []⟩ ∧ Walk P ⟨.call (), []⟩ b ⟨.returned (), []⟩ ∧
    ¬ Walk P ⟨.call (), []⟩ (receipt false 5) ⟨.returned (), []⟩ ∧
    (additive debit).historyGrade (a ++ b) = (additive debit).historyGrade (b ++ a) ∧
    (chronological id).historyGrade (a ++ b) ≠ (chronological id).historyGrade (b ++ a) := by
  refine ⟨(billed_iff _ _).mpr rfl, (billed_iff _ _).mpr rfl, ?_, ?_, ?_⟩
  · exact fun h => absurd ((billed_iff _ _).mp h) (by decide)
  · simp only [Mettapedia.GSLT.Dynamics.IndexedEventValuation.additive_historyGrade,
      List.map_append, List.sum_append, add_comm]
  · intro same
    have impossible := congrArg List.head? (Option.some.inj same)
    cases impossible

#print axioms two_orders

end Duplicate

end Mettapedia.GSLT.Compilation.Correctness.Extensions.CallPruning
