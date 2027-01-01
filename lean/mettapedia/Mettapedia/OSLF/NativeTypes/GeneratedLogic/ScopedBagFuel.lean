module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ScopedBagTransfer
public import Mettapedia.GSLT.Compilation.Correctness.ScopedDecisions

/-!
# A sufficient premise budget for local reactions

One round handles a row of direct relation tests. A restriction
congruence consumes another round for the recursive call on its open
body. The budget counts leading calls, independently of the size and
binder depth of a captured continuation in a reaction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.ScopedBags.Fuel

open Mettapedia.OSLF.MeTTaIL
open Syntax Match MatchSpec
open ReferenceStep hiding enough
open Engine (RelationEnv)
open Mettapedia.GSLT.Compilation
open Correctness.ScopedSearch
open ScopedPremiseCorrespondence

def layers : Pattern → ℕ
  | .apply _ [.lambda _ body] => layers body + 1
  | _ => 0

def localTest : Premise → Bool
  | .relationQuery .. | .freshness .. => true
  | _ => false

variable {size : ℕ} {image : ScopedPremiseCorrespondence.ToTransform.Image size}
    {hints : List Pattern} {n : ℕ} {r : RewriteRule} {s : Pattern} {bs : Bindings}
    {p : ScopedStepPremise} {x y label : String}

private theorem supplied (v : Response) (current : Bindings)
    (got : v ∈ levelWith image (fun _ x => [x]) hints (n+1)
      (.inr (.inr (.supply current [])))) : v = .inr current := by
  simp only [levelWith,advance,List.mem_map,List.mem_eraseDups,List.mem_filterMap] at got
  obtain ⟨_,⟨_,_,assigned⟩,rfl⟩ := got
  simp [ScopedPremiseCorrespondence.assign?,Inputs.additions,mergeBindings] at assigned
  cases assigned
  rfl

abbrev ready (image : ScopedPremiseCorrespondence.ToTransform.Image size) (hints : List Pattern)
    (n : ℕ) :=
  finished (levelWith image (fun _ x => [x]) hints (n+1))
    (enough image (fun x => [x]) hints (n+1))

private theorem local_done (frame : Frame) (current : Bindings) (ps : List Premise)
    (next : List Witness → Bindings → Continuation)
    (last : ∀ ws final, ready image hints n (next ws final))
    (localOnly : ps.all localTest) :
    ready image hints n (RequestInputs.readPorts .schematic frame ps current next) := by
  induction ps generalizing frame current next with
  | nil => exact last _ _
  | cons a ps ih =>
    obtain ⟨test,tail⟩ := Bool.and_eq_true_iff.mp localOnly
    have later (w : Witness) (middle : Bindings) :=
      ih (Inputs.schematic.next frame) middle (fun ws => next (w::ws)) (fun _ _ => last _ _) tail
    cases a <;> try contradiction
    · simp only [RequestInputs.readPorts,RequestInputs.readPort,ScopedPremiseCorrespondence.readCall,ScopedPremiseCorrespondence.inspect,
        ready,finished,enough,Bool.true_and,List.all_eq_true]
      rintro (_|result) _
      · rfl
      · exact later _ _
    · simp only [RequestInputs.readPorts,RequestInputs.readPort,ScopedPremiseCorrespondence.readCall,ready,finished,enough,Bool.true_and,List.all_eq_true]
      rintro ((result|result)|_) _
      · rfl
      · exact later _ _
      · rfl

private theorem answered (known : Bindings) (output : Correctness.ScopedPatterns.Matcher)
    (reply : ScopedPremiseCorrespondence.Answer) (next : Witness → Bindings → Continuation)
    (last : ∀ w final, ready image hints n (next w final)) :
    ready image hints n (ScopedPremiseCorrespondence.onReply known output reply next) := by
  simp only [ScopedPremiseCorrespondence.onReply,ScopedPremiseCorrespondence.inspect,
    ready,finished,enough,Bool.true_and,List.all_eq_true]
  rintro (_|matched) _
  · rfl
  · dsimp only
    split
    · exact last _ _
    · rfl

private theorem child_done (d : Delegates r label x y p) (next : Witness → Bindings → Continuation)
    (last : ∀ w final, ready image hints n (next w final))
    (child : enough image (fun x => [x]) hints n (.inl s)) :
    ready image hints n
      (RequestInputs.readPort .schematic (Inputs.schematic.start r) [(x,s)] (.scopedStep p) next) := by
  let f := Inputs.schematic.start r
  let depth := Inputs.schematic.level f (.scopedStep p)
  have no : Inputs.missing [(x,s)] p.source = [] := by
    simp [d.source,Inputs.missing,Pattern.freeFvarNames,Bindings.lookup]
  have send : Inputs.schematic.send f [(x,s)] depth p.source = some s := by
    have fact := (d.toInPlace.calls (s := s) (initial := [(x,s)]) (by simp) (by simp [d.separate]) [] s).1
    rw [Inputs.request?,Fixed.supplied no] at fact
    exact fact
  simp only [RequestInputs.readPort,RequestInputs.ask,stepEndpoints,RequestInputs.choose,no,
    ScopedPremiseCorrespondence.inspect,ready,finished,enough,List.isEmpty_nil,Bool.true_and,List.all_eq_true]
  intro v got
  rw [supplied v _ got]
  change ready image hints n (RequestInputs.send .schematic f depth p.source p.target [(x,s)] next)
  rw [RequestInputs.send,send]
  simp only [ready,finished,enough,Bool.and_eq_true,List.all_eq_true,List.mem_singleton]
  constructor
  · exact fun _ h => h.symm ▸ child
  · rintro ((reply|reply)|_) _
    · exact answered _ _ _ _ last
    · rfl
    · rfl

/-- Inverting a linear restriction pattern works even with an arbitrary
display label on the subject's binder. -/
theorem entered (d : Delegates r label x y p) (hit : bs ∈ Inputs.schematic.matchLeft r s) :
    ∃ binder body, s = .apply label [.lambda binder body] ∧ bs = [(x,body)] := by
  have one := LinearReading.term Frame.agrees (· == ·) identityReading [] 0 (scope label (.fvar x)) s
    (by simp [scope,Pattern.freeFvarNames,Pattern.freeFvarNamesList])
  rw [Fixed.at_capture d.left,d.lhs,show Inputs.schematic.equality = Frame.agrees from rfl,one.agree,
    matchPatternReading_identity,matchPattern_iff_matchRel] at hit
  cases hit with
  | apply args _ =>
    cases args with
    | cons h tail merged =>
      cases h with
      | lambda inner =>
        cases inner
        cases tail
        simp only [mergeBindings,List.foldlM_nil] at merged
        cases merged
        exact ⟨_,_,rfl,rfl⟩

def Supported (language : LanguageDef.Source) : Prop :=
  ∀ r ∈ language.rewrites, r.premises.all localTest = true ∨ ∃ label, under r label = true

/-- At every higher premise fuel the search covers every witness. -/
theorem sufficient (env : RelationEnv) {language : LanguageDef.Source} (supported : Supported language)
    (fuel : ℕ) {s : Pattern} (strict : layers s < fuel) (hints : List Pattern := []) :
    completeAt env language fuel s hints = true := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
    rw [completeAt,show 2 * (fuel + 1) = 2 * fuel + 1 + 1 by omega,enough,List.all_eq_true]
    intro i _
    let r := language.rewrites.get i
    dsimp only
    rw [RequestInputs.rule_at,List.all_eq_true]
    intro bs hit
    change bs ∈ Correctness.ScopedPatterns.run (Correctness.ScopedPatterns.entry .schematic r) s at hit
    rw [Correctness.ScopedPatterns.entry_exact] at hit
    rw [RequestInputs.start,RequestInputs.enter]
    let finish := fun (ws : List Witness) (final : Bindings) =>
      match ruleReduct? r final .schematic with
      | none => (Hosting.Premises.CallReturn.Body.refuse : Continuation)
      | some t => .yield (answer (.rule i.val bs ws,t))
    let source := RequestInputs.translate .schematic env language
    have last : ∀ ws final, ready source hints (2*fuel) (finish ws final) = true := by
      intro ws final
      unfold finish
      split <;> rfl
    change ready source hints (2*fuel)
      (RequestInputs.readPorts .schematic (Inputs.schematic.start r) r.premises bs finish) = true
    rcases supported r (List.get_mem ..) with localOnly | ⟨label,driver⟩
    · exact local_done _ _ _ _ last localOnly
    · obtain ⟨x,y,p,d⟩ := under_checked driver
      obtain ⟨binder,t,rfl,rfl⟩ := entered d hit
      rw [layers] at strict
      rw [d.single,RequestInputs.readPorts]
      apply child_done d
      · exact fun _ final => last _ final
      · exact ih (s := t) (by omega)

theorem local_bags {language : LanguageDef.Source} {carrier : GrammarRule} {unit binder name : String}
    (profile : Profile language carrier unit binder name) : Supported language := by
  intro r member
  rcases profile.rows r member with act | driver
  · obtain ⟨_,_,_,row⟩ := action_checked act
    exact .inl (by rw [row.noPremises]; rfl)
  · exact .inr ⟨_,driver⟩

/-- In particular, relation-only rules need one round for a bare
application with a nonbinding head. -/
theorem relations {language : LanguageDef.Source} (rows : ∀ r ∈ language.rewrites, r.premises.all localTest = true) :
    Supported language := fun _ h => .inl (rows _ h)

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.ScopedBags.Fuel
