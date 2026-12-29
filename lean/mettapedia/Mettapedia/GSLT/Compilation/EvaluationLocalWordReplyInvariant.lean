module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordTypedTransfers
import all Mettapedia.GSLT.Compilation.EvaluationLocalWordTypedTransfers
import Std.Data.String.ToNat
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Control.Basic
import all Init.Data.Option.Basic
import all Init.Data.Option.Lemmas
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.ByteArray.Basic
import all Init.Data.BitVec.Basic
import all Mathlib.Data.Finset.Defs
import all Mathlib.Data.Multiset.Defs

/-! # Every reachable native beta reply preserves the physical object type

The induction follows simultaneous firings in the full program. Helper
transfers preserve conditional register types. Other instructions can
issue demands and can restore saved controller rows. No isolation between
different requests in the store is required.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.WireTypes
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax
open Frames (substitute substitute_form)
open Publication (form Supported Cmd)
open SetExecution (rounds Firing consequence)
open Payload (publicObject)
open Guest.Readback (helper)

private def controller : Atom → Bool
  | .expression (.symbol h :: xs) => if h = "transform" then
      match xs with | .symbol id :: _ => id.startsWith "words." | _ => false
    else true
  | _ => false

private theorem fixed_controller {a} (ok : controller a = true) (σ : String → Atom) : helper (substitute σ a) = false := by
  unfold controller at ok; split at ok <;> try contradiction
  rename_i h xs
  change helper (substitute σ (form h xs)) = false
  rw [substitute_form]
  split at ok
  · rename_i eq; subst h; split at ok <;> try contradiction
    simp [form,helper,ok]
  · rename_i neq
    cases xs with
    | nil => simp [form,helper]
    | cons hd tail =>
      change helper (.expression (.symbol h :: substitute σ hd :: tail.map (substitute σ))) = false
      cases substitute σ hd <;> simp [helper,neq]

private theorem label_prefix (a : PortRules.Action) (i j : Nat) : (a.label i j).startsWith "words." := by
  cases a <;> simp [PortRules.Action.label]

private theorem before_helpers {p : Program} {n guest code r} (compiled : Frames.completeProgram p n = some code)
    (library : Guest.Wire.rules n = some guest) (inside : r ∈ code) : r ∈ guest ∨ controller r = true := by
  obtain rfl : [Protocol.betaFact n] ++ Inventory.expectedPlans p ++ Frames.expected p ++ Protocol.rules ++ [Protocol.tryRule n] ++ guest = code := by
    simpa [Frames.completeProgram,library] using compiled
  simp only [List.mem_append,List.mem_singleton] at inside
  rcases inside with (((((rfl | plan) | port) | admin) | rfl) | last)
  · exact .inr rfl
  · obtain ⟨entry,_,inside⟩ := List.mem_flatMap.mp plan
    obtain ⟨pair,_,rfl⟩ := List.mem_map.mp inside
    exact .inr rfl
  · obtain ⟨⟨g,i⟩,_,ops⟩ := List.mem_flatMap.mp port
    obtain ⟨j,_,actions⟩ := List.mem_flatMap.mp ops
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp actions
    exact .inr (label_prefix a i j.val)
  · exact .inr (List.all_eq_true.mp (show Protocol.rules.all controller = true by decide_cbv) r admin)
  · exact .inr (by change "words.try".startsWith "words." = true; decide_cbv)
  · exact .inl last

theorem rounds_safe {mode text} (image : Frames.CheckedReading mode text) (seed : Finset Atom)
    (licensed : ∀ a ∈ seed, Supported (seed : Set Atom) a)
    (initial : ∀ a ∈ seed, Safe (SestoftAgreement.names image.functionLast) a) (k : Nat) :
    ∀ a ∈ rounds (consequence (code := image.installed.rows)) seed k, Safe (SestoftAgreement.names image.functionLast) a := by
  let n := SestoftAgreement.names image.functionLast
  obtain ⟨guest,library,typed⟩ := (Option.any_eq_true ..).mp (scope_checks image.functionLast)
  obtain ⟨code,compiled,_⟩ := (Frames.checkComplete_iff ..).mp image.installed.complete
  induction k with
  | zero => exact initial
  | succ k ih =>
    let prior := rounds (consequence (code := image.installed.rows)) seed k
    have clean : ∀ a ∈ prior, Supported prior a := by
      cases k with
      | zero => exact licensed
      | succ j =>
        exact fun a h => Publication.supported_mono (fun _ held => Or.inl held) (Publication.next_supported image.installed.publication seed licensed j a h)
    rintro a (old | ⟨f,ready,made⟩)
    · exact ih a old
    obtain rfl : a = f.made := Finset.mem_singleton.mp made
    cases source : helper f.command with
    | false => exact safe_of_requests (fun _ => RawHelper.only_demand image.installed prior clean f ready source)
    | true =>
      obtain ⟨template,inside,σ,instance_⟩ := (image.installed.instances compiled f.command).mp f.present
      rcases before_helpers compiled library inside with helperRule | control
      · have checked := List.all_eq_true.mp typed _ helperRule
        unfold checkRule at checked
        split at checked <;> try contradiction
        rename_i id xs y parsed
        have instr := f.instruction
        rw [←instance_,Publication.parsed parsed] at instr
        obtain ⟨ins,out⟩ := Publication.ground_ports (.transfer id xs y) σ instr
        rw [out]
        apply transfer_preserves checked σ
        intro x mem
        apply ih _ (ready ?_)
        change substitute σ x ∈ f.reads.toFinset
        rw [ins]
        exact List.mem_toFinset.mpr (List.mem_map_of_mem mem)
      · have absent := fixed_controller control σ
        rw [instance_,source] at absent
        contradiction

/-- A public subject can be mixed with other initial requests, including
malformed ones. Whenever its reply occurs, its payload is exact. -/
theorem reply_from_requests {mode text} (image : Frames.CheckedReading mode text) (seed : Finset Atom)
    (licensed : ∀ a ∈ seed, Supported (seed : Set Atom) a)
    (requests : RawHelper.RequestSeeds (SestoftAgreement.names image.functionLast) seed)
    (t : Pattern) (value : Atom) (round : Nat)
    (seen : RootExecution.answer (publicObject t) value ∈ rounds (consequence (code := image.installed.rows)) seed round) :
    ∃ w v, (w,v) ∈ image.source.program.interface.roots t ∧ value = publicObject v := by
  have safe := rounds_safe image seed licensed (fun a h => safe_of_requests (requests a h)) round _ seen
  have answerType : Fits .obj value := by
    have implication := safe (Contract.mk [(.obj,publicObject t)] [(.obj,value)]) (by rfl)
    apply implication _ _ List.mem_cons_self
    intro a mem; obtain rfl := List.mem_singleton.mp mem
    exact object t.eraseBinderMetadata
  obtain ⟨obj,repr⟩ := (show ∃ u : Pattern, Payload.raw u = value from represented answerType)
  subst value
  obtain ⟨w,v,atRoot,same⟩ := RawHelper.projected_reply image seed licensed requests t _ round seen
  change RawHelper.project (Payload.raw obj) = _ at same
  rw [RawHelper.project_raw] at same
  exact ⟨w,v,atRoot,congrArg Payload.raw (RootRewritesOnTheStep.encode_injective same)⟩

/-- An arbitrary physical output on a canonical input equals the physical
encoding of a genuine source reduct. -/
theorem reachable_reply {mode text} (image : Frames.CheckedReading mode text) (loaded t : Pattern)
    (budget round : Nat) (value : Atom) :
    let start := form "w-eval" [PortRules.str mode.key,publicObject loaded,.symbol "halt",Payload.nat budget,.symbol "nil"]
    RootExecution.answer (publicObject t) value ∈ rounds (consequence (code := image.installed.rows)) {start} round →
      ∃ w v, (w,v) ∈ image.source.program.interface.roots t ∧ value = publicObject v := by
  intro start seen
  have lic : ∀ a ∈ ({start} : Finset Atom), Supported (↑({start} : Finset Atom) : Set Atom) a := by
    intro a h; obtain rfl := Finset.mem_singleton.mp h; trivial
  apply reply_from_requests image {start} lic _ t value round seen
  intro a mem v found; obtain rfl := Finset.mem_singleton.mp mem
  simp [start,RawHelper.row,form,Guest.Readback.portKind,show "w-eval".splitOn "/" = ["w-eval"] by decide_cbv] at found

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.WireTypes
