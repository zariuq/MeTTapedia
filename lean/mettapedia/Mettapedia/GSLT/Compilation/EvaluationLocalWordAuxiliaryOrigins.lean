module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordControlFiniteness
import all Mettapedia.GSLT.Compilation.EvaluationLocalWordControlFiniteness
public import Mettapedia.GSLT.Compilation.EvaluationLocalWordPooledTables
import all Mettapedia.GSLT.Compilation.EvaluationLocalWordPooledTables
import all Init.Data.Repr
import all Init.Control.Basic
import all Init.Data.Option.Basic
import all Init.Data.Option.Lemmas
import all Init.Data.String.Basic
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
import all Mathlib.Data.Finset.Defs
import all Mathlib.Data.Multiset.Defs

/-! # Origins of all auxiliary rows in a public lambda run

An external beta request names the subject of an actual control read.
Every other writer either stays within the decoded table, restores a
saved control, or introduces a declaration. Thus a single finite pool
of reachable subjects suffices for all rounds together.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.AuxiliaryOrigins
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Publication (Cmd form isControl staticControl Supported)
open Frames (substitute substitute_form)
open SetExecution (rounds consequence)
open Readback (startRow)
open RawHelper (project row)

def subject : Atom → Option Atom
  | .expression [.symbol "w-contract",_,t,_,_,_] => some t
  | _ => none

private theorem subject_ground {a t} (ok : subject a = some t) (σ : String → Atom) :
    subject (substitute σ a) = some (substitute σ t) ∧ isControl (substitute σ a) = true := by
  unfold subject at ok; split at ok <;> try contradiction
  obtain rfl := Option.some.inj ok
  rw [show Atom.expression _ = form "w-contract" _ from rfl,substitute_form]
  exact ⟨rfl,rfl⟩

private def asks (c : Cmd) := match c.output with
  | .expression [.symbol "demand",.symbol "w-guest",t] => c.reads.any fun a => subject a == some t
  | _ => false

private def eligible (c : Cmd) := isControl c.output ||
  DataOrigin.reserved c.output || Publication.continuation c.reads c.output || asks c

private def checked (a : Atom) := (Publication.parse a).any eligible || Guest.Readback.helper a

set_option cbv.maxSteps 3000000 in
set_option maxHeartbeats 1500000 in
private theorem library (s : Bool) : (Guest.Wire.rules (SestoftAgreement.names s)).any (fun rs => rs.all Guest.Readback.helper) = true := by
  cases s <;> decide_cbv

private theorem emitted {p : Program} {s : Bool} {code r} (built : Frames.completeProgram p (SestoftAgreement.names s) = some code)
    (member : r ∈ code) : checked r = true := by
  obtain ⟨guest,found,ok⟩ := (Option.any_eq_true ..).mp (library s)
  obtain rfl := Option.some.inj (by simpa only [Frames.completeProgram,found,bind,Option.bind,pure] using built)
  simp only [List.mem_append,List.mem_singleton] at member
  rcases member with (((((rfl | plan) | port) | admin) | rfl) | last)
  · rfl
  · obtain ⟨⟨m,c⟩,_,list⟩ := List.mem_flatMap.mp plan
    obtain ⟨⟨h,items⟩,_,rfl⟩ := List.mem_map.mp list; rfl
  · obtain ⟨⟨g,i⟩,_,ops⟩ := List.mem_flatMap.mp port
    obtain ⟨j,_,actions⟩ := List.mem_flatMap.mp ops
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp actions
    cases a <;> rfl
  · exact List.all_eq_true.mp (show Protocol.rules.all checked = true by decide_cbv) _ admin
  · cases s <;> rfl
  · simp [checked,List.all_eq_true.mp ok _ last]

private theorem ctrl_static {a} (ok : isControl a = true) : staticControl a = some true := by
  cases h : staticControl a with
  | none => simp [isControl,h] at ok
  | some b => simpa [isControl,h] using ok

private theorem reserved_ground (σ : String → Atom) {a} (ok : DataOrigin.reserved a = true) :
    DataOrigin.reserved (substitute σ a) = true := by
  unfold DataOrigin.reserved at ok; split at ok <;> try contradiction
  change DataOrigin.reserved (substitute σ (form _ _)) = _
  rw [substitute_form]; exact ok

private theorem dynamic_ctrl {a} (ok : Publication.dynamic a = true) : isControl a = true := by
  unfold Publication.dynamic at ok; split at ok <;> try contradiction
  obtain rfl | rfl := (by simpa using ok : _ = _ ∨ _ = _) <;> rfl

private theorem ordinary_none (p : List Uniform.DemandTransformation.Clause) {a} (ordinary : isControl a = true ∨ DataOrigin.reserved a = true) : row p a = none := by
  have skipped (tag : String) (xs : List Atom) (a : tag ≠ "demand") (b : tag ≠ "answer")
      (one : tag.splitOn "/" = [tag]) : row p (form tag xs) = none := by
    simp [row,form,Guest.Readback.portKind,a,b,one]
  rcases ordinary with ctrl | decl
  · have eq := ctrl_static ctrl
    unfold staticControl at eq; split at eq <;> try contradiction
    have mem := List.contains_iff_mem.mp (Option.some.inj eq)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply skipped <;> decide_cbv
  · unfold DataOrigin.reserved at decl; split at decl <;> try contradiction
    obtain rfl | rfl := (by simpa using decl : _ = _ ∨ _ = _) <;> apply skipped <;> decide_cbv

variable {mode : Control.Sestoft.Reading} {text : String}
def controls (image : Frames.CheckedReading mode text) (t : Pattern) (b : Nat) : Set Atom :=
  {a | isControl a = true ∧ ∃ j, a ∈ rounds (consequence (code := image.installed.rows)) {startRow mode.key t b} j}

def inputs (image : Frames.CheckedReading mode text) (t : Pattern) (b : Nat) : Set Expr :=
  (fun a => project ((subject a).getD (.symbol "nil"))) '' controls image t b

theorem finite_inputs {lib doc name image} (verified : Frames.verifyReading lib doc mode name text = .ok image)
    {t} (well : Control.Sestoft.Term image.functionLast t) (budget) : (inputs image t budget).Finite :=
  (Readback.finite_controls verified well budget).image _

theorem classified (image : Frames.CheckedReading mode text) (t : Pattern) (budget j : Nat) :
    ∀ a ∈ rounds (consequence (code := image.installed.rows)) {startRow mode.key t budget} j,
      isControl a = true ∨ DataOrigin.reserved a = true ∨
      ∃ v, row (Guest.program (SestoftAgreement.names image.functionLast)) a = some v ∧
        PooledTables.Packed (SestoftAgreement.names image.functionLast) (inputs image t budget) v := by
  let seed : Finset Atom := {startRow mode.key t budget}
  have valid : ∀ a ∈ seed, Supported (seed : Set Atom) a := by
    intro a h; obtain rfl := Finset.mem_singleton.mp h; trivial
  obtain ⟨code,built,_⟩ := (Frames.checkComplete_iff ..).mp image.installed.complete
  induction j with
  | zero =>
    intro a h; obtain rfl := Finset.mem_singleton.mp h; exact .inl rfl
  | succ j ih =>
    let prior := rounds (consequence (code := image.installed.rows)) seed j
    have clean : ∀ a ∈ prior, Supported prior a := by
      cases j with
      | zero => exact valid
      | succ k => exact fun a h => Publication.supported_mono (fun _ x => Or.inl x) (Publication.next_supported image.installed.publication seed valid k a h)
    rintro a (old | ⟨f,ready,made⟩)
    · exact ih a old
    obtain rfl := Finset.mem_singleton.mp made
    obtain ⟨r,listed,σ,eq⟩ := (image.installed.instances built f.command).mp f.present
    have choices := emitted built listed
    simp only [checked,Bool.or_eq_true] at choices
    rcases choices with licenses | helper
    swap
    · have h : Guest.Readback.helper (substitute σ r) = true := by
        unfold Guest.Readback.helper at helper; split at helper <;> try contradiction
        change Guest.Readback.helper (substitute σ (form "transform" _)) = true
        rw [substitute_form]
        simpa only [form,List.map_cons,Frames.substitute_symbol,Guest.Readback.helper] using helper
      obtain ⟨tab,parsed,_⟩ := SetExecution.checked_beta image
      obtain ⟨g,reads,writes⟩ := RawHelper.firing image.installed parsed f (eq ▸ h)
      have all (v) (mem : v ∈ g.read) : PooledTables.Packed (SestoftAgreement.names image.functionLast) (inputs image t budget) v := by
        obtain ⟨q,port,hit⟩ := RawHelper.source_of_mapM reads mem
        rcases ih q (ready (List.mem_toFinset.mpr port)) with qctrl | qdecl | ⟨u,found,belongs⟩
        · rw [ordinary_none _ (.inl qctrl)] at hit; contradiction
        · rw [ordinary_none _ (.inr qdecl)] at hit; contradiction
        · exact Option.some.inj (found.symm.trans hit) ▸ belongs
      obtain ⟨v,m,found⟩ := RawHelper.mapM_member writes (List.mem_singleton_self _)
      exact .inr (.inr ⟨v,found,PooledTables.preserves image.installed.substitution parsed g all _ m⟩)
    obtain ⟨c,parsed,ok⟩ := (Option.any_eq_true ..).mp licenses
    obtain rfl := Publication.parsed parsed
    have instr := eq.symm ▸ f.instruction
    obtain ⟨rs,out⟩ := Publication.ground_ports c σ instr
    have actual (a) (mem : a ∈ c.reads) : substitute σ a ∈ prior := ready (by
      change substitute σ a ∈ f.reads.toFinset; rw [rs]; exact List.mem_toFinset.mpr (List.mem_map_of_mem mem))
    simp only [eligible,Bool.or_eq_true] at ok
    rcases ok with ((ctrl | decl) | k) | ask
    · exact .inl (out ▸ (show isControl (substitute σ c.output) = true by
        simp [isControl,Threads.classify (ctrl_static ctrl) σ]))
    · exact .inr (.inl (out ▸ reserved_ground σ decl))
    · exact .inl (out ▸ dynamic_ctrl (Publication.continued σ (prior := prior) (fun a h => clean _ (actual a h)) k))
    · unfold asks at ask; split at ask <;> try contradiction
      rename_i x shape
      obtain ⟨pred,mem,pin⟩ := List.any_eq_true.mp ask
      obtain ⟨picked,ctrl⟩ := subject_ground (beq_iff_eq.mp pin) σ
      have inside : project (substitute σ x) ∈ inputs image t budget :=
        ⟨_,⟨ctrl,j,actual pred mem⟩,by simp [picked]⟩
      rw [out,shape,show Atom.expression _ = form "demand" _ from rfl,substitute_form]
      refine .inr (.inr ⟨_,?_,PooledTables.seeded inside⟩)
      simp [row,form,Guest.Readback.portKind,RawHelper.atKind,Guest.Readback.relationId,Guest.relation]

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.AuxiliaryOrigins
