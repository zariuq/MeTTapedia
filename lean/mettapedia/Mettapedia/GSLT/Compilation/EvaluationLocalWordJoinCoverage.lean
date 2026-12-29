module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordFiniteRounds
public import Mettapedia.GSLT.Compilation.EvaluationLocalWordDataOrigin
import all Init.Data.Repr

/-! # The finite ground solver covers every qualified physical template

A port transfer's input fixes its output by the frame-operation theorem.
Consequently every register in the transfer occurs in its reads. The
condition survives arbitrary template specialization, hence also the
exporter's register renamings.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.FiniteRounds
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (atomFreeVars isGroundAtom)
open Mettapedia.OSLF.MeTTaIL.Syntax (GrammarRule)
open Frames (substitute substitute_form)
open Publication (Cmd form)

private theorem checked_iff (c : Cmd) : covered c = true ↔ ∀ k ∈ atomFreeVars c.syntax, k ∈ atomFreeVars (.expression c.reads) := by
  simp [covered,List.all_eq_true]

private theorem sub_inj (a : Atom) (σ τ : String → Atom) (same : substitute σ a = substitute τ a) :
    ∀ k ∈ atomFreeVars a, σ k = τ k := by
  cases a with
  | var name => simpa [atomFreeVars] using same
  | symbol | grounded => simp [atomFreeVars]
  | expression xs =>
    rw [GroundJoin.sub_expr,GroundJoin.sub_expr] at same
    intro k h
    simp only [atomFreeVars,GroundJoin.listVars] at h
    obtain ⟨x,member,slot⟩ := List.mem_flatMap.mp h
    exact sub_inj x σ τ (List.map_inj_left.mp (Atom.expression.inj same) _ member) k slot
termination_by sizeOf a
decreasing_by subst_vars; have := List.sizeOf_lt_of_mem member; simp_wf; omega

theorem covered_of_determined (c : Cmd) (determines : ∀ σ τ : String → Atom,
    c.reads.map (substitute σ) = c.reads.map (substitute τ) → substitute σ c.syntax = substitute τ c.syntax) :
    covered c = true := by
  apply (checked_iff c).mpr
  intro k slot
  by_contra absent
  let σ : String → Atom := fun _ => .symbol "z"
  let τ : String → Atom := fun name => if name = k then .symbol "nil" else .symbol "z"
  have same := GroundJoin.sub_ext (.expression c.reads) σ τ (fun v mem => by
    have neq : v ≠ k := fun eq => absent (eq ▸ mem)
    simp [σ,τ,neq])
  rw [GroundJoin.sub_expr,GroundJoin.sub_expr] at same
  have wrong := sub_inj c.syntax σ τ (determines σ τ (Atom.expression.inj same)) k slot
  simp [σ,τ] at wrong

private theorem appendVars (σ : String → Atom) (a : Atom) :
    atomFreeVars (substitute σ a) = (atomFreeVars a).flatMap (atomFreeVars ∘ σ) := by
  cases a with
  | symbol | var | grounded => simp [atomFreeVars,substitute]
  | expression xs =>
    rw [GroundJoin.sub_expr]
    simp only [atomFreeVars,GroundJoin.listVars,List.flatMap_map,List.flatMap_assoc]
    apply congrArg List.flatten (List.map_congr_left ?_)
    intro x h; exact appendVars σ x
termination_by sizeOf a
decreasing_by subst_vars; have := List.sizeOf_lt_of_mem h; simp_wf; omega

private theorem specialize {r} (valid : (Publication.parse r).any covered = true) (σ : String → Atom) :
    (Publication.parse (substitute σ r)).any covered = true := by
  obtain ⟨c,parsed,licensed⟩ := (Option.any_eq_true ..).mp valid
  obtain rfl := Publication.parsed parsed
  have read := Publication.parse_substitute c σ
  rw [read,Option.any_some]
  apply (checked_iff _).mpr
  rw [←Publication.parsed read,Publication.instantiate_reads,←GroundJoin.sub_expr,appendVars,appendVars]
  intro k h
  obtain ⟨v,used,inside⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨v,(checked_iff c).mp licensed v used,inside⟩

private theorem static {c : Cmd} (ground : isGroundAtom c.syntax = true) : covered c = true :=
  covered_of_determined c (fun σ τ _ => (DataOrigin.grounded σ _ ground).trans (DataOrigin.grounded τ _ ground).symm)

private theorem port_safe (op : PortRules.Action) (g : GrammarRule) (ord : Nat) (i : Fin g.params.length) :
    (Publication.parse (PortRules.schema op g ord i)).any covered = true := by
  let io := PortRules.inputsOutputs op g i (PortRules.registers Atom.var)
  let c := Cmd.transfer (op.label ord i.val) [io.1] io.2
  change covered c = true
  apply covered_of_determined c
  intro σ τ same
  have input : substitute σ io.1 = substitute τ io.1 := by simpa [c,Cmd.reads] using same
  have step (θ : String → Atom) : PortRules.Operates g i op (substitute θ io.1) (substitute θ io.2) := by
    apply (PortRules.schema_iff op g ord i _ _).mp
    refine ⟨θ,?_⟩
    change substitute θ (form "transform" [.symbol _,form "read" [io.1],form "make" [io.2]]) = _
    simp only [substitute_form,List.map_cons,List.map_nil,Frames.substitute_symbol]; rfl
  have output := (input ▸ step σ : PortRules.Operates g i op (substitute τ io.1) (substitute σ io.2)).deterministic (step τ)
  simp only [c,Cmd.syntax,substitute_form,List.map_cons,List.map_nil,Frames.substitute_symbol,input,output]

private theorem generated {p : Program} {s : Bool} {code} (built : Frames.completeProgram p (SestoftAgreement.names s) = some code) :
    checked code = true := by
  have cert (s : Bool) : (Guest.Wire.rules (SestoftAgreement.names s)).any checked = true := by cases s <;> decide_cbv
  obtain ⟨guest,written,guestOK⟩ := (Option.any_eq_true ..).mp (cert s)
  obtain rfl := Option.some.inj (by simpa only [Frames.completeProgram,written,bind,Option.bind,pure] using built)
  apply List.all_eq_true.mpr
  intro r inside
  simp only [List.mem_append,List.mem_singleton] at inside
  rcases inside with (((((rfl | plan) | field) | fixed) | rfl) | last)
  · change covered (.beta [PortRules.str "App",PortRules.str "Lam"]) = true
    exact static (by simp [Cmd.syntax])
  · obtain ⟨⟨m,c⟩,_,plans⟩ := List.mem_flatMap.mp plan
    obtain ⟨⟨h,items⟩,_,rfl⟩ := List.mem_map.mp plans
    change covered (.plan [PortRules.str m,PortRules.str h,Sites.word m items]) = true
    exact static (by simp [Cmd.syntax])
  · obtain ⟨⟨g,i⟩,_,ops⟩ := List.mem_flatMap.mp field
    obtain ⟨j,_,actions⟩ := List.mem_flatMap.mp ops
    obtain ⟨op,_,rfl⟩ := List.mem_map.mp actions
    exact port_safe op g i j
  · exact List.all_eq_true.mp (show checked Protocol.rules = true by decide_cbv) r fixed
  · cases s <;> decide_cbv
  · exact List.all_eq_true.mp guestOK _ last

theorem checked_export {mode text} (image : Frames.CheckedReading mode text) : checked image.installed.rows = true := by
  obtain ⟨code,built,_⟩ := (Frames.checkComplete_iff ..).mp image.installed.complete
  have good := generated built
  apply List.all_eq_true.mpr
  intro r actual
  obtain ⟨schema,member,σ,eq⟩ := (image.installed.instances built r).mp ⟨r,actual,Atom.var,RawHelper.id_sub r⟩
  exact eq ▸ specialize (List.all_eq_true.mp good _ member) σ

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.FiniteRounds
