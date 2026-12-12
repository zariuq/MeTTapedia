module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordControlReaders

/-! # Exact outputs of native entry, predicates and guest budget decisions

These results quantify over every firing that reads the indicated state.
They do not require a caller to identify a matching rule in advance.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.ControlReaders
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open SetExecution (rounds Firing consequence)
open Publication (form Cmd)
open PortRules (str cons state)
open Payload (publicObject nat)
open RootExecution (eval request answer ask)
open NativeControl (administrative ret work)
open Guards (choice test polarity bit Subject)

private theorem req_fields (m t k f h m' t' k' f' h' : Atom) :
    request m t k f h = request m' t' k' f' h' ↔ m = m' ∧ t = t' ∧ k = k' ∧ f = f' ∧ h = h' := by simp [request,form]

/-- At zero allowance only the pending publication can consume the request.
With a positive allowance, it can issue the demand or commit its exact
source reduct, debiting once and preserving the saved stack. -/
theorem request_output {mode text} (image : Frames.CheckedReading mode text) (loaded t : Pattern)
    (budget round : Nat) (m : String) (stack : Atom) (fuel : Nat) (hist : List Pattern) (f : Firing image.installed.rows)
    (hit : request (str m) (publicObject t) stack (nat fuel) (Sites.log hist) ∈ f.reads)
    (ready : (↑(consequence f).read : Set Atom) ⊆ rounds (consequence (code := image.installed.rows))
      {eval (str mode.key) (publicObject loaded) (.symbol "halt") (nat budget) (.symbol "nil")} round) :
    match fuel with
    | 0 => f.made = form "w-pending" [publicObject t,Sites.log hist]
    | left+1 => f.made = ask (publicObject t) ∨ ∃ e v, (e,v) ∈ image.source.program.interface.roots t ∧
        f.made = eval (str m) (publicObject v) stack (nat left) (Sites.log (t :: hist)) := by
  obtain ⟨op,inside,σ,_,reads,made,_⟩ := classified image .request _ f hit
  rw [reads] at hit
  rcases (by simpa [StateTag.ops] using inside : op = _ ∨ op = _ ∨ op = _) with rfl | rfl | rfl
  · obtain ⟨_,term,_,amount,past⟩ := (req_fields ..).mp (List.mem_singleton.mp hit)
    change nat fuel = .symbol "z" at amount
    cases fuel with
    | zero =>
      change f.made = form "w-pending" [σ "subject",σ "history"] at made
      simpa only [←term,←past] using made
    | succ left => contradiction
  · obtain ⟨_,term,_,amount,_⟩ := (req_fields ..).mp (List.mem_singleton.mp hit)
    change nat fuel = form "s" [σ "fuel"] at amount
    cases fuel with
    | zero => contradiction
    | succ left => exact .inl (term.symm ▸ made)
  · change _ ∈ [request _ _ _ _ _, answer _ _] at hit
    rcases List.mem_cons.mp hit with req | wrong
    · obtain ⟨key,term,link,amount,past⟩ := (req_fields ..).mp req
      change nat fuel = form "s" [σ "fuel"] at amount
      cases fuel with
      | zero => contradiction
      | succ left =>
        have unspent : nat left = σ "fuel" := by simpa [nat,form] using amount
        have stored : answer (publicObject t) (σ "reduct") ∈ rounds (consequence (code := image.installed.rows))
            {eval (str mode.key) (publicObject loaded) (.symbol "halt") (nat budget) (.symbol "nil")} round := by
          apply ready; change _ ∈ f.reads.toFinset
          rw [reads,term]; exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ List.mem_cons_self)
        obtain ⟨e,v,legal,value⟩ := WireTypes.reachable_reply image loaded t budget round (σ "reduct") stored
        refine .inr ⟨e,v,legal,?_⟩
        change f.made = eval (σ "mode") (σ "reduct") (σ "stack") (σ "fuel") (cons (σ "subject") (σ "history")) at made
        rw [←key,←link,←unspent,←term,←past,value] at made
        exact made
    · obtain bad := List.mem_singleton.mp wrong
      simp [request,answer,form] at bad

private theorem choose_fields (positive hit p b : Bool) (on off x y : Atom)
    (same : choice hit (polarity positive) on off = choice b (polarity p) x y) :
    hit = b ∧ positive = p ∧ on = x ∧ off = y := by
  cases hit <;> cases b <;> cases positive <;> cases p <;> simp_all [choice,bit,polarity,str,form]

theorem choice_output {mode text} (image : Frames.CheckedReading mode text) (positive hit : Bool) (on off : Atom)
    (f : Firing image.installed.rows) (member : choice hit (polarity positive) on off ∈ f.reads) :
    f.made = if hit = positive then on else off := by
  obtain ⟨op,inside,σ,_,reads,made,_⟩ := classified image .choice _ f member
  rw [reads] at member
  rcases (by simpa [StateTag.ops] using inside : op = _ ∨ op = _ ∨ op = _ ∨ op = _) with rfl | rfl | rfl | rfl
  all_goals
    obtain ⟨rfl,rfl,rfl,rfl⟩ := choose_fields _ _ _ _ _ _ _ _ (List.mem_singleton.mp member)
    exact made

theorem test_output {mode text} (image : Frames.CheckedReading mode text) (obj : Subject) (expected : String)
    (pol on off : Atom) (f : Firing image.installed.rows) (member : test obj.atom (str expected) pol on off ∈ f.reads) :
    f.made = choice (obj.hit expected) pol on off := by
  obtain ⟨op,inside,σ,_,reads,made,ok⟩ := classified image .test _ f member
  rw [reads] at member
  rcases (by simpa [StateTag.ops] using inside : op = _ ∨ op = _ ∨ op = _ ∨ op = _) with rfl | rfl | rfl | rfl
  all_goals
    have eq := List.mem_singleton.mp member
    cases obj
    all_goals
      simp only [Op.cmd,Guards.compareRow,Cmd.output,CmdAllowed,Subject.atom,Subject.hit] at eq made ok ⊢
      simp [test,form,str] at eq
    rcases eq with ⟨shape,target,polEq,onEq,offEq⟩
    rw [polEq,onEq,offEq]
    first
    | exact made
    | simp_all [str,form,choice]
  all_goals
    apply congrArg bit
    first | exact (beq_iff_eq.mpr (by grind)).symm | exact (beq_eq_false_iff_ne.mpr (by grind)).symm

/-- Constructor entry uses the unique live plan for the authored mode. -/
theorem entry_output {lib doc mode name text image} (verified : Frames.verifyReading lib doc mode name text = .ok image)
    (loaded : Pattern) (budget round : Nat) (m head : String) (xs : List Pattern) (stack fuel hist : Atom)
    (f : Firing image.installed.rows)
    (member : eval (str m) (publicObject (.apply head xs)) stack fuel hist ∈ f.reads)
    (ready : (↑(consequence f).read : Set Atom) ⊆ rounds (consequence (code := image.installed.rows))
      {eval (str mode.key) (publicObject loaded) (.symbol "halt") (nat budget) (.symbol "nil")} round) :
    f.made = state (str m) (publicObject (.apply head xs))
      (Sites.word m (image.source.program.interface.word m (.apply head xs))) stack fuel hist := by
  obtain ⟨op,inside,σ,_,reads,made,_⟩ := classified image .entry _ f member
  rw [reads] at member
  rcases (by simpa [StateTag.ops] using inside : op = _ ∨ op = _ ∨ op = _) with rfl | rfl | rfl
  · change _ ∈ [eval _ _ _ _ _,form "w-plan" [_,_,_]] at member
    rcases List.mem_cons.mp member with same | invalid
    · have eq : str m = σ "mode" ∧ str head = σ "head" ∧ PortRules.cells (xs.map publicObject) = σ "args" ∧
          stack = σ "stack" ∧ fuel = σ "fuel" ∧ hist = σ "history" := by
        simpa [eval,Payload.public_app,PortRules.object,form,and_assoc] using same
      obtain ⟨modeEq,headEq,fields,link,amount,past⟩ := eq
      have live : form "w-plan" [str m,str head,σ "ops"] ∈ rounds (consequence (code := image.installed.rows))
          {eval (str mode.key) (publicObject loaded) (.symbol "halt") (nat budget) (.symbol "nil")} round := by
        apply ready; change _ ∈ f.reads.toFinset
        rw [reads,modeEq,headEq]; exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ List.mem_cons_self)
      have word := PlanKeys.live_word verified loaded budget round m head (σ "ops") xs live
      change f.made = state (σ "mode") (form "ap" [σ "head",σ "args"]) (σ "ops") (σ "stack") (σ "fuel") (σ "history") at made
      rw [←modeEq,←headEq,←fields,←link,←amount,←past,word] at made
      simpa only [Payload.public_app,PortRules.object] using made
    · have bad := List.mem_singleton.mp invalid; simp [eval,form] at bad
  · have eq := List.mem_singleton.mp member
    simp [eval,Payload.public_app,PortRules.object,form] at eq
  · have eq := List.mem_singleton.mp member
    simp [eval,Payload.public_app,PortRules.object,form] at eq

/-- Variable entry immediately returns the same variable through its saved
stack. Neither variable form can consume a constructor plan. -/
theorem variable_entry {mode text} (image : Frames.CheckedReading mode text) (bound : Bool)
    (modeRow name stack fuel hist : Atom) (f : Firing image.installed.rows) :
    let subject := form (if bound then "bv" else "fv") [name]
    eval modeRow subject stack fuel hist ∈ f.reads → f.made = ret subject stack fuel hist := by
  intro subject member
  obtain ⟨op,inside,σ,_,reads,made,_⟩ := classified image .entry _ f member
  rw [reads] at member
  rcases (by simpa [StateTag.ops] using inside : op = _ ∨ op = _ ∨ op = _) with rfl | rfl | rfl
  all_goals cases bound <;> simp [Op.cmd,administrative,Cmd.reads,eval,subject,form] at member
  all_goals
    obtain ⟨_,rfl,rfl,rfl,rfl⟩ := member
    exact made

/-- A published answer or budget cut has no outgoing reader in the complete
program, regardless of the other work in the store. -/
theorem terminal {mode text} (image : Frames.CheckedReading mode text) (f : Firing image.installed.rows) (xs : List Atom) :
    form "w-done" xs ∉ f.reads ∧ form "w-pending" xs ∉ f.reads := by
  constructor
  · intro h; obtain ⟨_,no,_⟩ := classified image .done_ xs f h; cases no
  · intro h; obtain ⟨_,no,_⟩ := classified image .pending xs f h; cases no

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.ControlReaders
