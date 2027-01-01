module

public import Mettapedia.GSLT.Compilation.EvaluationBindingTraversal

/-! # Finite run and readback agreement for evaluation with binding values

The guest presentation is independently admitted for sorted rewriting. Its
subject reduction theorem preserves the closed operands in a suspended stack.
At a binding redex, the directional wrapped clause performs the original
capture-aware substitution. Both directions of the result quantify over
unbounded finite paths.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingExecution
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern TypeExpr)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Control.AuthoredEvaluation (Machine SourceStep)
open Mettapedia.Machines.Refocusing (State Context Configuration)
open StrictExecution (Node Frames Sig Local stack initial Realization scanning_unique contract_guest)
open Administration

theorem local_iff {m : Machine} {n : Layout} {l : LanguageDef.Source} {sort : String}
    (checked : check m n l sort = true) (guestEnv targetEnv : RelationEnv) (node : Node m)
    (good : Typed m sort node) (out : Pattern) :
    Step targetEnv l (Node.wire m n sort node) out ↔
      ∃ next, Local m guestEnv node next ∧ out = Node.wire m n sort next := by
  cases node with
  | scanning s =>
    obtain ⟨next,tick,_,unique⟩ := search_exact checked guestEnv targetEnv s good
    rw [unique]
    constructor
    · rintro rfl; exact ⟨next,tick,rfl⟩
    · rintro ⟨q,other,eq⟩; exact (scanning_unique other tick) ▸ eq
  | @ready i ctx r =>
    obtain ⟨g,mem,cat,xs,subject,_⟩ := object_head (fun g mem cat => not_bare (check_row checked mem cat)) good.2
    have nonvalue := r.2.2
    rw [subject] at nonvalue
    have outside : g.label ∉ m.spec.values := of_decide_eq_false nonvalue
    have row := check_row checked mem cat
    have table : ScopedContraction.table n m.language l sort g.label = true := by
      cases params : simpleParams sort g.params with
      | false => exact (outside (binding_checks row params).2.1).elim
      | true => exact (plain_checks row params).2 outside
    have step := ScopedContraction.step_iff table targetEnv guestEnv xs (stack m n sort ctx) out
    change Step targetEnv l (.apply (n.reduce sort) [r.1,stack m n sort ctx]) out ↔ _
    rw [subject,step]
    constructor
    · rintro ⟨u,takes,eq⟩
      rw [←subject] at takes
      exact ⟨.scanning (.eval u ctx),.contract ((contract_guest m guestEnv r u).mpr takes),eq⟩
    · rintro ⟨q,move,eq⟩
      cases move with
      | contract takes => exact ⟨_,subject ▸ (contract_guest m guestEnv r _).mp takes,eq⟩
  | done v =>
    constructor
    · rintro ⟨_,valid⟩
      cases valid with
      | rule found matched _ _ =>
        have cannot := List.all_eq_true.mp (boundaries checked).2 _ (List.mem_iff_getElem?.mpr ⟨_,found⟩)
        have could := possibleHead_of_matchRule (head := n.done_ sort) (xs := [v.1]) matched
        simp [could] at cannot
    · rintro ⟨q,move,_⟩; cases move

/-- Finite admission of the original guest, separately from the control rules,
supplies the preservation used at a contraction. -/
def realization {lib : ModuleProgram.Library} {source : LanguageDef.ModuleSource.Module}
    {sort : String} {supply : List String} {policy : LanguageDef.ModuleSource.ApplicationPolicy}
    {guest : ModuleProgram.Output (.base sort)} (compiled : ModuleProgram.compileAt lib source (.base sort) supply policy = .ok guest)
    {m : Machine} (same : guest.entry.language.eraseBinderMetadata = m.language)
    {n : Layout} {target : LanguageDef.Source} (checked : check m n target sort = true)
    (env targetEnv : RelationEnv) (rows : guest.entry.SortedRows env) :
    StrictExecution.Realization m n target sort env targetEnv where
  Invariant := Typed m sort
  scans := fun s good => by
    obtain ⟨q,tick,_,_⟩ := search_exact checked env targetEnv s good
    exact ⟨q,tick⟩
  preserves := by
    intro p q good move
    cases move with
    | @search state cfg q tick represented =>
      obtain ⟨node,other,ok,_⟩ := search_exact checked env targetEnv state good
      exact (scanning_unique other (Local.search tick represented)) ▸ ok
    | @contract i ctx r u takes =>
      exact ⟨good.1,preserves_of_guest compiled m same env rows good.2 ((contract_guest m env r u).mp takes)⟩
    | halt v => exact good.2
  steps := local_iff checked env targetEnv

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingExecution
