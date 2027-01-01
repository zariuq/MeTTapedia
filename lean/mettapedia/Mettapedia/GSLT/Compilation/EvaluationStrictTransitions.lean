module

public import Mettapedia.GSLT.Compilation.EvaluationStrictTraversal

/-! # Local correspondence for nested, branching evaluation

One physical contraction joins two abstract transitions: selecting a
candidate and firing it. Inspection and resumption are the declaration's
own traversal. A final halt only publishes an already returned root value.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.StrictExecution
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Control (Declaration)
open Mettapedia.GSLT.Control.AuthoredEvaluation (Machine SourceStep Root contract_iff)
open Mettapedia.Machines.Refocusing (State Context Configuration)
open RootExecution (alphabet Ground)
open Administration

theorem contract_guest (m : Machine) (env : RelationEnv) {i : (Sig m).Kind} (r : (Sig m).Redex i) (u : Pattern) :
    u ∈ (m.strategy env).contract r ↔ Step env m.language r.1 u := by
  change u ∈ Declaration.contracta (V := Mettapedia.GSLT.Control.TermView.ofPattern)
    (Mettapedia.GSLT.Control.AuthoredEvaluation.candidates m.language)
    (Mettapedia.GSLT.Control.AuthoredEvaluation.targets env m.language m.spec) r.1 ↔ _
  rw [contract_iff]
  simp only [Root,r.2.2,eq_self,true_and,Mettapedia.GSLT.LanguageClasses.stepModulo_iff_step m.admitted.equationFree]

theorem local_preserves {m : Machine} {n : Layout} {l : LanguageDef.Source} {sort : String}
    (checked : check m n l sort = true) (env : RelationEnv) {p q : Node m}
    (ok : Node.Good m (alphabet m.language sort) p) (transition : Local m env p q) :
    Node.Good m (alphabet m.language sort) q := by
  cases transition with
  | @search state cfg q tick represented =>
    obtain ⟨node,other,good,_⟩ := search_exact checked env env state ok
    exact (scanning_unique other (Local.search tick represented)) ▸ good
  | @contract i ctx r u takes =>
    exact ⟨ok.1,root_preserves checked env ok.2 r.2.2 ((contract_guest m env r u).mp takes)⟩
  | halt v => exact ok.2

theorem local_iff {m : Machine} {n : Layout} {l : LanguageDef.Source} {sort : String}
    (checked : check m n l sort = true) (guestEnv targetEnv : RelationEnv) (node : Node m)
    (good : Node.Good m (alphabet m.language sort) node) (out : Pattern) :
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
    obtain ⟨head,xs,subject,rank⟩ := RootExecution.ground_root good.2
    obtain ⟨g,inTerms,category,label,_⟩ := find_head rank
    subst head
    have nonvalue := r.2.2
    rw [subject] at nonvalue
    have no : g.label ∉ m.spec.values := of_decide_eq_false nonvalue
    have table := (contract_ok (for_constructor checked inTerms category) no).1
    have step := step_contract_iff table targetEnv guestEnv xs (stack m n sort ctx) out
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
        have cannot := List.all_eq_true.mp (boundary checked).2 _ (List.mem_iff_getElem?.mpr ⟨_,found⟩)
        have could := possibleHead_of_matchRule (head := n.done_ sort) (xs := [v.1]) matched
        simp [could] at cannot
    · rintro ⟨q,move,_⟩; cases move

private theorem fromConfig_readback {m : Machine} {cfg : Configuration (Sig m) Nat ()} {q : Node m}
    (rep : fromConfig m cfg = some q) : Node.readback m q = cfg.readback := by
  cases cfg <;> cases rep <;> rfl

theorem local_reads {m : Machine} {env : RelationEnv} {p q : Node m} (step : Local m env p q) :
    Node.readback m p = Node.readback m q ∨ SourceStep env m.language m.spec (Node.readback m p) (Node.readback m q) := by
  cases step with
  | search tick represented =>
    exact Or.inl ((m.strategy env).searchStep_readback tick |>.symm.trans (fromConfig_readback represented).symm)
  | @contract i ctx r u takes =>
    have root : Root env m.language m.spec r.1 u := (contract_iff env m r.1 u).mp takes
    exact Or.inr (Declaration.Lowered.plug (d := m.spec.declaration) ctx (.rule r.2.1 root))
  | halt => exact Or.inl rfl

/-- The extra physical Done acknowledges a semantic root return. -/
def Node.configuration (m : Machine) : Node m → Configuration (Sig m) Nat ()
  | .scanning s => .search s
  | .ready ctx r => .focus ctx r
  | .done v => .search (.ret v .nil)

private theorem fromConfig_eq {m : Machine} {cfg : Configuration (Sig m) Nat ()} {q : Node m}
    (read : fromConfig m cfg = some q) : Node.configuration m q = cfg := by
  cases cfg <;> cases read <;> rfl

/-- Each physical contraction has both an actual selected candidate and an
actual returned witness in the reference machine. Failed attempts stay internal. -/
theorem local_machine_path {m : Machine} {env : RelationEnv} {p q : Node m} (step : Local m env p q) :
    Relation.ReflTransGen (fun a b => b ∈ ((m.strategy env).machine ()).step a)
      (Node.configuration m p) (Node.configuration m q) := by
  cases step with
  | search tick read =>
    apply Relation.ReflTransGen.single
    change _ ∈ ((m.strategy env).searchStep _).toList
    rw [tick,fromConfig_eq read]
    exact List.mem_singleton_self _
  | @contract i ctx r u takes =>
    obtain ⟨cand,allowed,applied⟩ := List.mem_flatMap.mp takes
    apply (Relation.ReflTransGen.single (b := Configuration.attempt ctx r cand) _).tail
    · exact List.mem_map_of_mem applied
    · exact List.mem_map_of_mem allowed
  | halt => exact .refl

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.StrictExecution
