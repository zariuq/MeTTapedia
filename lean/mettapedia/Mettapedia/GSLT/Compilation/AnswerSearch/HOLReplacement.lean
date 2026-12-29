module

public import Mettapedia.GSLT.Compilation.AnswerSearch.HOLLogic
public import Mettapedia.GSLT.Compilation.AnswerSearch.Replacement

/-!
# Changing the implementation of the HOL proof module

The equations for an article request its children in the search
language. The second implementation folds over the supplied tree and
compares computed child results with the exact ordered input vector of
the primitive request. It makes no calls through the equation library.
The two can be exchanged under arbitrary recursive clients, including
clients observing the first result and clients using negation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.HOL

open Mettapedia.Languages.OpenTheory
open Mettapedia.Languages.HOLLight
open Mettapedia.Logic (Derivation)

def fold : Article → Option Theorem
  | .node result label _ children =>
    if (List.ofFn fun i => fold (children i)) = label.premises.map some ∧
        label.check noAxioms = some result then some result else none

private theorem children_iff {n : Nat} (children : Fin n → Article)
    (ih : ∀ i out, fold (children i) = some out ↔
      (children i).valid (ruleWitness noAxioms) = true ∧ (children i).concl = out)
    (ps : List Theorem) :
    (List.ofFn fun i => fold (children i)) = ps.map some ↔
      ps = (List.ofFn fun i => (children i).concl) ∧
      ∀ i, (children i).valid (ruleWitness noAxioms) = true := by
  have compute (ok : ∀ i, (children i).valid (ruleWitness noAxioms) = true) :
      (List.ofFn fun i => fold (children i)) =
        (List.ofFn fun i => (children i).concl).map some := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => (ih i _).mpr ⟨ok i,rfl⟩)
  constructor
  · intro eq
    have ok : ∀ i, (children i).valid (ruleWitness noAxioms) = true := by
      intro i
      have mem : fold (children i) ∈ ps.map some := by
        rw [← eq]
        exact List.mem_ofFn.mpr ⟨i,rfl⟩
      obtain ⟨_,_,e⟩ := List.mem_map.mp mem
      exact ((ih i _).mp e.symm).1
    exact ⟨(List.map_inj_right (fun _ _ => Option.some.inj)).mp (eq.symm.trans (compute ok)),ok⟩
  · rintro ⟨rfl,ok⟩
    exact compute ok

/-- This covers rejected submissions as well as successful trees. -/
theorem fold_iff (p : Article) (out : Theorem) :
    fold p = some out ↔ p.valid (ruleWitness noAxioms) = true ∧ p.concl = out := by
  induction p generalizing out with
  | node result label n children ih =>
    rw [fold,Derivation.valid,Derivation.concl,Bool.and_eq_true]
    change RuleRequest at label
    change _ ↔ (RuleRequest.isInstance noAxioms label _ _ = true ∧ _) ∧ _
    rw [RuleRequest.isInstance_eq_true_iff]
    simp only [List.all_eq_true,List.forall_mem_ofFn_iff,id_eq]
    split
    · rename_i h
      rw [children_iff children ih,RuleRequest.check_eq_some_iff] at h
      exact ⟨fun e => ⟨⟨⟨h.1.1,h.2⟩,h.1.2⟩,Option.some.inj e⟩,
        fun g => congrArg some g.2⟩
    · rename_i h
      rw [children_iff children ih,RuleRequest.check_eq_some_iff] at h
      exact iff_of_false (by simp) fun g => h ⟨⟨g.1.1.1,g.1.2⟩,g.1.1.2⟩

def folded : Equations Article Theorem := fun p =>
  match fold p with
  | none => .empty
  | some out => .quote out

theorem same_report (p : Article) :
    ∃ xs, equations.runs .written p (.done xs) ∧ folded.runs .written p (.done xs) := by
  have source := (ProofInputs.finishes (ruleWitness noAxioms) .written p).gives
  rw [← compile_reports] at source
  refine ⟨_,source,?_⟩
  rw [Equations.unfold_at folded .written p]
  unfold folded
  cases h : fold p with
  | none =>
    have invalid : p.valid (ruleWitness noAxioms) = false := by
      cases valid : p.valid (ruleWitness noAxioms) with
      | false => rfl
      | true => cases h.symm.trans ((fold_iff p p.concl).mpr ⟨valid,rfl⟩)
    simp [invalid,Code.eval,Search.start,Search.exactList]
  | some out =>
    obtain ⟨valid,rfl⟩ := (fold_iff p out).mp h
    simp [valid,Code.eval,Search.start,Search.exactList]

theorem replace_checker {C : Type*} (client : C → Code (Article ⊕ C) Theorem)
    (c : C) (out : Multiset Theorem) :
    (equations.link id client).Returns .written (.inr c) out ↔
      (folded.link id client).Returns .written (.inr c) out :=
  Equations.replace_total equations folded id id same_report client c out

theorem count_article (p : Article) (out : Theorem) :
    let proves := Derives (ProofInputs.page (ruleWitness noAxioms))
      (ProofInputs.page (ruleWitness noAxioms) p) out
    Finite {t // proves t} ∧
    Nat.card {t // proves t} = if fold p = some out then 1 else 0 := by
  have endRun := (ProofInputs.finishes (ruleWitness noAxioms) .written p).gives
  rw [← compile_reports] at endRun
  have closed := count_derivations (ProofInputs.positive (ruleWitness noAxioms)) (o := .written)
    (q := p) ⟨_,endRun,rfl⟩ out
  refine ⟨closed.1,?_⟩
  rw [← closed.2]
  simp only [fold_iff]
  by_cases valid : p.valid (ruleWitness noAxioms) = true
  · by_cases eq : p.concl = out
    · subst out
      simp [valid]
    · simp [valid,eq,Ne.symm eq]
  · simp [valid]

def leaf (out : Theorem) (r : RuleRequest) : Article := .node out r 0 Fin.elim0

/-- Same claimed theorem, two different inference requests. No axioms
are available to a client of this version of the module. -/
theorem citation_matters (p : CanonicalTerm) (ok : p.IsBool) :
    let t := Theorem.emptyResult {p} p
    fold (leaf t (.inference (.assume p))) = some t ∧
    fold (leaf t (.axiom t.sequent)) = none := by
  dsimp only
  constructor
  · simp [leaf,fold,RuleRequest.premises,InferenceRequest.premises,RuleRequest.check,
      InferenceRequest.check,checkAssume,ok]
  · simp [leaf,fold,RuleRequest.check,noAxioms]

end Mettapedia.GSLT.Compilation.AnswerSearch.HOL
