module

public import Mettapedia.Languages.Lean.Spec.Versions.ArgumentComparison
public import Mettapedia.Languages.Lean.Spec.Versions.HistoryControls
public import Mettapedia.Languages.Lean.Spec.Versions.RevisionReplay
public import Mettapedia.Languages.Lean.Spec.AdmissionControls

/-!
# A persistent refusal of a derivable comparison

The only declared family is Lean's conjunction. Both fields are proofs
of the identity proposition. The subject is a variable of this conjunction.
The recursor returns the same sort regardless of either field.

A direct comparison gets stuck. Giving the comparison the very same
recursor applied to a constructor as a middle term also gets stuck on
its first leg. Comparing just the arguments first succeeds. The proof
closes over the original variable and uses no extra hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

namespace Mettapedia.Languages.Lean.Spec.Revision.ReplacementControls

open Controls (dataRecord)
open Layout (Request data)
open Conversion Replacement
open Recursors

def request : Request := ⟨andDecl, false, some [dataRecord], data andDecl false,
  [(declared dataRecord).record andDecl false 0]⟩
def tree := [Core.Event.family request]
def theory := Core.result Theory.empty tree
def rules := Core.rulesAfter [] tree

theorem admitted : History AxiomPolicy.standard theory ∧ Core.Complete theory rules :=
  Core.from_empty (fuel := 60) (by decide +kernel)

def idProp := Expr.forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))
def idProof := Expr.lam (.sort .zero) (.lam (.bvar 0) (.bvar 0))
def pair := (Expr.const `And []).appN [idProp, idProp]
def introPair := (Expr.const `And.intro []).appN [idProp, idProp, idProof, idProof]
def target := Expr.sort (.succ .zero)
def motive := Expr.lam pair target
def reader := (Expr.const `And.rec [.succ (.succ .zero)]).appN [idProp, idProp,
    motive, .lam idProp (.lam idProp (.sort .zero))]
def query : Query := ⟨0, .safe, [.cdecl pair], .app reader (.bvar 0), .sort .zero, target⟩
def proposal : Replacement := ⟨pair, .app motive (.bvar 0), introPair, .succ (.succ .zero)⟩

private theorem isNo {r : Check.Res Unit} (h : r.isNo = true) : r = .no := by
  cases r <;> first | rfl | contradiction

theorem direct : ask theory rules query 50 = .no := by
  rw [ask_eq]
  apply isNo
  decide +kernel

theorem first_leg :
    ask theory rules {query with right := .app reader introPair} 50 = .no := by
  rw [ask_eq]
  apply isNo
  decide +kernel

theorem success : search theory rules query 50 proposal = .ok () := by
  rw [search, direct, Check.Res.orElse]
  change checkAll theory rules 50 (requests proposal query reader (.bvar 0)) = .ok ()
  rw [all_iff]
  simp only [requests, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [ask_eq] <;> apply Check.Res.toOption_eq_some <;> decide +kernel

theorem accepted_despite_refusal :
    Fact theory query ∧ (∀ fuel, ask theory rules query fuel ≠ .ok ()) :=
  ⟨sound admitted.2.laws success, never_direct direct⟩

theorem under_binder :
    Derives theory 0 .safe [] (.lam pair query.left) (.lam pair query.right)
      (.forallE pair target) := by
  apply Derives.lamDF (u := .zero)
  · apply Core.typed (fuel := 50) admitted.2.laws
    decide +kernel
  · exact accepted_despite_refusal.1

theorem sustained (n : Nat) :
    ask theory rules query (50 + n) = .no ∧ search theory rules query (50 + n) proposal = .ok () :=
  ⟨refused direct (Nat.le_add_right _ _),
    (stable (Nat.le_add_right _ _) (by rw [success]; nofun)).trans success⟩

theorem stopped : search theory rules query 0 proposal = .out := by
  rw [search, ask_eq]
  rfl

/-- A proof of one conjunct cannot stand for a proof of the conjunction. -/
theorem wrong_proposition :
    ask theory rules {query with left := .bvar 0, right := idProof, type := pair} 50 = .no := by
  rw [ask_eq]
  apply isNo
  decide +kernel

/-- The good constructor does not make an out-of-scope subject well formed. -/
theorem lost_variable :
    ask theory rules {query with context := [], left := .bvar 0, right := introPair, type := pair} 50 = .no := by
  rw [ask_eq]
  apply isNo
  decide +kernel

theorem wrong_proposal (fuel : Nat) :
    search theory rules query fuel {proposal with argument := idProof} ≠ .ok () :=
  no_route (f := reader) (x := .bvar 0) direct rfl
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) wrong_proposition fuel

theorem no_capture (fuel : Nat) :
    attempt theory rules {query with context := []} fuel proposal ≠ .ok () :=
  missing_link (f := reader) (x := .bvar 0) rfl
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) lost_variable fuel

end Mettapedia.Languages.Lean.Spec.Revision.ReplacementControls
