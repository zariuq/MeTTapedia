module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.ConsultChanges
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.RegionStamp

/-!
# Work to keep an existing choice

Only a qualified rival with strictly larger priority can displace an
incumbent. The exact test can stop at the first such reply. When the
incumbent's own menu changes, the old transaction must be distinguished
from a new transaction selecting the same person.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Consult.Markets

open Interface (Frames)
open Worlds.Packages (Term extend)
open LocalProgram (consistent)
open Decisions
open RegionStamp (inspect inspect_spec)

def accepts (n : ℕ) (p : Offer) := !p.eligible || decide (p.priority ≤ n)

/-- A list of actual additions. The empty batch costs no visits. -/
def examine (n : ℕ) := inspect (accepts n)

theorem examination (n : ℕ) (batch : List Offer) :
    (examine n batch).1 = (updates batch).all (fun k => decide (k.2 ≤ n)) ∧
    (examine n batch).2 ≤ batch.length := by
  obtain ⟨answers,work⟩ := inspect_spec (accepts n) batch
  refine ⟨answers.trans ?_,work⟩
  apply Bool.eq_iff_iff.mpr
  simp only [updates,List.all_eq_true,List.forall_mem_map,List.forall_mem_filter,decide_eq_true_eq]
  simp [accepts,or_iff_not_imp_left,atDesk]

theorem settle (n : ℕ) (initial rest : List Offer)
    (passed : ∀ p ∈ initial, p.eligible = true → p.priority ≤ n) :
    examine n (initial ++ rest) =
      ((examine n rest).1,(examine n rest).2 + initial.length) := by
  induction initial with
  | nil => simp
  | cons p ps ih =>
    have h := passed p (by simp)
    have step : accepts n p = true := by
      cases ok : p.eligible with
      | false => simp [accepts,ok]
      | true => simp [accepts,h ok]
    have tail := ih (fun q mem => passed q (List.mem_cons_of_mem _ mem))
    unfold examine at *
    rw [List.cons_append,inspect,ite_eq_left step,tail]
    simp [Nat.add_assoc]

theorem stop (n : ℕ) (initial : List Offer) (p : Offer) (rest : List Offer)
    (passed : ∀ q ∈ initial, q.eligible = true → q.priority ≤ n)
    (yes : p.eligible = true) (better : n < p.priority) :
    examine n (initial ++ p :: rest) = (false,initial.length + 1) := by
  rw [settle n initial _ passed]
  simp [examine,inspect,accepts,yes,not_le.mpr better,Nat.add_comm]

variable {Obj : Type} {Tm : Obj → Type} {Hom : Obj → Obj → Type} (X : Frames Tm Hom)
  (a : Obj) (xs ys : List Offer) (o : Offer) (m : o ∈ xs) (ok : o.eligible = true)
  (zs : List Offer)

/-- No query to either service and no inspection of the old rosters.
The cost excludes obtaining the actual additions. -/
theorem review (batch : List Offer)
    (previous : (elected X).allows (offer X a xs ys o m ok))
    (real : batch ⊆ zs) (covered : zs ⊆ ys ++ batch) :
    let answer := examine o.priority batch
    (answer.1 = true ↔ (elected X).allows (offer X a xs zs o m ok)) ∧
      answer.2 ≤ batch.length := by
  obtain ⟨res,work⟩ := examination o.priority batch
  exact ⟨(congrArg (· = true) res).to_iff.trans
    (added X a xs ys o m ok zs batch previous real covered),work⟩

theorem same_record (other : List Offer) :
    Preparation.validates (extend X Row) (consistent (extend X Row)) (D X) _
      (incumbent X a xs ys o m ok) []
      (WorldAt (Tm := Tm) a other zs).present (WorldAt a other zs).label ↔
      xs = other := by
  constructor
  · intro test
    have same := test.1 (.slot 1) (by
      change Access.Probe.slot 1 ∈ [(.slot 0 : Access.Probe (Data Tm a) ℕ),.slot 1]
      simp)
    change some (Sum.inr (.expert xs) : Data Tm a) = some (.inr (.expert other)) at same
    simpa using same
  · rintro rfl
    exact valid X a xs ys o m ok zs

theorem renewed (other : List Offer) (present : o ∈ other) :
    (A X).allows (offer X a other zs o present ok) ∧
      (offer X a other zs o present ok).change = (offer X a xs ys o m ok).change :=
  ⟨admissible ..,rfl⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Consult.Markets
