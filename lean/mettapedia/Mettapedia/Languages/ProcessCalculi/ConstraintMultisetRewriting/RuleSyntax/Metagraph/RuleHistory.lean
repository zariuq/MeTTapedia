module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FixedRuleReflection

/-! # Self-modifying runs and their selected code occurrences
The repository, allowed read sites, regular redex policy and write grants
can all depend on the *current* data state. The trace records the clause as
read on entry and its address, including when its own firing edits it.
Forgetting those labels gives exactly the dynamic displayed-program steps;
the converse does not confer any privilege on an unselected occurrence. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleHistory
open RuleDomains RuleData LiveRuleDispatch RulePositions Publication
variable {Obj O C : Type} [DecidableEq C] [DecidableEq O] {H : Obj → Obj → Type} {E : Extensions H}
abbrev Data (Obj O : Type) := State (@Values Obj) O

structure Context (Obj O C : Type) where
  frames : Codec Obj
  repository : Data Obj O → Store C
  sites : Data Obj O → List (Address C)
  authority : Data Obj O → Address C → Bool
  policy : Data Obj O → Policy
  symbols : Data Obj O → Option SymbolCodec
  writes : Data Obj O → Write O → Bool

def self (s : Data Obj O) : Store O := ⟨s.present,s.label⟩
variable (X : Interface.Frames (@Values Obj) H) (ctx : Context Obj O C)

def Selected (s : Data Obj O) (which : Address C × Clause Obj) (t : Data Obj O) :=
  which ∈ entries ctx.frames (ctx.repository s) (ctx.authority s) (ctx.sites s) ∧
  RuleDispatch.Contract (E := E) X (ctx.policy s) (ctx.symbols s) (ctx.writes s) s t which.2

def Dynamic (s t : Data Obj O) :=
  Fires (E := E) (.parts (ctx.policy s) (displayed ctx.frames (ctx.symbols s) (ctx.repository s) (ctx.authority s) (ctx.sites s)))
    X s t (ctx.writes s)

theorem erased (s t : Data Obj O) : (∃ which, Selected (E := E) X ctx s which t) ↔ Dynamic (E := E) X ctx s t := by
  unfold Dynamic; rw [← live_step]
  constructor
  · rintro ⟨⟨a,c⟩,at_,step⟩
    obtain ⟨inside,allowed,read⟩ := (entries_exact ..).mp at_
    exact ⟨a,inside,(labelled ..).mpr ⟨c,allowed,read,step⟩⟩
  · rintro ⟨a,inside,go⟩
    obtain ⟨c,allowed,read,step⟩ := (labelled ..).mp go
    exact ⟨(a,c),(entries_exact ..).mpr ⟨inside,allowed,read⟩,step⟩

inductive Run : Data Obj O → List (Address C × Clause Obj) → Data Obj O → Prop where
  | nil : Run s [] s
  | cons : Selected (E := E) X ctx s use t → Run t rest u → Run s (use::rest) u

theorem unlabel {s t : Data Obj O} {uses} (run : Run (E := E) X ctx s uses t) :
    Relation.ReflTransGen (Dynamic (E := E) X ctx) s t := by
  induction run with
  | nil => exact .refl
  | cons h _ ih => exact .head ((erased ..).mp ⟨_,h⟩) ih

theorem runs_exact (s t : Data Obj O) :
    (∃ uses, Run (E := E) X ctx s uses t) ↔ Relation.ReflTransGen (Dynamic (E := E) X ctx) s t := by
  refine ⟨fun ⟨_,run⟩ => unlabel X ctx run,?_⟩
  intro path; induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[],.nil⟩
  | head h _ ih =>
    obtain ⟨who,step⟩ := (erased ..).mpr h
    obtain ⟨rest,tail⟩ := ih
    exact ⟨who::rest,.cons step tail⟩

/-- At fixed input, authority and address, the decoded body cannot be
silently exchanged for a different one. This is not uniqueness of
addresses having that body. -/
theorem body_at_selection {s t u : Data Obj O} {a : Address C} {c d : Clause Obj}
    (l : Selected (E := E) X ctx s (a,c) t) (r : Selected (E := E) X ctx s (a,d) u) : c = d := by
  obtain ⟨_,permission,found⟩ := (entries_exact ..).mp l.1
  obtain ⟨_,permission',found'⟩ := (entries_exact ..).mp r.1
  exact Option.some.inj (((read_exact ..).mpr ⟨permission,found⟩).symm.trans ((read_exact ..).mpr ⟨permission',found'⟩))

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleHistory
