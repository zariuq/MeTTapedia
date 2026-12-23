module

public import Mettapedia.Languages.Lean.Spec.Versions.EvidenceTransport
public import Mettapedia.Languages.Lean.Spec.CheckCache

/-!
# Two observations of a cached conversion

The existing task cache predicts an operational answer to a particular
search at a particular fuel. A successful answer also gives a typed fact.
The latter can be kept under edits preserving a finite collection of
observations. The executing checker may follow a different path after the
edit. Refusals and exhaustion carry no typed fact.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Conversion

open Evidence Check
open _root_.Lean (DefinitionSafety)

structure Query where
  levels : Nat
  safety : DefinitionSafety
  context : List LocalDecl
  left : Expr
  right : Expr
  type : Expr

def Fact (t : Theory) (q : Query) :=
  Derives t q.levels q.safety q.context q.left q.right q.type

/-- Use the cached implementation of the common term search. -/
def ask (t : Theory) (eqL : List Equation) (q : Query) (fuel : Nat) :=
  checkResC false t.guard t.visible eqL [] q.levels q.safety fuel q.context q.left q.right q.type

variable {t u : Theory} {eqL list : List Equation} {q : Query} {n m : Nat}

theorem ask_eq (t : Theory) (eqL : List Equation) (q : Query) (fuel : Nat) :
    ask t eqL q fuel =
      checkRes false t.guard t.visible eqL [] q.levels q.safety fuel q.context q.left q.right q.type :=
  checkResC_eq ..

theorem typed (laws : ∀ df ∈ eqL, t.equations df) (ok : ask t eqL q n = .ok ()) : Fact t q := by
  rw [ask_eq] at ok
  exact Core.typed (fuel := n) laws (congrArg Res.isOk ok)

theorem final (increase : n ≤ m) (settled : ask t eqL q n ≠ .out) :
    ask t eqL q m = ask t eqL q n := by
  rw [ask_eq] at settled
  rw [ask_eq,ask_eq]
  exact checkRes_mono increase settled

theorem exhausted (stop : ask t eqL q m = .out) (smaller : n ≤ m) :
    ask t eqL q n = .out := by
  by_cases out : ask t eqL q n = .out
  · exact out
  · exact (final smaller out).symm.trans stop

theorem refused (no : ask t eqL q n = .no) (increase : n ≤ m) :
    ask t eqL q m = .no :=
  (final increase (by rw [no]; intro h; cases h)).trans no

/-- A proof-only change in the revised theory leaves exact search
unchanged when the ordered computation list also agrees. -/
theorem same_search (profile : SameProfile t u) (seen : t.visible = u.visible) :
    ask t eqL q n = ask u eqL q n := by
  rw [ask_eq,ask_eq,profile.projection,seen]

/-- Every sufficient footprint can be checked against a complete
table. There is no assumption about the later search's execution. -/
theorem finite_transport (table : Core.Complete t eqL) (yes : Fact t q) :
    ∃ facts, validate t eqL q.safety facts = true ∧
      ∀ u es, SameProfile t u → Core.Complete u es →
        validate u es q.safety facts = true → Fact u q := by
  obtain ⟨facts,here,rebuild⟩ := Derives.support yes
  exact ⟨facts,(validate_iff table).mpr here,fun _ _ same tab valid =>
    rebuild _ same ((validate_iff tab).mp valid)⟩

theorem cached_transport (table : Core.Complete t eqL) (yes : ask t eqL q n = .ok ()) :
    ∃ facts, validate t eqL q.safety facts = true ∧
      ∀ u es, SameProfile t u → Core.Complete u es →
        validate u es q.safety facts = true → Fact u q :=
  finite_transport table (typed table.laws yes)

/-- Any prior read set remains valid along a typed admission history.
Positive evidence can consequently move forward without traversing it
again. Neither an arbitrary edit nor a rollback is such an extension. -/
theorem preserved_reads {policy : AxiomPolicy} {facts : List Need}
    (prior : History policy t) (later : Relation.ReflTransGen (Step policy) t u)
    (a : Core.Complete t eqL) (b : Core.Complete u list)
    (valid : validate t eqL q.safety facts) :
    validate u list q.safety facts :=
  (validate_iff b).mpr (preserved (prior.transport later).2 ((validate_iff a).mp valid))

theorem forward {policy : AxiomPolicy}
    (prior : History policy t) (later : Relation.ReflTransGen (Step policy) t u)
    (laws : ∀ df ∈ eqL, t.equations df) (yes : ask t eqL q n = .ok ()) : Fact u q :=
  prior.reuse later (typed laws yes)

end Mettapedia.Languages.Lean.Spec.Revision.Conversion
