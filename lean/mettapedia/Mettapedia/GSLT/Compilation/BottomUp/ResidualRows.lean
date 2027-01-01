module

public import Mettapedia.GSLT.Compilation.BottomUp.ResidualFunctions
public import Mettapedia.GSLT.Compilation.BottomUp.Dispatch

/-!
# From inference occurrences to residual equations

Each static form selects a list of possible rows. Each row, applied to
the held operands, returns its own list of matches. Equal answers from
different occurrences are never identified. The empty selection is an
empty search. An actual host that would leave a head with no equations
as data needs an explicit failure equation there.

The source definition uses all the rows and original questions. The
target makes only the discovered functions, and may first unfold calls
at any finite sequence of selected sites. Coverage of the row index is
needed at generated entries. Closure is needed for calls left *after*
unfolding, including calls inside continuations reached only at run time.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Residual

open AnswerSearch AnswerSearch.PeTTaExecution Discovery Dispatch
open Mettapedia.Languages.MeTTa.PeTTa

universe u v w z
variable {K Q V : Type u} {A : Type v} {F : Type w} {W : Type z}

/-- Unfolding can be performed on the selected rows of just this entry.
An intermediate call may disappear before the table is built. -/
def follow (q : Q) : List (Q → Q → Bool) → Equations Q V → Code Q V → Code Q V
  | [], _, entry => entry
  | select :: rest, P, entry =>
      follow q rest (P.inlineProgram select) (entry.subst (P.inlineCall (select q)))

theorem follow_entry (q : Q) (passes : List (Q → Q → Bool)) (P : Equations Q V) :
    follow q passes P (P q) = unfoldCalls passes P q := by
  induction passes generalizing P with
  | nil => rfl
  | cons select rest ih => exact ih (P.inlineProgram select)

variable [DecidableEq K]
variable (s : Split Q K A) (rows : List (Row K Q V)) (passes : List (Q → Q → Bool))

/-- The selected list, with one operand matcher per retained inference. -/
def matching (k : K) : List (A → List (Clause Q V)) :=
  (rows.filter (Row.applies k)).map fun r a =>
    match s.fill k a with
    | none => []
    | some q => r.enter q

def family (k : K) (a : A) : Code Q V :=
  match s.fill k a with
  | none => .empty
  | some q =>
    let clauses := (matching s rows k).flatMap (fun enter => enter a)
    follow q passes (compile (Row.raw rows).definition) (translate (clauses.foldr .alt .fail))

theorem matched (q : Q) :
    (matching s rows (s.key q)).flatMap (fun enter => enter (s.hold q)) =
      (Row.raw rows).rows q ↔ Row.Covers s.key rows q := by
  rw [← Row.exact_iff]
  simp only [matching, List.flatMap_map, s.recover, Row.candidates]

theorem family_at (q : Q) (kept : Row.Covers s.key rows q) :
    family s rows passes (s.key q) (s.hold q) =
      unfoldCalls passes (compile (Row.raw rows).definition) q := by
  rw [family, s.recover]
  simp only [(matched s rows q).mpr kept]
  exact follow_entry q passes _

/-- All checks concern syntactic calls, rule matches and freshness.
They do not require solving the recursive queries. -/
structure Ready (name : K → F) (table : List K)
    (host : F × A → Option (Code (F × A) V)) (calls : K → List K) : Prop where
  names : Set.InjOn name {k | k ∈ table}
  fresh : ∀ q, s.key q ∈ table → host (s.call name q) = none
  kept : ∀ q, s.key q ∈ table → Row.Covers s.key rows q
  uses : ∀ q, s.key q ∈ table →
    (family s rows passes (s.key q) (s.hold q)).Within fun t => s.key t ∈ calls (s.key q)

variable {s rows passes} {name : K → F} {table : List K} {calls : K → List K}
  {host : F × A → Option (Code (F × A) V)}
  {roots : List K} {stop : K → K → Prop} {n : ℕ}

namespace Ready

variable (h : Ready s rows passes name table host calls)
  (run : Run stop calls [] roots (.made table) n)

include h run

theorem installed :
    Installation s name table (family s rows passes) host
      (unfoldCalls passes (compile (Row.raw rows).definition)) (fun q => s.key q ∈ table) := by
  apply discovered run h.names h.fresh (fun q hq => family_at s rows passes q (h.kept q hq))
  intro q hq
  rw [← family_at s rows passes q (h.kept q hq)]
  exact h.uses q hq

variable [DecidableEq F]

/-- Every finite report, in particular the first answer before a
divergent tail. The order of alternatives is a common parameter. -/
theorem reports (o : Order) {q : Q} (asked : Reachable calls roots (s.key q)) :
    (install s name table (family s rows passes) host).runs o (s.call name q) =
      Reported ((Row.raw rows).definition.step o) q := by
  rw [← (h.installed run).reports o ((run.exactly _).mpr asked), unfolding, compile_reports]

theorem returns (o : Order) {q : Q} (asked : Reachable calls roots (s.key q))
    (bag : Multiset V) :
    (install s name table (family s rows passes) host).Returns o (s.call name q) bag ↔
      (Row.raw rows).definition.Ends o q bag := by
  rw [Equations.Returns, h.reports run o asked, Definition.Ends]

/-- Held operands and returned values can use different representations.
The result includes the converse: there are no foreign answers. -/
theorem encoded (E : Encoding V W) (o : Order) {q : Q}
    (asked : Reachable calls roots (s.key q)) (bag : Multiset W) :
    (E.program (install s name table (family s rows passes) host)).Returns o (s.call name q) bag ↔
      ∃ source, (Row.raw rows).definition.Ends o q source ∧ source.map E.send = bag := by
  rw [Equations.Returns, E.runs, h.reports run o asked]
  constructor
  · rintro ⟨answers, yes, rfl⟩
    obtain ⟨xs, done, rfl⟩ := (E.image_done _ _).mp yes
    exact ⟨xs, ⟨xs, done, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨xs, done, rfl⟩, rfl⟩
    exact ⟨_, (E.image_done _ _).mpr ⟨xs, done, rfl⟩, rfl⟩

/-- The existing local PeTTa selection and body tests suffice to pass
from these equation families to the declarative pure PeTTa machine. -/
theorem petta {layout : Layout (F × A) V} {program : SpaceSemantics.Program}
    (realized : Implements layout program (install s name table (family s rows passes) host))
    (faithful : Function.Injective layout.encode) {q : Q}
    (asked : Reachable calls roots (s.key q)) (bag : Multiset V)
    (w z : CompletedEquations.World) :
    ReturnsBag layout program (s.call name q) w bag z ↔
      (Row.raw rows).definition.Ends .written q bag ∧ w = z := by
  rw [realized.bag_iff faithful, h.returns run .written asked]

end Ready
end Mettapedia.GSLT.Compilation.BottomUp.Residual
