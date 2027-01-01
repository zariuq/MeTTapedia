module

public import Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealizationCompleteness
public import Mettapedia.GSLT.Compilation.AnswerSearch.ObservedDerivations
public import Mettapedia.Languages.MeTTa.PeTTa.UnifyingGround

/-!
# Recursive realization by PeTTa streaming equations

The `Body` and `Implements` hypotheses are local syntax, ordinary operation
dispatch, real unification and selected equations. They contain no
assumption about the existence, termination, order, number or correctness
of executions. The observation uses each packet's value and additionally
retains a predicate on the entire packet, including its caller bindings.

The realization covers the pure written-order fragment, with quoted
input ports, arbitrary superpositions and saved binders, nested
first-answer operations and completed collections. It places no limit on
recursive depth. No statement about host instruction cost follows.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealization

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Machines
open Unifying (Answer)
open SpaceSemantics (Program)
open Streaming Streaming.CallerExtension
open PeTTaFirst (report packets producer)
open Mettapedia.Machines.StoreAndDemand.FirstAnswer (Progress)

universe u
variable {Q : Type u} {L : Layout Q} {p : Program} {base w : World} {P : Equations Q Atom}
  {q : Q} {K : List Frame} {key : Nat} {env : Subst} {post offered : Allowed} {n i : Nat}
  {s t : State} {a : Answer} {k : Context} {r : Report Atom} {ρ : Replies Q Atom}
  {c : Code Q Atom} {e : Atom} {S T : SearchAtoms}

variable {D : Definition Q Atom}

/-- A finite prefix may leave an active agenda. A `.done` report
requires the actual agenda to be empty. -/
def observations (p : Program) (s : State) : SearchAtoms :=
  fun r => ∃ budget, output (advance p budget s) = r

theorem observations_done (p : Program) (s : State) (xs : List Atom) :
    observations p s (.done xs) ↔
      ∃ budget z, Streaming.run p budget s = .complete z ∧ values z.answers = xs := by
  simp [observations, output_done_iff, Streaming.run, PeTTaFirst.observe_complete,
    and_assoc, eq_comm (a := advance _ _ _)]

/-- A structural check of the expression and its called definitions
suffices for equality of all reports of the two systems. -/
theorem reports (impl : Implements L p base P) (body : Body L c env e offered)
    (good : Preserved base w) (key : Nat) :
    observations p (evaluate w key env e []) = c.eval .written (P.runs .written) := by
  funext r
  apply propext
  constructor
  · rintro ⟨i, rfl⟩
    have checked := (sound impl i body (Responds.root ..) good key).2
    rwa [under_root] at checked
  · intro seen
    obtain ⟨i, _, out⟩ := Delivers.root (complete impl body) good key seen
    exact ⟨i, out⟩

theorem preserves (impl : Implements L p base P) (body : Body L c env e offered)
    (good : Preserved base w) (key budget : Nat) :
    Valid base offered (advance p budget (evaluate w key env e [])) :=
  (sound impl budget body (Responds.root ..) good key).1

def request (L : Layout Q) (w : World) (key : Nat) (q : Q) : State :=
  evaluate w key (L.env q) (callTerm L q) []

theorem request_reports (impl : Implements L p base P) (q : Q)
    (good : Preserved base w) (key : Nat) :
    observations p (request L w key q) = P.runs .written q := by
  have shape : Body L (.call q) (L.env q) (callTerm L q) (L.result q) :=
    .call (fun _ h => h)
  rw [request, reports impl shape good, Code.eval]
  funext r
  apply propext
  exact ⟨by rintro (rfl | h); exact .stop _; exact h, Or.inr⟩

theorem request_preserves (impl : Implements L p base P) (q : Q)
    (good : Preserved base w) (key budget : Nat) :
    Valid base (L.result q) (advance p budget (request L w key q)) :=
  preserves impl (.call (fun _ h => h)) good key budget

private theorem rename_quoted (use : Nat) (xs : List Atom) :
    Unifying.rename.renameList use (xs.map quoted) =
      (xs.map (Unifying.rename use)).map quoted := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change Unifying.rename use (quoted x) :: Unifying.rename.renameList use (xs.map quoted) =
      quoted (Unifying.rename use x) :: (xs.map (Unifying.rename use)).map quoted
    rw [ih]
    rfl

/-- Opening an expression renames any free variables in its input ports.
An open query is interpreted at that activation, with one use reserved. -/
theorem scoped_reports (impl : Implements L p base P) (q : Q) {opened : Q}
    (good : Preserved base w) (head : L.head opened = L.head q)
    (ports : L.inputs opened = (L.inputs q).map (Unifying.rename w.uses))
    (empty : L.env opened = []) :
    observations p (enter w (callTerm L q)) = P.runs .written opened := by
  have h := request_reports impl opened (good.update 1) 0
  rw [request, empty, callTerm, head, ports, ← rename_quoted] at h
  exact h

/-- A closed call retains its input terms at the public source entry.
The dispatch proof is valid at the increased allocation supply. -/
theorem public_reports (impl : Implements L p base P) (empty : L.env q = [])
    (good : Preserved base w)
    (ground : Mettapedia.Languages.ProcessCalculi.MORK.isGroundAtom (callTerm L q) = true := by rfl) :
    observations p (enter w (callTerm L q)) = P.runs .written q := by
  have h := request_reports impl q (good.update 1) 0
  rw [request, empty] at h
  rw [enter, Unifying.rename_ground w.uses _ ground]
  exact h

theorem compiled_reports (impl : Implements L p base (compile D)) (q : Q)
    (good : Preserved base w) (key : Nat) :
    observations p (request L w key q) = Reported (D.step .written) q := by
  rw [request_reports impl q good, compile_reports]

theorem compiled_done (impl : Implements L p base (compile D)) (q : Q)
    (good : Preserved base w) (key : Nat) (xs : List Atom) :
    (∃ budget z, Streaming.run p budget (request L w key q) = .complete z ∧
        values z.answers = xs) ↔ Reported (D.step .written) q (.done xs) := by
  rw [← observations_done, compiled_reports impl q good]

def Returns (p : Program) (s : State) (b : Multiset Atom) : Prop :=
  ∃ budget z, Streaming.run p budget s = .complete z ∧ (values z.answers : Multiset Atom) = b

theorem returns_iff (impl : Implements L p base (compile D)) (q : Q)
    (good : Preserved base w) (key : Nat) (b : Multiset Atom) :
    Returns p (request L w key q) b ↔ D.Ends .written q b := by
  constructor
  · rintro ⟨n, z, done, eq⟩
    exact ⟨_, (compiled_done impl q good key _).mp ⟨n, z, done, rfl⟩, eq⟩
  · rintro ⟨xs, seen, rfl⟩
    obtain ⟨n, z, done, same⟩ := (compiled_done impl q good key xs).mpr seen
    exact ⟨n, z, done, by rw [same]⟩

theorem occurrence_count (impl : Implements L p base (compile D)) (q : Q)
    (good : Preserved base w) (key : Nat) {b : Multiset Atom}
    (finished : Returns p (request L w key q) b) (x : Atom) :
    let proves := DerivesUsing D (Reported (D.step .written)) (D q) x
    Finite {t // proves t} ∧ b.count x = Nat.card {t // proves t} ∧
      (x ∈ b ↔ ∃ t, proves t) :=
  count_observed D q ((compile_iff ..).mpr ((returns_iff impl q good key b).mp finished)) x

end Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealization
