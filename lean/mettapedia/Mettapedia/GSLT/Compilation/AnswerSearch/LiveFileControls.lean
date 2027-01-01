module

public import Mettapedia.GSLT.Compilation.AnswerSearch.LiveFileScript

/-!
# Edits, repeated unfolding and reflective queries

An insertion creates two occurrences at a previously empty name.
A one-pass private client still performs a live call. One more pass
captures the old absence unless it is revalidated.

A second example changes a resolution path without changing any leaf
space. The last example reads the equation through an argument already
bound by the caller.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.LiveFile.Controls

inductive Name where
  | outer | relay | changing
  deriving DecidableEq

open Name

def page (filled : Bool) : Equations Name Nat
  | outer => .call relay
  | relay => .call changing
  | changing => if filled then .superpose (.quote 7) (.quote 7) else .empty

def keep (n : Name) : Bool := decide (n = outer)

def relayOnly : Pass Name := fun q i => keep q && decide (i = relay)

def secondPass : Pass Name := fun q i => keep q && decide (i = changing)

theorem one_pass_valid (b : Bool) : Valid (page false) (page b) [relayOnly] keep := by
  intro q h i hit
  have head : q = outer := of_decide_eq_true h
  subst q
  rcases hit with rfl|⟨j,call,_,rfl⟩
  · rfl
  · obtain rfl : j = relay := call
    rfl

theorem private_client : prepare (page false) [relayOnly] outer = .call changing := rfl

theorem second_captures : needs (page false) [secondPass,relayOnly] outer changing :=
  .inr ⟨changing,rfl,rfl,.inl rfl⟩

theorem cannot_reuse_after_edit :
    ¬ValidAt (page false) (page true) [secondPass,relayOnly] keep outer := by
  intro ok
  have impossible := ok outer .start rfl _ second_captures
  cases impossible

def stale := plan (page false) (page true) [secondPass,relayOnly] keep

theorem stale_omits_both :
    stale.runs .written outer (.done []) ∧
    (page true).runs .written outer (.done [7,7]) ∧
    ¬stale.runs .written outer (.done [7,7]) := by
  have old : stale.runs .written outer (.done []) := (Stream.end_iff ..).mpr ⟨1,rfl⟩
  exact ⟨old,(Stream.end_iff ..).mpr ⟨3,rfl⟩,
    fun wrong => by cases Stream.unique_end _ _ old wrong⟩

/-- Structural equality is a sufficient test, not a necessity. The
new body may itself be a correct inlining of the old one. -/
theorem equivalent_edit (o : Order) :
    let updated := (page true).inlineProgram relayOnly
    ¬ValidAt (page true) updated [] (fun _ => true) outer ∧
      (plan (page true) updated [] (fun _ => true)).runs o outer = updated.runs o outer := by
  refine ⟨?_,congrFun (Equations.inline_correct (page true) o relayOnly).symm outer⟩
  intro ok
  have impossible := ok outer .start rfl outer rfl
  cases impossible

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics (Equation)

def script : Script Bool Unit Name Nat (List Nat × List Nat) :=
  .ask .written outer fun before => .edit (fun _ => true)
    (.ask .written outer fun after => .result (before,after))

/-- The file sees the old miss, the insertion and both new copies. -/
theorem insertion (publicRows : Visible Bool Unit) :
    Script.Runs publicRows (fun b => plan (page false) (page b) [relayOnly] keep)
      script false ([],[7,7]) true := by
  have ok := Script.private_checked (source := page) (reuse := fun _ => keep)
    one_pass_valid publicRows script false
  exact (ok.correct _ _).mp ⟨[],(Stream.end_iff ..).mpr ⟨3,rfl⟩,
    [7,7],stale_omits_both.2.1,rfl,rfl⟩

/-- After removal the same plan still dispatches to the empty bucket. -/
theorem removal :
    (plan (page false) (page false) [relayOnly] keep).runs .written outer (.done []) ∧
    (plan (page true) (page false) [secondPass,relayOnly] keep).runs .written outer (.done [7,7]) :=
  ⟨(Stream.end_iff ..).mpr ⟨2,rfl⟩,(Stream.end_iff ..).mpr ⟨1,rfl⟩⟩

section Resolution

open Mettapedia.GSLT.Contracts.LiveTheoryProjections
open Mettapedia.Machines.ReadOnlyQuery (Program)

def yieldRows : List Nat → Code Unit Nat
  | [] => .empty
  | x :: xs => .superpose (.quote x) (yieldRows xs)

def imports : Loader Bool Unit Nat Unit Nat :=
  fun _ => Mettapedia.Machines.ReadOnlyQuery.map yieldRows (resolve false .equation ())

def view (b : Bool) : Equations Unit Nat :=
  load oneAlias imports (fun _ => route b)

/-- A rebind from one space to another can change multiplicity.
Rechecking only leaf rows would permit stale dispatch. -/
theorem alias_changes :
    (∀ s, read oneAlias (route false) (.named s .equation ()) =
      read oneAlias (route true) (.named s .equation ())) ∧
    (view false).runs .written () (.done [1]) ∧
    (view true).runs .written () (.done [2,2]) ∧
    reuseRows oneAlias imports (fun _ => route false) (fun _ => route true) (fun _ => [()]) () =
      false :=
  ⟨changed_import_path.1,(Stream.end_iff ..).mpr ⟨1,rfl⟩,
    (Stream.end_iff ..).mpr ⟨1,rfl⟩,by decide +kernel⟩

theorem alias_repaired :
    Equations.runs (plan (view false) (view true) []
      (reuseRows oneAlias imports (fun _ => route false) (fun _ => route true) (fun _ => [()])))
      .written () (.done [2,2]) := by
  have h := rechecked (passes := []) oneAlias imports (fun _ => route false)
    (fun _ => route true) (fun _ => [()]) (by rintro ⟨⟩ ⟨⟩ _; simp) .written
  unfold view
  rw [h]
  exact alias_changes.2.2.1

end Resolution

section Reflection

open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics (query)

def row (body : Atom) := (Equation.mk "f" [.symbol "a"] body).toAtom

def pattern : Atom :=
  .expression [.symbol "=", .expression [.var "head",.symbol "a"],.symbol "new"]

def arguments : Subst := [("head",.symbol "f")]

/-- A formal already has a value. The instantiated pattern matches
a newly exposed equation. A changed row must be tested on both sides. -/
theorem bound_pattern :
    let pat := applySubst arguments pattern
    let old := [row (.symbol "old"),row (.symbol "new")]
    let new := [row (.symbol "new"),row (.symbol "new")]
    query old pat (.symbol "yes") = [.symbol "yes"] ∧
    query new pat (.symbol "yes") = [.symbol "yes",.symbol "yes"] ∧
    ¬Aligned pat old new := by
  have before : query [row (.symbol "old"),row (.symbol "new")] (applySubst arguments pattern)
      (.symbol "yes") = [.symbol "yes"] := by decide +kernel
  have after : query [row (.symbol "new"),row (.symbol "new")] (applySubst arguments pattern)
      (.symbol "yes") = [.symbol "yes",.symbol "yes"] := by decide +kernel
  refine ⟨before,after,?_⟩
  intro ok
  have eq := ok.same (.symbol "yes")
  rw [before,after] at eq
  cases eq

end Reflection
end Mettapedia.GSLT.Compilation.AnswerSearch.LiveFile.Controls
