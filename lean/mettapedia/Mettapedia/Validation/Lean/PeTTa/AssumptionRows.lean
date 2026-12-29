module

public import Mettapedia.Validation.Lean.PeTTa.Ground
public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Constructors

/-!
# Reading the final assumptions

The final response requires a closed question and a complete collection
of the assumption space. The read is exact, with no change to the store.
This separates the provenance of the identifiers from their spelling.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (form Returns Applies Definition)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

open Serial (Gives Invokes Computes Finishes FunctionAt)
open SpaceSemantics (Cases matchValue matchBinding)
open Serial (casesOn singletonPattern)

open Serial (Clause rowsAt)

def assumption (id : Atom) := form "Assumption" [id]
def assumptionPattern := assumption (.var "c")
def readAssumptions := form "collapse" [form "match"
  [.symbol "&kernel:assumptions", assumptionPattern, .var "c"]]
def endReply := form "let" [.symbol "Nothing", form "get-state" [.symbol "&kernel:asked"],
  assuming readAssumptions]

def idsAt (s : State) : List Atom :=
  (rowsAt s assumptionSlot).filterMap fun row =>
    (matchValue [] assumptionPattern row).map fun env => applySubst env (.var "c")

structure ResponseCode (p : Program) : Prop where
  ground : GroundCode p
  endClause : Clause p "kernel:answer" [.symbol "End",.var "_policy"] endReply
  constructor : Serial.callable p "Assuming" = false

variable {p : Program} {s t : State} {ans : Atom} {n : Nat}

theorem idsAt_of_rows (s : State) (ids : List Atom)
    (present : rowsAt s assumptionSlot = ids.map assumption) : idsAt s = ids := by
  rw [idsAt, present]
  suffices ∀ xs : List Atom, (xs.map assumption).filterMap (fun row =>
      (matchValue [] assumptionPattern row).map fun env => applySubst env (.var "c")) = xs from this ids
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.filterMap_cons]
    have first : matchValue [] assumptionPattern (assumption x) = some [("c", x)] := by
      with_unfolding_all rfl
    rw [first]
    change x :: _ = _
    rw [ih]


/-- Reading the rows keeps the same names in every binding
environment that leaves the result variable fresh. -/
theorem row_at {b : Subst} (free : b.lookup "c" = none) (row : Atom) :
    (matchValue b assumptionPattern row).map (fun env => applySubst env (.var "c")) =
      (matchValue [] assumptionPattern row).map (fun env => applySubst env (.var "c")) := by
  by_cases shape : ∃ c, row = assumption c
  · obtain ⟨c,rfl⟩ := shape
    have result {e : Subst} (fresh : e.lookup "c" = none) :
        matchValue e assumptionPattern (assumption c) = some (("c",c)::e) := by
      rw [assumptionPattern,assumption,assumption,Serial.match_tuple (by decide)]
      simp only [matchValue.matchValues,Serial.match_fresh fresh,bind,Option.bind]
    rw [result free,result rfl]
    rfl
  · have absent (e : Subst) : matchValue e assumptionPattern row = none := by
      cases h : matchValue e assumptionPattern row with
      | none => rfl
      | some found =>
        obtain ⟨c,eq,_⟩ := Serial.capture_form (by decide) h
        exact (shape ⟨c,eq⟩).elim
    rw [absent,absent]

theorem collect_ids (p : Program) (s : State) {b : Subst} (free : b.lookup "c" = none) :
    Returns p s b readAssumptions s [.expression (idsAt s)] := by
  have eq :
      (fun row => (matchValue b assumptionPattern row).map (fun env => applySubst env (.var "c"))) =
      (fun row => (matchValue [] assumptionPattern row).map (fun env => applySubst env (.var "c"))) :=
    funext (row_at free)
  rw [idsAt,← eq]
  exact Returns.query (rows := rowsAt s assumptionSlot) (Returns.symbol _ _ _ "&kernel:assumptions")
      rfl (fun e => applySubst e (.var "c")) (fun _ env _ => Returns.variable p s env "c")

theorem ResponseCode.end_exact (code : ResponseCode p)
    (run : Invokes p s "kernel:hear" [.symbol "End"] t [ans]) :
    s.cells "&kernel:asked" = some (.symbol "Nothing") ∧
    ans = assuming (.expression (idsAt s)) ∧ t = s := by
  have reached := code.endClause.invoked (b := [("_policy",FileSyntax.mode)]) (by with_unfolding_all rfl)
    (code.ground.heard run).2
  obtain ⟨mid, value, env, read, bound, response⟩ := Gives.bind reached
  obtain ⟨cell, same⟩ := read.get
  rw [SpaceSemantics.matchBinding_ordinary _ _ _ (by intro _ eq; cases eq)] at bound
  obtain ⟨rfl, rfl⟩ := Serial.match_symbol bound
  subst mid
  obtain ⟨payload, obtained, answer⟩ := Gives.unary rfl code.constructor response
  obtain ⟨unchanged, exactList⟩ := obtained.identify (collect_ids p s rfl)
  cases exactList
  exact ⟨cell, answer, unchanged⟩

theorem Finished.nothing_pending (code : ResponseCode p) (finish : Finished p s n t ans) :
    s.cells "&kernel:asked" = some (.symbol "Nothing") := by
  cases finish with
  | bare _ heard | names _ _ heard _ => exact (code.end_exact heard).1

theorem Finished.empty_iff {extra : Option Atom} (code : ResponseCode p)
    (finish : Finished p s n t (verified n extra)) :
    extra = none ↔ idsAt s = [] := by
  generalize eq : verified n extra = answer at finish
  cases finish with
  | bare _ heard =>
    obtain ⟨_, rfl⟩ := verified_inj eq
    have result := (code.end_exact heard).2.1
    simp [assuming, form] at result
    simp [← result]
  | names _ nonempty heard _ =>
    obtain ⟨_, rfl⟩ := verified_inj eq
    have result := (code.end_exact heard).2.1
    simp [assuming, form] at result
    simp [result] at nonempty
    simp [nonempty]

theorem Finished.disclosed {printed : Atom} (code : ResponseCode p)
    (finish : Finished p s n t (verified n (some printed))) :
    idsAt s ≠ [] ∧ Invokes p s "check:spelled-all" [.expression (idsAt s)] t [printed] := by
  have notNil := mt (finish.empty_iff code).mpr (by simp)
  generalize eq : verified n (some printed) = answer at finish
  cases finish with
  | bare => cases (verified_inj eq).2
  | names _ _ heard spell =>
    cases (verified_inj eq).2
    obtain ⟨_, answerEq, same⟩ := code.end_exact heard
    simp [assuming, form] at answerEq
    rw [same, answerEq] at spell
    exact ⟨notNil, spell⟩

end Mettapedia.Validation.Lean.PeTTa
