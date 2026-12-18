module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleComposition

/-!
# A policy read from space data, through the actual selector

The selector program's three uses are invoked by a mode written in the call. Here the program chooses the
mode itself, from data: `(match modes $m (use $m (color)))` reads every row of the space `modes` into the
name `$m`, and invokes the selector with it. The name is the one `ExampleLiveRevision.letQuery` binds at
scope `0`, so the selector receives its mode bound in the store (`ExampleLiveRevision.ModeArg.bound`).

**The control point** (`modeRead_reaches_control`). One step reads the mode rows and leaves, for each row,
the request `(use $m (color))` with its mode bound, before the selector's equation is chosen
(`control`). This is reached by an actual run.

**The bag at the control point** (`control_outcomes`). Whatever the world, edited or not, every run from
the control point answers the sum over the mode rows read of what each strategy answers: the diagonal of
the operand's values for each `Share` row, their product for each `Fresh` row
(`ExampleLiveRevision.bagSystem`, across every interleaving of the alternatives). So an edit of the mode
rows after the control point changes nothing; the policy was read at the step before.

**From the start** (`modeRead_outcomes`, `modeRead_both`). The bag is fixed by the mode rows present when the
program reads them: with rows `Share` and `Fresh` it is the diagonal plus the product, as for
`ExampleLiveRevision.letQuery`.

The operand here is a bag of values, whose positions are indexed by nothing in the world
(`ExampleLiveRevision.BPos`). For the operand `(match seen $y $y)` the same control point would need the
world-indexed by-need and by-name systems over a store already holding the mode
(`ExampleComposition.readSHandoff`, `SelectorReadStrategies.nameReadSystem` are stated for the mode written
in the call).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.SelectorLiveMode

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage
open Elaboration Toolkit PositionSystems FrameLaws ExampleLiveRevision StoreSupport ExampleComposition

/-! ## The program -/

/-- The address of the space of modes. -/
def modesAddr : MClosed := csym "modes"
def spModes : MData := Rigid.includeTerm (fam mkeys) modesAddr

/-- **The policy read from data**: `(match modes $m (use $m (color)))`. -/
def modeRead : Comp mkeys [] () MTy := .query spModes (mAt 0) (.apply (useOf (mAt 0)))

/-- The two policies a mode row can hold. -/
inductive Policy
  | share
  | fresh

/-- The mode a policy writes in its row. -/
def Policy.mode : Policy → String
  | .share => "Share"
  | .fresh => "Fresh"

/-- What a policy answers for the operand `(superpose vs)`: the diagonal by need, the product by name. -/
def Policy.bag (vs : List MClosed) : Policy → Multiset (Set MClosed)
  | .share => diagBag vs
  | .fresh => prodBag vs vs

/-- The row of a policy. -/
def Policy.row (p : Policy) : Row mkeys [] () := rowOfClosed (csym p.mode)

/-- **The control point**: the request `(use $m (color))` with the mode of `p` read at scope `s`, before the
selector's equation is chosen. -/
def control (s : ℕ) (p : Policy) : Branch mkeys [] () MTy :=
  ⟨[] ++ rowUse s p.row (mAt 0), .eval (.apply (useOf (mAt 0))), [], []⟩

/-- The control point is a position of the selector's system for the bag, for either policy. -/
theorem control_pos (vs : List MClosed) (s : ℕ) :
    ∀ p : Policy, ∃ r, BPos vs (control s p) (p.bag vs) r
  | .share => ⟨_, BPos.s0 (ModeArg.bound 0)⟩
  | .fresh => ⟨_, BPos.f0 (ModeArg.bound 0)⟩

theorem control_futures (vs : List MClosed) (s : ℕ) : ∀ ps : List Policy,
    ∃ R, Futures (D := D) (BPos vs) ((ps.map (control s) : List _) : Multiset _) (ps.map (Policy.bag vs)).sum R
  | [] => ⟨0, by simpa using Futures.zero⟩
  | p :: rest => by
      obtain ⟨r, pos⟩ := control_pos vs s p
      obtain ⟨R, tail⟩ := control_futures vs s rest
      refine ⟨r ::ₘ R, ?_⟩
      simp only [List.map_cons, List.sum_cons, ← Multiset.cons_coe]
      exact Futures.cons pos tail

/-! ## The bag at the control point, and from the start -/

/-- **At the control point the bag is fixed, whatever the world**: in the selector program for the operand
`(superpose vs)`, alternatives that read the policies `ps`, standing at the control point in any world,
answer on every run the sum of what each policy answers, across every interleaving. Edits to the mode rows,
or to any space, after the control point change nothing. -/
theorem control_outcomes (vs : List MClosed) (s : ℕ) (ps : List Policy) (w : World mkeys [] ()) :
    SharedWorld.Outcomes D (Pat (bagBody vs)) supply ⟨w, ((ps.map (control s) : List _) : Multiset _)⟩ =
      {(ps.map (Policy.bag vs)).sum} := by
  obtain ⟨R, futures⟩ := control_futures vs s ps
  exact (bagSystem vs).answer_outcomes
    ⟨R, _, 0, _, (add_zero _).symm, futures, by simp [answers], by simp⟩

theorem modes_addressed : Determines ([] : List (Constraint mkeys [] ())) spModes modesAddr :=
  determines_incl live_nil modesAddr

theorem modes_addr_eq {h : MClosed} (determined : Determines ([] : List (Constraint mkeys [] ())) spModes h) :
    modesAddr = h := by
  obtain ⟨X, tg, σ, -⟩ := (live_nil : Solvable ([] : List (Constraint mkeys [] ())))
  have read := determined.2 tg σ (fun _ member => by cases member)
  rw [spModes, Rigid.instantiate_include] at read
  exact Rigid.include_injective _ _ _ read

/-- **The control point is reached by an actual run**: from any world whose space `modes` holds the rows of
the policies `ps`, one step reads them and leaves one request per row at the control point. -/
theorem modeRead_reaches_control (vs : List MClosed) (ps : List Policy) (w : World mkeys [] ())
    (held : w.spaces modesAddr = ((ps.map Policy.row : List _) : Multiset _)) :
    Runs D (Pat (bagBody vs)) supply ⟨w, {⟨[], .eval modeRead, [], []⟩}⟩
      ⟨w.fresh, ((ps.map (control w.scope) : List _) : Multiset _)⟩ := by
  have read := Move.query (D := D) (P := Pat (bagBody vs)) (supply := supply) w [] spModes (mAt 0)
    (.apply (useOf (mAt 0))) [] [] modesAddr modes_addressed
  rw [held, Multiset.map_coe, List.map_map] at read
  exact .single (Step.of_eq rfl (add_zero _).symm live_nil read)

/-- **From the start, the bag is fixed by the mode rows read**: from any world whose space `modes` holds the
rows of the policies `ps`, every run of `(match modes $m (use $m (color)))` answers the sum of what each
policy answers. -/
theorem modeRead_outcomes (vs : List MClosed) (ps : List Policy) (w : World mkeys [] ())
    (held : w.spaces modesAddr = ((ps.map Policy.row : List _) : Multiset _)) :
    SharedWorld.Outcomes D (Pat (bagBody vs)) supply ⟨w, {⟨[], .eval modeRead, [], []⟩}⟩ =
      {(ps.map (Policy.bag vs)).sum} := by
  have read := Move.query (D := D) (P := Pat (bagBody vs)) (supply := supply) w [] spModes (mAt 0)
    (.apply (useOf (mAt 0))) [] [] modesAddr modes_addressed
  rw [held, Multiset.map_coe, List.map_map] at read
  rw [outcomes_single (b := ⟨[], .eval modeRead, [], []⟩) live_nil read fun _ _ m => by
    obtain ⟨h, det, rfl, rfl⟩ := query_inv m
    obtain rfl := modes_addr_eq det
    refine ⟨rfl, ?_⟩
    rw [held, Multiset.map_coe, List.map_map]]
  exact control_outcomes vs w.scope ps w.fresh

/-- **Both modes**: with the rows `Share` and `Fresh` the program answers the diagonal and the product,
as the mode chosen by `(superpose Share Fresh)` does (`ExampleLiveRevision.let_bag`). -/
theorem modeRead_both (vs : List MClosed) (w : World mkeys [] ())
    (held : w.spaces modesAddr = (([Policy.share, Policy.fresh].map Policy.row : List _) : Multiset _)) :
    SharedWorld.Outcomes D (Pat (bagBody vs)) supply ⟨w, {⟨[], .eval modeRead, [], []⟩}⟩ =
      {diagBag vs + prodBag vs vs} := by
  rw [modeRead_outcomes vs _ w held]
  simp [Policy.bag]

/-- **An edit of the mode rows before the read changes the bag; after it, nothing**: reading only `Share`
answers the diagonal; but once the rows `Share` and `Fresh` have been read, any world at the control point
answers the diagonal and the product. -/
theorem modeRead_edit (vs : List MClosed) (w w' : World mkeys [] ())
    (onlyShare : w.spaces modesAddr = (([Policy.share].map Policy.row : List _) : Multiset _)) (s : ℕ) :
    SharedWorld.Outcomes D (Pat (bagBody vs)) supply ⟨w, {⟨[], .eval modeRead, [], []⟩}⟩ = {diagBag vs} ∧
      SharedWorld.Outcomes D (Pat (bagBody vs)) supply
          ⟨w', (([Policy.share, Policy.fresh].map (control s) : List _) : Multiset _)⟩ =
        {diagBag vs + prodBag vs vs} := by
  refine ⟨?_, ?_⟩
  · rw [modeRead_outcomes vs _ w onlyShare]
    simp [Policy.bag]
  · rw [control_outcomes vs s _ w']
    simp [Policy.bag]

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.SelectorLiveMode
