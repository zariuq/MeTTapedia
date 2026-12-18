module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleComposition

/-!
# Through the actual selector, a write-then-read operand answers by its history

The selector program's resampling use `(use Fresh (color))` runs `(color)` at each use. With `(color)`
defined as `(add-atom seen A (match seen $y $y))`, the second run reads the row the first run wrote, as
well as its own. From the empty world every run answers `(Pair A A)` twice (`name_write_outcomes`), not
once as the product of the marginals of one run would (`ExampleComposition.twoCalls_not_marginals` is the
same phenomenon on the written-out calls).

**The three strategies** (`selector_write_strategies`, `pat_write_strategies`). By need and by value the
operand runs once: every run answers `(Pair A A)` once (`need_write_outcomes`, `value_write_outcomes`). By
name it runs at each use, and the second run reads both writes: twice (`name_write_outcomes`). So the
strategies differ (`write_value_ne_name`), and by name is not the product of the operand's marginal
(`name_write_not_marginals`).

**The stores.** Each write stores its atom with the store of the alternative that writes it, and a read of
that row copies the store. Assignments reading the selector's held code names as `(color)` and every other
name as `A` solve every store of the runs, copies included (`sel`, `selV`, `selS`, with `sel_copy`,
`selV_copy`, `selS_copy`). The second by-name run needs a principal solution of a store holding a copy of
the first use's store; it reads every name as what the store forces (`principal_S1`).

**The proofs.** Every step before the last reads is forced, beside dead alternatives
(`ExampleComposition.outcomes_single_dead`); by value and by need the run ends with one finished
alternative (`outcomes_finished_dead`), by name with two readers predicted by `tailWSystem`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.SelectorWriteHistory

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage
open Elaboration Toolkit PositionSystems FrameLaws ExampleLiveRevision StoreSupport ExampleComposition

variable {Q : Program mkeys [] () MTy} {supply : ℕ → MClosed}

/-! ## An assignment solving every store of the run -/

/-- Held code names, at the resampling selector's site, read as `(color)`; every other name as `A`. -/
noncomputable def sel : Assignment (fam mkeys) (fam mkeys) := fun x =>
  if x.key.site = [102] then tupleAt [symAt "color"] else symAt "A"

theorem sel_code (sc : List ℕ) : instantiate sel (foD sc [102] 0) = color := by
  rw [instantiate_foD]
  show (if [102] = [102] then tupleAt [symAt "color"] else symAt "A") = _
  split
  · rfl
  · exact absurd rfl ‹¬ ([102] : List ℕ) = [102]›

theorem sel_other (sc site : List ℕ) (other : site ≠ [102]) : instantiate sel (foD sc site 0) = incl atomA := by
  rw [instantiate_foD]
  show (if site = [102] then tupleAt [symAt "color"] else symAt "A") = _
  split
  · exact absurd ‹site = [102]› other
  · rfl

theorem sel_atom : instantiate sel (incl atomA) = incl atomA := Rigid.instantiate_include sel atomA

/-- Copies keep sites, so `sel` reads a copy as the original. -/
theorem sel_copy (n : ℕ) (t : MData) : instantiate sel (instantiate (copyAt mkeys n) t) = instantiate sel t := by
  rw [instantiate_comp]
  refine StoreSupport.instantiate_congr _ _ t fun x _ => ?_
  show instantiate sel (generator (fam mkeys) ⟨n :: x.scopes, x.key⟩) = sel x
  rw [instantiate_generator]
  rfl

theorem models_sel_copy {K : List (Constraint mkeys [] ())} (n : ℕ) (solved : Models sel K) :
    Models sel (copyStore n K) := by
  intro c member
  obtain ⟨c₀, member₀, rfl⟩ := List.mem_map.mp member
  rw [sel_copy, sel_copy]
  exact solved c₀ member₀

/-- A row holding `A`, written with a store `sel` solves, read at scope `n` into a name away from the code
site. -/
theorem models_sel_rowUse {K : List (Constraint mkeys [] ())} (n : ℕ) (solved : Models sel K) (sc site : List ℕ)
    (other : site ≠ [102]) : Models sel (rowUse n ⟨incl atomA, K⟩ (foD sc site 0)) := by
  rw [rowUse, models_append]
  refine ⟨models_sel_copy n solved, fun c member => ?_⟩
  rw [List.mem_singleton] at member
  subst member
  show instantiate sel (foD sc site 0) = instantiate sel (instantiate (copyAt mkeys n) (incl atomA))
  rw [sel_copy, sel_atom, sel_other sc site other]

theorem models_sel_snoc {K : List (Constraint mkeys [] ())} {a b : MData} (solved : Models sel K)
    (same : instantiate sel a = instantiate sel b) : Models sel (K ++ [(a, b)]) := by
  refine (models_append sel _ _).mpr ⟨solved, fun c member => ?_⟩
  rw [List.mem_singleton] at member
  subst member
  exact same

/-! ## The stores of the by-name run -/

/-- The resampling selector's store at scope `0`, as `(color)` is called. -/
abbrev H0 : List (Constraint mkeys [] ()) := headF 0

/-- The first run's row: `A`, with the store of the first use. -/
def row1 : Row mkeys [] () := ⟨incl atomA, H0⟩

/-- The first use after reading its row at scope `2`, with the read copied at `1`. -/
def K1 : List (Constraint mkeys [] ()) := H0 ++ rowUse 2 row1 (foD [1] [15] 0)

/-- After binding the first use at scope `3`, and as `(color)` is called again. -/
def S1 : List (Constraint mkeys [] ()) := store1 0 (rowUse 2 row1 (foD [1] [15] 0)) (foD [1] [15] 0) 3
def H2 : List (Constraint mkeys [] ()) := head2 0 (rowUse 2 row1 (foD [1] [15] 0)) (foD [1] [15] 0) 3

/-- The second run's row: `A`, with the store of the second use. -/
def row2 : Row mkeys [] () := ⟨incl atomA, H2⟩

theorem sel_H0 : Models sel H0 := by
  intro c member
  simp only [H0, headF, colorStoreF, callFIn, List.nil_append, List.mem_append, List.mem_singleton] at member
  rcases member with rfl | rfl
  · show tupleAt [instantiate sel (sym "use"), instantiate sel (sym "Fresh"), instantiate sel (codeFAt 0)] =
      tupleAt [instantiate sel (sym "use"), instantiate sel (sym "Fresh"), instantiate sel color]
    rw [codeFAt, sel_code]
    rfl
  · rfl

theorem sel_K1 : Models sel K1 :=
  (models_append sel _ _).mpr ⟨sel_H0, models_sel_rowUse 2 sel_H0 [1] [15] (by decide)⟩

theorem sel_S1 : Models sel S1 := by
  show Models sel ((H0 ++ rowUse 2 row1 (foD [1] [15] 0)) ++ [(aFIn 0 3, foD [1] [15] 0)])
  refine models_sel_snoc sel_K1 ?_
  rw [aFIn, sel_other [3, 0] [1, 102, 1] (by decide), sel_other [1] [15] (by decide)]

theorem sel_H2 : Models sel H2 := by
  show Models sel (S1 ++ [(color, color)])
  exact models_sel_snoc sel_S1 rfl


/-! ## The second run: a principal solution, and the final readers -/

/-- The held code names and the first use's names, read as a principal solution of the store `S1`. -/
def tableS1 : List ((List ℕ × List ℕ × ℕ) × MData) :=
  [(([0], [102], 0), color), (([2, 0], [102], 0), color), (([1], [15], 0), incl atomA),
    (([3, 0], [1, 102, 1], 0), incl atomA)]

theorem S1_eq : S1 = [(tuple [sym "use", sym "Fresh", foD [0] [102] 0], useOf (sym "Fresh")), (color, color),
    (tuple [sym "use", sym "Fresh", foD [2, 0] [102] 0], useOf (sym "Fresh")), (color, color),
    (foD [1] [15] 0, incl atomA), (foD [3, 0] [1, 102, 1] 0, foD [1] [15] 0)] := by
  rfl

theorem S1_names {x : Name mkeys} (member : x ∈ storeSupport S1) :
    x = fo [0] [102] 0 ∨ x = fo [2, 0] [102] 0 ∨ x = fo [1] [15] 0 ∨ x = fo [3, 0] [1, 102, 1] 0 := by
  rw [S1_eq] at member
  simp [storeSupport, useOf, color, support_tuple, support_sym, support_foD, support_inclM] at member
  tauto

theorem principal_S1 : Principal S1 (bindNames tableS1) := by
  refine principal_bindNames ((models_congr (bindNames tableS1) sel fun x occurs => ?_).mpr sel_S1) ?_
  · rcases S1_names occurs with rfl | rfl | rfl | rfl <;> rfl
  · intro entry member X target σ solved
    rw [S1_eq] at solved
    simp only [tableS1, List.mem_cons, List.not_mem_nil, or_false] at member
    have head0 := held_entails (mode := "Fresh") (sc := [0]) (site := [102]) (y := sym "Fresh") σ (by simp) solved
    have head2 := held_entails (mode := "Fresh") (sc := [2, 0]) (site := [102]) (y := sym "Fresh") σ (by simp) solved
    have readY : instantiate σ (foD [1] [15] 0) = instantiate σ (incl atomA) :=
      solved (foD [1] [15] 0, incl atomA) (by simp)
    have bindA : instantiate σ (foD [3, 0] [1, 102, 1] 0) = instantiate σ (foD [1] [15] 0) :=
      solved (foD [3, 0] [1, 102, 1] 0, foD [1] [15] 0) (by simp)
    rcases member with rfl | rfl | rfl | rfl
    · exact head0
    · exact head2
    · rw [← instantiate_foD σ [1] [15] 0]
      exact readY
    · rw [← instantiate_foD σ [3, 0] [1, 102, 1] 0]
      exact bindA.trans readY

/-- The final readers' stores: the second use's store after reading the row `r` at scope `5`. -/
def LW (r : Row mkeys [] ()) : List (Constraint mkeys [] ()) := H2 ++ rowUse 5 r (foD [4] [15] 0)

/-- Rows holding `A` with stores that `sel` solves. -/
def SelRow (r : Row mkeys [] ()) : Prop := r.atom = incl atomA ∧ Models sel r.store

theorem sel_LW {r : Row mkeys [] ()} (row : SelRow r) : Models sel (LW r) := by
  obtain ⟨atom, store⟩ := r
  obtain ⟨atomEq, solved⟩ := row
  change atom = incl atomA at atomEq
  subst atomEq
  exact (models_append sel _ _).mpr ⟨sel_H2, models_sel_rowUse 5 solved [4] [15] (by decide)⟩

theorem sel_LWb {r : Row mkeys [] ()} (row : SelRow r) (m : ℕ) :
    Models sel (LW r ++ [(bFIn 0 m, foD [4] [15] 0)]) := by
  refine models_sel_snoc (sel_LW row) ?_
  rw [bFIn, sel_other _ _ (by decide), sel_other _ _ (by decide)]

/-- In the final readers' stores, the first use holds `A` and the second read holds `A`. -/
theorem LW_determines {r : Row mkeys [] ()} (row : SelRow r) (m : ℕ) :
    Determines (LW r ++ [(bFIn 0 m, foD [4] [15] 0)]) (tuple [sym "Pair", aFIn 0 3, bFIn 0 m])
      (ctuple [csym "Pair", atomA, atomA]) := by
  have live : Solvable (LW r ++ [(bFIn 0 m, foD [4] [15] 0)]) := ⟨_, _, sel, sel_LWb row m⟩
  refine determines_pair ⟨live, fun target σ solved => ?_⟩ ⟨live, fun target σ solved => ?_⟩
  · have inS1 : ∀ c ∈ S1, c ∈ LW r ++ [(bFIn 0 m, foD [4] [15] 0)] := fun c member =>
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ member))
    have bindA : instantiate σ (aFIn 0 3) = instantiate σ (foD [1] [15] 0) :=
      solved (aFIn 0 3, foD [1] [15] 0) (inS1 _ (by rw [S1_eq]; simp [aFIn]))
    have readY : instantiate σ (foD [1] [15] 0) = instantiate σ (incl atomA) :=
      solved (foD [1] [15] 0, incl atomA) (inS1 _ (by rw [S1_eq]; simp))
    rw [bindA, readY, incl, Rigid.instantiate_include]
  · obtain ⟨atom, store⟩ := r
    obtain ⟨atomEq, -⟩ := row
    change atom = incl atomA at atomEq
    subst atomEq
    have bindB : instantiate σ (bFIn 0 m) = instantiate σ (foD [4] [15] 0) :=
      solved _ (List.mem_append_right _ (List.mem_singleton_self _))
    have readY : instantiate σ (foD [4] [15] 0) = instantiate σ (instantiate (copyAt mkeys 5) (incl atomA)) :=
      solved _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _))))
    rw [bindB, readY, incl, Rigid.instantiate_include, Rigid.instantiate_include]

/-- The positions of the final readers: about to return the value read, holding it, the pair bound, and
the pair returned. -/
inductive TailW : Branch mkeys [] () D.Ty → Multiset (Set MClosed) → ℕ → Prop
  | reading {r : Row mkeys [] ()} : SelRow r →
      TailW ⟨LW r, .eval (.ret (foD [4] [15] 0)), [frameBFAt 0 3], []⟩ {pairOf atomA atomA} 3
  | read {r : Row mkeys [] ()} : SelRow r →
      TailW ⟨LW r, .value (foD [4] [15] 0), [frameBFAt 0 3], []⟩ {pairOf atomA atomA} 2
  | bound {r : Row mkeys [] ()} (m : ℕ) : SelRow r →
      TailW ⟨LW r ++ [(bFIn 0 m, foD [4] [15] 0)], .eval (.ret (tuple [sym "Pair", aFIn 0 3, bFIn 0 m])), [], []⟩
        {pairOf atomA atomA} 1
  | done {r : Row mkeys [] ()} (m : ℕ) : SelRow r →
      TailW ⟨LW r ++ [(bFIn 0 m, foD [4] [15] 0)], .value (tuple [sym "Pair", aFIn 0 3, bFIn 0 m]), [], []⟩
        {pairOf atomA atomA} 0

/-- **The final readers answer `(Pair A A)` each**, whatever the world. -/
noncomputable def tailWSystem : PredictionSystem D Q supply (answers (D := D)) :=
  PredictionSystem.ofAnswers TailW
    (by
      intro b G r pos
      cases pos with
      | reading row => exact ⟨_, _, sel, sel_LW row⟩
      | read row => exact ⟨_, _, sel, sel_LW row⟩
      | bound m row => exact ⟨_, _, sel, sel_LWb row m⟩
      | done m row => exact ⟨_, _, sel, sel_LWb row m⟩)
    (by
      intro b G r w w' bs pos moved
      cases pos with
      | reading row =>
          obtain ⟨rfl, rfl⟩ := ret_inv moved
          exact ⟨_, 0, {2}, (add_zero _).symm, Futures.single (TailW.read row), by simp, by simp⟩
      | read row =>
          obtain ⟨rfl, rfl⟩ := letBind_inv moved
          exact ⟨_, 0, {1}, (add_zero _).symm, Futures.single (TailW.bound w.scope row), by simp, by simp⟩
      | bound m row =>
          obtain ⟨rfl, rfl⟩ := ret_inv moved
          exact ⟨_, 0, {0}, (add_zero _).symm, Futures.single (TailW.done m row), by simp, by simp⟩
      | done m row => exact (finished_no_move moved).elim)
    (by
      intro b G r pos unfinished w
      cases pos with
      | reading row => exact ⟨_, _, .ret _ _ _ _ _⟩
      | read row => exact ⟨_, _, .letBind _ _ _ _ _ _ _ _⟩
      | bound m row => exact ⟨_, _, .ret _ _ _ _ _⟩
      | done m row => exact absurd ⟨rfl, _, rfl⟩ unfinished)
    (by
      intro b G r pos finished
      cases pos with
      | reading row => exact absurd finished.1 (List.cons_ne_nil _ _)
      | read row => exact absurd finished.1 (List.cons_ne_nil _ _)
      | bound m row =>
          obtain ⟨-, t, focus⟩ := finished
          cases focus
      | done m row =>
          show {pairOf atomA atomA} = {Branch.answer (D := D) _}
          rw [answer_of_determines rfl (LW_determines row m)]
          rfl)


/-! ## The run, from the selector's start -/

/-- The space `seen` after the first run's write, and after the second's. -/
noncomputable def W1 : MClosed → Multiset (Row mkeys [] ()) := setSpace sp seenAddr (sp seenAddr + {row1})
noncomputable def W2 : MClosed → Multiset (Row mkeys [] ()) := setSpace W1 seenAddr (W1 seenAddr + {row2})

theorem W1_seen : W1 seenAddr = {row1} := by
  rw [W1, setSpace_same]
  exact zero_add _

theorem W2_seen : W2 seenAddr = {row1} + {row2} := by
  rw [W2, setSpace_same, W1_seen]

/-- The final reader of the row `r`. -/
def readingW (r : Row mkeys [] ()) : Branch mkeys [] () MTy :=
  ⟨LW r, .eval (.ret (foD [4] [15] 0)), [frameBFAt 0 3], []⟩

/-- **Through the actual selector, a write-then-read operand answers by its history**: in every program
carrying the selector with `(color)` defined as `(add-atom seen A (match seen $y $y))`, from the empty
world, every run of `(use Fresh (color))` answers `(Pair A A)` exactly twice. The first use writes its row
and reads it; the second use writes its own row and reads both. -/
theorem name_write_outcomes (hQ : SelectorProgram Q (writeRead atomA)) :
    SharedWorld.Outcomes D Q supply (start "Fresh") =
      {({pairOf atomA atomA} : Multiset (Set MClosed)) + {pairOf atomA atomA}} := by
  show SharedWorld.Outcomes D Q supply ⟨⟨0, 0, sp⟩, {⟨[], .eval (.apply (useOf (sym "Fresh"))), [], []⟩}⟩ = _
  have liveH0 : Solvable H0 := ⟨_, _, sel, sel_H0⟩
  have liveK1 : Solvable K1 := ⟨_, _, sel, sel_K1⟩
  have liveS1 : Solvable S1 := ⟨_, _, sel, sel_S1⟩
  have liveH2 : Solvable H2 := ⟨_, _, sel, sel_H2⟩
  obtain ⟨bF, aF, splitF, deadF⟩ := hQ.freshSplit
  have matchedF : ∃ e ∈ Q.equations,
      Solvable ([] ++ [(instantiate (copyAt mkeys 0) e.lhs, useOf (sym "Fresh"))]) :=
    ⟨freshE, by rw [splitF]; simp, live_callFIn .written 0⟩
  obtain ⟨eqnF, deadAllF⟩ := call_split_dead (fs := []) (ps := []) splitF (deadF · · 0)
  -- the call of the use, its let, and the run of its code
  have e1 : SharedWorld.Outcomes D Q supply ⟨⟨0, 0, sp⟩, {⟨[], .eval (.apply (useOf (sym "Fresh"))), [], []⟩}⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨1, 0, sp⟩, cb 0 [] (useOf (sym "Fresh")) [] [] freshE ::ₘ
        (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List _) : Multiset _)⟩ := by
    rw [outcomes_single live_nil (Move.apply (D := D) (P := Q) (supply := supply) ⟨0, 0, sp⟩ []
      (useOf (sym "Fresh")) [] [] matchedF) fun _ _ m => apply_inv m matchedF, eqnF]
    rfl
  have e2 : SharedWorld.Outcomes D Q supply ⟨⟨1, 0, sp⟩, cb 0 [] (useOf (sym "Fresh")) [] [] freshE ::ₘ
        (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List _) : Multiset _)⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨1, 0, sp⟩,
        {⟨callFIn [] (sym "Fresh") 0, .eval (.run (codeFAt 0)), [frameAFAt 0], []⟩} +
        (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List _) : Multiset _)⟩ :=
    outcomes_single_dead deadAllF (live_callFIn .written 0) (Move.letStart _ _ _ _ _ _ _ _) fun _ _ m => letStart_inv m
  obtain ⟨θ, principal⟩ := principal_callIn (H := []) (site := [102]) (by decide) ModeArg.written 0
  have code0 : ∀ θ' : Assignment (fam mkeys) (fam mkeys), Principal (callFIn [] (sym "Fresh") 0) θ' →
      instantiate θ' (codeFAt 0) = color := fun θ' principal' =>
    code_of_call (mode := "Fresh") (sc := [0]) (site := [102]) (y := sym "Fresh")
      (List.mem_append_right _ (List.mem_singleton_self _)) principal'.1
  have m3 := Move.run (D := D) (P := Q) (supply := supply) ⟨1, 0, sp⟩ (callFIn [] (sym "Fresh") 0) (codeFAt 0)
    [frameAFAt 0] [] θ principal
  rw [hQ.reflect, code0 θ principal] at m3
  have e3 : SharedWorld.Outcomes D Q supply ⟨⟨1, 0, sp⟩,
        ⟨callFIn [] (sym "Fresh") 0, .eval (.run (codeFAt 0)), [frameAFAt 0], []⟩ ::ₘ
        (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List _) : Multiset _)⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨1, 0, sp⟩,
        {⟨callFIn [] (sym "Fresh") 0, .eval (.apply color), [frameAFAt 0], []⟩} +
        (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List _) : Multiset _)⟩ :=
    outcomes_single_dead deadAllF (live_callFIn .written 0) m3 fun _ _ m => by
      obtain ⟨θ', principal', rfl, rfl⟩ := run_inv m
      rw [hQ.reflect, code0 θ' principal']
      exact ⟨rfl, rfl⟩
  -- the first call of `(color)`
  obtain ⟨bC, aC, splitC, deadC⟩ := hQ.colorSplit
  have matchedC1 : ∃ e ∈ Q.equations,
      Solvable (callFIn [] (sym "Fresh") 0 ++ [(instantiate (copyAt mkeys 1) e.lhs, color)]) :=
    ⟨colorAt (writeRead atomA), by rw [splitC]; simp, liveH0⟩
  obtain ⟨eqnC1, deadAllC1⟩ := call_split_dead (n := 1) (fs := [frameAFAt 0]) (ps := []) splitC
    (deadC · · 1 (callFIn [] (sym "Fresh") 0))
  have e4 : SharedWorld.Outcomes D Q supply ⟨⟨1, 0, sp⟩,
        ⟨callFIn [] (sym "Fresh") 0, .eval (.apply color), [frameAFAt 0], []⟩ ::ₘ
        (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List _) : Multiset _)⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨2, 0, sp⟩,
        (⟨H0, .eval (.add spSeen (incl atomA) (.query spSeen (foD [1] [15] 0) (.ret (foD [1] [15] 0)))),
          [frameAFAt 0], []⟩ ::ₘ
          (((bC ++ aC).map (callBranch D 1 (callFIn [] (sym "Fresh") 0) color [frameAFAt 0] []) : List _) :
            Multiset _)) +
        (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List _) : Multiset _)⟩ := by
    rw [outcomes_single_dead deadAllF (live_callFIn .written 0)
      (Move.apply (D := D) (P := Q) (supply := supply) ⟨1, 0, sp⟩ (callFIn [] (sym "Fresh") 0) color
        [frameAFAt 0] [] matchedC1) fun _ _ m => apply_inv m matchedC1, eqnC1]
    rfl
  -- the dead alternatives so far
  have dead1 : ∀ d : Branch mkeys [] () MTy,
      d ∈ (((bC ++ aC).map (callBranch D 1 (callFIn [] (sym "Fresh") 0) color [frameAFAt 0] []) :
        List (Branch mkeys [] () MTy)) : Multiset (Branch mkeys [] () MTy)) +
      (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List (Branch mkeys [] () MTy)) :
        Multiset (Branch mkeys [] () MTy)) →
      ¬ Solvable d.store := by
    intro d member
    rcases Multiset.mem_add.mp member with inC | inF
    · exact deadAllC1 d inC
    · exact deadAllF d inF
  -- the first write
  have e5 : SharedWorld.Outcomes D Q supply ⟨⟨2, 0, sp⟩,
        ⟨H0, .eval (.add spSeen (incl atomA) (.query spSeen (foD [1] [15] 0) (.ret (foD [1] [15] 0)))),
          [frameAFAt 0], []⟩ ::ₘ
        ((((bC ++ aC).map (callBranch D 1 (callFIn [] (sym "Fresh") 0) color [frameAFAt 0] []) : List _) :
          Multiset _) +
        (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List _) : Multiset _))⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨2, 0, W1⟩,
        {⟨H0, .eval (.query spSeen (foD [1] [15] 0) (.ret (foD [1] [15] 0))), [frameAFAt 0], []⟩} +
        ((((bC ++ aC).map (callBranch D 1 (callFIn [] (sym "Fresh") 0) color [frameAFAt 0] []) : List _) :
          Multiset _) +
        (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List _) : Multiset _))⟩ :=
    outcomes_single_dead dead1 liveH0 (Move.add _ _ _ _ _ _ _ seenAddr (determines_incl liveH0 seenAddr))
      fun _ _ m => by
        obtain ⟨h, det, rfl, rfl⟩ := ExampleComposition.add_inv m
        obtain rfl := addressed_seen liveH0 det
        exact ⟨rfl, rfl⟩
  -- the first read
  have m6 := Move.query (D := D) (P := Q) (supply := supply) ⟨2, 0, W1⟩ H0 spSeen (foD [1] [15] 0)
    (.ret (foD [1] [15] 0)) [frameAFAt 0] [] seenAddr (determines_incl liveH0 seenAddr)
  change Move D Q supply _ _ _ ((W1 seenAddr).map _) at m6
  rw [W1_seen, Multiset.map_singleton] at m6
  have e6 : SharedWorld.Outcomes D Q supply ⟨⟨2, 0, W1⟩,
        ⟨H0, .eval (.query spSeen (foD [1] [15] 0) (.ret (foD [1] [15] 0))), [frameAFAt 0], []⟩ ::ₘ
        ((((bC ++ aC).map (callBranch D 1 (callFIn [] (sym "Fresh") 0) color [frameAFAt 0] []) : List _) :
          Multiset _) +
        (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List _) : Multiset _))⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨3, 0, W1⟩,
        {⟨K1, .eval (.ret (foD [1] [15] 0)), [frameAFAt 0], []⟩} +
        ((((bC ++ aC).map (callBranch D 1 (callFIn [] (sym "Fresh") 0) color [frameAFAt 0] []) : List _) :
          Multiset _) +
        (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List _) : Multiset _))⟩ :=
    outcomes_single_dead dead1 liveH0 m6 fun _ _ m => by
      obtain ⟨h, det, rfl, rfl⟩ := query_inv m
      obtain rfl := addressed_seen liveH0 det
      refine ⟨rfl, ?_⟩
      change ((W1 seenAddr).map _) = _
      rw [W1_seen, Multiset.map_singleton]
      rfl
  -- the first use returns, is bound, and the code runs again
  have e7 : SharedWorld.Outcomes D Q supply ⟨⟨3, 0, W1⟩,
        ⟨K1, .eval (.ret (foD [1] [15] 0)), [frameAFAt 0], []⟩ ::ₘ
        ((((bC ++ aC).map (callBranch D 1 (callFIn [] (sym "Fresh") 0) color [frameAFAt 0] []) : List _) :
          Multiset _) +
        (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List _) : Multiset _))⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨3, 0, W1⟩,
        {⟨K1, .value (foD [1] [15] 0), [frameAFAt 0], []⟩} +
        ((((bC ++ aC).map (callBranch D 1 (callFIn [] (sym "Fresh") 0) color [frameAFAt 0] []) : List _) :
          Multiset _) +
        (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List _) : Multiset _))⟩ :=
    outcomes_single_dead dead1 liveK1 (.ret _ _ _ _ _) fun _ _ m => ret_inv m
  have e8 : SharedWorld.Outcomes D Q supply ⟨⟨3, 0, W1⟩,
        ⟨K1, .value (foD [1] [15] 0), [frameAFAt 0], []⟩ ::ₘ
        ((((bC ++ aC).map (callBranch D 1 (callFIn [] (sym "Fresh") 0) color [frameAFAt 0] []) : List _) :
          Multiset _) +
        (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List _) : Multiset _))⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨4, 0, W1⟩,
        {⟨S1, .eval (.let_ [1, 102, 2] (bFc 0) (.run (codeFAt 0)) (.ret (tuple [sym "Pair", aFIn 0 3, bFc 0]))),
          [], []⟩} +
        ((((bC ++ aC).map (callBranch D 1 (callFIn [] (sym "Fresh") 0) color [frameAFAt 0] []) : List _) :
          Multiset _) +
        (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List _) : Multiset _))⟩ :=
    outcomes_single_dead dead1 liveK1 (.letBind _ _ _ _ _ _ _ _) fun _ _ m => letBind_inv m
  have e9 : SharedWorld.Outcomes D Q supply ⟨⟨4, 0, W1⟩,
        ⟨S1, .eval (.let_ [1, 102, 2] (bFc 0) (.run (codeFAt 0)) (.ret (tuple [sym "Pair", aFIn 0 3, bFc 0]))),
          [], []⟩ ::ₘ
        ((((bC ++ aC).map (callBranch D 1 (callFIn [] (sym "Fresh") 0) color [frameAFAt 0] []) : List _) :
          Multiset _) +
        (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List _) : Multiset _))⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨4, 0, W1⟩,
        {⟨S1, .eval (.run (codeFAt 0)), [frameBFAt 0 3], []⟩} +
        ((((bC ++ aC).map (callBranch D 1 (callFIn [] (sym "Fresh") 0) color [frameAFAt 0] []) : List _) :
          Multiset _) +
        (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List _) : Multiset _))⟩ :=
    outcomes_single_dead dead1 liveS1 (.letStart _ _ _ _ _ _ _ _) fun _ _ m => letStart_inv m
  have codeS1 : ∀ θ' : Assignment (fam mkeys) (fam mkeys), Principal S1 θ' → instantiate θ' (codeFAt 0) = color :=
    fun θ' principal' => code_of_call (mode := "Fresh") (sc := [0]) (site := [102]) (y := sym "Fresh")
      (by rw [S1_eq]; simp) principal'.1
  have m10 := Move.run (D := D) (P := Q) (supply := supply) ⟨4, 0, W1⟩ S1 (codeFAt 0) [frameBFAt 0 3] []
    (bindNames tableS1) principal_S1
  rw [hQ.reflect, codeS1 _ principal_S1] at m10
  have e10 : SharedWorld.Outcomes D Q supply ⟨⟨4, 0, W1⟩,
        ⟨S1, .eval (.run (codeFAt 0)), [frameBFAt 0 3], []⟩ ::ₘ
        ((((bC ++ aC).map (callBranch D 1 (callFIn [] (sym "Fresh") 0) color [frameAFAt 0] []) : List _) :
          Multiset _) +
        (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List _) : Multiset _))⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨4, 0, W1⟩,
        {⟨S1, .eval (.apply color), [frameBFAt 0 3], []⟩} +
        ((((bC ++ aC).map (callBranch D 1 (callFIn [] (sym "Fresh") 0) color [frameAFAt 0] []) : List _) :
          Multiset _) +
        (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List _) : Multiset _))⟩ :=
    outcomes_single_dead dead1 liveS1 m10 fun _ _ m => by
      obtain ⟨θ', principal', rfl, rfl⟩ := run_inv m
      rw [hQ.reflect, codeS1 θ' principal']
      exact ⟨rfl, rfl⟩
  -- the second call of `(color)`
  have matchedC2 : ∃ e ∈ Q.equations, Solvable (S1 ++ [(instantiate (copyAt mkeys 4) e.lhs, color)]) :=
    ⟨colorAt (writeRead atomA), by rw [splitC]; simp, liveH2⟩
  obtain ⟨eqnC2, deadAllC2⟩ := call_split_dead (n := 4) (fs := [frameBFAt 0 3]) (ps := []) splitC (deadC · · 4 S1)
  have e11 : SharedWorld.Outcomes D Q supply ⟨⟨4, 0, W1⟩,
        ⟨S1, .eval (.apply color), [frameBFAt 0 3], []⟩ ::ₘ
        ((((bC ++ aC).map (callBranch D 1 (callFIn [] (sym "Fresh") 0) color [frameAFAt 0] []) : List _) :
          Multiset _) +
        (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List _) : Multiset _))⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨5, 0, W1⟩,
        (⟨H2, .eval (.add spSeen (incl atomA) (.query spSeen (foD [4] [15] 0) (.ret (foD [4] [15] 0)))),
          [frameBFAt 0 3], []⟩ ::ₘ
          (((bC ++ aC).map (callBranch D 4 S1 color [frameBFAt 0 3] []) : List _) : Multiset _)) +
        ((((bC ++ aC).map (callBranch D 1 (callFIn [] (sym "Fresh") 0) color [frameAFAt 0] []) : List _) :
          Multiset _) +
        (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List _) : Multiset _))⟩ := by
    rw [outcomes_single_dead dead1 liveS1
      (Move.apply (D := D) (P := Q) (supply := supply) ⟨4, 0, W1⟩ S1 color [frameBFAt 0 3] [] matchedC2)
      fun _ _ m => apply_inv m matchedC2, eqnC2]
    rfl
  have dead2 : ∀ d : Branch mkeys [] () MTy,
      d ∈ (((bC ++ aC).map (callBranch D 4 S1 color [frameBFAt 0 3] []) : List (Branch mkeys [] () MTy)) :
        Multiset (Branch mkeys [] () MTy)) +
      ((((bC ++ aC).map (callBranch D 1 (callFIn [] (sym "Fresh") 0) color [frameAFAt 0] []) :
        List (Branch mkeys [] () MTy)) : Multiset (Branch mkeys [] () MTy)) +
      (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List (Branch mkeys [] () MTy)) :
        Multiset (Branch mkeys [] () MTy))) →
      ¬ Solvable d.store := by
    intro d member
    rcases Multiset.mem_add.mp member with inC2 | inRest
    · exact deadAllC2 d inC2
    · exact dead1 d inRest
  -- the second write
  have e12 : SharedWorld.Outcomes D Q supply ⟨⟨5, 0, W1⟩,
        ⟨H2, .eval (.add spSeen (incl atomA) (.query spSeen (foD [4] [15] 0) (.ret (foD [4] [15] 0)))),
          [frameBFAt 0 3], []⟩ ::ₘ
        ((((bC ++ aC).map (callBranch D 4 S1 color [frameBFAt 0 3] []) : List _) : Multiset _) +
        ((((bC ++ aC).map (callBranch D 1 (callFIn [] (sym "Fresh") 0) color [frameAFAt 0] []) : List _) :
          Multiset _) +
        (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List _) : Multiset _)))⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨5, 0, W2⟩,
        {⟨H2, .eval (.query spSeen (foD [4] [15] 0) (.ret (foD [4] [15] 0))), [frameBFAt 0 3], []⟩} +
        ((((bC ++ aC).map (callBranch D 4 S1 color [frameBFAt 0 3] []) : List _) : Multiset _) +
        ((((bC ++ aC).map (callBranch D 1 (callFIn [] (sym "Fresh") 0) color [frameAFAt 0] []) : List _) :
          Multiset _) +
        (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List _) : Multiset _)))⟩ :=
    outcomes_single_dead dead2 liveH2 (Move.add _ _ _ _ _ _ _ seenAddr (determines_incl liveH2 seenAddr))
      fun _ _ m => by
        obtain ⟨h, det, rfl, rfl⟩ := ExampleComposition.add_inv m
        obtain rfl := addressed_seen liveH2 det
        exact ⟨rfl, rfl⟩
  -- the second read: both rows
  have m13 := Move.query (D := D) (P := Q) (supply := supply) ⟨5, 0, W2⟩ H2 spSeen (foD [4] [15] 0)
    (.ret (foD [4] [15] 0)) [frameBFAt 0 3] [] seenAddr (determines_incl liveH2 seenAddr)
  change Move D Q supply _ _ _ ((W2 seenAddr).map _) at m13
  rw [W2_seen, Multiset.map_add, Multiset.map_singleton, Multiset.map_singleton, Multiset.singleton_add] at m13
  have e13 : SharedWorld.Outcomes D Q supply ⟨⟨5, 0, W2⟩,
        ⟨H2, .eval (.query spSeen (foD [4] [15] 0) (.ret (foD [4] [15] 0))), [frameBFAt 0 3], []⟩ ::ₘ
        ((((bC ++ aC).map (callBranch D 4 S1 color [frameBFAt 0 3] []) : List _) : Multiset _) +
        ((((bC ++ aC).map (callBranch D 1 (callFIn [] (sym "Fresh") 0) color [frameAFAt 0] []) : List _) :
          Multiset _) +
        (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List _) : Multiset _)))⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨6, 0, W2⟩,
        {readingW row1, readingW row2} +
        ((((bC ++ aC).map (callBranch D 4 S1 color [frameBFAt 0 3] []) : List _) : Multiset _) +
        ((((bC ++ aC).map (callBranch D 1 (callFIn [] (sym "Fresh") 0) color [frameAFAt 0] []) : List _) :
          Multiset _) +
        (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List _) : Multiset _)))⟩ :=
    outcomes_single_dead dead2 liveH2 m13 fun _ _ m => by
      obtain ⟨h, det, rfl, rfl⟩ := query_inv m
      obtain rfl := addressed_seen liveH2 det
      refine ⟨rfl, ?_⟩
      change ((W2 seenAddr).map _) = _
      rw [W2_seen, Multiset.map_add, Multiset.map_singleton, Multiset.map_singleton, Multiset.singleton_add]
      rfl
  rw [e1, e2, Multiset.singleton_add, e3, Multiset.singleton_add, e4, Multiset.cons_add, e5, Multiset.singleton_add,
    e6, Multiset.singleton_add, e7, Multiset.singleton_add, e8, Multiset.singleton_add, e9, Multiset.singleton_add,
    e10, Multiset.singleton_add, e11, Multiset.cons_add, e12, Multiset.singleton_add, e13]
  exact (tailWSystem (Q := Q) (supply := supply)).answer_outcomes
    ⟨{3, 3}, {readingW row1, readingW row2}, _, _, rfl,
      Futures.pair (TailW.reading (r := row1) ⟨rfl, sel_H0⟩) (TailW.reading (r := row2) ⟨rfl, sel_H2⟩),
      by simp [answers], dead2⟩


/-- **Not the product of the marginals**: one run of `(color)` from the empty world answers `A` once
(`ExampleComposition.writeRead_outcomes`), so two independent runs would answer `(Pair A A)` once, as
`prodOf [A]`; through the selector, by name, the runs share the world and the answer comes twice. -/
theorem name_write_not_marginals (hQ : SelectorProgram Q (writeRead atomA)) :
    SharedWorld.Outcomes D Q supply (start "Fresh") ≠ {prodOf [atomA]} := by
  rw [name_write_outcomes hQ, Ne, Set.singleton_eq_singleton_iff]
  intro same
  have counted := congrArg Multiset.card same
  simp [prodOf, rowOf] at counted

/-- **In the selector program itself**: `(color)` defined as `(add-atom seen A (match seen $y $y))` beside the
three uses. -/
theorem pat_name_write_outcomes :
    SharedWorld.Outcomes D (Pat (writeRead atomA)) supply (start "Fresh") =
      {({pairOf atomA atomA} : Multiset (Set MClosed)) + {pairOf atomA atomA}} :=
  name_write_outcomes (patSelector (writeRead atomA))


/-! ## By value: the operand runs once, and answers once -/

/-- Held code names of the by-value selector read as `(color)`; every other name as `A`. -/
noncomputable def selV : Assignment (fam mkeys) (fam mkeys) := fun x =>
  if x.key.site = [103] then tupleAt [symAt "color"] else symAt "A"

theorem selV_code (sc : List ℕ) : instantiate selV (foD sc [103] 0) = color := by
  rw [instantiate_foD]
  show (if [103] = [103] then tupleAt [symAt "color"] else symAt "A") = _
  split
  · rfl
  · exact absurd rfl ‹¬ ([103] : List ℕ) = [103]›

theorem selV_other (sc site : List ℕ) (other : site ≠ [103]) : instantiate selV (foD sc site 0) = incl atomA := by
  rw [instantiate_foD]
  show (if site = [103] then tupleAt [symAt "color"] else symAt "A") = _
  split
  · exact absurd ‹site = [103]› other
  · rfl

theorem selV_copy (n : ℕ) (t : MData) : instantiate selV (instantiate (copyAt mkeys n) t) = instantiate selV t := by
  rw [instantiate_comp]
  refine StoreSupport.instantiate_congr _ _ t fun x _ => ?_
  show instantiate selV (generator (fam mkeys) ⟨n :: x.scopes, x.key⟩) = selV x
  rw [instantiate_generator]
  rfl

theorem models_selV_snoc {K : List (Constraint mkeys [] ())} {a b : MData} (solved : Models selV K)
    (same : instantiate selV a = instantiate selV b) : Models selV (K ++ [(a, b)]) := by
  refine (models_append selV _ _).mpr ⟨solved, fun c member => ?_⟩
  rw [List.mem_singleton] at member
  subst member
  exact same

/-- The by-value run's row: `A`, written with the by-value selector's store. -/
def rowV : Row mkeys [] () := ⟨incl atomA, colorStoreV 0⟩

def KV : List (Constraint mkeys [] ()) := colorStoreV 0 ++ rowUse 2 rowV (foD [1] [15] 0)
def VS : List (Constraint mkeys [] ()) := KV ++ [(vIn 0 3, foD [1] [15] 0)]
def VA : List (Constraint mkeys [] ()) := VS ++ [(aVIn 0 4, vIn 0 3)]
def VB : List (Constraint mkeys [] ()) := VA ++ [(bVIn 0 5, vIn 0 3)]

theorem selV_head : Models selV (colorStoreV 0) := by
  intro c member
  simp only [colorStoreV, callVIn, List.nil_append, List.mem_append, List.mem_singleton] at member
  rcases member with rfl | rfl
  · show tupleAt [instantiate selV (sym "use"), instantiate selV (sym "Value"), instantiate selV (codeVAt 0)] =
      tupleAt [instantiate selV (sym "use"), instantiate selV (sym "Value"), instantiate selV color]
    rw [codeVAt, selV_code]
    rfl
  · rfl

theorem selV_KV : Models selV KV := by
  refine (models_append selV _ _).mpr ⟨selV_head, ?_⟩
  rw [rowUse, models_append]
  refine ⟨fun c member => ?_, fun c member => ?_⟩
  · obtain ⟨c₀, member₀, rfl⟩ := List.mem_map.mp member
    rw [selV_copy, selV_copy]
    exact selV_head c₀ member₀
  · rw [List.mem_singleton] at member
    subst member
    show instantiate selV (foD [1] [15] 0) = instantiate selV (instantiate (copyAt mkeys 2) (incl atomA))
    rw [selV_copy, selV_other [1] [15] (by decide)]
    exact (Rigid.instantiate_include selV atomA).symm

theorem selV_VS : Models selV VS :=
  models_selV_snoc selV_KV (by rw [vIn, selV_other _ _ (by decide), selV_other _ _ (by decide)])
theorem selV_VA : Models selV VA :=
  models_selV_snoc selV_VS (by rw [aVIn, vIn, selV_other _ _ (by decide), selV_other _ _ (by decide)])
theorem selV_VB : Models selV VB :=
  models_selV_snoc selV_VA (by rw [bVIn, vIn, selV_other _ _ (by decide), selV_other _ _ (by decide)])

theorem VB_determines : Determines VB (tuple [sym "Pair", aVIn 0 4, bVIn 0 5]) (ctuple [csym "Pair", atomA, atomA]) := by
  have live : Solvable VB := ⟨_, _, selV, selV_VB⟩
  have readY : ∀ {X : Type} (target : X → MetaArity MSig) (σ : Assignment (fam mkeys) target), Models σ VB →
      instantiate σ (vIn 0 3) = Rigid.includeTerm target atomA := by
    intro X target σ solved
    have bindV : instantiate σ (vIn 0 3) = instantiate σ (foD [1] [15] 0) :=
      solved (vIn 0 3, foD [1] [15] 0) (by simp [VB, VA, VS])
    have read : instantiate σ (foD [1] [15] 0) = instantiate σ (instantiate (copyAt mkeys 2) (incl atomA)) :=
      solved (foD [1] [15] 0, instantiate (copyAt mkeys 2) (incl atomA)) (by simp [VB, VA, VS, KV, rowUse, rowV])
    rw [bindV, read, incl, Rigid.instantiate_include, Rigid.instantiate_include]
  refine determines_pair ⟨live, fun target σ solved => ?_⟩ ⟨live, fun target σ solved => ?_⟩
  · have bindA : instantiate σ (aVIn 0 4) = instantiate σ (vIn 0 3) := solved (aVIn 0 4, vIn 0 3) (by simp [VB, VA])
    rw [bindA, readY target σ solved]
  · have bindB : instantiate σ (bVIn 0 5) = instantiate σ (vIn 0 3) := solved (bVIn 0 5, vIn 0 3) (by simp [VB])
    rw [bindB, readY target σ solved]

/-- A configuration whose one live alternative has finished, beside dead ones, answers its answer. -/
theorem outcomes_finished_dead {Q' : Program mkeys [] () MTy} {w : World mkeys [] ()} {K : List (Constraint mkeys [] ())}
    {t : MData} {dead : Multiset (Branch mkeys [] () MTy)} (live : Solvable K)
    (deadAll : ∀ d ∈ dead, ¬ Solvable d.store) :
    SharedWorld.Outcomes D Q' supply ⟨w, ⟨K, .value t, [], []⟩ ::ₘ dead⟩ =
      {{Branch.answer (D := D) (⟨K, .value t, [], []⟩ : Branch mkeys [] () MTy)}} := by
  have quiet : Config.Quiescent (D := D) Q' supply (⟨w, ⟨K, .value t, [], []⟩ ::ₘ dead⟩ : Config mkeys [] () MTy) := by
    intro b member live' w' bs moved
    rcases Multiset.mem_cons.mp member with rfl | inDead
    · exact finished_no_move moved
    · exact deadAll b inDead live'
  have answered : Config.answers (D := D) (⟨w, ⟨K, .value t, [], []⟩ ::ₘ dead⟩ : Config mkeys [] () MTy) =
      {Branch.answer (D := D) (⟨K, .value t, [], []⟩ : Branch mkeys [] () MTy)} := by
    rw [Config.answers_cons_of_finished (D := D) ⟨rfl, _, rfl⟩ live]
    have none : Config.answers (D := D) (⟨w, dead⟩ : Config mkeys [] () MTy) = 0 := by
      classical
      simp only [Config.answers]
      rw [Multiset.filter_eq_nil.mpr fun b member found => deadAll b member found.2, Multiset.map_zero]
    rw [none]
    rfl
  ext A
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨C, run, -, rfl⟩
    rcases Relation.ReflTransGen.cases_head run with rfl | ⟨C', first, -⟩
    · exact answered
    · obtain ⟨w', bs, moved, -⟩ := step_of_live deadAll first
      exact (finished_no_move moved).elim
  · rintro rfl
    exact ⟨_, .refl, quiet, answered⟩


/-- The space `seen` after the by-value run's write. -/
noncomputable def WV : MClosed → Multiset (Row mkeys [] ()) := setSpace sp seenAddr (sp seenAddr + {rowV})

theorem WV_seen : WV seenAddr = {rowV} := by
  rw [WV, setSpace_same]
  exact zero_add _

/-- **From the operand's start, the by-value run answers `(Pair A A)` once**, beside any dead alternatives:
the operand writes its row, reads it, and the value is used twice. -/
theorem value_write_tail (dead : Multiset (Branch mkeys [] () MTy)) (deadAll : ∀ d ∈ dead, ¬ Solvable d.store) :
    SharedWorld.Outcomes D Q supply ⟨⟨2, 0, sp⟩,
        ⟨colorStoreV 0, .eval (.add spSeen (incl atomA) (.query spSeen (foD [1] [15] 0) (.ret (foD [1] [15] 0)))),
          [frameVAt 0], []⟩ ::ₘ dead⟩ = {{pairOf atomA atomA}} := by
  have liveH : Solvable (colorStoreV 0) := ⟨_, _, selV, selV_head⟩
  have liveK : Solvable KV := ⟨_, _, selV, selV_KV⟩
  have liveS : Solvable VS := ⟨_, _, selV, selV_VS⟩
  have liveA : Solvable VA := ⟨_, _, selV, selV_VA⟩
  have liveB : Solvable VB := ⟨_, _, selV, selV_VB⟩
  have e5 : SharedWorld.Outcomes D Q supply ⟨⟨2, 0, sp⟩,
        ⟨colorStoreV 0, .eval (.add spSeen (incl atomA) (.query spSeen (foD [1] [15] 0) (.ret (foD [1] [15] 0)))),
          [frameVAt 0], []⟩ ::ₘ dead⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨2, 0, WV⟩,
        {⟨colorStoreV 0, .eval (.query spSeen (foD [1] [15] 0) (.ret (foD [1] [15] 0))), [frameVAt 0], []⟩} + dead⟩ :=
    outcomes_single_dead deadAll liveH (Move.add _ _ _ _ _ _ _ seenAddr (determines_incl liveH seenAddr))
      fun _ _ m => by
        obtain ⟨h, det, rfl, rfl⟩ := ExampleComposition.add_inv m
        obtain rfl := addressed_seen liveH det
        exact ⟨rfl, rfl⟩
  have m6 := Move.query (D := D) (P := Q) (supply := supply) ⟨2, 0, WV⟩ (colorStoreV 0) spSeen (foD [1] [15] 0)
    (.ret (foD [1] [15] 0)) [frameVAt 0] [] seenAddr (determines_incl liveH seenAddr)
  change Move D Q supply _ _ _ ((WV seenAddr).map _) at m6
  rw [WV_seen, Multiset.map_singleton] at m6
  have e6 : SharedWorld.Outcomes D Q supply ⟨⟨2, 0, WV⟩,
        ⟨colorStoreV 0, .eval (.query spSeen (foD [1] [15] 0) (.ret (foD [1] [15] 0))), [frameVAt 0], []⟩ ::ₘ dead⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨3, 0, WV⟩, {⟨KV, .eval (.ret (foD [1] [15] 0)), [frameVAt 0], []⟩} + dead⟩ :=
    outcomes_single_dead deadAll liveH m6 fun _ _ m => by
      obtain ⟨h, det, rfl, rfl⟩ := query_inv m
      obtain rfl := addressed_seen liveH det
      refine ⟨rfl, ?_⟩
      change ((WV seenAddr).map _) = _
      rw [WV_seen, Multiset.map_singleton]
      rfl
  have e7 : SharedWorld.Outcomes D Q supply ⟨⟨3, 0, WV⟩, ⟨KV, .eval (.ret (foD [1] [15] 0)), [frameVAt 0], []⟩ ::ₘ dead⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨3, 0, WV⟩, {⟨KV, .value (foD [1] [15] 0), [frameVAt 0], []⟩} + dead⟩ :=
    outcomes_single_dead deadAll liveK (.ret _ _ _ _ _) fun _ _ m => ret_inv m
  have e8 : SharedWorld.Outcomes D Q supply ⟨⟨3, 0, WV⟩, ⟨KV, .value (foD [1] [15] 0), [frameVAt 0], []⟩ ::ₘ dead⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨4, 0, WV⟩, {⟨VS, .eval (restV1 0 3), [], []⟩} + dead⟩ :=
    outcomes_single_dead deadAll liveK (.letBind _ _ _ _ _ _ _ _) fun _ _ m => letBind_inv m
  have e9 : SharedWorld.Outcomes D Q supply ⟨⟨4, 0, WV⟩, ⟨VS, .eval (restV1 0 3), [], []⟩ ::ₘ dead⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨4, 0, WV⟩,
        {⟨VS, .eval (.ret (vIn 0 3)), [.bindTo [1, 103, 1] (aVc 0) (restV2 0 3)], []⟩} + dead⟩ :=
    outcomes_single_dead deadAll liveS (.letStart _ _ _ _ _ _ _ _) fun _ _ m => letStart_inv m
  have e10 : SharedWorld.Outcomes D Q supply ⟨⟨4, 0, WV⟩,
        ⟨VS, .eval (.ret (vIn 0 3)), [.bindTo [1, 103, 1] (aVc 0) (restV2 0 3)], []⟩ ::ₘ dead⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨4, 0, WV⟩,
        {⟨VS, .value (vIn 0 3), [.bindTo [1, 103, 1] (aVc 0) (restV2 0 3)], []⟩} + dead⟩ :=
    outcomes_single_dead deadAll liveS (.ret _ _ _ _ _) fun _ _ m => ret_inv m
  have e11 : SharedWorld.Outcomes D Q supply ⟨⟨4, 0, WV⟩,
        ⟨VS, .value (vIn 0 3), [.bindTo [1, 103, 1] (aVc 0) (restV2 0 3)], []⟩ ::ₘ dead⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨5, 0, WV⟩, {⟨VA, .eval (restV3 0 3 4), [], []⟩} + dead⟩ :=
    outcomes_single_dead deadAll liveS (.letBind _ _ _ _ _ _ _ _) fun _ _ m => letBind_inv m
  have e12 : SharedWorld.Outcomes D Q supply ⟨⟨5, 0, WV⟩, ⟨VA, .eval (restV3 0 3 4), [], []⟩ ::ₘ dead⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨5, 0, WV⟩, {⟨VA, .eval (.ret (vIn 0 3)), [frameVB 0 4], []⟩} + dead⟩ :=
    outcomes_single_dead deadAll liveA (.letStart _ _ _ _ _ _ _ _) fun _ _ m => letStart_inv m
  have e13 : SharedWorld.Outcomes D Q supply ⟨⟨5, 0, WV⟩, ⟨VA, .eval (.ret (vIn 0 3)), [frameVB 0 4], []⟩ ::ₘ dead⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨5, 0, WV⟩, {⟨VA, .value (vIn 0 3), [frameVB 0 4], []⟩} + dead⟩ :=
    outcomes_single_dead deadAll liveA (.ret _ _ _ _ _) fun _ _ m => ret_inv m
  have e14 : SharedWorld.Outcomes D Q supply ⟨⟨5, 0, WV⟩, ⟨VA, .value (vIn 0 3), [frameVB 0 4], []⟩ ::ₘ dead⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨6, 0, WV⟩,
        {⟨VB, .eval (.ret (tuple [sym "Pair", aVIn 0 4, bVIn 0 5])), [], []⟩} + dead⟩ :=
    outcomes_single_dead deadAll liveA (.letBind _ _ _ _ _ _ _ _) fun _ _ m => letBind_inv m
  have e15 : SharedWorld.Outcomes D Q supply ⟨⟨6, 0, WV⟩,
        ⟨VB, .eval (.ret (tuple [sym "Pair", aVIn 0 4, bVIn 0 5])), [], []⟩ ::ₘ dead⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨6, 0, WV⟩,
        {⟨VB, .value (tuple [sym "Pair", aVIn 0 4, bVIn 0 5]), [], []⟩} + dead⟩ :=
    outcomes_single_dead deadAll liveB (.ret _ _ _ _ _) fun _ _ m => ret_inv m
  rw [e5, Multiset.singleton_add, e6, Multiset.singleton_add, e7, Multiset.singleton_add, e8, Multiset.singleton_add,
    e9, Multiset.singleton_add, e10, Multiset.singleton_add, e11, Multiset.singleton_add, e12, Multiset.singleton_add,
    e13, Multiset.singleton_add, e14, Multiset.singleton_add, e15, Multiset.singleton_add,
    outcomes_finished_dead liveB deadAll, answer_of_determines rfl VB_determines]
  rfl

/-- **By value through the selector, the write-then-read operand answers once**: in every program carrying
the selector with `(color)` defined as `(add-atom seen A (match seen $y $y))`, from the empty world, every
run of `(use Value (color))` answers `(Pair A A)` exactly once. -/
theorem value_write_outcomes (hQ : SelectorProgram Q (writeRead atomA)) :
    SharedWorld.Outcomes D Q supply (start "Value") = {{pairOf atomA atomA}} := by
  show SharedWorld.Outcomes D Q supply ⟨⟨0, 0, sp⟩, {⟨[], .eval (.apply (call "Value")), [], []⟩}⟩ = _
  obtain ⟨bV, aV, splitV, deadV⟩ := hQ.valueSplit
  have matchedV : ∃ e ∈ Q.equations, Solvable ([] ++ [(instantiate (copyAt mkeys 0) e.lhs, call "Value")]) :=
    ⟨valueE, by rw [splitV]; simp, solvable_of_append (live_callVIn 0)⟩
  obtain ⟨eqnV, deadAllV⟩ := call_split_dead (fs := []) (ps := []) splitV (deadV · · 0)
  have e1 : SharedWorld.Outcomes D Q supply ⟨⟨0, 0, sp⟩, {⟨[], .eval (.apply (call "Value")), [], []⟩}⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨1, 0, sp⟩, cb 0 [] (call "Value") [] [] valueE ::ₘ
        (((bV ++ aV).map (callBranch D 0 [] (call "Value") [] []) : List _) : Multiset _)⟩ := by
    rw [outcomes_single live_nil (Move.apply (D := D) (P := Q) (supply := supply) ⟨0, 0, sp⟩ [] (call "Value") [] []
      matchedV) fun _ _ m => apply_inv m matchedV, eqnV]
    rfl
  have e2 : SharedWorld.Outcomes D Q supply ⟨⟨1, 0, sp⟩, cb 0 [] (call "Value") [] [] valueE ::ₘ
        (((bV ++ aV).map (callBranch D 0 [] (call "Value") [] []) : List _) : Multiset _)⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨1, 0, sp⟩, {⟨callVIn 0, .eval (.run (codeVAt 0)), [frameVAt 0], []⟩} +
        (((bV ++ aV).map (callBranch D 0 [] (call "Value") [] []) : List _) : Multiset _)⟩ :=
    outcomes_single_dead deadAllV (solvable_of_append (live_callVIn 0)) (Move.letStart _ _ _ _ _ _ _ _)
      fun _ _ m => letStart_inv m
  obtain ⟨θ, principal⟩ := principal_callIn (H := []) (site := [103]) (by decide) .written 0
  have code : ∀ θ' : Assignment (fam mkeys) (fam mkeys), Principal (callVIn 0) θ' →
      instantiate θ' (codeVAt 0) = color := fun θ' principal' =>
    code_of_call (mode := "Value") (sc := [0]) (site := [103]) (y := sym "Value")
      (List.mem_append_right _ (List.mem_singleton_self _)) principal'.1
  have m3 := Move.run (D := D) (P := Q) (supply := supply) ⟨1, 0, sp⟩ (callVIn 0) (codeVAt 0) [frameVAt 0] [] θ
    principal
  rw [hQ.reflect, code θ principal] at m3
  have e3 : SharedWorld.Outcomes D Q supply ⟨⟨1, 0, sp⟩, ⟨callVIn 0, .eval (.run (codeVAt 0)), [frameVAt 0], []⟩ ::ₘ
        (((bV ++ aV).map (callBranch D 0 [] (call "Value") [] []) : List _) : Multiset _)⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨1, 0, sp⟩, {⟨callVIn 0, .eval (.apply color), [frameVAt 0], []⟩} +
        (((bV ++ aV).map (callBranch D 0 [] (call "Value") [] []) : List _) : Multiset _)⟩ :=
    outcomes_single_dead deadAllV (solvable_of_append (live_callVIn 0)) m3 fun _ _ m => by
      obtain ⟨θ', principal', rfl, rfl⟩ := run_inv m
      rw [hQ.reflect, code θ' principal']
      exact ⟨rfl, rfl⟩
  obtain ⟨bC, aC, splitC, deadC⟩ := hQ.colorSplit
  have matchedC : ∃ e ∈ Q.equations, Solvable (callVIn 0 ++ [(instantiate (copyAt mkeys 1) e.lhs, color)]) :=
    ⟨colorAt (writeRead atomA), by rw [splitC]; simp, live_callVIn 0⟩
  obtain ⟨eqnC, deadAllC⟩ := call_split_dead (n := 1) (fs := [frameVAt 0]) (ps := []) splitC (deadC · · 1 (callVIn 0))
  have e4 : SharedWorld.Outcomes D Q supply ⟨⟨1, 0, sp⟩, ⟨callVIn 0, .eval (.apply color), [frameVAt 0], []⟩ ::ₘ
        (((bV ++ aV).map (callBranch D 0 [] (call "Value") [] []) : List _) : Multiset _)⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨2, 0, sp⟩,
        ⟨colorStoreV 0, .eval (.add spSeen (incl atomA) (.query spSeen (foD [1] [15] 0) (.ret (foD [1] [15] 0)))),
          [frameVAt 0], []⟩ ::ₘ
        ((((bC ++ aC).map (callBranch D 1 (callVIn 0) color [frameVAt 0] []) : List _) : Multiset _) +
          (((bV ++ aV).map (callBranch D 0 [] (call "Value") [] []) : List _) : Multiset _))⟩ := by
    rw [outcomes_single_dead deadAllV (solvable_of_append (live_callVIn 0))
      (Move.apply (D := D) (P := Q) (supply := supply) ⟨1, 0, sp⟩ (callVIn 0) color [frameVAt 0] [] matchedC)
      fun _ _ m => apply_inv m matchedC, eqnC, Multiset.cons_add]
    rfl
  rw [e1, e2, Multiset.singleton_add, e3, Multiset.singleton_add, e4]
  exact value_write_tail _ fun d member => by
    rcases Multiset.mem_add.mp member with inC | inV
    · exact deadAllC d inC
    · exact deadAllV d inV

/-- **The strategies differ for the write-then-read operand through the selector**: by value it answers
`(Pair A A)` once, by name twice. -/
theorem write_value_ne_name (hQ : SelectorProgram Q (writeRead atomA)) :
    SharedWorld.Outcomes D Q supply (start "Value") ≠ SharedWorld.Outcomes D Q supply (start "Fresh") := by
  rw [value_write_outcomes hQ, name_write_outcomes hQ, Ne, Set.singleton_eq_singleton_iff]
  intro same
  have counted := congrArg Multiset.card same
  simp at counted


/-! ## By need: the operand runs once, at the first demand, and answers once -/

/-- Held code names of the sharing selector read as `(color)`; every other name as `A`. -/
noncomputable def selS : Assignment (fam mkeys) (fam mkeys) := fun x =>
  if x.key.site = [101] then tupleAt [symAt "color"] else symAt "A"

theorem selS_code (sc : List ℕ) : instantiate selS (foD sc [101] 0) = color := by
  rw [instantiate_foD]
  show (if [101] = [101] then tupleAt [symAt "color"] else symAt "A") = _
  split
  · rfl
  · exact absurd rfl ‹¬ ([101] : List ℕ) = [101]›

theorem selS_other (sc site : List ℕ) (other : site ≠ [101]) : instantiate selS (foD sc site 0) = incl atomA := by
  rw [instantiate_foD]
  show (if site = [101] then tupleAt [symAt "color"] else symAt "A") = _
  split
  · exact absurd ‹site = [101]› other
  · rfl

theorem selS_copy (n : ℕ) (t : MData) : instantiate selS (instantiate (copyAt mkeys n) t) = instantiate selS t := by
  rw [instantiate_comp]
  refine StoreSupport.instantiate_congr _ _ t fun x _ => ?_
  show instantiate selS (generator (fam mkeys) ⟨n :: x.scopes, x.key⟩) = selS x
  rw [instantiate_generator]
  rfl

theorem models_selS_snoc {K : List (Constraint mkeys [] ())} {a b : MData} (solved : Models selS K)
    (same : instantiate selS a = instantiate selS b) : Models selS (K ++ [(a, b)]) := by
  refine (models_append selS _ _).mpr ⟨solved, fun c member => ?_⟩
  rw [List.mem_singleton] at member
  subst member
  exact same

/-- The by-need run's row: `A`, written with the sharing selector's store. -/
def rowS : Row mkeys [] () := ⟨incl atomA, headS 0⟩

/-- The operand's constraints after reading its row at scope `3`, the read copied at `2`. -/
def LS : List (Constraint mkeys [] ()) := rowUse 3 rowS (foD [2] [15] 0)

theorem selS_head : Models selS (headS 0) := by
  intro c member
  simp only [headS, colorStoreS, callSIn, List.nil_append, List.mem_append, List.mem_singleton] at member
  rcases member with rfl | rfl
  · show tupleAt [instantiate selS (sym "use"), instantiate selS (sym "Share"), instantiate selS (codeSAt 0)] =
      tupleAt [instantiate selS (sym "use"), instantiate selS (sym "Share"), instantiate selS color]
    rw [codeSAt, selS_code]
    rfl
  · rfl

theorem selS_returned : Models selS (headS 0 ++ LS) := by
  refine (models_append selS _ _).mpr ⟨selS_head, ?_⟩
  rw [LS, rowUse, models_append]
  refine ⟨fun c member => ?_, fun c member => ?_⟩
  · obtain ⟨c₀, member₀, rfl⟩ := List.mem_map.mp member
    rw [selS_copy, selS_copy]
    exact selS_head c₀ member₀
  · rw [List.mem_singleton] at member
    subst member
    show instantiate selS (foD [2] [15] 0) = instantiate selS (instantiate (copyAt mkeys 3) (incl atomA))
    rw [selS_copy, selS_other [2] [15] (by decide)]
    exact (Rigid.instantiate_include selS atomA).symm

theorem selS_cell : Models selS (cellStoreT 0 1 LS (foD [2] [15] 0)) :=
  models_selS_snoc selS_returned (by rw [cellAt, selS_other _ _ (by decide), selS_other _ _ (by decide)])
theorem selS_a : Models selS (aStoreT 0 1 LS (foD [2] [15] 0) 4) :=
  models_selS_snoc selS_cell (by rw [aSIn, selS_other _ _ (by decide), selS_other _ _ (by decide)])
theorem selS_b : Models selS (bStoreT 0 1 LS (foD [2] [15] 0) 4 5) :=
  models_selS_snoc selS_a (by rw [bSIn, cellAt, selS_other _ _ (by decide), selS_other _ _ (by decide)])

theorem bS_determines : Determines (bStoreT 0 1 LS (foD [2] [15] 0) 4 5)
    (tuple [sym "Pair", aSIn 0 4, bSIn 0 5]) (ctuple [csym "Pair", atomA, atomA]) := by
  have live : Solvable (bStoreT 0 1 LS (foD [2] [15] 0) 4 5) := ⟨_, _, selS, selS_b⟩
  have readY : ∀ {X : Type} (target : X → MetaArity MSig) (σ : Assignment (fam mkeys) target),
      Models σ (bStoreT 0 1 LS (foD [2] [15] 0) 4 5) →
      instantiate σ (foD [2] [15] 0) = Rigid.includeTerm target atomA := by
    intro X target σ solved
    have read : instantiate σ (foD [2] [15] 0) = instantiate σ (instantiate (copyAt mkeys 3) (incl atomA)) :=
      solved (foD [2] [15] 0, instantiate (copyAt mkeys 3) (incl atomA))
        (by simp [bStoreT, aStoreT, cellStoreT, LS, rowUse, rowS])
    rw [read, incl, Rigid.instantiate_include, Rigid.instantiate_include]
  refine determines_pair ⟨live, fun target σ solved => ?_⟩ ⟨live, fun target σ solved => ?_⟩
  · have bindA : instantiate σ (aSIn 0 4) = instantiate σ (foD [2] [15] 0) :=
      solved (aSIn 0 4, foD [2] [15] 0) (by simp [bStoreT, aStoreT])
    rw [bindA, readY target σ solved]
  · have bindB : instantiate σ (bSIn 0 5) = instantiate σ (cellAt 0 1) := solved (bSIn 0 5, cellAt 0 1) (by simp [bStoreT])
    have cell : instantiate σ (cellAt 0 1) = instantiate σ (foD [2] [15] 0) :=
      solved (cellAt 0 1, foD [2] [15] 0) (by simp [bStoreT, aStoreT, cellStoreT])
    rw [bindB, cell, readY target σ solved]

/-- The space `seen` after the by-need run's write. -/
noncomputable def WS : MClosed → Multiset (Row mkeys [] ()) := setSpace sp seenAddr (sp seenAddr + {rowS})

theorem WS_seen : WS seenAddr = {rowS} := by
  rw [WS, setSpace_same]
  exact zero_add _

/-- **From the operand's start, the by-need run answers `(Pair A A)` once**, beside any dead alternatives:
the operand writes and reads its row, fills the cell, and both uses read the cell. -/
theorem need_write_tail (dead : Multiset (Branch mkeys [] () MTy)) (deadAll : ∀ d ∈ dead, ¬ Solvable d.store) :
    SharedWorld.Outcomes D Q supply ⟨⟨3, 0, sp⟩,
        ⟨headS 0, .eval (.add spSeen (incl atomA) (.query spSeen (foD [2] [15] 0) (.ret (foD [2] [15] 0)))),
          memoAt 0 1, []⟩ ::ₘ dead⟩ = {{pairOf atomA atomA}} := by
  have liveH : Solvable (headS 0) := ⟨_, _, selS, selS_head⟩
  have liveR : Solvable (headS 0 ++ LS) := ⟨_, _, selS, selS_returned⟩
  have liveC : Solvable (cellStoreT 0 1 LS (foD [2] [15] 0)) := ⟨_, _, selS, selS_cell⟩
  have liveA : Solvable (aStoreT 0 1 LS (foD [2] [15] 0) 4) := ⟨_, _, selS, selS_a⟩
  have liveB : Solvable (bStoreT 0 1 LS (foD [2] [15] 0) 4 5) := ⟨_, _, selS, selS_b⟩
  have e7 : SharedWorld.Outcomes D Q supply ⟨⟨3, 0, sp⟩,
        ⟨headS 0, .eval (.add spSeen (incl atomA) (.query spSeen (foD [2] [15] 0) (.ret (foD [2] [15] 0)))),
          memoAt 0 1, []⟩ ::ₘ dead⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨3, 0, WS⟩,
        {⟨headS 0, .eval (.query spSeen (foD [2] [15] 0) (.ret (foD [2] [15] 0))), memoAt 0 1, []⟩} + dead⟩ :=
    outcomes_single_dead deadAll liveH (Move.add _ _ _ _ _ _ _ seenAddr (determines_incl liveH seenAddr))
      fun _ _ m => by
        obtain ⟨h, det, rfl, rfl⟩ := ExampleComposition.add_inv m
        obtain rfl := addressed_seen liveH det
        exact ⟨rfl, rfl⟩
  have m8 := Move.query (D := D) (P := Q) (supply := supply) ⟨3, 0, WS⟩ (headS 0) spSeen (foD [2] [15] 0)
    (.ret (foD [2] [15] 0)) (memoAt 0 1) [] seenAddr (determines_incl liveH seenAddr)
  change Move D Q supply _ _ _ ((WS seenAddr).map _) at m8
  rw [WS_seen, Multiset.map_singleton] at m8
  have e8 : SharedWorld.Outcomes D Q supply ⟨⟨3, 0, WS⟩,
        ⟨headS 0, .eval (.query spSeen (foD [2] [15] 0) (.ret (foD [2] [15] 0))), memoAt 0 1, []⟩ ::ₘ dead⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨4, 0, WS⟩,
        {⟨headS 0 ++ LS, .eval (.ret (foD [2] [15] 0)), memoAt 0 1, []⟩} + dead⟩ :=
    outcomes_single_dead deadAll liveH m8 fun _ _ m => by
      obtain ⟨h, det, rfl, rfl⟩ := query_inv m
      obtain rfl := addressed_seen liveH det
      refine ⟨rfl, ?_⟩
      change ((WS seenAddr).map _) = _
      rw [WS_seen, Multiset.map_singleton]
      rfl
  have e9 : SharedWorld.Outcomes D Q supply ⟨⟨4, 0, WS⟩,
        ⟨headS 0 ++ LS, .eval (.ret (foD [2] [15] 0)), memoAt 0 1, []⟩ ::ₘ dead⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨4, 0, WS⟩, {⟨headS 0 ++ LS, .value (foD [2] [15] 0), memoAt 0 1, []⟩} + dead⟩ :=
    outcomes_single_dead deadAll liveR (.ret _ _ _ _ _) fun _ _ m => ret_inv m
  have e10 : SharedWorld.Outcomes D Q supply ⟨⟨4, 0, WS⟩,
        ⟨headS 0 ++ LS, .value (foD [2] [15] 0), memoAt 0 1, []⟩ ::ₘ dead⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨4, 0, WS⟩,
        {⟨cellStoreT 0 1 LS (foD [2] [15] 0), .value (foD [2] [15] 0), [frameAt 0 1], []⟩} + dead⟩ :=
    outcomes_single_dead deadAll liveR (.memo _ _ _ _ _ _) fun _ _ m => memo_inv m
  have e11 : SharedWorld.Outcomes D Q supply ⟨⟨4, 0, WS⟩,
        ⟨cellStoreT 0 1 LS (foD [2] [15] 0), .value (foD [2] [15] 0), [frameAt 0 1], []⟩ ::ₘ dead⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨5, 0, WS⟩,
        {⟨aStoreT 0 1 LS (foD [2] [15] 0) 4, .eval (.let_ [1, 101, 2] (bS0At 0) (.force (cellAt 0 1))
          (.ret (tuple [sym "Pair", aSIn 0 4, bS0At 0]))), [], []⟩} + dead⟩ :=
    outcomes_single_dead deadAll liveC (.letBind _ _ _ _ _ _ _ _) fun _ _ m => letBind_inv m
  have e12 : SharedWorld.Outcomes D Q supply ⟨⟨5, 0, WS⟩,
        ⟨aStoreT 0 1 LS (foD [2] [15] 0) 4, .eval (.let_ [1, 101, 2] (bS0At 0) (.force (cellAt 0 1))
          (.ret (tuple [sym "Pair", aSIn 0 4, bS0At 0]))), [], []⟩ ::ₘ dead⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨5, 0, WS⟩,
        {⟨aStoreT 0 1 LS (foD [2] [15] 0) 4, .eval (.force (cellAt 0 1)), [frameBSAt 0 4], []⟩} + dead⟩ :=
    outcomes_single_dead deadAll liveA (.letStart _ _ _ _ _ _ _ _) fun _ _ m => letStart_inv m
  have e13 : SharedWorld.Outcomes D Q supply ⟨⟨5, 0, WS⟩,
        ⟨aStoreT 0 1 LS (foD [2] [15] 0) 4, .eval (.force (cellAt 0 1)), [frameBSAt 0 4], []⟩ ::ₘ dead⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨5, 0, WS⟩,
        {⟨aStoreT 0 1 LS (foD [2] [15] 0) 4, .value (cellAt 0 1), [frameBSAt 0 4], []⟩} + dead⟩ :=
    outcomes_single_dead deadAll liveA (.forceDone _ _ _ _ _ fun _ member => by cases member)
      fun _ _ m => forceDone_inv rfl m
  have e14 : SharedWorld.Outcomes D Q supply ⟨⟨5, 0, WS⟩,
        ⟨aStoreT 0 1 LS (foD [2] [15] 0) 4, .value (cellAt 0 1), [frameBSAt 0 4], []⟩ ::ₘ dead⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨6, 0, WS⟩,
        {⟨bStoreT 0 1 LS (foD [2] [15] 0) 4 5, .eval (.ret (tuple [sym "Pair", aSIn 0 4, bSIn 0 5])), [], []⟩} + dead⟩ :=
    outcomes_single_dead deadAll liveA (.letBind _ _ _ _ _ _ _ _) fun _ _ m => letBind_inv m
  have e15 : SharedWorld.Outcomes D Q supply ⟨⟨6, 0, WS⟩,
        ⟨bStoreT 0 1 LS (foD [2] [15] 0) 4 5, .eval (.ret (tuple [sym "Pair", aSIn 0 4, bSIn 0 5])), [], []⟩ ::ₘ dead⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨6, 0, WS⟩,
        {⟨bStoreT 0 1 LS (foD [2] [15] 0) 4 5, .value (tuple [sym "Pair", aSIn 0 4, bSIn 0 5]), [], []⟩} + dead⟩ :=
    outcomes_single_dead deadAll liveB (.ret _ _ _ _ _) fun _ _ m => ret_inv m
  rw [e7, Multiset.singleton_add, e8, Multiset.singleton_add, e9, Multiset.singleton_add, e10, Multiset.singleton_add,
    e11, Multiset.singleton_add, e12, Multiset.singleton_add, e13, Multiset.singleton_add, e14, Multiset.singleton_add,
    e15, Multiset.singleton_add, outcomes_finished_dead liveB deadAll, answer_of_determines rfl bS_determines]
  rfl


/-- **By need through the selector, the write-then-read operand answers once**: in every program carrying
the selector with `(color)` defined as `(add-atom seen A (match seen $y $y))`, from the empty world, every
run of `(use Share (color))` answers `(Pair A A)` exactly once. -/
theorem need_write_outcomes (hQ : SelectorProgram Q (writeRead atomA)) :
    SharedWorld.Outcomes D Q supply (start "Share") = {{pairOf atomA atomA}} := by
  show SharedWorld.Outcomes D Q supply ⟨⟨0, 0, sp⟩, {⟨[], .eval (.apply (useOf (sym "Share"))), [], []⟩}⟩ = _
  obtain ⟨bS, aS, splitS, deadS⟩ := hQ.shareSplit
  have matchedS : ∃ e ∈ Q.equations,
      Solvable ([] ++ [(instantiate (copyAt mkeys 0) e.lhs, useOf (sym "Share"))]) :=
    ⟨shareE, by rw [splitS]; simp, live_callSIn .written 0⟩
  obtain ⟨eqnS, deadAllS⟩ := call_split_dead (fs := []) (ps := []) splitS (deadS · · 0)
  have e1 : SharedWorld.Outcomes D Q supply ⟨⟨0, 0, sp⟩, {⟨[], .eval (.apply (useOf (sym "Share"))), [], []⟩}⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨1, 0, sp⟩, cb 0 [] (useOf (sym "Share")) [] [] shareE ::ₘ
        (((bS ++ aS).map (callBranch D 0 [] (useOf (sym "Share")) [] []) : List _) : Multiset _)⟩ := by
    rw [outcomes_single live_nil (Move.apply (D := D) (P := Q) (supply := supply) ⟨0, 0, sp⟩ []
      (useOf (sym "Share")) [] [] matchedS) fun _ _ m => apply_inv m matchedS, eqnS]
    rfl
  have e2 : SharedWorld.Outcomes D Q supply ⟨⟨1, 0, sp⟩, cb 0 [] (useOf (sym "Share")) [] [] shareE ::ₘ
        (((bS ++ aS).map (callBranch D 0 [] (useOf (sym "Share")) [] []) : List _) : Multiset _)⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨2, 0, sp⟩,
        {⟨callSIn [] (sym "Share") 0, .eval (restAt 0 1), [], pendAt 0 1⟩} +
        (((bS ++ aS).map (callBranch D 0 [] (useOf (sym "Share")) [] []) : List _) : Multiset _)⟩ :=
    outcomes_single_dead deadAllS (live_callSIn .written 0) (Move.delay _ _ _ _ _ _ _ _) fun _ _ m => delay_inv m
  have e3 : SharedWorld.Outcomes D Q supply ⟨⟨2, 0, sp⟩,
        ⟨callSIn [] (sym "Share") 0, .eval (restAt 0 1), [], pendAt 0 1⟩ ::ₘ
        (((bS ++ aS).map (callBranch D 0 [] (useOf (sym "Share")) [] []) : List _) : Multiset _)⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨2, 0, sp⟩,
        {⟨callSIn [] (sym "Share") 0, .eval (.force (cellAt 0 1)), [frameAt 0 1], pendAt 0 1⟩} +
        (((bS ++ aS).map (callBranch D 0 [] (useOf (sym "Share")) [] []) : List _) : Multiset _)⟩ :=
    outcomes_single_dead deadAllS (live_callSIn .written 0) (Move.letStart _ _ _ _ _ _ _ _) fun _ _ m => letStart_inv m
  have e4 : SharedWorld.Outcomes D Q supply ⟨⟨2, 0, sp⟩,
        ⟨callSIn [] (sym "Share") 0, .eval (.force (cellAt 0 1)), [frameAt 0 1], pendAt 0 1⟩ ::ₘ
        (((bS ++ aS).map (callBranch D 0 [] (useOf (sym "Share")) [] []) : List _) : Multiset _)⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨2, 0, sp⟩,
        {⟨callSIn [] (sym "Share") 0, .eval (.run (codeSAt 0)), memoAt 0 1, []⟩} +
        (((bS ++ aS).map (callBranch D 0 [] (useOf (sym "Share")) [] []) : List _) : Multiset _)⟩ :=
    outcomes_single_dead deadAllS (live_callSIn .written 0)
      (Move.forcePending _ _ _ (cellAt 0 1) _ _ [] [] fun _ _ _ => rfl) fun _ _ m => forceOne_inv rfl m
  obtain ⟨θ, principal⟩ := principal_callIn (H := []) (site := [101]) (by decide) ModeArg.written 0
  have code : ∀ θ' : Assignment (fam mkeys) (fam mkeys), Principal (callSIn [] (sym "Share") 0) θ' →
      instantiate θ' (codeSAt 0) = color := fun θ' principal' =>
    code_of_call (mode := "Share") (sc := [0]) (site := [101])
      (List.mem_append_right _ (List.mem_singleton_self _)) principal'.1
  have m5 := Move.run (D := D) (P := Q) (supply := supply) ⟨2, 0, sp⟩ (callSIn [] (sym "Share") 0) (codeSAt 0)
    (memoAt 0 1) [] θ principal
  rw [hQ.reflect, code θ principal] at m5
  have e5 : SharedWorld.Outcomes D Q supply ⟨⟨2, 0, sp⟩,
        ⟨callSIn [] (sym "Share") 0, .eval (.run (codeSAt 0)), memoAt 0 1, []⟩ ::ₘ
        (((bS ++ aS).map (callBranch D 0 [] (useOf (sym "Share")) [] []) : List _) : Multiset _)⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨2, 0, sp⟩,
        {⟨callSIn [] (sym "Share") 0, .eval (.apply color), memoAt 0 1, []⟩} +
        (((bS ++ aS).map (callBranch D 0 [] (useOf (sym "Share")) [] []) : List _) : Multiset _)⟩ :=
    outcomes_single_dead deadAllS (live_callSIn .written 0) m5 fun _ _ m => by
      obtain ⟨θ', principal', rfl, rfl⟩ := run_inv m
      rw [hQ.reflect, code θ' principal']
      exact ⟨rfl, rfl⟩
  obtain ⟨bC, aC, splitC, deadC⟩ := hQ.colorSplit
  have matchedC : ∃ e ∈ Q.equations,
      Solvable (callSIn [] (sym "Share") 0 ++ [(instantiate (copyAt mkeys 2) e.lhs, color)]) :=
    ⟨colorAt (writeRead atomA), by rw [splitC]; simp, live_colorStoreS .written 0⟩
  obtain ⟨eqnC, deadAllC⟩ := call_split_dead (n := 2) (fs := memoAt 0 1) (ps := []) splitC
    (deadC · · 2 (callSIn [] (sym "Share") 0))
  have e6 : SharedWorld.Outcomes D Q supply ⟨⟨2, 0, sp⟩,
        ⟨callSIn [] (sym "Share") 0, .eval (.apply color), memoAt 0 1, []⟩ ::ₘ
        (((bS ++ aS).map (callBranch D 0 [] (useOf (sym "Share")) [] []) : List _) : Multiset _)⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨3, 0, sp⟩,
        ⟨headS 0, .eval (.add spSeen (incl atomA) (.query spSeen (foD [2] [15] 0) (.ret (foD [2] [15] 0)))),
          memoAt 0 1, []⟩ ::ₘ
        ((((bC ++ aC).map (callBranch D 2 (callSIn [] (sym "Share") 0) color (memoAt 0 1) []) : List _) :
            Multiset _) +
          (((bS ++ aS).map (callBranch D 0 [] (useOf (sym "Share")) [] []) : List _) : Multiset _))⟩ := by
    rw [outcomes_single_dead deadAllS (live_callSIn .written 0)
      (Move.apply (D := D) (P := Q) (supply := supply) ⟨2, 0, sp⟩ (callSIn [] (sym "Share") 0) color (memoAt 0 1)
        [] matchedC) fun _ _ m => apply_inv m matchedC, eqnC, Multiset.cons_add]
    rfl
  rw [e1, e2, Multiset.singleton_add, e3, Multiset.singleton_add, e4, Multiset.singleton_add, e5,
    Multiset.singleton_add, e6]
  exact need_write_tail _ fun d member => by
    rcases Multiset.mem_add.mp member with inC | inS
    · exact deadAllC d inC
    · exact deadAllS d inS

/-! ## The three strategies through the selector, for a write read later -/

/-- **The three strategies through the actual selector, for the write-then-read operand**: in every program
carrying the selector with `(color)` defined as `(add-atom seen A (match seen $y $y))`, from the empty world,
by need and by value every run answers `(Pair A A)` once, and by name twice: the second run reads the first
run's write as well as its own. -/
theorem selector_write_strategies (hQ : SelectorProgram Q (writeRead atomA)) :
    SharedWorld.Outcomes D Q supply (start "Share") = {{pairOf atomA atomA}} ∧
      SharedWorld.Outcomes D Q supply (start "Value") = {{pairOf atomA atomA}} ∧
      SharedWorld.Outcomes D Q supply (start "Fresh") =
        {({pairOf atomA atomA} : Multiset (Set MClosed)) + {pairOf atomA atomA}} :=
  ⟨need_write_outcomes hQ, value_write_outcomes hQ, name_write_outcomes hQ⟩

/-- **In the selector program itself.** -/
theorem pat_write_strategies :
    SharedWorld.Outcomes D (Pat (writeRead atomA)) supply (start "Share") = {{pairOf atomA atomA}} ∧
      SharedWorld.Outcomes D (Pat (writeRead atomA)) supply (start "Value") = {{pairOf atomA atomA}} ∧
      SharedWorld.Outcomes D (Pat (writeRead atomA)) supply (start "Fresh") =
        {({pairOf atomA atomA} : Multiset (Set MClosed)) + {pairOf atomA atomA}} :=
  selector_write_strategies (patSelector (writeRead atomA))

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.SelectorWriteHistory
