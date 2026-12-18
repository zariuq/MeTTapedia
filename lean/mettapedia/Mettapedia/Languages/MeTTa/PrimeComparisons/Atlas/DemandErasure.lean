module

public import Mettapedia.GSLT.Dynamics.EffectfulDemandAgreement
public import Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTaStrategy

/-!
# Comparison: three ways to erase tMeTTa's evaluation-deciding type declarations

A tMeTTa type declaration such as `(: f (-> Atom Atom))` types a head and also
decides, for each argument position, whether the operand is passed unevaluated
as syntax or evaluated first.  In such positions the head behaves like an
fexpr (an operative, in Shutt's terms), and programs are referentially opaque:
a result can depend on the form of an argument, not only on its value.  The
evaluation mode of a position is computed from the declarations that survive
the checks already made (`TMeTTa.Strategy.Overloads.demandAt`).  Three
observations tell programs apart: what a call returns, what it does (its
events), and what the program can query from its space about itself
(reflection).  "Erasing the types" names three different operations, and the
gradual guarantee of Siek et al. (SNAPL 2015), that removing annotations does
not change results, is tested against each.

* **Source deletion** removes the declarations from the space.
  - Returns: for one erased source, the two declarations `(-> Atom Atom)` and
    `(-> Number Atom)` decide different evaluation modes, so the returns of
    `(f (+ 1 1))` do not factor through the erased source
    (`returns_do_not_factor`).
  - Events: when the body ignores its operand, both modes return the same
    answer, and only one records the operand's write
    (`effects_differ_with_equal_answers`).
  - Reflection: a query for the declarations of `select-second` finds two
    before deletion and none after (`reflection_sees_source_deletion`).
* **Elaboration into an explicit core, then type erasure.**  The elaborated
  program makes evaluation explicit with quote and eval (equivalently, thunk
  and force), and the types are then erased from execution.
  - The evaluation mode of `select-second`'s second operand is not a fixed
    mode of the call (`demand_not_static`), and no fixed mode reproduces the
    typed run on the branch-dependent input `(amb 2 True)`
    (`static_demand_fails`).
  - Evaluating the first operand once and choosing, in each branch, from its
    value whether to quote or evaluate the second does reproduce the typed
    run, answers and events alike (`elaborated_agrees_on_branches`).
  - In each branch, the overload that accepts the first argument is the one
    that accounts for the result (`accepted_in_number_branch`).
  - For every number and every symbol as first argument, dispatching on its
    shape, rejecting what no overload accepts, and then quoting or evaluating
    the second operand reproduces the typed run (`elaborated_agrees`).  The
    overload check must be elaborated too: without it, a symbol that no
    overload accepts gets a result (`admission_must_be_elaborated`).
  - The declarations stay in the space as data, so reflection is unchanged.
  - This covers the two declarations of `select-second` with numbers and
    symbols as first arguments.  It does not derive an elaboration for other
    types.
* **Erasure on the fragment where it is sound.**  An inert operand, whose value
  is its own syntax and which emits nothing, is passed alike in either mode
  (`inert_passes_alike`, `inert_ignored_alike`).  On calls whose operands are
  inert, source deletion preserves returns and events; reflection must be
  excluded from the observation.

Each separation is one particular context, not a claim about all quotation.
`EffectfulDemandAgreement.strategies_agree_iff` quantifies over all clients of
three evaluation strategies; it neither decides a given call nor compares
syntax with a value.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.DemandErasure

open Mettapedia.GSLT.Dynamics.EffectfulDemandAgreement
open Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTa.Strategy.Overloads
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.Elaboration

/-! ## Operands and bodies -/

section Bodies

variable {D E : Type}

/-- An operand: the syntax passed when it is held, and the computation run
when its value is demanded. -/
structure Operand (D E : Type) where
  source : D
  compute : Comp E D

/-- A body that returns its operand, using it once. -/
def returning (mode : Mode) (operand : Operand D E) : Comp E D :=
  match mode with
  | .data => Comp.pure operand.source
  | .value | .name | .need => operand.compute

/-- A body that ignores its operand: only an evaluated operand is run. -/
def ignoring (answer : D) (mode : Mode) (operand : Operand D E) : Comp E D :=
  match mode with
  | .value => Comp.map (fun _ => answer) operand.compute
  | .data | .name | .need => Comp.pure answer

/-- An inert operand: its value is its syntax, and it emits nothing. -/
def Inert (operand : Operand D E) : Prop := operand.compute = Comp.pure operand.source

/-- **An inert operand is returned alike under every demand.** -/
theorem inert_passes_alike (operand : Operand D E) (inert : Inert operand) (mode mode' : Mode) :
    returning mode operand = returning mode' operand := by
  unfold Inert at inert
  cases mode <;> cases mode' <;> simp [returning, inert]

/-- **An inert operand is ignored alike under every demand.** -/
theorem inert_ignored_alike (answer : D) (operand : Operand D E) (inert : Inert operand)
    (mode mode' : Mode) : ignoring answer mode operand = ignoring answer mode' operand := by
  unfold Inert at inert
  cases mode <;> cases mode' <;> simp [ignoring, inert, Comp.map, Comp.pure]

end Bodies

/-! ## Source deletion -/

inductive Datum where
  /-- The syntax `(+ 1 1)`. -/
  | sum
  /-- The value `2`. -/
  | two
  /-- The constant answer `ok`. -/
  | ok
  deriving DecidableEq, Repr

/-- `(+ 1 1)`: its syntax differs from its value. -/
def sum : Operand Datum Unit := ⟨.sum, Comp.pure .two⟩

/-- An operand whose evaluation records one write. -/
def writing : Operand Datum Unit := ⟨.sum, [(.two, [()])]⟩

/-- The literal `2`: inert. -/
def literal : Operand Datum Unit := ⟨.two, Comp.pure .two⟩

theorem literal_inert : Inert literal := rfl

/-- `(: f (-> Atom Atom))`. -/
def atomDecl : Decl := ⟨"f", [.atom], .atom⟩

/-- `(: f (-> Number Atom))`. -/
def numberDecl : Decl := ⟨"f", [.value "Number"], .atom⟩

theorem atom_holds (fallback : Mode) : demandAt fallback 0 (standing numbers [atomDecl] []) = .data :=
  rfl

theorem number_evaluates (fallback : Mode) :
    demandAt fallback 0 (standing numbers [numberDecl] []) = .value := rfl

/-- **Returns do not factor through the erased source**: deleting either
declaration leaves the same source, but `(f (+ 1 1))` returns its syntax under
one and `2` under the other. -/
theorem returns_do_not_factor (fallback : Mode) :
    ¬ ∃ fromErased : Comp Unit Datum, ∀ decls ∈ [[atomDecl], [numberDecl]],
      returning (demandAt fallback 0 (standing numbers decls [])) sum = fromErased := by
  rintro ⟨fromErased, factors⟩
  have held := factors [atomDecl] (by simp)
  have evaluated := factors [numberDecl] (by simp)
  rw [atom_holds] at held
  rw [number_evaluates] at evaluated
  exact absurd (held.trans evaluated.symm) (by decide)

/-- At the literal `2` both declarations return `2`. -/
theorem literal_returns_alike (fallback : Mode) :
    returning (demandAt fallback 0 (standing numbers [atomDecl] [])) literal =
      returning (demandAt fallback 0 (standing numbers [numberDecl] [])) literal :=
  inert_passes_alike literal literal_inert _ _

/-- **Equal answers, different effects**: `(= (g $x) ok)` returns `ok` under
both declarations, and only the evaluating one records the write. -/
theorem effects_differ_with_equal_answers (fallback : Mode) :
    List.map Prod.fst (ignoring .ok (demandAt fallback 0 (standing numbers [atomDecl] [])) writing) =
        List.map Prod.fst (ignoring .ok (demandAt fallback 0 (standing numbers [numberDecl] [])) writing) ∧
      ignoring .ok (demandAt fallback 0 (standing numbers [atomDecl] [])) writing ≠
        ignoring .ok (demandAt fallback 0 (standing numbers [numberDecl] [])) writing := by
  rw [atom_holds, number_evaluates]
  decide

/-- A reflective query: the declared types of a head. -/
def declaredTypes (space : List Decl) (head : String) : List (List MTy × MTy) :=
  (space.filter fun d => d.head == head).map fun d => (d.params, d.result)

/-- The declarations of `select-second`. -/
abbrev selectSecond : List Decl := [lazySecond, strictSecond]

/-- **Reflection sees source deletion.** -/
theorem reflection_sees_source_deletion :
    (declaredTypes selectSecond "sx").length = 2 ∧ (declaredTypes [] "sx").length = 0 := by
  decide

/-! ## Elaborating demand into executable content -/

/-- **The second operand's demand is not a fixed mode of the call.** -/
theorem demand_not_static (fallback : Mode) :
    ¬ ∃ mode : Mode, ∀ value ∈ [cnum 2, csym "True"],
      demandAt fallback 1 (standing numbers selectSecond [(0, value)]) = mode := by
  rintro ⟨mode, fixed⟩
  obtain ⟨number, bool⟩ := first_operand_decides_second fallback
  rw [fixed (cnum 2) (by simp)] at number
  rw [fixed (csym "True") (by simp)] at bool
  exact absurd (number.symm.trans bool) (by decide)

section Runs

variable {D E : Type}

/-- The typed run: the first operand is evaluated once, and the declarations
that survive its check decide the second operand's demand. -/
noncomputable def typedRun (fallback : Mode) (first : Comp E MClosed) (second : Operand D E) :
    Comp E D :=
  Comp.bind first fun value =>
    returning (demandAt fallback 1 (standing numbers selectSecond [(0, value)])) second

/-- The demand chosen from the first operand's value, as in
`(if (== $tag 2) (hold …) (run …))`. -/
def tagDemand (value : MClosed) : Mode := if value = cnum 2 then .data else .value

/-- The elaborated program: bind the first operand once and choose hold or run
in each branch.  It does not consult the declarations. -/
def elaboratedRun (first : Comp E MClosed) (second : Operand D E) : Comp E D :=
  Comp.bind first fun value => returning (tagDemand value) second

/-- `(amb 2 True)`. -/
def twoOrTrue : Comp E MClosed := [(cnum 2, []), (csym "True", [])]

theorem bind_twoOrTrue (k : MClosed → Comp E D) :
    Comp.bind twoOrTrue k = k (cnum 2) ++ k (csym "True") := by
  simp [twoOrTrue, Comp.bind]

theorem true_ne_two : csym "True" ≠ cnum 2 := by
  intro equal
  cases equal

/-- **Per-branch elaboration reproduces the typed run** on the
branch-dependent first operand, answers and events alike. -/
theorem elaborated_agrees_on_branches (fallback : Mode) (second : Operand D E) :
    typedRun fallback twoOrTrue second = elaboratedRun twoOrTrue second := by
  obtain ⟨number, bool⟩ := first_operand_decides_second fallback
  rw [typedRun, elaboratedRun, bind_twoOrTrue, bind_twoOrTrue, number, bool]
  simp [tagDemand, true_ne_two]

/-- **No fixed demand reproduces the typed run** on `(amb 2 True)` when the
second operand's syntax differs from its value. -/
theorem static_demand_fails (fallback : Mode) (second : Operand D E)
    (differs : Comp.pure second.source ≠ second.compute) (mode : Mode) :
    Comp.bind twoOrTrue (fun _ => returning mode second) ≠ typedRun fallback twoOrTrue second := by
  obtain ⟨number, bool⟩ := first_operand_decides_second fallback
  rw [typedRun, bind_twoOrTrue, bind_twoOrTrue, number, bool]
  intro same
  cases mode <;> simp only [returning] at same
  · exact differs (List.append_cancel_left same)
  all_goals exact differs (List.append_cancel_right same).symm

end Runs

/-- In the branch where the first argument is `2`, a result is accepted
exactly when the declaration admitting that argument accounts for it. -/
theorem accepted_in_number_branch (value : MClosed) :
    (∃ d ∈ standing numbers selectSecond [(0, cnum 2)], numbers.admits d.result value) ↔
      numbers.admits lazySecond.result value := by
  have keeps : survives numbers (0, cnum 2) lazySecond :=
    ⟨.value "Number", rfl, (show ∃ k, cnum 2 = cnum k from ⟨2, rfl⟩)⟩
  have drops : ¬ survives numbers (0, cnum 2) strictSecond := by
    rintro ⟨t, h, fits⟩
    change some (MTy.value "Bool") = some t at h
    cases h
    change cnum 2 = csym "True" ∨ cnum 2 = csym "False" at fits
    rcases fits with eq | eq <;> cases eq
  rw [result_iff]
  constructor
  · rintro ⟨d, member, checks, admitted⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact admitted
    · exact absurd (checks _ (by simp)) drops
  · intro admitted
    exact ⟨lazySecond, by simp, fun c member => by simp at member; subst member; exact keeps, admitted⟩

/-! ## Every number and every symbol -/

theorem number_keeps (k : Int) : survives numbers (0, cnum k) lazySecond :=
  ⟨.value "Number", rfl, (show ∃ j, cnum k = cnum j from ⟨k, rfl⟩)⟩

theorem number_drops (k : Int) : ¬ survives numbers (0, cnum k) strictSecond := by
  rintro ⟨t, h, fits⟩
  change some (MTy.value "Bool") = some t at h
  cases h
  change cnum k = csym "True" ∨ cnum k = csym "False" at fits
  rcases fits with eq | eq <;> cases eq

theorem symbol_drops_lazy (b : String) : ¬ survives numbers (0, csym b) lazySecond := by
  rintro ⟨t, h, fits⟩
  change some (MTy.value "Number") = some t at h
  cases h
  change ∃ k, csym b = cnum k at fits
  obtain ⟨k, eq⟩ := fits
  cases eq

theorem symbol_strict_iff (b : String) :
    survives numbers (0, csym b) strictSecond ↔ b = "True" ∨ b = "False" := by
  constructor
  · rintro ⟨t, h, fits⟩
    change some (MTy.value "Bool") = some t at h
    cases h
    change csym b = csym "True" ∨ csym b = csym "False" at fits
    rcases fits with eq | eq
    · injection eq with _ _ operator _
      injection operator with names
      exact .inl names
    · injection eq with _ _ operator _
      injection operator with names
      exact .inr names
  · rintro (rfl | rfl)
    · exact ⟨.value "Bool", rfl, .inl rfl⟩
    · exact ⟨.value "Bool", rfl, .inr rfl⟩

theorem standing_number (k : Int) : standing numbers selectSecond [(0, cnum k)] = [lazySecond] := by
  classical
  rw [standing_eq]
  simp [number_keeps k, number_drops k]

theorem standing_symbol (b : String) :
    standing numbers selectSecond [(0, csym b)] =
      if b = "True" ∨ b = "False" then [strictSecond] else [] := by
  classical
  rw [standing_eq]
  by_cases boolean : b = "True" ∨ b = "False"
  · simp [symbol_drops_lazy b, (symbol_strict_iff b).mpr boolean, boolean]
  · simp [symbol_drops_lazy b, mt (symbol_strict_iff b).mp boolean, boolean]

/-- A first argument: a number or a symbol. -/
inductive Input where
  | number (k : Int)
  | symbol (b : String)

def Input.value : Input → MClosed
  | .number k => cnum k
  | .symbol b => csym b

section Checked

variable {D E : Type}

/-- The typed run with admission: when no declaration admits the first
argument the call has no result; otherwise the survivors decide the demand. -/
noncomputable def checkedRun (fallback : Mode) (first : Comp E Input) (second : Operand D E) : Comp E D :=
  Comp.bind first fun input =>
    if standing numbers selectSecond [(0, input.value)] = [] then []
    else returning (demandAt fallback 1 (standing numbers selectSecond [(0, input.value)])) second

/-- The demand read from the shape of the first argument, with its check. -/
def shapeDemand : Input → Option Mode
  | .number _ => some .data
  | .symbol b => if b = "True" ∨ b = "False" then some .value else none

/-- The elaborated program: it reads the first argument's shape, rejects what
no declaration admits, and holds or runs the second operand.  It does not
consult the declarations. -/
def elaboratedRun' (first : Comp E Input) (second : Operand D E) : Comp E D :=
  Comp.bind first fun input =>
    match shapeDemand input with
    | none => []
    | some mode => returning mode second

/-- **For every number and every symbol, elaborating demand and admission into
executable content reproduces the typed run**, answers and events alike. -/
theorem elaborated_agrees (fallback : Mode) (first : Comp E Input) (second : Operand D E) :
    checkedRun fallback first second = elaboratedRun' first second := by
  unfold checkedRun elaboratedRun'
  congr 1
  funext input
  cases input with
  | number k =>
      simp only [Input.value, standing_number, shapeDemand]
      rfl
  | symbol b =>
      simp only [Input.value, standing_symbol, shapeDemand]
      by_cases boolean : b = "True" ∨ b = "False"
      · simp [boolean]
        rfl
      · simp [boolean]

/-- **The admission check is part of the elaboration**: dropping it and
passing a rejected symbol's operand by the fallback gives a result the typed
run does not. -/
theorem admission_must_be_elaborated (fallback : Mode) (second : Operand D E)
    (nonempty : returning fallback second ≠ []) :
    checkedRun fallback (Comp.pure (.symbol "a")) second ≠
      Comp.bind (Comp.pure (Input.symbol "a")) fun _ => returning fallback second := by
  have rejected : shapeDemand (Input.symbol "a") = none := by decide
  rw [elaborated_agrees, elaboratedRun', Comp.bind_pure, Comp.bind_pure, rejected]
  exact fun same => nonempty same.symm

end Checked

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.DemandErasure
