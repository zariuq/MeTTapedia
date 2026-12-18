module

public import Mettapedia.GSLT.LanguageDef.ModuleFormat.PrologDatalog
public import Mettapedia.Languages.Datalog.ClosureTyping
public import Mettapedia.Languages.Datalog.LPBridge
public import Mettapedia.Logic.Prolog.PositiveFragment

/-!
# The positive Prolog fragment of a checked Datalog program

Static range restriction survives the translation to LP, including the
separate positional variables used for anonymous arguments. Admission
through the Prolog reader therefore gives an ordered embedding and finite
saturation of the resulting clauses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleFormat.PrologDatalog.Semantics

open Mettapedia.Logic
open Mettapedia.Logic.Prolog
open Mettapedia.Logic.Prolog.PositiveFragment

open Mettapedia.Languages.Datalog in
theorem recover_clause_stream (source : Mettapedia.Languages.Datalog.Program) :
    Program.toLP? (Program.ofLP (LPBridge.encodeProgram source)) =
      some (LPBridge.encodeProgram source) :=
  Program.toLP?_ofLP _

open Mettapedia.Languages.Datalog
open Mettapedia.Languages.Datalog.LPBridge

local instance : DecidableEq LPBridge.signature.vars := inferInstanceAs (DecidableEq Variable)

private theorem body_var (atom : Atom) (name : String) (site : Nat)
    (used : name ∈ atom.variables) :
    Variable.named name ∈ (encodeAtom site atom).freeVars := by
  obtain ⟨arg, inside, use⟩ := List.mem_flatMap.mp used
  have eq : arg = .var name := by
    cases arg with
    | literal _ | anonymous => simp [Argument.vars] at use
    | var n =>
      have h : name = n := by simpa [Argument.vars] using use
      rw [h]
  obtain ⟨i, hi, atIndex⟩ := List.getElem_of_mem inside
  refine Finset.mem_biUnion.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, ?_⟩
  change Variable.named name ∈ (encodeArgument site i atom.arguments[i]).freeVars
  rw [atIndex, eq]
  exact Finset.mem_singleton.mpr rfl

theorem safe_clause (c : Clause) (safe : c.RangeRestricted) :
    (encodeClause c).isRangeRestricted := by
  intro v hv
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hv
  let i : Fin c.head.arguments.length := j
  change v ∈ (encodeArgument 0 i.val c.head.arguments[i.val]).freeVars at hj
  have required : c.head.arguments[i.val] ∈ c.requiredArguments :=
    List.mem_append.mpr (.inl (List.getElem_mem i.isLt))
  cases h : c.head.arguments[i.val] with
  | anonymous => exact False.elim (safe.1 _ required h)
  | literal value => simp [h, encodeArgument, LP.Term.freeVars] at hj
  | var name =>
    rw [h] at hj
    have eq : v = Variable.named name := Finset.mem_singleton.mp hj
    have needed : name ∈ c.requiredVariables :=
      List.mem_flatMap.mpr ⟨_, required, by simp [h, Argument.vars]⟩
    obtain ⟨a, positive, used⟩ := List.mem_flatMap.mp (safe.2 name needed)
    have inside : Premise.atom a ∈ c.body := by
      obtain ⟨p, hp, e⟩ := List.mem_filterMap.mp positive
      cases p with
      | comparison _ => contradiction
      | atom b =>
        change some b = some a at e
        exact (Option.some.inj e) ▸ hp
    obtain ⟨k, hk, located⟩ := List.getElem_of_mem inside
    rw [eq]
    refine ⟨encodeAtom (k+1) a, List.mem_mapIdx.mpr ⟨k, hk,?_⟩, body_var a name _ used⟩
    rw [located]
    rfl

theorem checked_safe (source : Mettapedia.Languages.Datalog.Program)
    (checked : ProgramStatic.checkProgram source = true) :
    ∀ c ∈ encodeProgram source, c.isRangeRestricted := by
  intro c hc
  obtain ⟨⟨i, rule⟩, origin, rfl⟩ := List.mem_map.mp hc
  obtain ⟨_, typed⟩ := Closure.clauseAt_typed source
    ((ProgramStatic.checkProgram_iff _).mp checked)
    ((ProgramGrounding.clauseAt_iff_numbered _ _ _).mpr origin)
  exact safe_clause rule typed.1

def core (source : Mettapedia.Languages.Datalog.Program)
    (checked : ProgramStatic.checkProgram source = true) : PositiveCore LPBridge.signature :=
  ⟨encodeProgram source, checked_safe source checked⟩

theorem checked_recovered (source : Mettapedia.Languages.Datalog.Program)
    (checked : ProgramStatic.checkProgram source = true) :
    PositiveCore.recognize (Program.ofLP (encodeProgram source)) = some (core source checked) :=
  PositiveCore.recover (core source checked)

/-- At the clause level comparison predicates are ordinary relations.
    Their intended interpretation, declaration metadata and output
    projection are separate obligations of the source semantics. -/
theorem checked_complete (source : Mettapedia.Languages.Datalog.Program)
    (checked : ProgramStatic.checkProgram source = true)
    (inputs : List (LP.GroundAtom LPBridge.signature)) :
    ∃ n, (rounds (asDatabase inputs (encodeProgram source)) n).1 =
      LP.leastHerbrandModel (asClauses inputs (encodeProgram source)) :=
  safe_complete (σ := LPBridge.signature) (fun _ => .const (Value.number 0)) inputs
    (encodeProgram source) (checked_safe source checked)

theorem accepted_prolog (declarations : List RelationDeclaration)
    (forms : List Mettapedia.Logic.Prolog.ReaderSource.Form)
    (source : Mettapedia.Languages.Datalog.Program)
    (accepted : PrologDatalog.program? declarations forms = some source) :
    ∃ p : PositiveCore LPBridge.signature, p.val = encodeProgram source ∧
      PositiveCore.recognize (Program.ofLP (encodeProgram source)) = some p := by
  have checked := (ProgramStatic.checkProgram_iff _).mpr (PrologDatalog.program?_typed accepted)
  exact ⟨core source checked, rfl, checked_recovered source checked⟩

/-- The selected stage is stable. Moving the input between unit clauses
and the base set changes the order of proofs, but no later stage adds a
ground consequence. -/
theorem accepted_stabilizes (declarations : List RelationDeclaration)
    (forms : List Mettapedia.Logic.Prolog.ReaderSource.Form)
    (source : Mettapedia.Languages.Datalog.Program)
    (accepted : PrologDatalog.program? declarations forms = some source)
    (inputs : List (LP.GroundAtom LPBridge.signature)) :
    ∃ n, ∀ m ≥ n, (rounds (asDatabase inputs (encodeProgram source)) m).1 =
      LP.leastHerbrandModel (asClauses inputs (encodeProgram source)) := by
  have checked := (ProgramStatic.checkProgram_iff _).mpr (PrologDatalog.program?_typed accepted)
  obtain ⟨n, stage⟩ := checked_complete source checked inputs
  refine ⟨n, fun m later => ?_⟩
  rw [rounds_exact] at stage ⊢
  refine Set.Subset.antisymm ?_ ?_
  · rw [sameLeastModel (σ := LPBridge.signature) (fun _ => .const (Value.number 0))]
    exact LP.T_P_LP_iter_le_leastHerbrandModel _ _
  · rw [← stage]
    exact LP.T_P_LP_iter_mono _ n m later

private def edge : Atom := ⟨["edge"], [.var "X", .var "Y"]⟩
private def path : Atom := ⟨["path"], [.var "X", .var "Z"]⟩
private def nextEdge : Atom := ⟨["edge"], [.var "Y", .var "Z"]⟩
private def safeRule := encodeClause ⟨path, [.atom edge, .atom nextEdge]⟩
private def unsafeRule := encodeClause ⟨path, [.atom edge]⟩
private def anonymousHead := encodeClause ⟨⟨["p"], [.anonymous]⟩, [.atom edge]⟩

example : (PositiveCore.recognize (Program.ofLP [safeRule, safeRule])).map (·.val.length) =
    some 2 := by decide
example : (PositiveCore.recognize (Program.ofLP [unsafeRule])).isNone = true := by decide
example : (PositiveCore.recognize (Program.ofLP [anonymousHead])).isNone = true := by decide
example : (PositiveCore.recognize [{head := safeRule.head, body := .cut}]).isNone = true := by
  decide
example : (PositiveCore.recognize
    [{head := safeRule.head, body := .disj (.call safeRule.head) .fail}]).isNone = true := by
  decide

end Mettapedia.GSLT.LanguageDef.ModuleFormat.PrologDatalog.Semantics
