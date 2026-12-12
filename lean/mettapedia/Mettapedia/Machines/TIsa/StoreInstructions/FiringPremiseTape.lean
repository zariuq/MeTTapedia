module

public import Mettapedia.Machines.TIsa.StoreInstructions.SymbolicFiringCode

/-!
# The ordered premise tape of a selected firing

A MATCH sees the identity and term of the same snapshot
occurrence. It checks the use of that occurrence, then
records one equation. TELL records an equation without
deciding it. The resolver receives the exact ordered
information of the Transform firing.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.FiringPremiseTape

open Mettapedia.Logic.LP
open Derivation (Role Match Store)
open Derivation.SymbolicFiring (Attempt LiveWorld Rules problem)
open SymbolicExecution (Equations Work storeOf initial propose)
open SymbolicPortCode (Port Ready)

universe u p
variable {σ : LPSignature.{u,u,p,u}}

abbrev Entry (σ : LPSignature) := Match (Term σ) (Work σ)
abbrev Equation (σ : LPSignature) := Term σ × Term σ

inductive Op (σ : LPSignature) where
  | select (role : Role) (pattern : Term σ) (ordinal : ℕ)
  | tell (equation : Equation σ)

def Op.advance : Op σ → ℕ
  | .select _ _ _ => 1
  | .tell _ => 0

def Op.record (store : Store (Term σ)) (entry : Entry σ) : Op σ → Option (Entry σ × Equation σ)
  | .select role pattern ordinal =>
    store.occurrences[ordinal]?.bind fun candidate =>
      (propose role pattern entry candidate).map (fun following => (following, (pattern, candidate.2)))
  | .tell equation => some ({ entry with bindings := entry.bindings.extend equation }, equation)

def run (store : Store (Term σ)) (entry : Entry σ) : List (Op σ) → Option (Entry σ × Equations σ)
  | [] => some (entry, [])
  | op :: later => (op.record store entry).bind fun (chosen, equation) =>
    (run store chosen later).map fun (finish, equations) => (finish, equation :: equations)

theorem Op.records_equation (store : Store (Term σ)) (entry : Entry σ) (op : Op σ)
    {after : Entry σ} {eqn : Equation σ} (known : op.record store entry = some (after, eqn)) :
    after.bindings.newer = eqn :: entry.bindings.newer := by
  cases op with
  | tell equation =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj known)
    rfl
  | select role pattern ordinal =>
    simp only [Op.record] at known
    obtain ⟨candidate, chosen, recorded⟩ := Option.bind_eq_some_iff.mp known
    obtain ⟨next, allowed, result⟩ := Option.map_eq_some_iff.mp recorded
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj result
    unfold propose at allowed
    split at allowed
    · obtain rfl := Option.some.inj allowed
      cases role <;> rfl
    · contradiction

theorem history (store : Store (Term σ)) (ops : List (Op σ)) (entry : Entry σ)
    {after : Entry σ} {eqs : Equations σ} (known : run store entry ops = some (after, eqs)) :
    after.bindings.newer = eqs.reverse ++ entry.bindings.newer := by
  induction ops generalizing entry after eqs with
  | nil =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj known)
    rfl
  | cons first rest ih =>
    simp only [run] at known
    obtain ⟨⟨selected, eqn⟩, step, more⟩ := Option.bind_eq_some_iff.mp known
    obtain ⟨⟨finish, equations⟩, remaining, found⟩ := Option.map_eq_some_iff.mp more
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj found
    rw [ih selected remaining, first.records_equation store entry step]
    simp [List.reverse_cons, List.append_assoc]

theorem equation_count (store : Store (Term σ)) (ops : List (Op σ)) (entry : Entry σ)
    {after : Entry σ} {eqs : Equations σ} (known : run store entry ops = some (after, eqs)) :
    eqs.length = ops.length := by
  induction ops generalizing entry after eqs with
  | nil =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj known)
    rfl
  | cons first rest ih =>
    obtain ⟨⟨selected, eqn⟩, step, more⟩ := Option.bind_eq_some_iff.mp known
    obtain ⟨⟨finish, equations⟩, remaining, found⟩ := Option.map_eq_some_iff.mp more
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj found
    simp only [List.length_cons, ih selected remaining]

theorem run_append (store : Store (Term σ)) (entry : Entry σ) (first later : List (Op σ)) :
    run store entry (first ++ later) =
      (run store entry first).bind fun (selected, eqs) =>
        (run store selected later).map fun (final, more) => (final, eqs ++ more) := by
  induction first generalizing entry with
  | nil => simp [run]
  | cons op rest ih =>
    simp only [List.cons_append, run]
    cases recorded : op.record store entry with
    | none => rfl
    | some result =>
      obtain ⟨picked, equation⟩ := result
      simp only [Option.bind_some, ih]
      cases run store picked rest with
      | none => rfl
      | some output =>
        obtain ⟨chosen, eqs⟩ := output
        simp [Option.map_map, Function.comp_def]

def ports (world : LiveWorld σ) (role : Role) (entries : List (Port σ)) : List (Op σ) :=
  entries.map fun (term, id) => .select role term (world.live.idxOf id)

theorem selected_occurrence (world : LiveWorld σ) (id : ℕ) (present : id ∈ world.live) :
    (storeOf world).occurrences[world.live.idxOf id]? = some (id, world.state.label id) := by
  have bound : world.live.idxOf id < world.live.length := List.idxOf_lt_length_iff.mpr present
  simp only [storeOf, List.getElem?_map, List.getElem?_eq_getElem bound, List.getElem_idxOf, Option.map_some]

theorem ports_exact (world : LiveWorld σ) (role : Role) (entries : List (Port σ)) (entry : Entry σ)
    (allowed : Ready world role entry entries) :
    run (storeOf world) entry (ports world role entries) =
      some (SymbolicPortCode.extendAll world.state.label role entries entry,
        entries.map fun pair => (pair.1, world.state.label pair.2)) := by
  induction allowed with
  | nil => rfl
  | @cons entry pair rest live permitted tail ih =>
    have taken := selected_occurrence world pair.2 live
    have step : (Op.select role pair.1 (world.live.idxOf pair.2)).record (storeOf world) entry =
        some (SymbolicPortCode.extend world.state.label role entry pair, (pair.1, world.state.label pair.2)) := by
      simp only [Op.record, taken, Option.bind_some, propose, if_pos permitted, Option.map_some, SymbolicPortCode.extend]
    change run (storeOf world) entry (Op.select role pair.1 (world.live.idxOf pair.2) :: ports world role rest) = _
    simp only [run, step, Option.bind_some, ih, Option.map_some, List.map_cons, SymbolicPortCode.extendAll]

theorem tells_exact (store : Store (Term σ)) (entry : Entry σ) (eqs : Equations σ) :
    run store entry (eqs.map Op.tell) = some (SymbolicTestCode.afterTells entry eqs, eqs) := by
  induction eqs generalizing entry with
  | nil => rfl
  | cons eqn later ih =>
    let next : Entry σ := {entry with bindings := entry.bindings.extend eqn}
    have sequential : SymbolicTestCode.afterTells next later = SymbolicTestCode.afterTells entry (eqn :: later) := by
      cases later <;> simp [SymbolicTestCode.afterTells, next, Work.extend, List.reverse_cons, List.append_assoc]
    change (some (next, eqn)).bind
      (fun result => (run store result.1 (later.map Op.tell)).map (fun done => (done.1, result.2 :: done.2))) = _
    simp only [Option.bind_some, ih, Option.map_some, sequential]

variable {rules : Rules σ} {world : LiveWorld σ}

def compile (trial : Attempt rules world) : List (Op σ) :=
  ports world .take (SymbolicPrepared.takes trial) ++
    (ports world .read (SymbolicPrepared.reads trial) ++ (SymbolicPrepared.body trial).tell.map Op.tell)

def information (trial : Attempt rules world) : Equations σ :=
  ((SymbolicPrepared.takes trial ++ SymbolicPrepared.reads trial).map fun p => (p.1, world.state.label p.2)) ++
    (SymbolicPrepared.body trial).tell

theorem compile_exact (trial : Attempt rules world) :
    run (storeOf world) (initial σ) (compile trial) = some (SymbolicFiringCode.beforeSolve trial, information trial) := by
  rw [compile, run_append, ports_exact _ _ _ _ (SymbolicPrepared.takes_ready trial)]
  change (run (storeOf world) (SymbolicPrepared.afterTakes trial) _).map _ = _
  rw [run_append, ports_exact _ _ _ _ (SymbolicPrepared.reads_ready trial)]
  change ((run (storeOf world) (SymbolicPrepared.entered trial) _).map _).map _ = _
  rw [tells_exact]
  simp only [Option.map_some, SymbolicFiringCode.beforeSolve, information, List.map_append, List.append_assoc]

theorem information_exact (trial : Attempt rules world) :
    world.state.knowledge ++ information trial = problem trial.seed := by
  have chronological := history (storeOf world) (compile trial) (initial σ) (compile_exact trial)
  have source := SymbolicFiringCode.beforeSolve_problem trial
  simpa only [Work.problem, chronological, initial, List.append_nil, List.reverse_reverse] using source

namespace Examples

abbrev signature : LPSignature where
  vars := ℕ
  constants := Bool
  relationSymbols := Empty
  relationArity := fun _ => 0
  functionSymbols := Empty
  functionArity := fun _ => 0

private instance : DecidableEq signature.vars := inferInstanceAs (DecidableEq ℕ)
private instance : DecidableEq signature.constants := inferInstanceAs (DecidableEq Bool)
private instance : DecidableEq signature.functionSymbols := inferInstanceAs (DecidableEq Empty)

def duplicates : Store (Term signature) := ⟨[(7, .const true), (9, .const true)], 10⟩
def takeFrom (ordinal : ℕ) : Op signature := .select .take (.var 0) ordinal

theorem two_equal_atoms_can_supply_two_takes :
    (run duplicates (initial signature) [takeFrom 0, takeFrom 1]).map (fun answer => answer.1.taken) = some [7, 9] := by
  decide +kernel

theorem the_same_occurrence_cannot_supply_two_takes :
    (run duplicates (initial signature) [takeFrom 0, takeFrom 0]).isNone = true := by decide +kernel

theorem an_inconsistent_tell_is_recorded_before_the_solver_declines :
    let announced := run duplicates (initial signature) [.tell (.const true, .const false)]
    announced.isSome = true ∧
      (announced.bind fun selected => SymbolicExecution.resolve [] selected.1).isNone = true := by decide +kernel

end Examples

end Mettapedia.Machines.TIsa.StoreInstructions.FiringPremiseTape
