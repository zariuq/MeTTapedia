module

public import Mettapedia.Logic.TierZero.ScopedJudgments

/-! # Specializing scoped instances into a finite flat rule image

A table entry contains just an ordered premise vector and a conclusion. The executor
selects a row by number, compares its named parents, and appends the conclusion.
An installation may specialize any finite menu of rule witnesses and contexts.
It can serve many certificates. A missing or malformed entry refuses that instruction.
The general checker remains available for instances outside an installation.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Scoped.Flat
open Mettapedia.Logic.TierZero
open Mettapedia.Logic.TierZero.Scoped
universe u

abbrev Image (J : Type u) := List (Option (List J × J))

abbrev machine {J : Type u} (rows : Image J) : Presentation where
  J := J
  R := ULift.{u} Nat
  A := PUnit
  inst i _ := rows[i.down]?.join
  side _ := false

variable {T : Theory.{u}}
abbrev Key (T : Theory.{u}) := Reason T.Rule × List T.Decl

def install (T : Theory.{u}) (keys : List (Key T)) : Image (Sequent T) :=
  keys.map fun k => (presentation T).inst k.1 k.2

abbrev Instruction := Nat × List Kid

def code {J : Type u} (rows : Image J) (tape : List Instruction) : List (Node (machine rows)) :=
  tape.map fun (i, parents) => (ULift.up i, PUnit.unit, parents)

/-- A finite link manifest. Multiple calls can select the same installed rule. -/
inductive Linked (T : Theory.{u}) (keys : List (Key T)) : List Instruction → Graph T → Prop
  | nil : Linked T keys [] []
  | cons {i r Γ parents tape graph} : keys[i]? = some (r, Γ) → Linked T keys tape graph →
      Linked T keys ((i, parents) :: tape) ((r, Γ, parents) :: graph)

variable [DecidableEq T.Decl] [DecidableEq T.J]

private theorem sameParents (rows : Image (Sequent T)) (look : Kid → Option (Sequent T))
    (ps : List (Sequent T)) (ks : List Kid) :
    discharge (P := machine rows) look ps ks = discharge (P := presentation T) look ps ks := by
  induction ps generalizing ks with
  | nil => cases ks <;> rfl
  | cons p ps ih => cases ks <;> simp [discharge,machine,presentation,ih]

theorem run_hit {P : Presentation.{u}} [DecidableEq P.J] (lib done : List P.J)
    {r a ps c} (hit : P.inst r a = some (ps,c)) (parents : List Kid) (rest : List (Node P)) :
    run lib done ((r,a,parents) :: rest) =
    (if discharge (P := P) (lookup lib done) ps parents then run lib (done ++ [c]) rest else none) := by
  simp [run,hit]

theorem run_miss {P : Presentation.{u}} [DecidableEq P.J] (lib done : List P.J)
    {r a} (miss : P.inst r a = none) (parents : List Kid) (rest : List (Node P)) :
    run lib done ((r,a,parents) :: rest) = none := by simp [run,miss]

/-- Specializing a linked graph preserves its full cache or refusal, from any initial cache. -/
theorem linked_run {keys : List (Key T)} {tape : List Instruction} {graph : Graph T}
    (link : Linked T keys tape graph) (lib done : List (Sequent T)) :
    run (P := machine (install T keys)) lib done (code _ tape) =
    run (P := presentation T) lib done graph := by
  induction link generalizing done with
  | nil => rfl
  | @cons i r Γ parents tail rest found _ ih =>
    have get : (machine (install T keys)).inst (ULift.up i) PUnit.unit = (presentation T).inst r Γ := by
      change ((keys.map _)[i]?).join = _
      simp [List.getElem?_map,found]
    change run (P := machine _) lib done ((ULift.up i,PUnit.unit,parents) :: code _ tail) =
      run (P := presentation T) lib done ((r,Γ,parents) :: rest)
    cases h : (presentation T).inst r Γ with
    | none => rw [run_miss _ _ (get.trans h),run_miss _ _ h]
    | some row =>
      obtain ⟨ps,c⟩ := row
      rw [run_hit _ _ (get.trans h),run_hit _ _ h,sameParents]
      have look : lookup (P := machine (install T keys)) lib done =
          lookup (P := presentation T) lib done := by funext k; cases k <;> rfl
      rw [look,ih]


theorem linked_check {keys : List (Key T)} {tape : List Instruction} {graph : Graph T}
    (link : Linked T keys tape graph) (lib : List (Sequent T)) (root : Kid) (s : Sequent T) :
    check (P := machine (install T keys)) lib (code _ tape) root s = checkGraph lib graph root s := by
  unfold checkGraph check
  rw [linked_run link]
  cases run (P := presentation T) lib [] graph with
  | none => rfl
  | some done => cases root <;> rfl

omit [DecidableEq T.Decl] [DecidableEq T.J] in
theorem installed_sound {keys : List (Key T)} {lib : List (Sequent T)} {s : Sequent T}
    (h : Derivable (machine (install T keys)) lib s) : Derives T lib s := by
  refine Derivable.rec (P := machine (install T keys)) (hyps := lib)
    (motive := fun q _ => Derives T lib q) (fun mem => .imported mem) ?_ h
  rintro ⟨i⟩ _ ps c hit _ ih
  change ((keys.map _)[i]?).join = some (ps,c) at hit
  rw [List.getElem?_map] at hit
  cases key : keys[i]? with
  | none => simp [key] at hit
  | some k =>
    obtain ⟨r,Γ⟩ := k
    simp [key] at hit
    exact derivable_iff.mp (Derivable.rule (P := presentation T) hit
      (fun p mem _ => derivable_iff.mpr (ih p mem rfl)))

def keysOf (T : Theory.{u}) (g : Graph T) : List (Key T) := g.map fun n => (n.1,n.2.1)

def emit (T : Theory.{u}) (start : Nat) : Graph T → List Instruction
  | [] => []
  | (_,_,parents) :: gs => (start,parents) :: emit T (start+1) gs

omit [DecidableEq T.Decl] [DecidableEq T.J] in
private theorem emit_links (prefixKeys suffixKeys : List (Key T)) (g : Graph T) :
    Linked T (prefixKeys ++ keysOf T g ++ suffixKeys) (emit T prefixKeys.length g) g := by
  induction g generalizing prefixKeys with
  | nil => exact .nil
  | cons n rest ih =>
    obtain ⟨r,Γ,parents⟩ := n
    apply Linked.cons
    · simp [keysOf,List.append_assoc]
    · simpa [keysOf,List.append_assoc] using ih (prefixKeys ++ [(r,Γ)])

theorem compiled_check (g : Graph T) (lib : List (Sequent T)) (root : Kid) (s : Sequent T) :
    check (P := machine (install T (keysOf T g))) lib (code _ (emit T 0 g)) root s =
      checkGraph lib g root s := by
  apply linked_check
  simpa using emit_links (T := T) [] [] g

/-- All finite specializations together recover the full open judgment. Any single
installation may cover fewer rule instances. -/
theorem flat_iff (lib : List (Sequent T)) (s : Sequent T) :
    (∃ keys : List (Key T), ∃ tape root,
      check (P := machine (install T keys)) lib (code _ tape) root s = true) ↔ Derives T lib s := by
  constructor
  · rintro ⟨keys,tape,root,ok⟩
    exact installed_sound (check_sound ok)
  · intro h
    obtain ⟨g,root,ok⟩ := (graph_iff lib s).mpr h
    exact ⟨keysOf T g,emit T 0 g,root,(compiled_check g lib root s).trans ok⟩

end Mettapedia.Logic.TierZero.Scoped.Flat
