module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Lean.Elab.Term.TermElabM
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public meta import Lean.Elab.Term.TermElabM

@[expose] public section

/-! # Certifying distinct declaration labels by their source positions

A lookup tree proposes the position of each label. Checking those positions
in source order certifies distinctness, independently of how the lookup
tree was constructed or balanced.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface.LabelRanks

inductive Table where
  | empty
  | branch (key : String) (index : Nat) (left right : Table)

def rank (s : String) : Table → Option Nat
  | .empty => none
  | .branch k i l r =>
    match compare s k with
    | .lt => rank s l
    | .eq => some i
    | .gt => rank s r

theorem distinct {names : List String} (table : Table)
    (checked : names.map (fun s => rank s table) = (List.range names.length).map some) : names.Nodup := by
  apply List.Nodup.of_map (fun s => rank s table)
  rw [checked]
  exact (List.nodup_map_iff (Option.some_injective _)).mpr List.nodup_range

def Matches (table : Table) (start : Nat) (names : List String) : Prop :=
  names.map (fun x => rank x table) = (List.range' start names.length).map some

theorem matches_nil (t : Table) (i : Nat) : Matches t i [] := rfl

theorem matches_cons (t : Table) (i : Nat) (s : String) (rest : List String)
    (position : rank s t = some i) (later : Matches t (i+1) rest) : Matches t i (s :: rest) := by
  simp only [Matches,List.map_cons,List.length_cons,List.range'_succ,List.map_cons,position,List.cons.injEq,true_and]
  exact later

theorem unique (t : Table) (ss : List String) (h : Matches t 0 ss) : ss.Nodup :=
  distinct t (by simpa only [Matches,List.range_eq_range'] using h)

open Lean Elab Term
meta def tree : Nat → List (String × Nat) → Lean.Expr
  | 0, _ | _, [] => mkConst ``Table.empty
  | d+1, values =>
    let k := values.length/2
    match values.drop k with
    | [] => mkConst ``Table.empty
    | (key,i)::after => mkApp4 (mkConst ``Table.branch) (toExpr key) (toExpr i)
        (tree d (values.take k)) (tree d after)

scoped syntax (name := rankView) "module_label_ranks% " term:max : term
@[term_elab rankView] meta unsafe def elabRank : TermElab := fun stx _ => do
  let `(module_label_ranks% $source:term) := stx | throwUnsupportedSyntax
  let type := mkApp (mkConst ``List [Level.zero]) (mkConst ``String)
  let e ← elabTermEnsuringType source type
  synthesizeSyntheticMVarsNoPostponing
  let names ← Meta.evalExpr (List String) type (← instantiateMVars e)
  return tree names.length ((names.zipIdx).mergeSort (fun p q => p.1 ≤ q.1))

/-- Each lookup is checked separately by conversion before its result is
combined with the others. Quoting the proposed labels does not validate
the source: the resulting proposition must still have the target type. -/
scoped syntax (name := ranksChecked) "module_distinct_labels% " term:max " using " term:max : term
@[term_elab ranksChecked] meta unsafe def elabDistinct : TermElab := fun stx _ => do
  let `(module_distinct_labels% $source:term using $candidate:term) := stx | throwUnsupportedSyntax
  let strings := mkApp (mkConst ``List [Level.zero]) (mkConst ``String)
  let src ← elabTermEnsuringType source strings
  let t ← elabTermEnsuringType candidate (mkConst ``Table)
  synthesizeSyntheticMVarsNoPostponing
  let table ← instantiateMVars t
  let names ← Meta.evalExpr (List String) strings (← instantiateMVars src)
  let mut tail := toExpr ([] : List String)
  let mut proof := mkApp2 (mkConst ``matches_nil) table (toExpr names.length)
  for (key,i) in names.zipIdx.reverse do
    let label := toExpr key
    let number := toExpr i
    let rhs := toExpr (some i)
    let query := mkApp2 (mkConst ``rank) label table
    let obligation ← Meta.mkEq query rhs
    let receipt ← Meta.mkAuxTheorem obligation (← Meta.mkEqRefl rhs) (kind? := `_label_position)
    proof := mkAppN (mkConst ``matches_cons) #[table,number,label,tail,receipt,proof]
    tail := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``String) label tail
  return mkApp3 (mkConst ``unique) table tail proof

end Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface.LabelRanks

end
