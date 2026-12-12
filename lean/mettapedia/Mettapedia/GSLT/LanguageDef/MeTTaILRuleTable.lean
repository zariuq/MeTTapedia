module

public import Mettapedia.GSLT.LanguageDef.MeTTaILFirstSuccess

/-!
# Ordered rule lookup by constructor

A constructor selects those rules that can match it, in source order.
The fallback for an unlisted constructor preserves the untagged rules.
The table stores positions, so two equal rules can remain distinct.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.MeTTaILRuleTable

open MeTTaIL

def ruleHead (rule : RewriteDecl) : Option String :=
  match rule.rw with
  | .base (.sexp (.id head) _) _ => some head
  | _ => none

def keeps (label : String) (rule : RewriteDecl) : Bool :=
  match ruleHead rule with
  | some head => head == label
  | none => true

private theorem missed_rule (label : String) (args : List AST) {rule : RewriteDecl}
    (skipped : keeps label rule = false) :
    applyBaseRewrite rule (.sexp (.id label) args) = none := by
  rcases rule with ⟨name, body⟩
  cases body with
  | ctx hypothesis body => simp [keeps, ruleHead] at skipped
  | base left right =>
    cases left with
    | var path => simp [keeps, ruleHead] at skipped
    | subst body repl path => simp [keeps, ruleHead] at skipped
    | sexp head patterns =>
      cases head <;> simp [keeps, ruleHead] at skipped
      case id head =>
        have different : (Label.id head == Label.id label) = false := by
          change (head == label) = false
          simp [skipped]
        simp [applyBaseRewrite, AST.matchPat, different]

private theorem root_eq_filtered (rules : List RewriteDecl) (label : String) (args : List AST) :
    (rules.findSome? fun rule => applyBaseRewrite rule (.sexp (.id label) args)) =
      (rules.filter (keeps label)).findSome? (fun rule => applyBaseRewrite rule (.sexp (.id label) args)) := by
  induction rules with
  | nil => rfl
  | cons rule rest ih =>
    cases kept : keeps label rule with
    | false => simp [kept, missed_rule label args kept, ih]
    | true => simp [kept, List.findSome?_cons, ih]

structure Table where
  branches : List (String × List Nat)
  fallback : List Nat
  deriving DecidableEq

def positions {α : Type} (keep : α → Bool) (rows : List α) : List Nat :=
  rows.zipIdx.filterMap fun (row, index) => if keep row then some index else none

private theorem filterMap_eq_of_mem {α β : Type} {f g : α → Option β} (rows : List α)
    (same : ∀ row ∈ rows, f row = g row) : rows.filterMap f = rows.filterMap g := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    simp only [List.filterMap_cons, same row List.mem_cons_self,
      ih (fun part present => same part (List.mem_cons_of_mem _ present))]

theorem filter_eq_positions {α : Type} (keep : α → Bool) (rows : List α) :
    rows.filter keep = (positions keep rows).filterMap (fun i => rows[i]?) := by
  calc
    rows.filter keep = (rows.zipIdx.map Prod.fst).filter keep :=
      congrArg (List.filter keep) (List.zipIdx_map_fst 0 rows).symm
    _ = _ := by
      rw [positions, List.filterMap_filterMap, List.filter_map,
        ← List.filterMap_eq_map', List.filterMap_filter]
      apply filterMap_eq_of_mem
      intro row present
      by_cases kept : keep row.1
      · simp [kept, List.mem_zipIdx_iff_getElem?.mp present]
      · simp [kept]

def expected (rules : List RewriteDecl) : Table :=
  ⟨(rules.filterMap ruleHead).eraseDups.map (fun head => (head, positions (keeps head) rules)),
    positions (fun rule => (ruleHead rule).isNone) rules⟩

def bucket (table : Table) (head : String) : List Nat :=
  (table.branches.findSome? fun row => if row.1 = head then some row.2 else none).getD table.fallback

private theorem find_bucket (labels : List String) (value : String → List Nat) (head : String) :
    ((labels.map fun name => (name, value name)).findSome? fun row =>
      if row.1 = head then some row.2 else none) =
      if head ∈ labels then some (value head) else none := by
  induction labels with
  | nil => simp
  | cons name tail ih =>
    by_cases same : name = head
    · subst name
      simp
    · simp [same, Ne.symm same, ih]

theorem read_expected (rules : List RewriteDecl) (head : String) :
    (bucket (expected rules) head).filterMap (fun i => rules[i]?) = rules.filter (keeps head) := by
  simp only [bucket, expected, find_bucket]
  by_cases present : head ∈ (rules.filterMap ruleHead).eraseDups
  · simpa only [present, ite_true, Option.getD_some] using
      (filter_eq_positions (keeps head) rules).symm
  · simp only [present, ite_false, Option.getD_none]
    rw [← filter_eq_positions]
    apply List.filter_congr
    intro rule member
    cases h : ruleHead rule with
    | none => simp [keeps, h]
    | some name =>
      have different : name ≠ head := by
        intro same
        subst name
        exact present (List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨rule, member, h⟩))
      simp [keeps, h, different]

def root (p : Presentation) (table : Table) (source : AST) : Option AST :=
  match source with
  | .sexp (.id head) args =>
    ((bucket table head).filterMap (fun i => p.rewrites[i]?)).findSome?
      fun rule => applyBaseRewrite rule (.sexp (.id head) args)
  | _ => p.rewrites.findSome? (fun rule => applyBaseRewrite rule source)

theorem root_eq (p : Presentation) (source : AST) :
    root p (expected p.rewrites) source = (baseReducts p source).head? := by
  cases source with
  | var name => simp [root, baseReducts]
  | subst body repl path => simp [root, baseReducts]
  | sexp label args =>
    cases label <;> try simp [root, baseReducts]
    case id head =>
      simp only [read_expected p.rewrites head, ← root_eq_filtered]

def evaluate (p : Presentation) (table : Table) (fuel : Nat) (source : AST) : AST :=
  MeTTaILFirstSuccess.evaluate (m := Id) (root p table) fuel source

theorem evaluate_eq (p : Presentation) {table : Table} (checked : table = expected p.rewrites)
    (fuel : Nat) (source : AST) : evaluate p table fuel source = eval p fuel source := by
  subst table
  exact MeTTaILFirstSuccess.evaluate_eq p _ (root_eq p) fuel source

namespace Controls

private def constructorRule : RewriteDecl :=
  ⟨"constructor", .base (.sexp (.id "source") []) (.sexp (.id "target") [])⟩

private def untaggedRule : RewriteDecl :=
  ⟨"untagged", .base (.sexp .wild []) (.sexp (.id "target") [])⟩

private def rules : List RewriteDecl := [untaggedRule, constructorRule, constructorRule, untaggedRule]

example : bucket (expected rules) "source" = [0, 1, 2, 3] := rfl
example : bucket (expected rules) "other" = [0, 3] := rfl
example : expected rules ≠ ⟨[("source", [1, 2, 0, 3])], [0, 3]⟩ := by decide

end Controls

#print axioms evaluate_eq

end Mettapedia.GSLT.LanguageDef.MeTTaILRuleTable
