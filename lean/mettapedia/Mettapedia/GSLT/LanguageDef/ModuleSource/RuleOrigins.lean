module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.FreshJoinCertificate
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.IndexedJoinCertificate
import all Init.Data.Repr

/-!
# Rule names and introduction sites

A constructor names a single operator across a join. A rule label is
local to the introducing instance. Reusing the same source declaration
in two branches gives one site. Two fresh applications of one theory
give two sites, even when both equations have identical bodies.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.RuleOrigins
open Mettapedia.OSLF.MeTTaIL.Syntax

theorem rewrite_keys (i j : Nat) (a b : String) (p q : RewriteRule) :
    (newItem i .rewrite a (.rewrite p)).label =
      (newItem j .rewrite b (.rewrite q)).label ↔ i = j ∧ a = b := by
  simp [newItem, Kind.atInstance]

theorem term_keys (i j : Nat) (a b : String) (p q : GrammarRule) :
    (newItem i .term a (.term p)).label =
      (newItem j .term b (.term q)).label ↔ a = b := by
  simp [newItem, Kind.atInstance]

/-- Two instances of a rule can independently be cited. -/
theorem join_distinct {i j : Nat} (different : i ≠ j) (name : String) (p q : RewriteRule) :
    let a := newItem i .rewrite name (.rewrite p)
    let b := newItem j .rewrite name (.rewrite q)
    joinEntries [a] [b] = .ok [a,b] := by
  simp [joinEntries, ModuleAlgebra.orderedJoin?, ModuleAlgebra.orderedCheck?,
    List.unionCompatible?, List.insertCompatible?, ModuleAlgebra.entryCompatible,
    newItem, Kind.atInstance, different, Ne.symm different]

/-- The same declaration imported by both branches is shared. -/
theorem join_shared (a : Item) : joinEntries [a] [a] = .ok [a] := by
  simp [joinEntries, ModuleAlgebra.orderedJoin?, ModuleAlgebra.orderedCheck?,
    List.unionCompatible?, List.insertCompatible?]

private theorem fold_bound (xs : List Nat) (base : Nat) :
    base ≤ xs.foldl max base ∧ ∀ x ∈ xs, x ≤ xs.foldl max base := by
  induction xs generalizing base with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨le,bound⟩ := ih (max base a)
    refine ⟨(le_max_left _ _).trans le, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | rest
    · exact (le_max_right _ _).trans le
    · exact bound x rest

private theorem leading_marks (n : Nat) (xs : List Char) :
    n ≤ ((List.replicate n '@' ++ xs).takeWhile (· == '@')).length := by
  simp

/-- Even an authored name beginning with many marks cannot be confused
with a generated display label. -/
theorem prefix_fresh (ns : List String) (s : String) (member : s ∈ ns) :
    ¬ (qualificationPrefix ns).toList <+: s.toList := by
  intro prefixOf
  let count := fun n : String => (n.toList.takeWhile (· == '@')).length
  let longest := (ns.map count).foldl max 0
  have bound : count s ≤ longest := (fold_bound _ 0).2 _ (List.mem_map_of_mem member)
  obtain ⟨rest,h⟩ := prefixOf
  have start : List.replicate (longest+1) '@' ++ rest = s.toList := by
    simpa [qualificationPrefix, count, longest] using h
  have many := leading_marks (longest+1) rest
  rw [start] at many
  exact Nat.not_succ_le_self longest (many.trans bound)

/-- The table of `authoredNames` holds, for each name, how many labels carry it. -/
theorem occurrences_table (names : List String) (name : String) :
    (names.foldl (fun (m : Std.HashMap String Nat) n => m.insert n (m.getD n 0 + 1)) ∅).getD name 0 =
      names.count name := by
  suffices counted : ∀ table : Std.HashMap String Nat,
      (names.foldl (fun m n => m.insert n (m.getD n 0 + 1)) table).getD name 0 =
        table.getD name 0 + names.count name by simpa using counted ∅
  induction names with
  | nil => simp
  | cons n names ih =>
    intro table
    rw [List.foldl_cons, ih, Std.HashMap.getD_insert, List.count_cons]
    by_cases same : n = name
    · subst same
      simp [Nat.add_assoc, Nat.add_comm]
    · simp [same]

/-- `authoredNames`, with the occurrences of a name counted in the list of names. This is the form that Lean's
kernel evaluates: a table is filled by the hash of a string, which the kernel does not compute. -/
def countedNames (value : Value) : Value :=
  let names := value.entries.filterMap fun item =>
    match item.body with
    | .rewrite _ | .equation _ => some item.origin.name
    | _ => none
  let mark := qualificationPrefix names
  let showName := fun (o : Origin) (ending : String) =>
    if names.count o.name > 1 then s!"{mark}{o.name}@{o.inst}{ending}" else o.name
  { value with entries := value.entries.map fun item =>
      match item.body with
      | .equation row => { item with body := .equation { row with name := showName item.origin "" } }
      | .rewrite row => { item with body := .rewrite { row with name := showName item.origin ":rewrite" } }
      | _ => item }

theorem authoredNames_counted : authoredNames = countedNames := by
  funext value
  simp only [authoredNames, countedNames, occurrences_table]
  rfl

namespace Controls

def pick (target : String) (name := "Pick") : RewriteRule :=
  ⟨name,[],[],.apply "Start" [],.apply target [],none⟩

def left := newItem 2 .rewrite "Pick" (.rewrite (pick "Left"))
def right := newItem 3 .rewrite "Pick" (.rewrite (pick "Right"))

def displayed (xs : List Item) := (authoredNames {entries := xs}).entries.filterMap fun x =>
  match x.body with
  | .rewrite r => some r.name
  | .equation e => some e.name
  | _ => none

/-- A rule that stands alone keeps its name; two instances of one rule are told apart. -/
theorem displayed_names : displayed [left] = ["Pick"] ∧
    displayed [left, right] = ["@Pick@2:rewrite", "@Pick@3:rewrite"] := by
  unfold displayed
  rw [authoredNames_counted]
  decide +kernel

#guard displayed [left] == ["Pick"]
#guard displayed [left,right] == ["@Pick@2:rewrite","@Pick@3:rewrite"]
#guard displayed [left,right,
    newItem 2 .equation "Pick" (.equation ⟨"Pick",[],[],.apply "Start" [],.apply "Start" [],none⟩),
    newItem 3 .rewrite "@Pick@2:rewrite" (.rewrite (pick "Other" "@Pick@2:rewrite"))] ==
  ["@@Pick@2:rewrite","@@Pick@3:rewrite","@@Pick@2","@Pick@2:rewrite"]
#guard (IndexedJoinCertificate.collect [left,right,left]).isSome
#guard !(joinEntries [left] [{right with origin := left.origin}]).toOption.isSome
#guard !(joinEntries [newItem 2 .sort "Term" (.sort "Term")]
    [newItem 3 .sort "Term" (.sort "Term")]).toOption.isSome

end Controls
end Mettapedia.GSLT.LanguageDef.ModuleSource.RuleOrigins
