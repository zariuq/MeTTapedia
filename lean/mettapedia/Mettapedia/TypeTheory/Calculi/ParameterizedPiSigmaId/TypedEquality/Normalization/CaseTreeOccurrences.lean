module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.CaseTreeCompile

/-!
# Reading all matching equations through a case tree

Observe each row independently. A match contributes its instantiated
right side, a blocked row contributes a wait, and a mismatch contributes
nothing. Ignore order but retain multiplicity. On a constructor split,
distinct tags suffice for priority selection to preserve this observation
as soon as the inspected argument is canonical.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.ClauseOccurrences

variable {Head : Type} {n : Nat}
variable (roles : Roles Head) (familyOf : DeclName → DeclName)

def readRow (args : List (Tm Head n)) (e : Equation Head) : Option (Option (Tm Head n)) :=
  match Pat.matchValues roles familyOf e.patterns args with
  | .yes vs => some (some (e.result vs))
  | .no => none
  | .blocked _ _ => some none

def allRows (es : List (Equation Head)) (args : List (Tm Head n)) : List (Option (Tm Head n)) :=
  es.filterMap (readRow roles familyOf args)

def observe : Selection Head n → List (Option (Tm Head n))
  | .found u => [some u]
  | .blocked => [none]
  | .missed => []

variable {roles familyOf}
variable {es : List (Equation Head)} {args : List (Tm Head n)}

theorem first :
    observe (select roles familyOf es args) = (allRows roles familyOf es args).take 1 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases h : Pat.matchValues roles familyOf e.patterns args <;>
      simp [select, allRows, readRow, h, observe] at ih ⊢
    exact ih

/-- Even equal results occupy separate slots. -/
theorem exact_iff :
    (allRows roles familyOf es args).Perm (observe (select roles familyOf es args)) ↔
      (allRows roles familyOf es args).length ≤ 1 := by
  rw [first]
  constructor
  · intro p
    have eq := p.length_eq
    rw [List.length_take] at eq
    omega
  · intro h
    rw [List.take_of_length_le h]

theorem member {u : Tm Head n} :
    some u ∈ allRows roles familyOf es args ↔
      ∃ e ∈ es, ∃ vs, e.Matches roles familyOf args vs ∧ e.result vs = u := by
  rw [allRows, List.mem_filterMap]
  apply exists_congr
  intro e
  apply and_congr_right
  intro _
  cases h : Pat.matchValues roles familyOf e.patterns args <;>
    simp [readRow, Equation.Matches, h]

theorem single (separate : es.Pairwise (fun e f =>
    e.Mismatches roles familyOf args ∨ f.Mismatches roles familyOf args)) :
    (allRows roles familyOf es args).length ≤ 1 := by
  induction es with
  | nil => simp [allRows]
  | cons e es ih =>
    obtain ⟨rest, pairs⟩ := List.pairwise_cons.mp separate
    by_cases miss : e.Mismatches roles familyOf args
    · have h : readRow roles familyOf args e = none := by
        unfold Equation.Mismatches at miss
        simp [readRow, miss]
      simpa [allRows, h] using ih pairs
    · have empty : allRows roles familyOf es args = [] := by
        apply List.filterMap_eq_nil_iff.mpr
        intro f hf
        have no := (rest f hf).resolve_left miss
        unfold Equation.Mismatches at no
        simp [readRow, no]
      unfold allRows at empty ⊢
      cases h : readRow roles familyOf args e <;> simp [h, empty]

/-- Every equation tests a constructor of the same family after a
prefix of variable patterns. The suffix can contain further tests. -/
def Tests (familyOf : DeclName → DeclName) (family : DeclName) (column : Nat)
    (e : Equation Head) (tag : DeclName) : Prop :=
  familyOf tag = family ∧ ∃ fs tail,
    e.patterns = List.replicate column .var ++ (.con tag fs :: tail)

def Distinct (familyOf : DeclName → DeclName) (family : DeclName) (column : Nat)
    (es : List (Equation Head)) : Prop :=
  es.Pairwise fun e f => ∃ a b, Tests familyOf family column e a ∧
    Tests familyOf family column f b ∧ a ≠ b

variable {family tag : DeclName} {cs : List (DeclName × List (Field Head))}
variable {before after fields : List (Tm Head n)} {major : Tm Head n}

private theorem other (decl : roles family = .inductive cs)
    (value : canonicalIn cs major = some (tag, fields))
    {label : DeclName} (belongs : familyOf label = family) (ne : tag ≠ label)
    (ps tail : List Pat) :
    Pat.matchValues roles familyOf (List.replicate before.length .var ++ (.con label ps :: tail))
      (before ++ major :: after) = .no := by
  induction before with
  | nil => simp [Pat.matchValues, Pat.matchValue, belongs, decl, value, ne, MatchResult.seq]
  | cons v before ih =>
    simp [List.replicate_succ, Pat.matchValues, Pat.matchValue, ih, MatchResult.seq]

theorem constructor_single (decl : roles family = .inductive cs)
    (value : canonicalIn cs major = some (tag, fields))
    (distinct : Distinct familyOf family before.length es) :
    (allRows roles familyOf es (before ++ major :: after)).length ≤ 1 := by
  apply single
  apply List.Pairwise.imp _ distinct
  intro e f h
  obtain ⟨a,b,⟨ha,ps,tail,left⟩,⟨hb,qs,rest,right⟩,hne⟩ := h
  by_cases hit : tag = a
  · right
    unfold Equation.Mismatches
    rw [right]
    exact other decl value hb (hit ▸ hne) qs rest
  · left
    unfold Equation.Mismatches
    rw [left]
    exact other decl value ha hit ps tail

/-- Substitution can resolve further tests within a branch. It cannot
create a second surviving branch once this split sees a constructor. -/
theorem exact_subst (decl : roles family = .inductive cs)
    (value : canonicalIn cs major = some (tag, fields))
    (distinct : Distinct familyOf family before.length es) {m : Nat} (σ : Sub Head n m) :
    let xs := (before ++ major :: after).map (Presentation.subst σ)
    (allRows roles familyOf es xs).Perm (observe (select roles familyOf es xs)) := by
  dsimp only
  rw [List.map_append, List.map_cons, exact_iff]
  apply constructor_single decl (canonicalIn_subst value σ)
  simpa only [List.length_map] using distinct

/-- A compiled split at a canonical input gives exactly the individual
matching rows' outputs, including under permutation of the equations. -/
theorem compiled {arity : Nat} {tree : CaseTree Head} {rows : List (Equation Head)}
    (built : compile roles familyOf arity es = some tree)
    (decl : roles family = .inductive cs)
    (value : canonicalIn cs major = some (tag, fields))
    (distinct : Distinct familyOf family before.length es)
    (length : (before ++ major :: after).length = arity)
    (permutation : es.Perm rows) {u : Tm Head n} :
    tree.Eval (before ++ major :: after) u ↔
      ∃ e ∈ rows, ∃ vs, e.Matches roles familyOf (before ++ major :: after) vs ∧ e.result vs = u := by
  have one := constructor_single (after := after) decl value distinct
  have agreement := exact_iff.mpr one
  have reordering : (allRows roles familyOf es (before ++ major :: after)).Perm
      (allRows roles familyOf rows (before ++ major :: after)) :=
    permutation.filterMap _
  rw [compile_eval built length, ← member, ← (agreement.symm.trans reordering).mem_iff]
  cases select roles familyOf es (before ++ major :: after) <;> simp [observe, eq_comm]

theorem duplicate {e : Equation Head} {vs : List (Tm Head n)}
    (hit : e.Matches roles familyOf args vs) :
    ¬ (allRows roles familyOf [e,e] args).Perm (observe (select roles familyOf [e,e] args)) := by
  rw [exact_iff]
  unfold Equation.Matches at hit
  simp [allRows, readRow, hit]

theorem blocked_pair {e f : Equation Head}
    (stuck : e.Blocked roles familyOf args) (otherRow : f.Blocked roles familyOf args) :
    allRows roles familyOf [e,f] args = [none, none] ∧
      observe (select roles familyOf [e,f] args) = [none] := by
  obtain ⟨_,_,a⟩ := stuck
  obtain ⟨_,_,b⟩ := otherRow
  simp [allRows, readRow, select, observe, a, b]

namespace Controls

def colours : Roles Empty := fun name =>
  if name = `Colour then .inductive [(`red, []), (`blue, [])]
  else if name = `red ∨ name = `blue then .constructor 0 else .rigid

def row (tag answer : DeclName) : Equation Empty :=
  ⟨[.con tag []], .const answer⟩

def rows := [row `red `two, row `blue `three]

theorem closed :
    ∃ tree, compile colours (fun _ => `Colour) 1 rows = some tree ∧
      tree.Eval [(.const `blue : Tm Empty 0)] (.const `three) ∧
      allRows colours (fun _ => `Colour) rows [(.const `blue : Tm Empty 0)] =
        [some (.const `three)] := by
  refine ⟨.split 0 `Colour (.cons `red 0 (.leaf 0 (.const `two))
    (.cons `blue 0 (.leaf 0 (.const `three)) .nil)), ?_⟩
  have built : compile colours (fun _ => `Colour) 1 rows =
      some (.split 0 `Colour (.cons `red 0 (.leaf 0 (.const `two))
        (.cons `blue 0 (.leaf 0 (.const `three)) .nil))) := by
    simp [compile, compileFuel, rows, row, Pat.sizeAll, Pat.size, compileAt,
      Pat.matchValues, Pat.matchValue, MatchResult.seq, colours, CaseBranches.build,
      Pat.terms, Pat.fillAll, Pat.fill, List.headD, appSpine, varTerms, canonicalIn,
      constSpine?, ctorFields, Pat.splitAllAt, Pat.splitAt, Equation.result, subst]
  refine ⟨built, (compile_eval built rfl).mpr ?_, ?_⟩ <;>
    simp [allRows, readRow, select, rows, row, Pat.matchValues, Pat.matchValue,
      MatchResult.seq, colours, canonicalIn, constSpine?, ctorFields, Equation.result, subst]

theorem waiting :
    allRows colours (fun _ => `Colour) rows [(.var 0 : Tm Empty 1)] = [none, none] ∧
    observe (select colours (fun _ => `Colour) rows [(.var 0 : Tm Empty 1)]) = [none] := by
  simp [allRows, readRow, observe, select, rows, row, Pat.matchValues, Pat.matchValue,
    MatchResult.seq, colours, canonicalIn, constSpine?]

end Controls

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.ClauseOccurrences
