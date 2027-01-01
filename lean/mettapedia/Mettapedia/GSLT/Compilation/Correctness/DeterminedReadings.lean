module

public import Mettapedia.GSLT.Compilation.Correctness.DeclarationFamilies
public import Mettapedia.GSLT.Compilation.Correctness.DeterminedOperands

/-!
# Exhaustive formation at a declaration

A positive answer to finite search supplies a visit. An empty answer
is conclusive only with a proof covering the remaining levels. Here a
solved constraint system can determine the whole vector of arguments,
independently of the stock of candidate sorts. An inconsistent system
also has an exact answer.

Both ordinal checkers return `none` for unsettled cases. A returned
list contains exactly the visits at its ordinal, in the order of the
ordinary search at every level. In particular `some []` rules out a
visit at any depth.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DeterminedReadings

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Unification (solve close?)
open SortEnumeration (choices project)
open FormationChoices (constraints schema proposals)
open TypedSourceContexts (missing)
open TypedOccurrenceReader (Reading written)
open ResolvedCollections (body structural form solutions targets SortsAt)
open ScopedEquationExecution (orientedRule)

section Constraints

variable {H : Sorts} {V : Type} [DecidableEq V]

/-- In a solved problem every allocated variable must project to a
closed sort before the search can discard the candidate stock. -/
def assignments (p : SortInference.Problem H V) : Option (List (List (Ty H V))) :=
  if SortEvidence.bounded p then
    match solve p.constraints with
    | none => some []
    | some σ => ((List.range p.next).mapM fun i => close? (σ i)).map List.singleton
  else some []

theorem assignments_exact (p : SortInference.Problem H V) {rows}
    (known : assignments p = some rows) (stock : List (Ty H V)) :
    choices p stock = rows := by
  unfold assignments at known
  unfold choices
  split
  · rename_i valid
    rw [ite_eq_left valid] at known
    cases unifier : solve p.constraints with
    | none =>
      rw [unifier] at known
      cases known
      cases List.range p.next <;> rfl
    | some σ =>
      rw [unifier] at known
      obtain ⟨ts,done,rfl⟩ := Option.map_eq_some_iff.mp known
      have projected := List.mapM_eq_some_iff_forall₂.mp done
      clear done known
      generalize List.range p.next = keys at projected ⊢
      induction projected with
      | nil => rfl
      | cons closed _ ih =>
        rw [project.eq_def]
        dsimp only
        rw [closed,ih]
        rfl
  · rename_i bad
    rw [ite_eq_right bad] at known
    exact Option.some.inj known

/-- In a determined system the stock-free result is exhaustive even
for assignments a client supplied directly. -/
theorem solved_iff (p : SortInference.Problem H V) {rows} (known : assignments p = some rows)
    (ts : List (Ty H V)) :
    FamilyFormation.Solved p ts ↔ ts ∈ rows := by
  rw [← assignments_exact p known ts]
  exact ⟨fun ok => SortEnumeration.mem_choices ok ts (fun _ x => x),SortEnumeration.solves ts⟩

/-- Two distinct assignments force an unresolved sort problem. -/
theorem unresolved_of_two {p : SortInference.Problem H V} {xs ys}
    (first : FamilyFormation.Solved p xs) (second : FamilyFormation.Solved p ys)
    (different : xs ≠ ys) : assignments p = none := by
  cases out : assignments p with
  | none => rfl
  | some rows =>
    have h := (solved_iff p out xs).mp first
    have k := (solved_iff p out ys).mp second
    unfold assignments at out
    split at out
    · split at out
      · cases out; contradiction
      · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp out
        exact (different ((List.mem_singleton.mp h).trans (List.mem_singleton.mp k).symm)).elim
    · cases out; contradiction

/-- With an unresolved projection, using no stock gives no answers.
A larger stock can still supply a solution. -/
theorem without_stock {p : SortInference.Problem H V} (pending : assignments p = none) :
    choices p [] = [] := by
  unfold assignments at pending
  unfold choices
  split
  · rename_i valid
    rw [ite_eq_left valid] at pending
    cases unifier : solve p.constraints with
    | none => cases List.range p.next <;> rfl
    | some σ =>
      rw [unifier] at pending
      simp only [Option.map_eq_none_iff] at pending
      generalize List.range p.next = keys at pending ⊢
      induction keys with
      | nil => contradiction
      | cons i is ih =>
        rw [project.eq_def]
        dsimp only
        cases closed : close? (σ i) with
        | none => rfl
        | some a =>
          rw [List.mapM_cons,closed] at pending
          cases tail : is.mapM (fun j => close? (σ j)) with
          | none => rw [ih tail]; rfl
          | some ts => rw [tail] at pending; contradiction
  · rfl

end Constraints

section Alternatives

variable {α β : Type}

def gather (xs : List α) (k : α → Option (List β)) :=
  (xs.mapM k).map List.flatten

private theorem gather_exact {xs : List α} {k : α → Option (List β)} {rows}
    (known : gather xs k = some rows) (f : α → List β)
    (agree : ∀ x ys, k x = some ys → f x = ys) : xs.flatMap f = rows := by
  obtain ⟨parts,done,rfl⟩ := Option.map_eq_some_iff.mp known
  have paired := List.mapM_eq_some_iff_forall₂.mp done
  clear done known
  induction paired with
  | nil => rfl
  | cons h _ ih => rw [List.flatMap_cons,agree _ _ h,ih,List.flatten_cons]

end Alternatives

variable (base : LanguageDef.Source) {l : LanguageDef.Source} (R : Reading l)

/-- Read the sort assignments of one already resolved rule with all
local variables accounted for. An earlier rejection needs no solver. -/
def sortsOf (r : RewriteRule) : Option (List (SortsAt R)) :=
  match written r with
  | .error _ => some []
  | .ok p =>
    match constraints R r p.val (structural l p.val []) with
    | .error _ => some []
    | .ok q => assignments q

private theorem sorts_exact (r : RewriteRule) {ts} (known : sortsOf R r = some ts) (n : Nat) :
    solutions R r [] n = ts := by
  unfold sortsOf at known
  unfold solutions
  split at known <;> rename_i h <;> rw [h]
  · exact Option.some.inj known
  · dsimp only
    split at known <;> rename_i result <;> rw [result]
    · exact Option.some.inj known
    · exact assignments_exact _ known _

/-- A changed binder application can generate a second sort problem. -/
def exposed (raw : R.code) (t : RewriteRule) : Option (List (Option (SortsAt R))) :=
  if t = raw.source then some [none] else (sortsOf R t).map (List.map some)

private theorem exposed_exact (raw : R.code) (t : RewriteRule) {ts}
    (known : exposed R raw t = some ts) (n : Nat) : targets R raw t n = ts := by
  unfold exposed at known
  unfold targets
  split at known
  · rename_i h
    rw [ite_eq_left h]
    exact Option.some.inj known
  · rename_i h
    obtain ⟨us,checked,rfl⟩ := Option.map_eq_some_iff.mp known
    rw [ite_eq_right h,sorts_exact R t checked n]

/-- Resolve all constructor choices before checking the possible
additional problem exposed by a binding declaration. -/
def rewrites (i : Fin l.rewrites.length) : Option (List (ResolvedCollections.Visit base R)) :=
  let source := l.rewrites.get i
  gather (CollectionViews.choicesAt base (R.ruleScope i) (body source)) fun cs =>
    match ResolvedCollections.resolve base l source cs with
    | .error _ => some []
    | .ok r =>
      if (missing (schema r)).isEmpty then do
        let lists ← sortsOf R r
        gather lists fun ts =>
          match form R r [] ts with
          | .error _ => some []
          | .ok raw =>
            match ResolvedCollections.project R raw [] with
            | .error _ => some []
            | .ok t => do
              let xs ← exposed R raw t
              return xs.filterMap fun zs =>
                ResolvedCollections.accept base R ⟨i,⟨[],cs⟩,ts,zs⟩
      else if Operands.impossible R r then some [] else none

theorem rewrites_exact {i rows} (known : rewrites base R i = some rows) (n : Nat) :
    ResolvedCollections.atLevel base R i n = rows := by
  unfold rewrites at known
  unfold ResolvedCollections.atLevel
  refine gather_exact known _ ?_
  intro cs ys computed
  split at computed <;> rename_i resolved <;> simp only [resolved]
  · exact Option.some.inj computed
  · split at computed
    · rename_i fixed
      simp only [proposals,fixed,↓reduceIte,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      obtain ⟨ts,seen,done⟩ := Option.bind_eq_some_iff.mp computed
      rw [sorts_exact R _ seen n]
      refine gather_exact done _ ?_
      intro args zs checked
      split at checked <;> rename_i formed <;> simp only [formed]
      · exact Option.some.inj checked
      · split at checked <;> rename_i projected <;> simp only [projected]
        · exact Option.some.inj checked
        · obtain ⟨targets,all,used⟩ := Option.bind_eq_some_iff.mp checked
          rw [exposed_exact R _ _ all n]
          exact Option.some.inj used
    · split at computed
      · rename_i bad
        rw [← Option.some.inj computed]
        simp [Operands.impossible_exact R bad]
      · contradiction

def equations (i : Fin l.equations.length) : Option (List (ResolvedEquations.Visit base R)) :=
  let q := l.equations.get i
  gather (CollectionViews.choicesAt base (R.lawScope i) (body (orientedRule q .forward))) fun cs =>
    match ResolvedEquations.resolve base l q cs with
    | .error _ => some []
    | .ok law =>
      let active := EquationFormation.inOrder (CollectionViews.sortSide q) law
      let r := orientedRule active .forward
      match written r with
      | .error _ => some []
      | .ok raw =>
        if (missing (schema r)).isEmpty then
          match EquationFormation.prepare R ⟨active,active⟩ active (structural l raw.val []) with
          | .error _ => some []
          | .ok s =>
            match SortInference.constraints R.source.signature s with
            | .error _ => some []
            | .ok p => do
              let lists ← assignments p
              return lists.filterMap fun ts => ResolvedEquations.accept base R ⟨i,⟨[],cs⟩,ts⟩
        else none

theorem equations_exact {i rows} (known : equations base R i = some rows) (n : Nat) :
    ResolvedEquations.atLevel base R i n = rows := by
  unfold equations at known
  unfold ResolvedEquations.atLevel
  refine gather_exact known _ ?_
  intro cs ys computed
  split at computed <;> rename_i resolved <;> simp only [resolved]
  · exact Option.some.inj computed
  · dsimp only at computed
    split at computed <;> rename_i wrote <;> simp only [wrote]
    · exact Option.some.inj computed
    · split at computed
      · rename_i fixed
        have noExtras := List.isEmpty_iff.mp fixed
        simp only [noExtras,FormationChoices.contexts,List.flatMap_cons,List.flatMap_nil,List.append_nil]
        split at computed <;> rename_i prepared <;> simp only [prepared]
        · exact Option.some.inj computed
        · split at computed <;> rename_i constraints <;> simp only [constraints]
          · exact Option.some.inj computed
          · obtain ⟨ts,unique,done⟩ := Option.bind_eq_some_iff.mp computed
            rw [assignments_exact _ unique]
            exact Option.some.inj done
      · contradiction

/-- Directly submitted visits have the same coverage certificate
as enumerated visits. Equal copies of a rule remain distinct sites. -/
theorem rewrite_mem {i rows} (known : rewrites base R i = some rows)
    (v : ResolvedCollections.Visit base R) : v ∈ rows ↔ v.offer.position = i := by
  constructor
  · intro h
    exact ResolvedCollections.at_origin base R ((rewrites_exact base R known 0).symm ▸ h)
  · intro pos
    obtain ⟨k,seen⟩ := ResolvedCollections.eventually base R v
    rw [← rewrites_exact base R known k,← pos]
    exact seen k le_rfl

theorem equation_mem {i rows} (known : equations base R i = some rows)
    (v : ResolvedEquations.Visit base R) : v ∈ rows ↔ v.offer.position = i := by
  constructor
  · intro h
    exact ResolvedEquations.at_origin base R ((equations_exact base R known 0).symm ▸ h)
  · intro pos
    obtain ⟨k,seen⟩ := ResolvedEquations.eventually base R v
    rw [← equations_exact base R known k,← pos]
    exact seen k le_rfl

theorem rewrite_empty_iff {i rows} (known : rewrites base R i = some rows) :
    rows = [] ↔ ¬ ∃ v : ResolvedCollections.Visit base R, v.offer.position = i := by
  simp only [List.eq_nil_iff_forall_not_mem,rewrite_mem base R known,not_exists]

theorem equation_empty_iff {i rows} (known : equations base R i = some rows) :
    rows = [] ↔ ¬ ∃ v : ResolvedEquations.Visit base R, v.offer.position = i := by
  simp only [List.eq_nil_iff_forall_not_mem,equation_mem base R known,not_exists]

/-- A single certified empty ordinal prevents a common formation table
at every level, irrespective of the other declarations. -/
theorem refused (empty : (∃ i, rewrites base R i = some []) ∨ (∃ i, equations base R i = some [])) :
    ¬ DeclarationFamilies.Formed base R ∧ ∀ n, DeclarationFamilies.ready base R n = false := by
  have blocked : ¬ DeclarationFamilies.Formed base R := by
    intro ok
    rcases empty with ⟨i,no⟩ | ⟨i,no⟩
    · exact (rewrite_empty_iff base R no).mp rfl (ok.1 i)
    · exact (equation_empty_iff base R no).mp rfl (ok.2 i)
  exact ⟨blocked,fun _ => Bool.eq_false_iff.mpr (fun ready =>
    blocked (DeclarationFamilies.formed base R ready))⟩

/-- The declarations before external relation signatures are supplied. -/
def vocabulary (entry : ModuleGrammar.Entry) := do
  let signature ← entry.presentation
  CollectionViews.vocabulary (CoreReduction.canonicalGrammar signature)

/-- A malformed object vocabulary cannot be repaired by any selection
of additional relation types. -/
theorem no_vocabulary {entry : ModuleGrammar.Entry} {msg}
    (rejected : vocabulary entry = .error msg) :
    ¬ ∃ a : AuthoredCompilation.Family, a.source = entry := by
  rintro ⟨a,rfl⟩
  have check := a.reading.accepted
  unfold vocabulary at rejected
  rw [a.checked] at rejected
  change CollectionViews.vocabulary a.signature = .error msg at rejected
  unfold TypedOccurrenceReader.signature at check
  rw [rejected] at check
  contradiction

/-- At these same declarations there is no family to issue visits. -/
theorem no_family {entry : ModuleGrammar.Entry} {relations msg}
    (rejected : AuthoredCompilation.Family.read entry relations = .error msg) :
    ¬ ∃ a : AuthoredCompilation.Family, a.source = entry ∧ a.reading.relations = relations := by
  rintro ⟨a,ok⟩
  have success := (AuthoredCompilation.Family.read_iff entry relations a).mpr ok
  rw [rejected] at success
  contradiction

#print axioms no_vocabulary
#print axioms no_family
#print axioms without_stock
#print axioms solved_iff
#print axioms unresolved_of_two
#print axioms rewrites_exact
#print axioms equations_exact
#print axioms rewrite_empty_iff
#print axioms equation_empty_iff
#print axioms refused

end Mettapedia.GSLT.Compilation.Correctness.DeterminedReadings
