module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OrdinaryFiles
public import Mettapedia.GSLT.Dynamics.RegionReuse

/-!
# Independent parts of a Lean article

Each contributor checks an ordered part against the same immutable prefix.
The contributors can choose different inferences and can shorten the bodies
that they publish. A requirement issues no name. For parts that have each
succeeded in isolation the exact condition for any ordering of whole
parts is that their newly published names are distinct.

The conclusion concerns the authored logic, with the original declarations
and their binders. It does not impose an order on the search for evidence.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Independent

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open FamilyFormation (DerivesWith EqualityLaw reconstructed)
open Articles (Policy publishing checked)
open Files (Names)
open DeclarationOrder (Library)
open Execution (Checks)

variable {N : Type} {p : Policy}

abbrev Part (N : Type) (p : Policy) := List (publishing N p).Step

/-- Count occurrences. Two publications of an identical declaration
under one name still compete for that name. -/
def writes : Part N p → List N
  | [] => []
  | .publish c _ :: rest => c :: writes rest
  | .require _ :: rest | .lemma _ :: rest => writes rest

theorem writes_append (xs ys : Part N p) : writes (xs ++ ys) = writes xs ++ writes ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | «lemma» | require => exact ih
    | publish c => exact congrArg (c :: ·) ih

theorem writes_flatten (parts : List (Part N p)) : writes parts.flatten = parts.flatMap writes := by
  induction parts with
  | nil => rfl
  | cons x xs ih => rw [List.flatten_cons, writes_append, ih, List.flatMap_cons]

variable [DecidableEq N]
  {F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))}
  {old now : Library N} {xs ys : Part N p}

theorem fresh (done : Checks F p old xs) : (writes xs).Disjoint (old.map (·.1)) := by
  induction done with
  | empty => exact fun _ h => (List.not_mem_nil h).elim
  | require _ _ _ ih => exact ih
  | @publish prior c _ keep _ newName _ _ _ _ ih =>
    intro d mem oldName
    rcases List.mem_cons.mp mem with rfl | later
    · exact newName oldName
    · exact ih later (List.mem_cons_of_mem _ oldName)

theorem unique (done : Checks F p old xs) : (writes xs).Nodup := by
  induction done with
  | empty => exact .nil
  | require _ _ _ ih => exact ih
  | publish _ _ _ _ rest ih =>
    exact List.nodup_cons.mpr ⟨fun h => fresh rest h (List.mem_cons_self ..), ih⟩

omit [DecidableEq N] in
private theorem names {c : N} (keep : old ⊆ now) (mem : c ∈ old.map (·.1)) :
    c ∈ now.map (·.1) := by
  obtain ⟨v, here, rfl⟩ := List.mem_map.mp mem
  exact List.mem_map_of_mem (keep here)

/-- A positive answer may pass to a larger prefix. The freshness tests
of the publication protocol remain separate negative observations. -/
theorem rebase (done : Checks F p old xs) (keep : old ⊆ now) :
    Checks F p now xs ↔ (writes xs).Disjoint (now.map (·.1)) := by
  refine ⟨fresh, ?_⟩
  induction done generalizing now with
  | empty => exact fun _ => .empty
  | require ready ran _ ih =>
    intro apart
    exact .require (fun c h => ready c (fun m => h (names keep m)))
      (ran.reuse F (fun _ m => keep m)) (ih keep apart)
  | @publish prior c S small rest _ ready ran same more ih =>
    intro apart
    have reserved := fresh more
    refine .publish (apart (List.mem_cons_self ..)) (fun d h => ready d (fun m => h (names keep m)))
      (ran.reuse F (fun _ m => keep m)) same (ih ?_ ?_)
    · intro entry mem
      rcases List.mem_cons.mp mem with rfl | oldEntry
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (keep oldEntry)
    · intro d later present
      rcases List.mem_cons.mp present with rfl | older
      · exact reserved later (List.mem_cons_self ..)
      · exact apart (List.mem_cons_of_mem _ later) older

/-- Two parts may use the same old facts, including the same proof.
Only new publications must have disjoint names. -/
theorem join (left : Checks F p old xs) (right : Checks F p old ys)
    (apart : (writes xs).Disjoint (writes ys)) : Checks F p old (xs ++ ys) := by
  induction left with
  | empty => exact right
  | require ready ran _ ih => exact .require ready ran (ih right apart)
  | @publish prior c _ small _ newName ready ran same _ ih =>
    refine .publish newName ready ran same (ih ((rebase right ?_).mpr ?_) ?_)
    · exact fun _ h => List.mem_cons_of_mem _ h
    · intro d later present
      rcases List.mem_cons.mp present with rfl | older
      · exact apart (List.mem_cons_self ..) later
      · exact fresh right later older
    · exact fun _ h => apart (List.mem_cons_of_mem _ h)

/-- The only possible interference between successful, independently
checked parts over a common prefix is a repeated publication. -/
theorem together {parts : List (Part N p)} (each : ∀ part ∈ parts, Checks F p old part) :
    Checks F p old parts.flatten ↔ (parts.flatMap writes).Nodup := by
  refine ⟨fun h => writes_flatten parts ▸ unique h, ?_⟩
  induction parts with
  | nil => exact fun _ => .empty
  | cons a more ih =>
    intro distinct
    rw [List.flatten_cons]
    rw [List.flatMap_cons] at distinct
    obtain ⟨_, rest, disjoint⟩ := List.nodup_append.mp distinct
    refine join (each a (List.mem_cons_self ..)) (ih (fun b m => each b (List.mem_cons_of_mem _ m)) rest) ?_
    intro c left right
    change c ∈ writes more.flatten at right
    rw [writes_flatten] at right
    exact disjoint _ left _ right rfl

theorem any_order {parts order : List (Part N p)} (each : ∀ part ∈ parts, Checks F p old part)
    (reorder : parts.Perm order) : Checks F p old parts.flatten ↔ Checks F p old order.flatten := by
  rw [together each, together (fun b m => each b (reorder.mem_iff.mpr m))]
  exact (List.Perm.flatMap_right _ reorder).nodup_iff

/-- Once an independently checked wave has distinct names, the article
in every arrival order has a derivation in the original logic. -/
theorem article (M : Places N) (C : GuardedPremises.Interpretation (Names N))
    {parts order : List (Part N p)} (each : ∀ part ∈ parts, Checks F p [] part)
    (distinct : (parts.flatMap writes).Nodup) (reorder : parts.Perm order) :
    DerivesWith (reconstructed logicText) (Names N) C EqualityLaw
      ⟨[], [], checked p.term ((publishing N p).articleOf order.flatten)⟩ :=
  (Execution.article F M C ((any_order each reorder).mp ((together each).mpr distinct))).2

/-- A prefix can expose a shorter form of a published body. Use the
actual extension allowed by the checked prefix, including those choices,
when the next wave begins. -/
theorem continue_from (done : Checks F p old xs) :
    ∃ published : Library N, old ⊆ published ∧
      (∀ c, c ∈ published.map (·.1) ↔ c ∈ old.map (·.1) ∨ c ∈ writes xs) ∧
      ∀ tail, Checks F p published tail → Checks F p old (xs ++ tail) := by
  induction done with
  | @empty prior =>
    exact ⟨prior, List.Subset.refl _, fun c => (or_iff_left (List.not_mem_nil (a := c))).symm, fun _ h => h⟩
  | require ready ran _ ih =>
    obtain ⟨published, keep, names, next⟩ := ih
    exact ⟨published, keep, names, fun tail h => .require ready ran (next tail h)⟩
  | @publish prior c _ small _ newName ready ran same _ ih =>
    obtain ⟨published, keep, allNames, next⟩ := ih
    refine ⟨published, fun _ h => keep (List.mem_cons_of_mem _ h), fun d => ?_,
      fun tail h => .publish newName ready ran same (next tail h)⟩
    rw [allNames]
    change d ∈ c :: prior.map (·.1) ∨ _ ↔ _ ∨ d ∈ c :: _
    rw [List.mem_cons, List.mem_cons, or_assoc, or_left_comm]
    rfl

/-- Every part of the wave starts with this exact library. Its checks
can be dispatched before committing any of the individual results. -/
theorem advance (done : Checks F p old xs) :
    ∃ published : Library N, old ⊆ published ∧
      ∀ parts : List (Part N p), (∀ part ∈ parts, Checks F p published part) →
        (parts.flatMap writes).Nodup → ∀ order, parts.Perm order →
          Checks F p old (xs ++ order.flatten) := by
  obtain ⟨published, keep, _, next⟩ := continue_from done
  exact ⟨published, keep, fun _ each distinct _ perm =>
    next _ ((any_order each perm).mp ((together each).mpr distinct))⟩

/-- After an arbitrary checked prefix, each such publication has the
original formation and body obligations at the corresponding places. -/
theorem original (C : GuardedPremises.Interpretation (Names N)) (M : Places N)
    (done : Checks F p [] xs) :
    ∃ published : Library N,
      ∀ parts : List (Part N p), (∀ part ∈ parts, Checks F p published part) →
        (parts.flatMap writes).Nodup → ∀ order, parts.Perm order →
          DeclarationOrder.Ready C p (DeclarationOrder.tasks [] (xs ++ order.flatten)) := by
  obtain ⟨published, _, next⟩ := advance done
  exact ⟨published, fun parts each distinct order perm =>
    DeclarationOrder.original C M (next parts each distinct order perm)⟩

/-- Repeating a pure assertion has no effect on a later publication. -/
theorem repeat_assertion {s : Files.Says N} (h : Checks F p old [.require s]) (done : Checks F p old xs) :
    Checks F p old (.require s :: xs) :=
  join h done (fun _ m => (List.not_mem_nil m).elim)

/-- A second publication is refused even when the candidate and all
the evidence were identical in both branches. -/
theorem conflicting {c : N} {s : Files.Says N} (here : c ∈ writes xs) :
    ¬ Checks F p old (xs ++ .publish c s :: ys) := by
  intro done
  have one := unique done
  rw [writes_append] at one
  exact (List.nodup_append.mp one).2.2 _ here _ (List.mem_cons_self ..) rfl

section Reuse

open Mettapedia.GSLT.Dynamics.ObservationQualified.Applicability
open Mettapedia.GSLT.Dynamics.ObservationQualified.Applicability.Reuse

/-- A prefix followed by an ordered series of publications and
requirements. The retained library here uses the full declarations. -/
structure Edit (N : Type) (p : Policy) where
  prior : Library N
  changes : Part N p

def Edit.later (i : Edit N p) : Library N :=
  DeclarationOrder.after i.prior i.changes

omit [DecidableEq N] in
theorem retained (old : Library N) (ss : Part N p) : old ⊆ DeclarationOrder.after old ss := by
  induction ss generalizing old with
  | nil => exact List.Subset.refl old
  | cons a more ih =>
    cases a with
    | «lemma» | require => exact ih old
    | publish c s => exact fun _ mem => ih ((c, s) :: old) (List.mem_cons_of_mem _ mem)

variable (F p)

def prior (i : Edit N p) (part : Part N p) : Prop := Checks F p i.prior part

def current (i : Edit N p) (part : Part N p) : Prop := Checks F p i.later part

/-- The exact region of the policy that keeps successes and recomputes
other questions. Rechecking just freshness is sufficient under extension.
The converse includes changes that shadow a single name. -/
theorem admissible_iff (cases : Set (Edit N p)) (asked : Set (Part N p)) :
    hits (Part N p) ∈ available (Reuse.run (prior p F) (current p F)) (current p F)
      (observe (fun _ => Prop) asked) cases ↔
      ∀ i ∈ cases, ∀ part ∈ asked, Checks F p i.prior part → (writes part).Disjoint (i.later.map (·.1)) := by
  rw [accept_iff]
  exact ⟨fun h i m part a yes => fresh (h i m part a yes),
    fun h i m part a yes => (rebase yes (retained i.prior i.changes)).mpr (h i m part a yes)⟩

end Reuse

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Independent
