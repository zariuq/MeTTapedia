module

public import Mettapedia.GSLT.Compilation.BagRewritesOnTheStep
public import Mettapedia.GSLT.Compilation.Hosting.FlatRoot
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Scope.Composition
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Presentation.Firings

/-!
# Bag rewriting, hosted strictly and member by member

`BagRewritesOnTheStep.compile` sends a language of premise-free rewrites between bags of first-order members to one
rule per rewrite, which takes the rows of the matched members and makes the rows of the result; one member is one row,
and the rest of the bag is the frame of the firing. The source is the language's one-step reduction by the engine,
read on multisets of members (`BagRewritesOnTheStep.BagStep`); how it differs from the engine step on bag patterns is
in `Hosting.SourceSemantics`. The hostings here are theorems about two targets: rewriting of bags of
rows by the compiled rules (`Machines.rewriting`), and the step of the compiled program at one frame
(`Machines.stepSystem ℕ`, the successor relation of `RuleSyntax.step` over rows with unknowns).

* **Strict** (`rowsWeak`, `stepWeak`, `stepWeak_strict`): a `Representation.Hosting.WeakCorrespondence` with
  potential zero, one firing for one source step both ways. Its relation is the one of the existing
  `BagRewritesOnTheStep.stepCorrespondence` (`stepWeak_related_iff_existing`), and every bag is hosted
  (`stepWeak_exists`).
* **Parallel composition is union** (`parallelIsUnion`): two states that host two bags, and that compose (`Composable`:
  disjoint present occurrences, knowledge solvable together), host the sum of the bags side by side
  (`Scope.beside`). States private from each other compose (`composable_of_privateFrom`). Both conditions are needed:
  one row beside itself is one row (`Controls.overlap_not_union`), and two rows pinned by one unknown to different
  values are read as nothing (`Controls.pinned_not_union`).
* **The footprint is the matched members** (`footprint_matched`): at a state that hosts `a`, the footprint of every
  admitted firing holds exactly the rows of a part `matched` of `a`, and the firing completes a source step from
  `matched + rest` to `made + rest`: the rest of the bag is its frame.
* **No residue** (`no_residue`): no proper part of the bag that hosts a source bag hosts it.
* **The root hosting is not uniform on bags** (`oneRow_not_parallelIsUnion`): a hosting that reads every source state
  as one row, as the root hosting does with a whole term, is a parallel-is-union hosting for no composition of the
  source, since two composable one-row states side by side have two rows. The root compiler refuses the bag rewrite
  that the bag compiler accepts (`Controls.spend_root_refused`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Bag

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (Step engineBasePremises)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence)
open Mettapedia.Logic.LP (Subst)
open NamesOnTheStep (Expr)
open RuleSyntax
open RuleSyntax.Presentation.Schematic
open RuleSyntax.Machines
open RuleSyntax.Machines.Branching (liftWeak)
open RootRewritesOnTheStep (encode encode_injective)
open BagRewritesOnTheStep

/-! ## Bags of rows of members -/

/-- **A bag of rows of members comes from a bag of members.** -/
theorem exists_members {N : Multiset Expr} {a : Multiset Pattern} (le : N ≤ a.map encode) :
    ∃ n : Multiset Pattern, n.map encode = N := by
  classical
  have : Nonempty Pattern := ⟨.fvar ""⟩
  refine ⟨N.map (Function.invFun encode), ?_⟩
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id N]
  refine Multiset.map_congr rfl fun x member => ?_
  obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le le member)
  exact congrArg encode (Function.leftInverse_invFun encode_injective y)

/-- A state reads as a bag with one row for each present occurrence. -/
theorem card_of_readsBag {O : Type} {s : SState O} {bag : Multiset Expr} (reads : ReadsBag s bag) :
    bag.card = s.present.card := by
  obtain ⟨rows, -, rfl⟩ := reads
  rw [Multiset.card_map]
  rfl

variable {relEnv : RelationEnv} {language : LanguageDef.Source} {program : List SRule}

/-- Every compiled rule takes rows and makes rows, and reads, tells and checks nothing. -/
theorem rule_shape (compiled : compile language = .ok program) {r : SRule} (member : r ∈ program) :
    ∃ taken made : List Tm, r = bagRule taken made := by
  obtain ⟨_, _, origin⟩ := exists_authored (compile_origins compiled) member
  cases origin with
  | intro _ _ _ taken made => exact ⟨taken, made, rfl⟩

/-! ## The rows layer -/

/-- **A bag of members, hosted by the bag of their rows**, for rewriting of bags by the compiled rules: one source
step for one rewrite, both ways, with no silent rewrite. -/
def rowsWeak (relEnv : RelationEnv) (compiled : compile language = .ok program) :
    WeakCorrespondence (sourceSystem relEnv language) (rewriting program) :=
  strictOfEmbedding (fun a => a.map encode) (Multiset.map_injective encode_injective)
    (fun {_ _} stepped => bagStep_of_rewrites (relEnv := relEnv) compiled stepped)
    (fun {_ _} stepped => rewrites_of_bagStep compiled stepped)

theorem rowsWeak_strict (compiled : compile language = .ok program) : Strict (rowsWeak relEnv compiled) :=
  fun _ _ _ => rfl

/-- **No proper part of the bag that hosts a source bag hosts it.** -/
theorem no_residue (compiled : compile language = .ok program) {a : Multiset Pattern} {M : Multiset Expr}
    (related : (rowsWeak relEnv compiled).related a M) :
    ¬ HoldsResidue (rowsWeak relEnv compiled).related (fun x y : Multiset Expr => x < y) a M := by
  rintro ⟨part, smaller, hosts⟩
  have partIs : @Eq (Multiset Expr) part (a.map encode) := hosts
  have wholeIs : @Eq (Multiset Expr) M (a.map encode) := related
  have smaller' : @LT.lt (Multiset Expr) _ part M := smaller
  rw [partIs, wholeIs] at smaller'
  exact lt_irrefl _ smaller'

/-! ## On the step of the compiled program -/

/-- **A bag of members, hosted by the states of the step that read as the bag of their rows.** -/
noncomputable def stepWeak (relEnv : RelationEnv) (compiled : compile language = .ok program) :
    WeakCorrespondence (sourceSystem relEnv language) (stepSystem ℕ program) :=
  liftWeak (compile_fragment compiled) (rowsWeak relEnv compiled)

/-- **The hosting on the step is strict.** -/
theorem stepWeak_strict (compiled : compile language = .ok program) : Strict (stepWeak relEnv compiled) :=
  FlatRoot.strict_liftWeak _ (rowsWeak_strict compiled)

theorem stepWeak_related_iff (compiled : compile language = .ok program) {a : Multiset Pattern} {s : SState ℕ} :
    (stepWeak relEnv compiled).related a s ↔ ReadsBag s (a.map encode) := by
  constructor
  · rintro ⟨M, isImage, reads⟩
    have same : @Eq (Multiset Expr) M (a.map encode) := isImage
    subst same
    exact reads
  · intro reads
    exact ⟨a.map encode, rfl, reads⟩

/-- **The relation is the one of the existing correspondence.** -/
theorem stepWeak_related_iff_existing (compiled : compile language = .ok program) {a : Multiset Pattern}
    {s : SState ℕ} :
    (stepWeak relEnv compiled).related a s ↔
      (BagRewritesOnTheStep.stepCorrespondence (O := ℕ) relEnv compiled).related a s := by
  rw [stepWeak_related_iff compiled]
  constructor
  · intro reads
    exact ⟨a.map encode, rfl, reads⟩
  · rintro ⟨M, isImage, reads⟩
    have same : @Eq (Multiset Expr) M (a.map encode) := isImage
    subst same
    exact reads

/-- **Every bag of members is hosted.** -/
theorem stepWeak_exists (compiled : compile language = .ok program) (a : Multiset Pattern) :
    ∃ s : SState ℕ, (stepWeak relEnv compiled).related a s := by
  obtain ⟨s, reads⟩ := exists_reads (a.map encode)
  exact ⟨s, (stepWeak_related_iff compiled).mpr reads⟩

/-! ## Parallel composition -/

section Union

variable {O : Type} [DecidableEq O]

/-- **Two states compose** when their present occurrences are disjoint and their knowledge is solvable together. -/
def Composable (D C : SState O) : Prop :=
  Disjoint D.present C.present ∧ A.Consistent (D.knowledge ++ C.knowledge)

/-- **Two composable states side by side read as the sum of their bags.** -/
theorem readsBag_beside {D C : SState O} {M M' : Multiset Expr} (readsD : ReadsBag D M) (readsC : ReadsBag C M')
    (composable : Composable D C) : ReadsBag (Scope.beside D C) (M + M') := by
  obtain ⟨apart, joint⟩ := composable
  obtain ⟨rowsD, ⟨-, onD⟩, rfl⟩ := readsD
  obtain ⟨rowsC, ⟨-, onC⟩, rfl⟩ := readsC
  refine ⟨fun o => if o ∈ D.present then rowsD o else rowsC o, ⟨joint, ?_⟩, ?_⟩
  · intro σ models o present
    have both := (A.models_append σ D.knowledge C.knowledge).mp models
    show σ.applyTerm ((Scope.beside D C).label o) = toTerm (if o ∈ D.present then rowsD o else rowsC o)
    by_cases inD : o ∈ D.present
    · rw [Scope.beside_label_left inD, ite_eq_left inD]
      exact onD σ both.1 o inD
    · have inC : o ∈ C.present := (Finset.mem_union.mp present).resolve_left inD
      rw [Scope.beside_label_right apart inC, ite_eq_right inD]
      exact onC σ both.2 o inC
  · show (D.present ∪ C.present).val.map (fun o => if o ∈ D.present then rowsD o else rowsC o) =
      D.present.val.map rowsD + C.present.val.map rowsC
    rw [Presentation.val_union_of_disjoint apart, Multiset.map_add]
    congr 1
    · exact Multiset.map_congr rfl fun o inD => ite_eq_left (Finset.mem_val.mp inD)
    · exact Multiset.map_congr rfl fun o inC => ite_eq_right (Finset.disjoint_right.mp apart (Finset.mem_val.mp inC))

omit [DecidableEq O] in
/-- **States private from each other compose**, when their present occurrences are disjoint. -/
theorem composable_of_privateFrom {D C : SState O} {M M' : Multiset Expr} (readsD : ReadsBag D M)
    (readsC : ReadsBag C M') (apart : Disjoint D.present C.present) (privateFrom : Scope.PrivateFrom A D C) :
    Composable D C :=
  ⟨apart, Scope.consistent_append privateFrom
    (fun _ member => member.elim Or.inl fun second => Or.inr (Or.inl second))
    (fun _ member => member.elim Or.inl fun second => Or.inr (Or.inl second))
    readsD.readsAs.1 readsC.readsAs.1⟩

end Union

/-- **Parallel composition is union**: two composable states that host two bags host their sum side by side. -/
theorem parallelIsUnion (compiled : compile language = .ok program) :
    ParallelIsUnion (fun (a : Multiset Pattern) (s : SState ℕ) => (stepWeak relEnv compiled).related a s)
      (fun a a' => a + a') Scope.beside Composable := by
  intro a a' D C related related' composable
  have union := readsBag_beside ((stepWeak_related_iff compiled).mp related)
    ((stepWeak_related_iff compiled).mp related') composable
  rw [← Multiset.map_add] at union
  exact (stepWeak_related_iff compiled).mpr union

/-! ## Footprint -/

/-- **The footprint of a firing is the matched members.** At a state that hosts `a`, read through `rows`, the
footprint of an admitted firing holds exactly the rows of a part `matched` of `a`, and the firing completes the
source step from `matched + rest` to `made + rest`, to a state that hosts its result. -/
theorem footprint_matched (compiled : compile language = .ok program) {a : Multiset Pattern} {s : SState ℕ}
    (related : (stepWeak relEnv compiled).related a s) (g : Firing ℕ E (RuleSyntax.Program.ofList program) s.frame)
    (admitted : (schematicStep ℕ program).Admits (s := s) g) :
    ∃ rows : ℕ → Expr, Reads s rows ∧ s.present.val.map rows = a.map encode ∧
      ∃ matched made rest : Multiset Pattern, a = matched + rest ∧
        (footprint (schematicStep ℕ program).toStep g).val.map rows = matched.map encode ∧
        BagStep relEnv language a (made + rest) ∧
        (stepWeak relEnv compiled).related (made + rest) ((schematicStep ℕ program).result g admitted) := by
  obtain ⟨rows, reads, hosts⟩ := (stepWeak_related_iff compiled).mp related
  refine ⟨rows, reads, hosts, ?_⟩
  obtain ⟨θ, takes, -, equations, after⟩ := rewrite_of_admitted reads (compile_fragment compiled) g admitted
  obtain ⟨-, ⟨takenNodup, madeNodup, -, readLength, produceLength, -⟩, enabled, -⟩ := (admits_iff g).mp admitted
  obtain ⟨taken, made, ruleIs⟩ := rule_shape compiled (RuleSyntax.Program.mem_ofList.mp g.member)
  have readNil : g.selection.read = [] := by
    have none : g.selection.read.length = 0 := by
      rw [← readLength, ruleIs]
      rfl
    exact List.length_eq_zero_iff.mp none
  have footprintIs : footprint (schematicStep ℕ program).toStep g = g.selection.taken.toFinset := by
    ext o
    rw [mem_footprint, List.mem_toFinset]
    show o ∈ g.selection.taken ∨ o ∈ g.selection.read ↔ o ∈ g.selection.taken
    rw [readNil]
    simp
  have takenRows : (footprint (schematicStep ℕ program).toStep g).val.map rows =
      (g.selection.taken.map rows : Multiset Expr) := by
    rw [footprintIs, Presentation.toFinset_val_of_nodup takenNodup, Multiset.map_coe]
  have split : a.map encode = (g.selection.taken.map rows : Multiset Expr) +
      (s.present \ g.selection.taken.toFinset).val.map rows := by
    rw [← hosts]
    exact Presentation.bagOf_split rows (C := ⟨[], s.present⟩) takenNodup enabled.taken_subset
  have takenLe : (g.selection.taken.map rows : Multiset Expr) ≤ a.map encode := by
    rw [split]
    exact Multiset.le_add_right _ _
  have restLe : (s.present \ g.selection.taken.toFinset).val.map rows ≤ a.map encode := by
    rw [split]
    exact Multiset.le_add_left _ _
  obtain ⟨matched, matchedIs⟩ := exists_members takenLe
  obtain ⟨rest, restIs⟩ := exists_members restLe
  have aIs : a = matched + rest :=
    Multiset.map_injective encode_injective (by rw [Multiset.map_add, matchedIs, restIs]; exact split)
  have rewrites : Rewrites program (a.map encode) ((g.rule.body.produce.map (inst θ) : Multiset Expr) +
      (s.present \ g.selection.taken.toFinset).val.map rows) := by
    refine ⟨g.rule, RuleSyntax.Program.mem_ofList.mp g.member, θ,
      (s.present \ g.selection.taken.toFinset).val.map rows, ?_, ?_, equations, rfl⟩
    · rw [takes, split]
    · intro q member
      rw [ruleIs] at member
      exact absurd member List.not_mem_nil
  obtain ⟨result, bagStep, resultIs⟩ := bagStep_of_rewrites (relEnv := relEnv) compiled rewrites
  have produceLe : (g.rule.body.produce.map (inst θ) : Multiset Expr) ≤ result.map encode := by
    rw [← resultIs]
    exact Multiset.le_add_right _ _
  obtain ⟨madeMembers, madeIs⟩ := exists_members produceLe
  have resultEq : result = madeMembers + rest :=
    Multiset.map_injective encode_injective (by rw [Multiset.map_add, madeIs, restIs]; exact resultIs.symm)
  refine ⟨matched, madeMembers, rest, aIs, by rw [takenRows]; exact matchedIs.symm, resultEq ▸ bagStep, ?_⟩
  apply (stepWeak_related_iff compiled).mpr
  have lengths : g.selection.made.length = (g.rule.body.produce.map (inst θ)).length := by
    rw [List.length_map]
    exact produceLength.symm
  refine ⟨_, after, ?_⟩
  rw [Multiset.map_add, madeIs, restIs]
  exact (bag_after s.present rows g.selection madeNodup lengths enabled.fresh).trans (add_comm _ _)

/-! ## The root hosting on bags -/

/-- **One row for the whole source state**: the shape of the root hosting, for any reading `code` of a source state
as one row. -/
def OneRow {S : Type*} (code : S → Expr) (a : S) (s : SState ℕ) : Prop := ReadsBag s {code a}

/-- The state with one occurrence `n`, labelled by a row. -/
def rowStateAt (n : ℕ) (e : Expr) : SState ℕ := ⟨PUnit.unit, [], {n}, fun _ => toTerm e⟩

theorem rowStateAt_reads (n : ℕ) (e : Expr) : ReadsBag (rowStateAt n e) {e} :=
  ⟨fun _ => e, reads_of_ground (fun _ _ => rfl) (fun _ member => absurd member List.not_mem_nil), rfl⟩

/-- The empty knowledge is solvable. -/
theorem consistent_nil : A.Consistent ([] : List (Tm × Tm)) :=
  ⟨Subst.id rowSig, fun _ member => absurd member List.not_mem_nil⟩

/-- **A one-row hosting is a parallel-is-union hosting for no composition of the source**: two composable one-row
states side by side have two rows. -/
theorem oneRow_not_parallelIsUnion {S : Type*} [Nonempty S] (code : S → Expr) (par : S → S → S) :
    ¬ ParallelIsUnion (OneRow code) par Scope.beside Composable := by
  intro union
  obtain ⟨a⟩ := ‹Nonempty S›
  have composable : Composable (rowStateAt 0 (code a)) (rowStateAt 1 (code a)) :=
    ⟨Finset.disjoint_singleton.mpr (by decide), consistent_nil⟩
  have counted := card_of_readsBag (union (rowStateAt_reads 0 (code a)) (rowStateAt_reads 1 (code a)) composable)
  have two : (Scope.beside (rowStateAt 0 (code a)) (rowStateAt 1 (code a))).present.card = 2 := by
    show ({0} ∪ {1} : Finset ℕ).card = 2
    decide
  rw [two, Multiset.card_singleton] at counted
  exact absurd counted (by decide)

/-! ## Controls -/

namespace Controls

open Mettapedia.OSLF.MeTTaIL.Match
open BagRewritesOnTheStep.Controls (spend spend_compiles languageOf rewrite token leftWon rightWon)

/-- **Control: the root compiler refuses the bag rewrite the bag compiler accepts.** -/
theorem spend_root_refused :
    RootRewritesOnTheStep.compile spend = .error (.notFirstOrder "spend") ∧
      ∃ program, compile spend = .ok program := by
  refine ⟨?_, spend_compiles⟩
  simp [RootRewritesOnTheStep.compile, spend, languageOf, rewrite, token, leftWon, rightWon,
    LanguageDef.Source.hasAlgebraDeclarations, RootRewritesOnTheStep.lowerRules, RootRewritesOnTheStep.lowerRule,
    RootRewritesOnTheStep.lower?, ruleDepthAligned, depthAligned, depthAlignedList, captureDepth,
    captureDepthList]

/-- **Control: one row beside itself is one row**, not two: disjointness of the occurrences is needed. -/
theorem overlap_not_union (e : Expr) :
    ReadsBag (rowState e) {e} ∧ ¬ ReadsBag (Scope.beside (rowState e) (rowState e)) ({e} + {e}) := by
  refine ⟨rowState_reads e, fun reads => ?_⟩
  have counted := card_of_readsBag reads
  have one : (Scope.beside (rowState e) (rowState e)).present.card = 1 := by
    show ({0} ∪ {0} : Finset ℕ).card = 1
    decide
  rw [one, Multiset.card_add, Multiset.card_singleton] at counted
  exact absurd counted (by decide)

/-- The substitution that sends every unknown to a row. -/
def pin (e : Expr) : Subst rowSig := fun _ => toTerm e

/-- The state with one occurrence `n` whose label is the unknown `0`, pinned by its knowledge to a row. -/
def pinned (n : ℕ) (e : Expr) : SState ℕ := ⟨PUnit.unit, [(.var 0, toTerm e)], {n}, fun _ => .var 0⟩

theorem pinned_reads (n : ℕ) (e : Expr) : ReadsBag (pinned n e) {e} := by
  refine ⟨fun _ => e, ⟨⟨pin e, fun pair member => ?_⟩, fun σ models o _ => ?_⟩, rfl⟩
  · obtain rfl := List.mem_singleton.mp member
    show (pin e).applyTerm (.var 0) = (pin e).applyTerm (toTerm e)
    rw [applyTerm_toTerm]
    rfl
  · have solved : σ.applyTerm (.var 0) = σ.applyTerm (toTerm e) := models _ (List.mem_singleton_self _)
    rw [applyTerm_toTerm] at solved
    exact solved

/-- **Control: two rows pinned by one unknown to different values are read as nothing side by side**, though their
occurrences are disjoint: joint solvability is needed. -/
theorem pinned_not_union {e e' : Expr} (different : e ≠ e') (bag : Multiset Expr) :
    ReadsBag (pinned 0 e) {e} ∧ ReadsBag (pinned 1 e') {e'} ∧
      Disjoint (pinned 0 e).present (pinned 1 e').present ∧
        ¬ ReadsBag (Scope.beside (pinned 0 e) (pinned 1 e')) bag := by
  refine ⟨pinned_reads 0 e, pinned_reads 1 e', Finset.disjoint_singleton.mpr (by decide), fun reads => ?_⟩
  obtain ⟨σ, models⟩ := reads.readsAs.1
  have first : σ.applyTerm (.var 0) = σ.applyTerm (toTerm e) := models _ (List.mem_cons_self)
  have second : σ.applyTerm (.var 0) = σ.applyTerm (toTerm e') :=
    models _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  rw [applyTerm_toTerm] at first second
  exact different (toTerm_injective (first.symm.trans second))

end Controls

#print axioms rowsWeak_strict
#print axioms stepWeak_strict
#print axioms stepWeak_related_iff_existing
#print axioms stepWeak_exists
#print axioms no_residue
#print axioms readsBag_beside
#print axioms composable_of_privateFrom
#print axioms parallelIsUnion
#print axioms footprint_matched
#print axioms oneRow_not_parallelIsUnion
#print axioms Controls.spend_root_refused
#print axioms Controls.overlap_not_union
#print axioms Controls.pinned_not_union

end Mettapedia.GSLT.Compilation.Hosting.Bag
