module

public import Mettapedia.GSLT.Compilation.RepresentativeSearch
public import Mettapedia.GSLT.Core.ComputationQuotient
public import Mettapedia.GSLT.LanguageDef.CollectionConsumers
public meta import Mettapedia.GSLT.LanguageDef.CollectionConsumers
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-! # Local transport across an oriented structural fold

A reaction carries its original label. Folding its source must leave a
reaction with the same label and an equivalent result. An orientation
which reaches irreducible canonical forms then licenses a finite search
using only the reactions at those forms. Multiple raw successors may
share one answer, including the current class.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.RepresentativeSearch.LocalCoverage

open Mettapedia.GSLT.ComputationQuotient
open Mettapedia.GSLT.LanguageDef (ComputableSetoidSection)
open Relation (ReflTransGen)
universe u v
variable {S : GSLT.{u}} {Label : Type v} (P : Split S Label)
variable (canonical : ComputableSetoidSection S.Term P.conversion)

/-- It suffices that the chosen orientation has a finite path to the
selected irreducible representative from every state. -/
structure Normalizes : Prop where
  descends : ∀ x, ReflTransGen P.compute x (canonical.normalize x)
  normal : ∀ x z, ¬ P.compute (canonical.normalize x) z

/-- A terminating orientation whose terminal points are exactly the
fixed representatives satisfies the normalization premise. Since a fold
preserves its conversion class, the terminal representative is unique. -/
theorem Normalizes.of_wellFounded (wf : WellFounded (fun y x => P.compute x y))
    (fixed : ∀ x, (∀ z, ¬ P.compute x z) ↔ canonical.normalize x = x) :
    Normalizes P canonical := by
  constructor
  · intro x
    apply wf.induction x
    intro a ih
    by_cases done_ : ∀ z, ¬ P.compute a z
    · rw [(fixed a).mp done_]
    · obtain ⟨b,fold⟩ := Classical.not_forall.mp done_
      have edge : P.compute a b := Classical.not_not.mp fold
      have same := canonical.complete (Quotient.exact (P.compute_equal edge))
      rw [same]
      exact .head edge (ih b edge)
  · intro x
    exact (fixed _).mpr (canonical.normalize_idempotent x)

/-- A raw firing can be postponed across one descending structural move. -/
def Postpones : Prop := ∀ {l x y z}, P.effect l x y → P.compute x z →
  ∃ y', P.effect l z y' ∧ P.project y' = P.project y

private theorem normal_projects (x : S.Term) : P.project (canonical.normalize x) = P.project x :=
  Quotient.sound (canonical.equivalent x)

theorem lifts (orientation : Normalizes P canonical) (localLaw : Postpones P) : P.Lifts := by
  have join {x u : S.Term} (eq : P.project x = P.project u) :
      ∃ z, ReflTransGen P.compute x z ∧ ReflTransGen P.compute u z := by
    refine ⟨canonical.normalize x,orientation.descends x,?_⟩
    rw [canonical.complete (Quotient.exact eq)]
    exact orientation.descends u
  intro x u v l same fire
  exact P.lifts_of_join_postponement join localLaw same fire

/-- For a normalized source, the structural preparation in the trace
lifting theorem is empty. -/
theorem canonical_firing (orientation : Normalizes P canonical) (localLaw : Postpones P)
    {l : Label} {x y : S.Term} (seen : P.visible l (P.project x) (P.project y)) :
    ∃ z, P.effect l (canonical.normalize x) z ∧ P.project z = P.project y := by
  obtain ⟨a,b,start,finish,react⟩ := seen
  obtain ⟨z,⟨mid,folds,fire⟩,endClass⟩ := lifts P canonical orientation localLaw
    ((normal_projects P canonical x).trans start.symm) react
  rcases folds.cases_head with eq | ⟨w,fold,_⟩
  · exact ⟨z,eq ▸ fire,endClass.trans finish⟩
  · exact (orientation.normal x w fold).elim

/-- Candidate soundness refers to an original reaction modulo structural
equivalence. Coverage is required only for raw firings at normal forms,
up to equality of output classes. -/
structure Frontier (next : Label → S.Term → List S.Term) : Prop where
  sound : ∀ l x y, y ∈ next l (canonical.normalize x) → P.visible l (P.project x) (P.project y)
  complete : ∀ l x y, P.effect l (canonical.normalize x) y →
    ∃ z ∈ next l (canonical.normalize x), P.project z = P.project y

variable (next : Label → S.Term → List S.Term)

/-- Finite enumeration is exactly the observable one-letter frontier.
This also applies to class-internal reactions. -/
theorem one_label (orientation : Normalizes P canonical) (localLaw : Postpones P)
    (front : Frontier P canonical next) (l : Label) (x y : S.Term) :
    (∃ z ∈ next l (canonical.normalize x), P.project z = P.project y) ↔
      P.visible l (P.project x) (P.project y) := by
  constructor
  · rintro ⟨z,member,endClass⟩
    rw [← endClass]
    exact front.sound l x z member
  · intro visible
    obtain ⟨z,step,endClass⟩ := canonical_firing P canonical orientation localLaw visible
    obtain ⟨out,mem,same⟩ := front.complete l x z step
    exact ⟨out,mem,same.trans endClass⟩

/-- A GSLT observing the selected raw reaction label modulo the static
equations. The other letters of the alphabet keep their own relations. -/
def atLabel (l : Label) : GSLT where
  Term := S.Term
  equations := P.conversion
  rewrites x y := P.visible l (P.project x) (P.project y)
  rewrites_resp_left := by
    intro x u y eq seen
    have same : P.project x = P.project u := Quotient.sound eq
    exact ⟨y,same ▸ seen,P.conversion.refl y⟩
  rewrites_resp_right := by
    intro x y z seen eq
    have same : P.project y = P.project z := Quotient.sound eq
    exact same ▸ seen

/-- The covered enumerator for the existing representative search may
normalize its argument before asking for candidates. -/
theorem covers_classes [DecidableEq S.Term] (orientation : Normalizes P canonical) (localLaw : Postpones P)
    (front : Frontier P canonical next) (l : Label) :
    CoversClasses (S := atLabel P l) canonical (fun x => next l (canonical.normalize x)) where
  sound := front.sound l
  covers x y step := by
    obtain ⟨z,mem,same⟩ := (one_label P canonical next orientation localLaw front l x y).mpr step
    exact ⟨z,mem,canonical.complete (Quotient.exact same)⟩

/-- Follow the requested finite word, retaining one transition for each
letter, even when the term stays in the same static class. -/
def along [DecidableEq S.Term] : List Label → S.Term → List S.Term
  | [],x => [canonical.normalize x]
  | l::ls,x => ((next l (canonical.normalize x)).flatMap (along ls)).eraseDups

/-- All successor classes of a single label, tested at its canonical start. -/
def ExactAtLetters : Prop := ∀ l x y,
  (∃ z ∈ next l (canonical.normalize x), P.project z = P.project y) ↔
    P.visible l (P.project x) (P.project y)

private theorem word_of_letters [DecidableEq S.Term] (one : ExactAtLetters P canonical next)
    (word : List Label) (x y : S.Term) :
    canonical.normalize y ∈ along P canonical next word x ↔
      Split.Trace P.visible (P.project x) word (P.project y) := by
  induction word generalizing x y with
  | nil =>
    simp only [along,List.mem_singleton]
    constructor
    · intro equal
      have classes : P.project x = P.project y := Quotient.sound
        ((canonical.equivalent_iff_normalize_eq _ _).mpr equal.symm)
      rw [classes]; exact .nil _
    · have ends {a b : P.Class} (t : Split.Trace P.visible a [] b) : a = b := by cases t; rfl
      intro trace
      exact canonical.complete (Quotient.exact (ends trace).symm)
  | cons l ls ih =>
    simp only [along,List.mem_eraseDups,List.mem_flatMap]
    constructor
    · rintro ⟨v,h,tail⟩
      exact .cons ((one l x v).mp ⟨v,h,rfl⟩) ((ih v y).mp tail)
    · intro trace
      cases trace with
      | @cons _ middle _ _ _ head tail =>
        obtain ⟨m,rfl⟩ := Quotient.exists_rep middle
        obtain ⟨z,h,same⟩ := (one l x m).mpr head
        refine ⟨z,h,(ih z y).mpr ?_⟩
        rw [same]
        exact tail

/-- One-letter words witness necessity of global frontier coverage.
Longer words then follow by composition. -/
theorem exact_words_iff_letters [DecidableEq S.Term] :
    (∀ word x y, canonical.normalize y ∈ along P canonical next word x ↔
      Split.Trace P.visible (P.project x) word (P.project y)) ↔ ExactAtLetters P canonical next := by
  refine ⟨?_,word_of_letters P canonical next⟩
  intro allWords l x y
  have singleton {a b : P.Class} : Split.Trace P.visible a [l] b ↔ P.visible l a b := by
    constructor
    · intro path
      cases path with
      | cons head tail => cases tail; exact head
    · intro step
      exact .cons step (.nil _)
  rw [← singleton,← allWords [l]]
  simp only [along,List.mem_eraseDups,List.mem_flatMap,List.mem_singleton]
  apply exists_congr
  intro z
  apply and_congr_right
  intro _
  exact ⟨fun same => canonical.complete (Quotient.exact same.symm),
    fun same => Quotient.sound ((canonical.equivalent_iff_normalize_eq _ _).mpr same.symm)⟩

theorem word_exact [DecidableEq S.Term] (orientation : Normalizes P canonical) (localLaw : Postpones P)
    (front : Frontier P canonical next) (word : List Label) (x y : S.Term) :
    canonical.normalize y ∈ along P canonical next word x ↔
      Split.Trace P.visible (P.project x) word (P.project y) :=
  word_of_letters P canonical next (one_label P canonical next orientation localLaw front) word x y

theorem word_weak_iff [DecidableEq S.Term] (orientation : Normalizes P canonical) (localLaw : Postpones P)
    (front : Frontier P canonical next) (word : List Label) (x y : S.Term) :
    canonical.normalize y ∈ along P canonical next word x ↔
      ∃ z, Split.Trace P.weak x word z ∧ P.project z = P.project y :=
  (word_exact P canonical next orientation localLaw front word x y).trans
    (P.trace_iff (lifts P canonical orientation localLaw) x word (P.project y))

namespace Controls

/-- Three spellings of a single installed service, and a separate
state after that service has closed. -/
inductive Service where
  | separate | intermediate | compact | off
  deriving DecidableEq, Repr

inductive Action where
  | serve | close
  deriving DecidableEq

inductive Fold : Service → Service → Prop where
  | combine : Fold .separate .intermediate
  | finish : Fold .intermediate .compact

def form : Service → Service
  | .off => .off
  | _ => .compact

def after : Action → Service → Service
  | .serve,x => x
  | .close,_ => .off

def effect (intermediateReady : Bool) (l : Action) (x y : Service) : Prop :=
  x ≠ .off ∧ (intermediateReady = true ∨ x ≠ .intermediate) ∧ y = after l x

def host (enabled : Bool) := Mettapedia.OSLF.Framework.GSLTTypeSynthesis.equalityGSLT Service
  (fun x y => Fold x y ∨ ∃ l, effect enabled l x y)

def service (enabled : Bool) : Split (host enabled) Action where
  compute := Fold
  effect := effect enabled
  accounts _ _ := Iff.rfl

theorem folds : ∀ x : Service, ReflTransGen Fold x (form x)
  | .off | .compact => .refl
  | .intermediate => .single .finish
  | .separate => (ReflTransGen.single Fold.combine).tail .finish

local instance (enabled : Bool) : DecidableEq (host enabled).Term := inferInstanceAs (DecidableEq Service)

def notationSection (enabled : Bool) : ComputableSetoidSection Service (service enabled).conversion where
  normalize := form
  equivalent x := Quotient.exact ((service enabled).reductions_equal (folds x)).symm
  complete h := by
    induction h with
    | rel a b e =>
      rcases e with same | fold
      · exact congrArg form same
      · cases fold <;> rfl
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh

private theorem normalizes (enabled : Bool) : Normalizes (service enabled) (notationSection enabled) where
  descends := folds
  normal x _ h := by cases x <;> cases h

def options (l : Action) (x : Service) := if x = .off then [] else [after l x]

theorem options_iff (enabled : Bool) (l : Action) (x y : Service) :
    y ∈ options l (form x) ↔ effect enabled l (form x) y := by
  cases x <;> simp [options,form,effect]

private theorem frontier (enabled : Bool) : Frontier (service enabled) (notationSection enabled) options where
  sound l x y mem := ⟨form x,y,normal_projects _ (notationSection enabled) x,rfl,(options_iff enabled l x y).mp mem⟩
  complete l x y edge := ⟨y,(options_iff enabled l x y).mpr edge,rfl⟩

private theorem postpones_ready : Postpones (service true) := by
  intro l x y z fire fold
  obtain ⟨_,_,rfl⟩ := fire
  refine ⟨after l z,?_,?_⟩
  · cases fold <;> simp [service,effect]
  · cases l with
    | close => rfl
    | serve => exact ((service true).compute_equal fold).symm

/-- Serving retains the class-internal reaction. Closing changes class,
and another serve is impossible until a service is installed. -/
theorem server_words :
    along (service true) (notationSection true) options [.serve,.serve,.close] .separate = [.off] ∧
    along (service true) (notationSection true) options [.close,.serve] .separate = [] ∧
    ∀ w x y, form y ∈ along (service true) (notationSection true) options w x ↔
      Split.Trace (service true).visible ((service true).project x) w ((service true).project y) := by
  refine ⟨by decide,by decide,?_⟩
  exact word_exact (service true) (notationSection true) options (normalizes _) postpones_ready (frontier true)

/-- A half-folded spelling temporarily disables the service. Its normal
form serves again. Exact words still hold even though the first fold
cannot transport a raw reaction to its immediate successor. -/
theorem local_law_not_necessary :
    (∀ w x y, form y ∈ along (service false) (notationSection false) options w x ↔
      Split.Trace (service false).visible ((service false).project x) w ((service false).project y)) ∧
    ¬ Postpones (service false) := by
  constructor
  · apply (exact_words_iff_letters (service false) (notationSection false) options).mpr
    intro l x y
    constructor
    · rintro ⟨z,mem,same⟩
      rw [← same]
      exact (frontier false).sound l x z mem
    · rintro ⟨u,v,src,dst,raw⟩
      have same : form u = form x := (notationSection false).complete (Quotient.exact src)
      obtain ⟨nonempty,working,rfl⟩ := raw
      refine ⟨after l (form u),?_,?_⟩
      · change _ ∈ options l (form x)
        rw [← same]
        cases u with
        | off => exact (nonempty rfl).elim
        | separate | intermediate | compact => exact .head _
      · refine Eq.trans ?_ dst
        cases l with
        | close => rfl
        | serve => exact normal_projects _ (notationSection false) u
  · intro law
    have tick : (service false).effect .serve .separate .separate := ⟨by decide,Or.inr (by decide),rfl⟩
    obtain ⟨_,impossible,_⟩ := law tick Fold.combine
    exact impossible.2.1.elim (by decide) (fun h => h rfl)

namespace AuthoredGraph
open Mettapedia.GSLT.LanguageDef.CollectionConsumers
open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.Engine

def loopEdge := edge "A" "A"
def rooted := rewriteStepWithPremisesUsing RelationEnv.empty reachability
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
private def materialized : LanguageDef.Source := module_language_view% (some reachability)
private theorem materialized_rules : reachability.rewrites = materialized.rewrites := by cbv

private theorem run_materialized (x : Pattern) :
    rooted x = rewriteStepWithPremisesUsing RelationEnv.empty materialized x := by
  simp only [rooted,rewriteStepWithPremisesUsing,materialized_rules]
  rfl

set_option maxRecDepth 16384 in
/-- The authored Transitive row consumes two selectable occurrences.
A duplicated self-loop can supply both; ordinary set deduplication
leaves one occurrence. All three output occurrences have the same set
denotation as the input, so the missing reaction is a labelled self-edge. -/
theorem duplicate_self_loop :
    graph [loopEdge,loopEdge,loopEdge] ∈ rooted (graph [loopEdge,loopEdge]) ∧
    rooted (graph [loopEdge]) = [] ∧
    [loopEdge,loopEdge].dedup = [loopEdge] ∧ [loopEdge,loopEdge,loopEdge].dedup = [loopEdge] := by
  rw [run_materialized,run_materialized]
  decide +kernel

set_option maxRecDepth 16384 in
/-- An ordinary length-two path does fire when its two edge occurrences
are distinct. -/
theorem two_edges_close :
    let ab := edge "A" "B"
    let bc := edge "B" "C"
    graph [ab,bc,edge "A" "C"] ∈ rooted (graph [ab,bc]) := by
  dsimp only
  rw [run_materialized]
  decide +kernel

/-- No equivalence on outputs can restore the missing raw firing at the
singleton graph. -/
theorem no_target_repair (sameOutput : Pattern → Pattern → Prop) :
    ¬ ∀ y ∈ rooted (graph [loopEdge,loopEdge]), ∃ z ∈ rooted (graph [loopEdge]), sameOutput z y := by
  intro localLaw
  obtain ⟨_,absent,_⟩ := localLaw _ duplicate_self_loop.1
  rw [duplicate_self_loop.2.1] at absent
  cases absent

end AuthoredGraph
end Controls

end Mettapedia.GSLT.Compilation.RepresentativeSearch.LocalCoverage
