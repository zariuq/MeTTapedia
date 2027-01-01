module

public import Mettapedia.GSLT.Compilation.Correctness.ConditionalSearch
meta import Mettapedia.GSLT.Compilation.Correctness.ConditionalSearch
meta import Mettapedia.GSLT.Compilation.Correctness.CollectionSearch

/-!
# Search through a filtered family of compiled presentations

A probe carries the two routes into one stage. The interpreter checks
finite paths there using only the stage's declarations and its relation
provider. The schedule revisits each probe with increasing local work.
An individual hit is decisive. Absence at a finite level is inconclusive.

The diagram need only supply a cofinal listing for the chosen endpoints.
No decision procedure for the diagram's equations or paths is required.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FairExecution

open _root_.CategoryTheory IndexedOperational IndexedOperational.OperationalColimits
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Control.FilteredEvaluationSearch (Probe Cofinal)
open Control.ListedStageRoutes (StageArrow routeProbes listed)
open Control.FairOccurrenceEnumeration (Enumerates)
open FilteredExecution (Stage)
open OpenTypingSearch (Test)

def changes (s : Stage) (hints : List Pattern) : ScopedSearch.Supply :=
  ConditionalSearch.representatives hints s.provider s.language

theorem changes_exact (s : Stage) (hints : List Pattern) : ScopedSearch.Edges s (changes s hints) :=
  ConditionalSearch.representatives_exact hints s.provider s.language

def paths (s : Stage) (hints : List Pattern) := ConditionalSearch.paths hints s.provider s.language s.reading

theorem paths_exact (s : Stage) (hints : List Pattern) (x : Pattern) :
    Enumerates (fun b => paths s hints b x) (s.source.closure.Step x) :=
  ConditionalSearch.paths_exact hints s.provider s.language s.reading x

/-- The selected sites affect the decomposition of a run into contexts.
The endpoint observation forgets that decomposition. -/
theorem runs (s : Stage) (select : Nat → Bool) (x y : Pattern) (hints : List Pattern) :
    s.Run select x y ↔ ∃ n, ∀ b ≥ n, y ∈ paths s hints b x :=
  (s.run_iff select x y).trans ((paths_exact s hints x).eventually y)

def localPath (s : Stage) (hints : List Pattern) (x y : Pattern) : Test (s.source.closure.Step x y) where
  run b := decide (y ∈ paths s hints b x)
  sound b hit := (paths_exact s hints x).sound b y (of_decide_eq_true hit)
  complete ok := by
    obtain ⟨n,h⟩ := (paths_exact s hints x).complete y ok
    exact ⟨n,fun b le => decide_eq_true (h b le)⟩

variable {J : Type} [SmallCategory J] [IsFilteredOrEmpty J]
    (D : FilteredExecution.Diagram J) (hints : J → List Pattern) {i j : J}

/-- On diagonal n each probe of index k ≤ n gets n − k units of local work. -/
def scan (probes : Nat → Option (Probe i j)) (inspect : Probe i j → Nat → Bool) (n : Nat) : Bool :=
  (List.range (n+1)).any fun k => (probes k).any fun p => inspect p (n-k)

def visit (probes : Nat → Option (Probe i j)) {P : Probe i j → Prop}
    (check : ∀ p, Test (P p)) :
    Test (∃ k p, probes k = some p ∧ P p) where
  run := scan probes fun p => (check p).run
  sound n hit := by
    obtain ⟨k,_,seen⟩ := List.any_eq_true.mp hit
    cases h : probes k with
    | none => simp [h] at seen
    | some p =>
      rw [h] at seen
      exact ⟨k,p,h,(check p).sound (n-k) seen⟩
  complete := by
    rintro ⟨k,p,atK,ok⟩
    obtain ⟨b,h⟩ := (check p).complete ok
    refine ⟨k+b,fun n le => List.any_eq_true.mpr ⟨k,List.mem_range.mpr (by omega),?_⟩⟩
    rw [atK]
    exact h (n-k) (by omega)

def between {probes : Nat → Option (Probe i j)} (covers : Cofinal probes) (x y : Pattern) :
    Test ((theory D.system).MultiStep (D.atStage i x) (D.atStage j y)) :=
  (visit probes (fun p => localPath (D.stage p.stage) (hints p.stage)
    ((D.arrow p.first).mapTerm x) ((D.arrow p.second).mapTerm y))).via (by
      constructor
      · rintro ⟨k,p,_,hit⟩
        apply (Control.FilteredEvaluationSearch.between D.system x y).mpr
        exact ⟨p.stage,p.first,p.second,(closure_path_iff (D.stage p.stage).source).mpr hit⟩
      · intro path
        obtain ⟨m,f,g,run⟩ := (Control.FilteredEvaluationSearch.between D.system x y).mp path
        obtain ⟨k,p,atK,u,hf,hg⟩ := covers ⟨m,f,g⟩
        have carried := (D.arrow u).mapPath ((closure_path_iff (D.stage m).source).mp run)
        change f ≫ u = p.first at hf
        change g ≫ u = p.second at hg
        refine ⟨k,p,atK,?_⟩
        rw [← hf,← hg,D.compose,D.compose]
        exact carried)

def listedPaths [DecidableEq J] {arrows : Nat → Option (StageArrow J)}
    (generates : ∀ {a b : J} (f : a ⟶ b), (listed arrows).multiplicativeClosure f)
    (i j : J) (x y : Pattern) :=
  between D hints (Control.ListedStageRoutes.routeProbes_cofinal_of_generates generates i j) x y

#print axioms runs
#print axioms between
#print axioms listedPaths

/-- A stage-local observation can inspect actual endpoints of the run. -/
def inspectStage (s : Stage) (extra : List Pattern) (x : Pattern)
    {P : Pattern → Prop} (observe : ∀ y, Test (P y)) :
    Test (∃ y, s.source.closure.Step x y ∧ P y) where
  run n := (paths s extra n x).any fun y => (observe y).run n
  sound n hit := by
    obtain ⟨y,mem,ok⟩ := List.any_eq_true.mp hit
    exact ⟨y,(paths_exact s extra x).sound n y mem,(observe y).sound n ok⟩
  complete := by
    rintro ⟨y,path,seen⟩
    obtain ⟨i,h⟩ := (paths_exact s extra x).complete y path
    obtain ⟨j,g⟩ := (observe y).complete seen
    exact ⟨max i j,fun n le => List.any_eq_true.mpr ⟨y,h n (by omega),g n (by omega)⟩⟩

/-- An OSLF predicate with effective observations on representatives
lifts to the same positive search for its reachability modality. -/
def observe {probes : Nat → Option (Probe i i)} (covers : Cofinal probes)
    (φ : EquationPredicate (theory D.system)) (detect : ∀ k y, Test (φ.val (D.atStage k y)))
    (x : Pattern) : Test ((semanticReach (theory D.system) φ).val (D.atStage i x)) :=
  (visit probes (fun p => inspectStage (D.stage p.stage) (hints p.stage)
    ((D.arrow p.first).mapTerm x) (detect p.stage))).via (by
      rw [D.observe (fun _ _ => true)]
      constructor
      · rintro ⟨k,p,_,y,path,seen⟩
        exact ⟨p.stage,p.first,y,((D.stage p.stage).run_iff _ _ _).mpr path,seen⟩
      · rintro ⟨m,f,y,path,seen⟩
        obtain ⟨k,p,atK,u,hf,_⟩ := covers ⟨m,f,f⟩
        change f ≫ u = p.first at hf
        refine ⟨k,p,atK,(D.arrow u).mapTerm y,?_,?_⟩
        · rw [← hf,D.compose]
          exact (D.arrow u).mapPath (((D.stage m).run_iff _ _ _).mp path)
        · have eq : D.atStage m y = D.atStage p.stage ((D.arrow u).mapTerm y) :=
            inject_along D.system u y
          exact eq ▸ seen)

#print axioms observe

open Control.ListedStageRoutes (readRoute generated_reads)
open Mettapedia.GSLT.Scope.DisparitySearch (listOfRank exists_listOfRank_eq)

/-- Both legs use one word. Parallel arrows need not be equal
at their codomain, but filteredness makes them equal later. -/
def visits [DecidableEq J] (arrows : Nat → Option (StageArrow J))
    (start : J) (n : Nat) : Option (Probe start start) :=
  (readRoute arrows start (listOfRank n)).map fun ⟨k,f⟩ => ⟨k,f,f⟩

theorem visits_cofinal [DecidableEq J] {arrows : Nat → Option (StageArrow J)}
    (generates : ∀ {a b : J} (f : a ⟶ b), (listed arrows).multiplicativeClosure f)
    (start : J) : Cofinal (visits arrows start) := by
  intro p
  obtain ⟨k,f,e⟩ := IsFilteredOrEmpty.cocone_maps p.first p.second
  obtain ⟨word,read⟩ := generated_reads (generates (p.first ≫ f))
  obtain ⟨n,rank⟩ := exists_listOfRank_eq word
  exact ⟨n,⟨k,p.first ≫ f,p.first ≫ f⟩,by simp [visits,rank,read],f,rfl,e.symm⟩

def listedObservation [DecidableEq J] {arrows : Nat → Option (StageArrow J)}
    (generates : ∀ {a b : J} (f : a ⟶ b), (listed arrows).multiplicativeClosure f)
    (start : J) (φ : EquationPredicate (theory D.system))
    (detect : ∀ k y, Test (φ.val (D.atStage k y))) (x : Pattern) :=
  observe D hints (visits_cofinal generates start) φ detect x

#print axioms visits_cofinal
#print axioms listedObservation

namespace Examples

open ScopedPremiseCorrespondence.Controls (atom)
open FilteredExecution.Examples (early late growing)
open Control.ListedStageRoutes (sequenceProbes sequenceProbes_cofinal)

def aliases (_ : Nat) := [atom "A",atom "B"]

def eventual := between growing aliases (sequenceProbes_cofinal 0 0) (atom "Ask") (atom "Done")

/-- The witness belongs to a later stage, even though both
questions were expressed entirely in the first. -/
theorem later : ∃ n, ∀ b ≥ n, eventual.run b = true :=
  eventual.complete (FilteredExecution.Examples.later_answer (fun _ _ => true)).2

theorem absent_initially (b : Nat) :
    (localPath early (aliases 0) (atom "Ask") (atom "Done")).run b = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  exact (FilteredExecution.Examples.later_answer (fun _ _ => true)).1
    ((early.run_iff _ _ _).mpr ((localPath _ _ _ _).sound b hit))

/-- Keep the later language and vary only the interpretation of premises. -/
def withoutConversion : Stage := { late with reading := .presentation }

def bucket : GrammarRule :=
  { label := "Set", category := "Term", params := [.simple "xs" (.collection .hashSet (.base "Term"))],
    syntaxPattern := [], algebra? := some {unit := some "Empty"} }

def empty : GrammarRule :=
  { label := "Empty", category := "Term", params := [], syntaxPattern := [] }

def declared := LanguageDef.Source.ofRows "Collections" [] [bucket,empty] [] []

#guard (List.range 5).map eventual.run == [false,false,false,false,true]
#guard !(localPath withoutConversion (aliases 0) (atom "Ask") (atom "Done")).run 3
#guard (localPath late (aliases 0) (atom "Ask") (atom "Done")).run 3
#guard !(localPath late (aliases 0) (atom "Done") (atom "Ask")).run 3
#guard (CollectionSearch.dedup declared (atom "Empty") []).tryAt.run 0
#guard !(CollectionSearch.dedup declared (atom "Undeclared") []).tryAt.run 0
#guard (CollectionSearch.emptyUnit declared ⟨bucket,by simp [declared,LanguageDef.Source.ofRows]⟩ .hashSet "Empty").tryAt.run 0
#guard !(CollectionSearch.emptyUnit declared ⟨bucket,by simp [declared,LanguageDef.Source.ofRows]⟩ .hashBag "Empty").tryAt.run 0
#guard !(CollectionSearch.emptyUnit {declared with terms := [bucket]} ⟨bucket,by simp⟩ .hashSet "Empty").tryAt.run 0

/-- Reindex the growing example by a monotone clock. Each arrow
still maps terms identically. -/
def paced (clock : Nat → Nat) (ordered : Monotone clock) : FilteredExecution.Diagram ℕ where
  stage i := growing.stage (clock i)
  arrow f := growing.arrow (homOfLE (ordered (leOfHom f)))
  identity _ _ := rfl
  compose _ _ _ := rfl

def frozen := paced (fun _ => 0) monotone_const
def delayed (n : Nat) := paced (fun i => i - n) (fun _ _ h => Nat.sub_le_sub_right h n)

def Answer (D : FilteredExecution.Diagram ℕ) :=
  (theory D.system).MultiStep (D.atStage 0 (atom "Ask")) (D.atStage 0 (atom "Done"))

theorem frozen_absent : ¬ Answer frozen := by
  intro path
  obtain ⟨k,_,run⟩ := (frozen.along (fun _ _ => true) _ _).mp path
  exact (FilteredExecution.Examples.later_answer (fun _ _ => true)).1 run

theorem delayed_present (n : Nat) : Answer (delayed n) := by
  apply ((delayed n).along (fun _ _ => true) _ _).mpr
  refine ⟨n+1,homOfLE (Nat.zero_le _),?_⟩
  change (growing.stage (n+1-n)).Run (fun _ => true) (atom "Ask") (atom "Done")
  rw [show n+1-n = 1 by omega]
  exact (late.run_iff _ _ _).mpr (GSLT.closure_step_of_step FilteredExecution.Examples.late_step)

def AgreeThrough (m : Nat) (D E : FilteredExecution.Diagram ℕ) : Prop :=
  (∀ k ≤ m, D.stage k = E.stage k) ∧
  ∀ {i j : Nat} (_ : j ≤ m) (f : i ⟶ j) (x : Pattern), (D.arrow f).mapTerm x = (E.arrow f).mapTerm x

theorem agrees (m : Nat) : AgreeThrough m frozen (delayed m) := by
  refine ⟨fun k le => ?_,fun _ _ _ => rfl⟩
  change growing.stage 0 = growing.stage (k-m)
  rw [Nat.sub_eq_zero_of_le le]

/-- At the frozen sequence no finite amount of inspection can
certify absence for all possible continuations of that sequence. -/
theorem no_finite_negative :
    ¬ Answer frozen ∧ ∀ m, ∃ E, AgreeThrough m frozen E ∧ Answer E :=
  ⟨frozen_absent,fun m => ⟨delayed m,agrees m,delayed_present m⟩⟩

/-- Even allowing a different stopping time per input does not help. -/
theorem no_local_decider (decideAt : FilteredExecution.Diagram ℕ → Bool)
    (finite : ∀ D, ∃ n, ∀ E, AgreeThrough n D E → decideAt D = decideAt E) :
    ¬ ∀ D, decideAt D = true ↔ Answer D := by
  intro right
  obtain ⟨n,done⟩ := finite frozen
  apply frozen_absent
  rw [← right,done _ (agrees n),right]
  exact delayed_present n

#print axioms no_local_decider

end Examples

#print axioms Examples.later
#print axioms Examples.absent_initially

end Mettapedia.GSLT.Compilation.Correctness.FairExecution
