module

public import Mettapedia.GSLT.Compilation.Correctness.FilteredExecution
public import Mettapedia.GSLT.Control.ListedStageRoutes
public import Mathlib.Data.List.Sections

/-!
# Finite search for scoped calls modulo conversion

A search level supplies finite lists of representatives. The lists may
grow or change order as long as every equivalent presentation eventually
appears and stays. The same level bounds recursive calls. A miss at a
level leaves the question open.

The interpreter reads the compiled vector. Its entry, conversion and
read operations have the least-model meaning of CallConversion. In
particular, changing the presentation of a tuple cannot change which
tuple the provider returned.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ScopedSearch

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open ScopedPremiseCorrespondence (Question Response Continuation answer Inspection Reply)
open ScopedPremiseCorrespondence.ToTransform
open Hosting.Premises.CallReturn (Body)
open Hosting.Premises.CallReturn.Enumeration (bodyAnswers)
open Control.FairOccurrenceEnumeration (Enumerates)
open CallConversion (RequestAt Runs nested entries calls)

abbrev Supply := Nat → Pattern → List Pattern
abbrev Replies := RequestAt → List Response
abbrev Answers := RequestAt → Response → Prop

variable {size : Nat}

/-- Change both sides of one child invocation. -/
def child (present : Pattern → List Pattern) (ask : Replies) (s : Pattern) : List Response :=
  (present s).flatMap fun a =>
    (ask (.inl a)).flatMap fun
      | .inl (.reduced (w,b)) => (present b).map fun t => answer (w,t)
      | _ => []

def query (image : Image size) (present : Pattern → List Pattern)
    (name : String) (known : Bindings) (args : List Pattern) : List Response :=
  let fields := args.map ScopedPatterns.field
  (image.query name (args.map (applyBindings known))).flatMap fun tuple =>
    (List.sections (tuple.map present)).flatMap fun shown =>
      (ScopedPatterns.tuple known fields shown).filterMap fun extra =>
        (mergeBindings known extra).map fun final => .inl (.related tuple final)

/-- A finite layer. An invocation may use any answer of the previous
layer, including a different choice for each use of a shared call. -/
def advance (image : Image size) (present : Pattern → List Pattern) (ask : Replies) : Replies
  | .inl s => (List.finRange size).flatMap fun i =>
    let code := image.rules.get i
    (ScopedPatterns.run code.left s).flatMap fun bs =>
      bodyAnswers (fun q => ask (.inr q)) (code.start i.val bs)
  | .inr (.inl (.step s)) => child present ask s
  | .inr (.inl (.relation name known args)) => query image present name known args
  | .inr (.inr (.capture out value)) =>
    (present value).flatMap fun shown => (ScopedPatterns.run out shown).map Sum.inr
  | .inr (.inr (.fresh current c)) => (Inspection.fresh current c).results.map Sum.inr

def level (image : Image size) (present : Supply) : Nat → Replies
  | 0 => fun _ => []
  | n+1 => advance image (present n) (level image present n)

def Eventually (results : Nat → Replies) : Answers :=
  fun q v => ∃ n, ∀ b ≥ n, v ∈ results b q

theorem body_sound (A : Answers) (ask : Replies) (sound : ∀ q v, v ∈ ask q → A q v)
    (b : Continuation) (v : Response) (seen : v ∈ bodyAnswers (fun q => ask (.inr q)) b) :
    Runs A (nested b) v := by
  induction b with
  | refuse | fresh => cases seen
  | yield output => exact (List.mem_singleton.mp seen).symm
  | check e _ => exact e.elim
  | invoke q next ih =>
    obtain ⟨r,found,rest⟩ := List.mem_flatMap.mp seen
    rw [nested, CallConversion.invocation]
    exact ⟨r,sound _ _ found,ih r rest⟩

theorem body_complete (results : Nat → Replies) (b : Continuation) (v : Response)
    (good : Runs (Eventually results) (nested b) v) :
    ∃ n, ∀ k ≥ n, v ∈ bodyAnswers (fun q => results k (.inr q)) b := by
  induction b with
  | refuse | fresh => exact False.elim good
  | yield out =>
    change out = v at good
    exact ⟨0,fun _ _ => List.mem_singleton.mpr good.symm⟩
  | check e _ => exact e.elim
  | invoke q next ih =>
    rw [nested, CallConversion.invocation] at good
    obtain ⟨r,⟨n,found⟩,rest⟩ := good
    obtain ⟨m,more⟩ := ih r rest
    exact ⟨max n m, fun k le => List.mem_flatMap.mpr ⟨r,found k (by omega),more k (by omega)⟩⟩

variable {T : Setoid Pattern} {present : Supply} (cover : ∀ t, Enumerates (fun n => present n t) (T.r t))

include cover in
theorem fields_sound (n : Nat) (args shown : List Pattern)
    (seen : shown ∈ List.sections (args.map (present n))) : List.Forall₂ T.r args shown := by
  induction args generalizing shown with
  | nil => simp at seen; subst shown; exact .nil
  | cons a rest ih =>
    simp only [List.map_cons, List.sections, List.mem_flatMap, List.mem_map] at seen
    obtain ⟨_, later, b, found, rfl⟩ := seen
    exact .cons ((cover a).sound n b found) (ih _ later)

include cover in
theorem fields_complete {args shown : List Pattern} (equiv : List.Forall₂ T.r args shown) :
    ∃ n, ∀ k ≥ n, shown ∈ List.sections (args.map (present k)) := by
  induction equiv with
  | nil => exact ⟨0,fun _ _ => List.mem_singleton_self _⟩
  | @cons a v args shown e _ ih =>
    obtain ⟨n,hd⟩ := (cover a).complete v e
    obtain ⟨m,tl⟩ := ih
    refine ⟨max n m,fun k le => ?_⟩
    rw [List.map_cons,List.sections]
    exact List.mem_flatMap.mpr ⟨_,tl k (by omega),List.mem_map.mpr ⟨v,hd k (by omega),rfl⟩⟩

variable (image : Image size)

include cover in
theorem sound (n : Nat) (q : RequestAt) (v : Response) (seen : v ∈ level image present n q) :
    (calls T image).leastModel q v := by
  induction n generalizing q v with
  | zero => cases seen
  | succ n ih =>
    apply (CallConversion.one T image q v).mpr
    rw [level] at seen
    rcases q with s | (s | ⟨name, known, args⟩) | (⟨out,value⟩ | ⟨current,c⟩)
    · rw [advance] at seen
      obtain ⟨i,_,inside⟩ := List.mem_flatMap.mp seen
      obtain ⟨bs,found,result⟩ := List.mem_flatMap.mp inside
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp found
      exact ⟨.root i, ⟨s,j⟩, rfl, body_sound _ _ ih _ _ result⟩
    · rw [advance, child] at seen
      obtain ⟨a,left,more⟩ := List.mem_flatMap.mp seen
      obtain ⟨r,reply,last⟩ := List.mem_flatMap.mp more
      rcases r with (⟨⟨w,b⟩⟩ | ⟨tuple,bs⟩) | extra <;> try cases last
      obtain ⟨t,right,rfl⟩ := List.mem_map.mp last
      let p : CallConversion.Passage T := ⟨s,a,b,t,(cover s).sound n a left,(cover b).sound n t right⟩
      exact ⟨.child,p,rfl,(CallConversion.child_run T _ p _).mpr ⟨w,ih _ _ reply,rfl⟩⟩
    · rw [advance,query] at seen
      obtain ⟨tuple,actual,tail⟩ := List.mem_flatMap.mp seen
      obtain ⟨shown,eq,later⟩ := List.mem_flatMap.mp tail
      obtain ⟨extra,matched,merged⟩ := List.mem_filterMap.mp later
      obtain ⟨final,e,rfl⟩ := Option.map_eq_some_iff.mp merged
      exact ⟨.read,.relation name known args tuple shown actual
        (fields_sound cover _ _ _ eq) extra final matched e,rfl,rfl⟩
    · rw [advance] at seen
      obtain ⟨shown,same,outputs⟩ := List.mem_flatMap.mp seen
      obtain ⟨bs,found,rfl⟩ := List.mem_map.mp outputs
      exact ⟨.read,.capture out value shown ((cover value).sound n shown same) bs found,rfl,rfl⟩
    · rw [advance] at seen
      obtain ⟨bs,found,rfl⟩ := List.mem_map.mp seen
      exact ⟨.read,.fresh current c bs found,rfl,rfl⟩

include cover in
theorem complete :
    (calls T image).leastModel ≤ Eventually (level image present) := by
  apply Hosting.Premises.CallReturn.Program.leastModel_le
  rintro q v ⟨_,_,⟨i,p,rfl,rfl,rfl⟩,good⟩
  change Runs _ ((entries T image i).body p) v at good
  cases i with
  | root i =>
    obtain ⟨n, eventual⟩ := body_complete _ _ _ good
    refine ⟨n+1, ?_⟩
    rintro (_|k) le
    · omega
    rw [level]
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_flatMap.mpr
      ⟨_,List.get_mem _ p.2,eventual k (by omega)⟩⟩
  | child =>
    obtain ⟨w,⟨m,hit⟩,rfl⟩ := (CallConversion.child_run T _ p _).mp good
    obtain ⟨i,left⟩ := (cover _).complete _ p.before
    obtain ⟨j,right⟩ := (cover _).complete _ p.after
    refine ⟨max (max i j) m + 1, ?_⟩
    rintro (_|k) le
    · omega
    simp only [level,entries,advance,child]
    exact List.mem_flatMap.mpr ⟨_,left k (by omega),List.mem_flatMap.mpr
      ⟨_,hit k (by omega),List.mem_map.mpr ⟨_,right k (by omega),rfl⟩⟩⟩
  | read =>
    change p.response = v at good
    subst v
    cases p with
    | fresh current c result checked =>
      refine ⟨1, ?_⟩
      rintro (_|k) le
      · omega
      exact List.mem_map.mpr ⟨result,checked,rfl⟩
    | capture out raw shown same matched found =>
      obtain ⟨n,eventual⟩ := (cover _).complete _ same
      refine ⟨n+1, ?_⟩
      rintro (_|k) le
      · omega
      exact List.mem_flatMap.mpr ⟨_,eventual k (by omega),List.mem_map.mpr ⟨_,found,rfl⟩⟩
    | relation name known args tuple shown actual same extra final matched merged =>
      obtain ⟨n,eventual⟩ := fields_complete cover same
      refine ⟨n+1, ?_⟩
      rintro (_|k) le
      · omega
      exact List.mem_flatMap.mpr ⟨_,actual,List.mem_flatMap.mpr
        ⟨_,eventual k (by omega),List.mem_filterMap.mpr
          ⟨_,matched,Option.map_eq_some_iff.mpr ⟨_,merged,rfl⟩⟩⟩⟩

#print axioms sound
#print axioms complete

/-- Keep exactly the object answers of a root request. -/
def endpoints (present : Supply) (depth : Nat) (s : Pattern) : List Pattern :=
  (level image present depth (.inl s)).filterMap fun
    | .inl (.reduced (_,t)) => some t
    | _ => none

include cover in
theorem returns (q : RequestAt) :
    Enumerates (fun n => level image present n q)
      (CallFirings.Returns (CallConversion.compile T image) q) := by
  have transfer (v : Response) : CallFirings.Returns (CallConversion.compile T image) q v ↔
      (calls T image).leastModel q v := by
    rw [CallConversion.compile, CallFirings.Entry.returns_iff, ← Hosting.Premises.CallReturn.Program.leastModel_iff_derivable]
    rfl
  exact ⟨fun n v h => (transfer v).mpr (sound cover image n q v h),
    fun v ok => complete cover image _ _ ((transfer v).mp ok)⟩

include cover in
theorem endpoints_enumerate (s : Pattern) :
    Enumerates (fun n => endpoints image present n s)
      (fun t => ∃ w, CallFirings.Returns (CallConversion.compile T image) (.inl s) (answer (w,t))) := by
  constructor
  · intro n t member
    obtain ⟨v,seen,eq⟩ := List.mem_filterMap.mp member
    rcases v with (⟨⟨w,v⟩⟩ | ⟨ts,bs⟩) | bs <;> cases eq
    exact ⟨w,(returns cover image _).sound _ _ seen⟩
  · rintro t ⟨w,valid⟩
    obtain ⟨n,eventual⟩ := (returns cover image _).complete _ valid
    exact ⟨n,fun b hb => List.mem_filterMap.mpr ⟨_,eventual b hb,rfl⟩⟩

/-- Literal presentation requires no change of representatives. -/
def literal (image : Image size) (depth : Nat) (s : Pattern) : List Pattern :=
  (enumerate image depth (.inl (.step s))).filterMap fun
    | .inl (.reduced (_,t)) => some t
    | _ => none

theorem literal_enumerate (env : Engine.RelationEnv) (lang : LanguageDef) (s : Pattern) :
    Enumerates (fun n => literal (translate env lang) n s) (Step env lang s) := by
  have results (n : Nat) : literal (translate env lang) n s = (stepsAt env lang n s).map Prod.snd := by
    rw [literal, enumerate_exact]
    induction stepsAt env lang n s with
    | nil => rfl
    | cons a rest ih =>
      cases a
      simp only [List.map_cons, answer, List.filterMap_cons, ih]
  constructor
  · intro n t seen
    rw [results] at seen
    obtain ⟨⟨w,t⟩,found,rfl⟩ := List.mem_map.mp seen
    exact ⟨w,stepValid_of_mem_stepsAt env lang found⟩
  · rintro t ⟨w,good⟩
    refine ⟨w.depth,fun n le => ?_⟩
    rw [results]
    exact List.mem_map.mpr ⟨_,mem_stepsAt_of_stepValid env lang good le,rfl⟩

#print axioms returns
#print axioms endpoints_enumerate
#print axioms literal_enumerate

open FilteredExecution (Stage)
open Control.FairOccurrenceEnumeration (boundedEndpoints)

/-- Only a primitive equation enumerator is needed. The interpreter
computes its closure, the calls at that closure and then the paths. -/
def Edges (s : Stage) (moves : Supply) : Prop :=
  ∀ x, Enumerates (fun n => moves n x) (s.compile.travel x)

def roots (s : Stage) (moves : Supply) : Supply :=
  match s.reading with
  | .presentation => literal s.compile.image
  | .equational => endpoints s.compile.image (boundedEndpoints moves)

def next (s : Stage) (moves : Supply) (n : Nat) (x : Pattern) : List Pattern :=
  roots s moves n x ++ moves n x

def paths (s : Stage) (moves : Supply) := boundedEndpoints (next s moves)

def test (s : Stage) (moves : Supply) (x y : Pattern) (n : Nat) : Bool :=
  decide (y ∈ paths s moves n x)

variable {s : Stage} {moves : Supply}

theorem roots_enumerate (e : Edges s moves) (x : Pattern) :
    Enumerates (fun n => roots s moves n x) (StepWith s.policy s.provider s.language x) := by
  rcases s with ⟨lang,env,mode⟩
  cases mode with
  | presentation => exact literal_enumerate env lang x
  | equational =>
    have reps := Control.FairOccurrenceEnumeration.endpoints_enumerate
      (next := moves) (step := (PathsModulo.compile env lang).travel) e
    have result := endpoints_enumerate (T := CallConversion.conversion (PathsModulo.compile env lang))
      (present := boundedEndpoints moves) reps (translate env lang) x
    exact ⟨fun n t h => (CallConversion.application_iff env lang x t).mp (result.sound n t h),
      fun t h => result.complete t ((CallConversion.application_iff env lang x t).mpr h)⟩

theorem paths_enumerate (e : Edges s moves) (x : Pattern) :
    Enumerates (fun n => paths s moves n x) (s.source.closure.Step x) := by
  let root := StepWith s.policy s.provider s.language
  have one (a : Pattern) :
      Enumerates (fun n => next s moves n a) (s.compile.moveWith root a) := by
    constructor
    · intro b t hit
      exact (List.mem_append.mp hit).imp ((roots_enumerate e a).sound b t) ((e a).sound b t)
    · rintro b (rw | eq)
      · obtain ⟨n,h⟩ := (roots_enumerate e a).complete b rw
        exact ⟨n,fun k le => List.mem_append.mpr (.inl (h k le))⟩
      · obtain ⟨n,h⟩ := (e a).complete b eq
        exact ⟨n,fun k le => List.mem_append.mpr (.inr (h k le))⟩
  have reach := Control.FairOccurrenceEnumeration.endpoints_enumerate (next := next s moves)
    (step := s.compile.moveWith root) one x
  have eq (y : Pattern) := PathsModulo.relative_reachability s.provider s.language
    (root := root) (policy := s.policy) (fun _ _ => Iff.rfl) x y
  exact ⟨fun b y h => (eq y).mp (reach.sound b y h),fun y h => reach.complete y ((eq y).mpr h)⟩

theorem path_iff (e : Edges s moves) (x y : Pattern) :
    s.source.closure.Step x y ↔ ∃ n, test s moves x y n = true := by
  simp only [test, decide_eq_true_eq]
  constructor
  · intro step
    obtain ⟨n,h⟩ := (paths_enumerate e x).complete y step
    exact ⟨n,h n le_rfl⟩
  · rintro ⟨n,h⟩
    exact (paths_enumerate e x).sound n y h

open _root_.CategoryTheory IndexedOperational IndexedOperational.OperationalColimits
open Control.FilteredEvaluationSearch (Probe Cofinal)
open Control.FilteredPathSearch (DiagonalHit)
open Control.ListedStageRoutes (StageArrow routeProbes listed)

variable {J : Type} [SmallCategory J] [IsFilteredOrEmpty J]
    (D : FilteredExecution.Diagram J) {supply : J → Supply}

/-- Search indexed by pairs of routes and local work, with no stage path oracle. -/
theorem search (edges : ∀ i, Edges (D.stage i) (supply i)) {i j : J}
    {probes : Nat → Option (Probe i j)} (cofinal : Cofinal probes) (x y : Pattern) :
    (theory D.system).MultiStep (D.atStage i x) (D.atStage j y) ↔
      ∃ n, ∀ b ≥ n, DiagonalHit D.stages probes (fun k => test (D.stage k) (supply k)) x y b :=
  (path_reduction_iff_multiStep D.stages).symm.trans
    (Control.FilteredPathSearch.cofinal_diagonal_search D.stages probes cofinal
      (fun k => test (D.stage k) (supply k)) (fun k => path_iff (edges k)) x y)

theorem listed_search [DecidableEq J] (edges : ∀ i, Edges (D.stage i) (supply i))
    {arrows : Nat → Option (StageArrow J)}
    (generates : ∀ {i j : J} (f : i ⟶ j), (listed arrows).multiplicativeClosure f)
    {i j : J} (x y : Pattern) :
    (theory D.system).MultiStep (D.atStage i x) (D.atStage j y) ↔
      ∃ n, ∀ b ≥ n, DiagonalHit D.stages (routeProbes arrows i j)
        (fun k => test (D.stage k) (supply k)) x y b :=
  search D edges (Control.ListedStageRoutes.routeProbes_cofinal_of_generates generates i j) x y

#print axioms paths_enumerate
#print axioms listed_search

end Mettapedia.GSLT.Compilation.Correctness.ScopedSearch
