module

public import Mettapedia.GSLT.Compilation.Correctness.FilteredExecution
public import Mettapedia.OSLF.MeTTaIL.PatternEnumeration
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
open PatternEnumeration (initial covered)
open scoped PatternEnumeration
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
    (name : String) (known : Bindings) (args : ScopedPatterns.Columns) : List Response :=
  (args.read (image.query name) known).flatMap fun tuple =>
    (List.sections (tuple.map present)).flatMap fun shown =>
      (ScopedPatterns.tuple known args.fields shown).filterMap fun extra =>
        (mergeBindings known extra).map fun final => .inl (.related tuple final)

/-- A finite layer. An invocation may use any answer of the previous
layer, including a different choice for each use of a shared call. -/
def advance (image : Image size) (present : Pattern → List Pattern) (ask : Replies)
    (hints : List Pattern) (rank : Nat) : Replies
  | .inl s => (List.finRange size).flatMap fun i =>
    let code := image.rules.get i
    (ScopedPatterns.run code.left s).flatMap fun bs =>
      bodyAnswers (fun q => ask (.inr q)) (code.start i.val bs)
  | .inr (.inl (.step s)) => child present ask s
  | .inr (.inl (.relation name known args)) => query image present name known args
  | .inr (.inr (.capture out value)) =>
    (present value).flatMap fun shown => (ScopedPatterns.run out shown).map Sum.inr
  | .inr (.inr (.fresh current x term)) => (Inspection.fresh current x term).results.map Sum.inr
  | .inr (.inr (.supply current names)) =>
    let choices := (List.sections (names.map fun _ => hints)).map (List.zip names)
    ((choices ++ initial Bindings rank).filterMap
      (ScopedPremiseCorrespondence.assign? current names)).eraseDups.map Sum.inr

/-- Try the suggested values in every combination. The finite prefix
of all assignments ensures completeness even with no suggestions. -/
def levelWith (image : Image size) (present : Supply) (hints : List Pattern) : Nat → Replies
  | 0 => fun _ => []
  | n+1 => advance image (present n) (levelWith image present hints n) hints n

def level (image : Image size) (present : Supply) := levelWith image present []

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

variable (valid : ∀ t n b, b ∈ present n t → T.r t b)

include valid in
theorem fields_sound (n : Nat) (args shown : List Pattern)
    (seen : shown ∈ List.sections (args.map (present n))) : List.Forall₂ T.r args shown := by
  induction args generalizing shown with
  | nil => simp at seen; subst shown; exact .nil
  | cons a rest ih =>
    simp only [List.map_cons, List.sections, List.mem_flatMap, List.mem_map] at seen
    obtain ⟨_, later, b, found, rfl⟩ := seen
    exact .cons (valid a n b found) (ih _ later)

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

include valid in
/-- Each finite answer needs soundness only for the representatives
that could be read. Exhaustiveness is independent. -/
theorem sound_from (hints : List Pattern) (n : Nat) (q : RequestAt) (v : Response) (seen : v ∈ levelWith image present hints n q) :
    (calls T image).leastModel q v := by
  induction n generalizing q v with
  | zero => cases seen
  | succ n ih =>
    apply (CallConversion.one T image q v).mpr
    rw [levelWith] at seen
    rcases q with s | (s | ⟨name, known, args⟩) | (⟨out,value⟩ | ⟨current,x,term⟩ | ⟨current, names⟩)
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
      let p : CallConversion.Passage T := ⟨s,a,b,t,valid s n a left,valid b n t right⟩
      exact ⟨.child,p,rfl,(CallConversion.child_run T _ p _).mpr ⟨w,ih _ _ reply,rfl⟩⟩
    · rw [advance,query] at seen
      obtain ⟨tuple,actual,tail⟩ := List.mem_flatMap.mp seen
      obtain ⟨shown,eq,later⟩ := List.mem_flatMap.mp tail
      obtain ⟨extra,matched,merged⟩ := List.mem_filterMap.mp later
      obtain ⟨final,e,rfl⟩ := Option.map_eq_some_iff.mp merged
      exact ⟨.read,.relation name known args tuple shown actual
        (fields_sound valid _ _ _ eq) extra final matched e,rfl,rfl⟩
    · rw [advance] at seen
      obtain ⟨shown,same,outputs⟩ := List.mem_flatMap.mp seen
      obtain ⟨bs,found,rfl⟩ := List.mem_map.mp outputs
      exact ⟨.read,.capture out value shown (valid value n shown same) bs found,rfl,rfl⟩
    · rw [advance] at seen
      obtain ⟨bs,found,rfl⟩ := List.mem_map.mp seen
      exact ⟨.read,.fresh current x term bs found,rfl,rfl⟩
    · rw [advance] at seen
      obtain ⟨known, found, rfl⟩ := List.mem_map.mp seen
      obtain ⟨proposal, _, entered⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp found)
      exact ⟨.read, .supply current names known ⟨proposal, entered⟩, rfl, rfl⟩

include cover in
theorem sound_at (hints : List Pattern) (n : Nat) (q : RequestAt) (v : Response)
    (seen : v ∈ levelWith image present hints n q) : (calls T image).leastModel q v :=
  sound_from (fun t => (cover t).sound) image hints n q v seen

include cover in
theorem complete_at (hints : List Pattern) :
    (calls T image).leastModel ≤ Eventually (levelWith image present hints) := by
  apply Hosting.Premises.CallReturn.Program.leastModel_le
  rintro q v ⟨_,_,⟨i,p,rfl,rfl,rfl⟩,good⟩
  change Runs _ ((entries T image i).body p) v at good
  cases i with
  | root i =>
    obtain ⟨n, eventual⟩ := body_complete _ _ _ good
    refine ⟨n+1, ?_⟩
    rintro (_|k) le
    · omega
    rw [levelWith]
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_flatMap.mpr
      ⟨_,List.get_mem _ p.2,eventual k (by omega)⟩⟩
  | child =>
    obtain ⟨w,⟨m,hit⟩,rfl⟩ := (CallConversion.child_run T _ p _).mp good
    obtain ⟨i,left⟩ := (cover _).complete _ p.before
    obtain ⟨j,right⟩ := (cover _).complete _ p.after
    refine ⟨max (max i j) m + 1, ?_⟩
    rintro (_|k) le
    · omega
    simp only [levelWith,entries,advance,child]
    exact List.mem_flatMap.mpr ⟨_,left k (by omega),List.mem_flatMap.mpr
      ⟨_,hit k (by omega),List.mem_map.mpr ⟨_,right k (by omega),rfl⟩⟩⟩
  | read =>
    change p.response = v at good
    subst v
    cases p with
    | supply current names known selected =>
      obtain ⟨proposal, entered⟩ := selected
      refine ⟨Encodable.encode proposal + 1, ?_⟩
      rintro (_|k) le
      · omega
      exact List.mem_map.mpr ⟨known, List.mem_eraseDups.mpr (List.mem_filterMap.mpr
        ⟨proposal, List.mem_append.mpr (.inr (covered proposal (by omega))), entered⟩), rfl⟩
    | fresh current x term result checked =>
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

include cover in
theorem sound (n : Nat) (q : RequestAt) (v : Response) (seen : v ∈ level image present n q) :
    (calls T image).leastModel q v := sound_at cover image [] n q v seen

include cover in
theorem complete :
    (calls T image).leastModel ≤ Eventually (level image present) := complete_at cover image []

#print axioms sound
#print axioms complete

/- Candidate terms affect the first successful level only. In both
directions the rule occurrences and child witnesses are unchanged. -/
include cover in
theorem answers_with (hints : List Pattern) (q : RequestAt) :
    Enumerates (fun n => levelWith image present hints n q)
      (CallFirings.Returns (CallConversion.compile T image) q) := by
  have transfer (v : Response) : CallFirings.Returns (CallConversion.compile T image) q v ↔
      (calls T image).leastModel q v := by
    rw [CallConversion.compile, CallFirings.Entry.returns_iff, ← Hosting.Premises.CallReturn.Program.leastModel_iff_derivable]
    rfl
  exact ⟨fun n v h => (transfer v).mpr (sound_at cover image hints n q v h),
    fun v ok => complete_at cover image hints _ _ ((transfer v).mp ok)⟩

def unchanged : Supply := fun _ p => [p]

theorem unchanged_exact (x : Pattern) :
    Enumerates (fun n => unchanged n x) ((⊥ : Setoid Pattern).r x) := by
  constructor
  · intro _ y h
    exact (List.mem_singleton.mp h).symm
  · intro y h
    change x = y at h
    exact ⟨0, fun _ _ => List.mem_singleton.mpr h.symm⟩

/-- The answers obtained by executing the compiled vector are exactly
the witnesses the independently defined source checker accepts. -/
theorem discover_iff_checked (mode : Inputs) (env : Engine.RelationEnv) (lang : LanguageDef.Source)
    (hints : List Pattern) (s t : Pattern) (w : Witness) :
    (∃ n, answer (w,t) ∈ levelWith (ScopedPremiseCorrespondence.RequestInputs.translate mode env lang)
        unchanged hints n (.inl s)) ↔
      mode.checkStep env lang s w = some t := by
  have fair := answers_with unchanged_exact (ScopedPremiseCorrespondence.RequestInputs.translate mode env lang)
    hints (.inl s)
  rw [← CallConversion.returns_iff_checked]
  constructor
  · rintro ⟨n, found⟩
    exact fair.sound n _ found
  · intro h
    obtain ⟨n, eventual⟩ := fair.complete _ h
    exact ⟨n, eventual n le_rfl⟩

#print axioms discover_iff_checked

/-- Keep exactly the object answers of a root request. -/
def endpointsWith (present : Supply) (hints : List Pattern) (depth : Nat) (s : Pattern) : List Pattern :=
  (levelWith image present hints depth (.inl s)).filterMap fun
    | .inl (.reduced (_,t)) => some t
    | _ => none

include cover in
theorem returns (q : RequestAt) :
    Enumerates (fun n => level image present n q)
      (CallFirings.Returns (CallConversion.compile T image) q) := by
  exact answers_with cover image [] q

include cover in
theorem endpointsWith_enumerate (hints : List Pattern) (s : Pattern) :
    Enumerates (fun n => endpointsWith image present hints n s)
      (fun t => ∃ w, CallFirings.Returns (CallConversion.compile T image) (.inl s) (answer (w,t))) := by
  constructor
  · intro n t member
    obtain ⟨v,seen,eq⟩ := List.mem_filterMap.mp member
    rcases v with (⟨⟨w,v⟩⟩ | ⟨ts,bs⟩) | bs <;> cases eq
    exact ⟨w,(answers_with cover image hints _).sound _ _ seen⟩
  · rintro t ⟨w,valid⟩
    obtain ⟨n,eventual⟩ := (answers_with cover image hints _).complete _ valid
    exact ⟨n,fun b hb => List.mem_filterMap.mpr ⟨_,eventual b hb,rfl⟩⟩

def endpoints (present : Supply) := endpointsWith image present []

include cover in
theorem endpoints_enumerate (s : Pattern) :
    Enumerates (fun n => endpoints image present n s)
      (fun t => ∃ w, CallFirings.Returns (CallConversion.compile T image) (.inl s) (answer (w,t))) :=
  endpointsWith_enumerate cover image [] s

/-- Literal presentation requires no change of representatives. -/
def literal (image : Image size) (depth : Nat) (s : Pattern) : List Pattern :=
  (enumerate image depth (.inl (.step s))).filterMap fun
    | .inl (.reduced (_,t)) => some t
    | _ => none

theorem literal_enumerate (env : Engine.RelationEnv) (lang : LanguageDef.Source) (s : Pattern) :
    Enumerates (fun n => literal (translate env lang) n s) (Fixed.Step env lang s) := by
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

/-- A supply of representatives for the declared least congruence.
It may expose them at any finite depths, in any order. -/
def Edges (s : Stage) (moves : Supply) : Prop :=
  ∀ x, Enumerates (fun n => moves n x) ((equivalentSetoid s.provider s.language).r x)

def rootsWith (s : Stage) (moves : Supply) (hints : List Pattern) : Supply :=
  match s.reading with
  | .presentation => endpointsWith s.compile.image unchanged hints
  | .equational => endpointsWith s.compile.image moves hints

def roots (s : Stage) (moves : Supply) := rootsWith s moves []

def next (s : Stage) (moves : Supply) (n : Nat) (x : Pattern) : List Pattern :=
  roots s moves n x ++ moves n x

def paths (s : Stage) (moves : Supply) := boundedEndpoints (next s moves)

def test (s : Stage) (moves : Supply) (x y : Pattern) (n : Nat) : Bool :=
  decide (y ∈ paths s moves n x)

variable {s : Stage} {moves : Supply}

theorem rootsWith_enumerate (e : Edges s moves) (hints : List Pattern) (x : Pattern) :
    Enumerates (fun n => rootsWith s moves hints n x) (StepWith s.policy s.provider s.language x) := by
  rcases s with ⟨lang,env,mode⟩
  let image := ScopedPremiseCorrespondence.RequestInputs.translate .schematic env lang
  cases mode with
  | presentation =>
    have hits := endpointsWith_enumerate unchanged_exact image hints x
    have eq (y : Pattern) :
        (∃ w, CallFirings.Returns (CallConversion.compile ⊥ image) (.inl x) (answer (w,y))) ↔
          StepWith .presentation env lang x y :=
      (exists_congr fun w => CallConversion.returns_iff_checked env lang .schematic x y w).trans
        (step_iff_exists_check env lang).symm
    exact ⟨fun n y h => (eq y).mp (hits.sound n y h), fun y h => hits.complete y ((eq y).mpr h)⟩
  | equational =>
    have hits := endpointsWith_enumerate (T := equivalentSetoid env lang) (present := moves) e image hints x
    have eq := CallConversion.returns_iff_step_at (equivalentSetoid env lang) env lang .schematic x
    exact ⟨fun n y h => (eq y).mp (hits.sound n y h), fun y h => hits.complete y ((eq y).mpr h)⟩

theorem roots_enumerate (e : Edges s moves) (x : Pattern) :
    Enumerates (fun n => roots s moves n x) (StepWith s.policy s.provider s.language x) :=
  rootsWith_enumerate e [] x

theorem paths_enumerate (e : Edges s moves) (x : Pattern) :
    Enumerates (fun n => paths s moves n x) (s.source.closure.Step x) := by
  let R := fun a b => StepWith s.policy s.provider s.language a b ∨ Equivalent s.provider s.language a b
  have one (a : Pattern) : Enumerates (fun n => next s moves n a) (R a) := by
    constructor
    · intro b t hit
      exact (List.mem_append.mp hit).imp ((roots_enumerate e a).sound b t) ((e a).sound b t)
    · rintro b (rw | eq)
      · obtain ⟨n,h⟩ := (roots_enumerate e a).complete b rw
        exact ⟨n,fun k le => List.mem_append.mpr (.inl (h k le))⟩
      · obtain ⟨n,h⟩ := (e a).complete b eq
        exact ⟨n,fun k le => List.mem_append.mpr (.inr (h k le))⟩
  have reach := Control.FairOccurrenceEnumeration.endpoints_enumerate (next := next s moves) (step := R) one x
  have eq (y : Pattern) := ScopedContexts.paths_iff s.provider s.language s.reading
    (R := R) (fun _ _ => Iff.rfl) x y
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
