module

public import Mettapedia.GSLT.Compilation.Correctness.VisitTransport
public import Mettapedia.GSLT.Core.FilteredEventLocalization
public import Mettapedia.GSLT.Core.OperationalColimitExecutions

/-!
# Histories of typed contextual contractions

Two contractions compose when the entire typed output of the first
agrees with the input of the second. The free context, binder telescope
and sort are part of this comparison. Each event retains its address,
openings, proof and ordered choices of formations.

The state space includes well-formed terms with no incident step.
Changing presentations can identify events. A history still records
every use of each event, in order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Typed.Event

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType)
open Mettapedia.GSLT.Core.InteractionComposition (EventPath)
open Mettapedia.GSLT.Core.InteractionEvent (InteractionPresentation)
open IndexedOperational (OperationalTheory OperationalTranslation EventSpan)
open IndexedOperational.OperationalColimits (inject inject_along transport realization term_from_stage
  inject_eq_iff_eventually_equal)
open ProofRelevant (ExactTranslation)

abbrev Point (A : System) := {s : State //
  HasType A.stage.definition s.free s.ambient s.term s.sort}

variable {A B : System}

def sendPoint (f : A ⟶ B) (x : Point A) : Point B :=
  ⟨x.val.act f,f.symbols.presentation.terms.typed x.property⟩

def ends (p : Event A) (ok : p.formed) : Point A × Point A :=
  let j := p.question
  (⟨⟨j.free,j.ambient,j.input,p.start⟩,ok.1⟩,⟨⟨j.free,j.ambient,j.output,p.finish⟩,ok.2⟩)

section Graph

variable (F : System ⥤ Type) (sides : ∀ A, F.obj A → Point A × Point A)
  (along : ∀ {A B : System} (f : A ⟶ B) p,
    sides B (F.map f p) = Prod.map (sendPoint f) (sendPoint f) (sides A p))

def graph : System ⥤ OperationalTheory where
  obj A := ⟨equalityGSLT (Point A) (fun x y => ∃ p, sides A p = (x,y))⟩
  map f :=
    { mapTerm := sendPoint f
      mapEquiv := fun h => congrArg (sendPoint f) h
      mapStep := by
        rintro x y ⟨p,h⟩
        exact ⟨F.map f p,(along f p).trans (congrArg (Prod.map (sendPoint f) (sendPoint f)) h)⟩ }
  map_id A := OperationalTranslation.ext (funext fun x => Subtype.ext (State.identity A x.val))
  map_comp f g := OperationalTranslation.ext (funext fun x => Subtype.ext (State.comp f g x.val))

def span : EventSpan (graph F sides along) where
  events := F
  endpoints := sides
  natural := along
  covers _ _ _ := Iff.rfl

end Graph

def sourceGraph := graph declared (fun _ p => p.val.ends p.property.1) (fun _ _ => rfl)
def programGraph := graph emitted (fun _ p => p.val.ends p.property.1) (fun _ _ => rfl)

def sourceSpan : EventSpan sourceGraph :=
  span declared (fun _ p => p.val.ends p.property.1) (fun _ _ => rfl)

def programSpan : EventSpan programGraph :=
  span emitted (fun _ p => p.val.ends p.property.1) (fun _ _ => rfl)

def operationalComparison : sourceGraph ≅ programGraph :=
  NatIso.ofComponents (fun A =>
    { hom :=
        { mapTerm := id
          mapEquiv := id
          mapStep := fun ⟨p,h⟩ => ⟨compilation.hom.app A p,h⟩ }
      inv :=
        { mapTerm := id
          mapEquiv := id
          mapStep := fun ⟨p,h⟩ => ⟨compilation.inv.app A p,h⟩ }
      hom_inv_id := OperationalTranslation.ext rfl
      inv_hom_id := OperationalTranslation.ext rfl }) (fun _ => OperationalTranslation.ext rfl)

noncomputable section

def operationalInd : IndDiagram.lift sourceGraph ≅ IndDiagram.lift programGraph :=
  IndDiagram.liftFunctor.mapIso operationalComparison

variable (X : IndDiagram System)

def statesIso :=
  IndDiagram.realizeIso (realization sourceGraph) (realization programGraph) operationalComparison X

theorem states_at (i : X.I) (x : Point (X.F.obj i)) :
    (statesIso X).hom.mapTerm (inject (X.F ⋙ sourceGraph) i x) =
      inject (X.F ⋙ programGraph) i x :=
  congrArg (fun r : sourceGraph.obj (X.F.obj i) ⟶ (realization programGraph X).cocone.pt =>
    r.mapTerm x)
    (IndDiagram.ι_realize (realization sourceGraph) (realization programGraph)
      operationalComparison.hom X i)

theorem compare_ends (e : Stated X) :
    programSpan.boundary X (compare X e) =
      Prod.map (statesIso X).hom.mapTerm (statesIso X).hom.mapTerm (sourceSpan.boundary X e) := by
  obtain ⟨i,p,rfl⟩ := sourceSpan.representative X e
  have here : compare X (sourceSpan.atStage X i p) =
      programSpan.atStage X i (compilation.hom.app _ p) := compare_at X i p
  erw [here,programSpan.boundary_at,sourceSpan.boundary_at]
  exact Prod.ext (states_at X i _).symm (states_at X i _).symm

def realizedComparison : ExactTranslation (sourceSpan.realized X) (programSpan.realized X) :=
  sourceSpan.compare programSpan (statesIso X) (compare X) (compare_ends X)

/-- Occurrences determine their intermediate endpoints, including their sorts. -/
theorem determined {D : System ⥤ OperationalTheory} (S : EventSpan D)
    {x y} (p q : S.History X x y) (same : p.sites _ = q.sites _) : p = q := by
  induction p with
  | nil => cases q with
    | nil => rfl
    | cons => cases same
  | @cons a b c e h p ih =>
    cases q with
    | nil => cases same
    | @cons _ d _ g k q =>
      obtain ⟨rfl,tail⟩ := List.cons.inj same
      have mid : b = d := congrArg Prod.snd (h.down.symm.trans k.down)
      subst d
      rw [ih q tail]
      cases h
      cases k
      rfl

abbrev Original := (sourceSpan.realized X).theory.Term
abbrev Compiled := (programSpan.realized X).theory.Term

def compileHistory {x y : Original X} (p : sourceSpan.History X x y) :
    programSpan.History X ((statesIso X).hom.mapTerm x) ((statesIso X).hom.mapTerm y) :=
  EventPath.map (sourceSpan.occurrences X) (programSpan.occurrences X)
    (statesIso X).hom.mapTerm (compare X) (fun h => ⟨by erw [compare_ends,h.down];rfl⟩) p

theorem compiled_sites {x y : Original X} (p : sourceSpan.History X x y) :
    (compileHistory X p).sites _ = (p.sites _).map (compare X) :=
  EventPath.sites_map ..

theorem compiled_append {x y z : Original X} (p : sourceSpan.History X x y)
    (q : sourceSpan.History X y z) :
    compileHistory X (p.append _ q) = (compileHistory X p).append _ (compileHistory X q) :=
  EventPath.map_append ..

theorem before_after (x : Original X) :
    (statesIso X).inv.mapTerm ((statesIso X).hom.mapTerm x) = x :=
  congrArg (fun r : OperationalTranslation (sourceSpan.realized X).theory
    (sourceSpan.realized X).theory => r.mapTerm x)
    (statesIso X).hom_inv_id

theorem read_back (e : Checked X) :
    sourceSpan.boundary X ((compare X).symm e) =
      Prod.map (statesIso X).inv.mapTerm (statesIso X).inv.mapTerm (programSpan.boundary X e) := by
  obtain ⟨p,rfl⟩ := (compare X).surjective e
  erw [Equiv.symm_apply_apply,compare_ends]
  exact Prod.ext (before_after X _).symm (before_after X _).symm

theorem original_sites {x y : Compiled X} (p : programSpan.History X x y) :
    ∃ q : sourceSpan.History X ((statesIso X).inv.mapTerm x) ((statesIso X).inv.mapTerm y),
      (q.sites _).map (compare X) = p.sites _ := by
  let back := EventPath.map (programSpan.occurrences X) (sourceSpan.occurrences X)
    (statesIso X).inv.mapTerm (compare X).symm (fun h => ⟨by erw [read_back,h.down];rfl⟩) p
  refine ⟨back,?_⟩
  unfold back
  erw [EventPath.sites_map,List.map_map]
  exact (List.map_congr_left (fun e _ => (compare X).apply_symm_apply e)).trans (List.map_id _)

def histories (x y : Original X) :
    sourceSpan.History X x y ≃
      programSpan.History X ((statesIso X).hom.mapTerm x) ((statesIso X).hom.mapTerm y) :=
  Equiv.ofBijective (compileHistory X) (by
    constructor
    · intro p q eq
      have same := congrArg (EventPath.sites _) eq
      erw [compiled_sites,compiled_sites] at same
      exact determined X sourceSpan p q (List.map_injective_iff.mpr (compare X).injective same)
    · intro p
      have back := original_sites X p
      erw [before_after,before_after] at back
      obtain ⟨q,eq⟩ := back
      exact ⟨q,determined X programSpan _ _ ((compiled_sites X q).trans eq)⟩)

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Address)

/-- Every visit is reindexed at the position specified by the arrow,
including multiple visits of the same declaration within one proof. -/
theorem positions (f : A ⟶ B) (p : emitted.obj A) :
    ((active (emitted.map f p)).sites.map (·.position)) =
      (active p).sites.map (fun t => f.symbols.presentation.rules.index t.position) := by
  obtain ⟨u,v,hu,hv,kept,pairs⟩ :=
    (f.symbols.sends_iff _ _).mp (f.legal p.val.focus.proof.sites)
  change ((f.select p.val.focus.proof.sites).val.map (·.position)) =
    p.val.focus.proof.sites.val.map (fun t => f.symbols.presentation.rules.index t.position)
  rw [← hu,← hv,List.map_map,List.map_map]
  clear hu hv kept
  induction pairs with
  | nil => rfl
  | cons first _ ih =>
    rw [List.map_cons,List.map_cons,ih]
    exact congrArg (· :: _) first.1

def location : programSpan.Observation (Address × List (List String) × Nat) where
  measure _ p := (p.val.place,p.val.focus.openings,(active p).sites.length)
  carries f p := by
    have same := congrArg List.length (positions f p)
    rw [List.length_map,List.length_map] at same
    exact congrArg (fun n => (p.val.place,p.val.focus.openings,n)) same

variable {X} {Y : IndDiagram System}

theorem history_sites (f : X.value ⟶ Y.value) {x y : Compiled X}
    (p : programSpan.History X x y) :
    (programSpan.carryPath f p).sites _ = (p.sites _).map (move f) :=
  programSpan.sites_carryPath f p

theorem chronological (f : X.value ⟶ Y.value) {x y : Compiled X}
    (p : programSpan.History X x y) :
    location.sequence Y (programSpan.carryPath f p) = location.sequence X p :=
  location.chronological f p

theorem natural_sites (f : X.value ⟶ Y.value) {x y : Original X}
    (p : sourceSpan.History X x y) :
    (compileHistory Y (sourceSpan.carryPath f p)).sites _ =
      (programSpan.carryPath f (compileHistory X p)).sites _ := by
  erw [compiled_sites,history_sites,sourceSpan.sites_carryPath,compiled_sites,List.map_map,List.map_map]
  exact List.map_congr_left (fun e _ => natural f e)

theorem natural_point (f : X.value ⟶ Y.value) (x : Original X) :
    (statesIso Y).hom.mapTerm ((transport sourceGraph f).mapTerm x) =
      (transport programGraph f).mapTerm ((statesIso X).hom.mapTerm x) :=
  congrArg (fun r : OperationalTranslation (sourceSpan.realized X).theory
    (programSpan.realized Y).theory => r.mapTerm x)
    (IndDiagram.realize_natural (realization sourceGraph) (realization programGraph)
      operationalComparison.hom f)

theorem natural_history (f : X.value ⟶ Y.value) {x y : Original X}
    (p : sourceSpan.History X x y) :
    HEq (compileHistory Y (sourceSpan.carryPath f p))
      (programSpan.carryPath f (compileHistory X p)) := by
  have align {a b c d : Compiled Y} (q : programSpan.History Y a b)
      (r : programSpan.History Y c d) (first : a = c) (last : b = d)
      (same : q.sites _ = r.sites _) : HEq q r := by
    subst c d
    exact heq_of_eq (determined Y programSpan q r same)
  exact align _ _ (natural_point f x) (natural_point f y) (natural_sites f p)

section Replay

variable (X)

def localEvents (A : System) : InteractionPresentation (programGraph.obj A).theory :=
  programSpan.site A

abbrev Local {A : System} := EventPath (localEvents A)

def mapLocal (f : A ⟶ B) {x y : Point A} (p : Local (A := A) x y) :
    Local (A := B) (sendPoint f x) (sendPoint f y) :=
  programSpan.changeStage f p

theorem mapLocal_sites (f : A ⟶ B) {x y : Point A} (p : Local (A := A) x y) :
    (mapLocal f p).sites _ = (p.sites _).map (emitted.map f) :=
  programSpan.changeStage_sites f p

theorem submitted_along {i j : X.I} (u : i ⟶ j) (e : emitted.obj (X.F.obj i)) :
    submitted X j (emitted.map (X.F.map u) e) = submitted X i e :=
  programSpan.along X u e

theorem local_sites {i j : X.I} (u : i ⟶ j) {x y : Point (X.F.obj i)}
    (p : Local (A := X.F.obj i) x y) :
    ((mapLocal (X.F.map u) p).sites _).map (submitted X j) =
      (p.sites _).map (submitted X i) :=
  programSpan.chronological X u p

def submitHistory (i : X.I) {x y : Point (X.F.obj i)}
    (p : Local (A := X.F.obj i) x y) :
    programSpan.History X (inject (X.F ⋙ programGraph) i x) (inject (X.F ⋙ programGraph) i y) :=
  programSpan.includePath X i p

theorem submit_sites (i : X.I) {x y : Point (X.F.obj i)}
    (p : Local (A := X.F.obj i) x y) :
    (submitHistory X i p).sites _ = (p.sites _).map (submitted X i) :=
  programSpan.includePath_sites X i p

theorem meets_iff (e d : Checked X) :
    (Comparison.terms .finish .start).holds e d ↔
      (programSpan.boundary X e).2 = (programSpan.boundary X d).1 := by
  obtain ⟨i,p,rfl⟩ := programSpan.representative X e
  obtain ⟨j,q,rfl⟩ := programSpan.representative X d
  erw [Comparison.on_representatives,Comparison.atLimit,Types.FilteredColimit.colimit_eq_iff,
    programSpan.boundary_at,programSpan.boundary_at]
  dsimp only [Prod.map]
  rw [inject_eq_iff_eventually_equal]
  refine exists_congr fun k => exists_congr fun _ => exists_congr fun _ => ?_
  exact ⟨fun h => Subtype.ext h,fun h => congrArg (fun t : Point (X.F.obj k) => t.val) h⟩

/-- Localize the exact occurrence sequence, including the empty history.
Joining a head and a tail can require transporting both stages. -/
theorem localize {x y : Compiled X} (p : programSpan.History X x y) :
    ∃ (i : X.I) (a b : Point (X.F.obj i)) (q : Local (A := X.F.obj i) a b),
      inject (X.F ⋙ programGraph) i a = x ∧ inject (X.F ⋙ programGraph) i b = y ∧
      (q.sites _).map (submitted X i) = p.sites _ :=
  programSpan.localize X p

private theorem finiteComparisons : Finite Comparison := by
  let _ : Finite End := Finite.of_surjective (fun b : Bool => if b then End.start else End.finish)
    (by rintro (_|_); exact ⟨true,rfl⟩; exact ⟨false,rfl⟩)
  let pick : Option (Option (End × End)) → Comparison
    | none => .proof
    | some none => .raw
    | some (some p) => .terms p.1 p.2
  apply Finite.of_surjective pick
  rintro (_|_|⟨a,b⟩)
  · exact ⟨none,rfl⟩
  · exact ⟨some none,rfl⟩
  · exact ⟨some (some (a,b)),rfl⟩

/-- Every comparison among the selected visits has settled at this
stage, including comparisons of erased records. The one emitted
program replays them all at every sufficiently large bound. -/
def settled (i : X.I) (events : List (emitted.obj (X.F.obj i))) :=
  (∀ c : Comparison, ∀ p ∈ events, ∀ q ∈ events,
    c.holds (submitted X i p) (submitted X i q) ↔ c.agrees p q) ∧
  ∃ N, ∀ n ≥ N, (X.F.obj i).stage.Offered n (X.F.obj i).stage.result ∧
    ∀ p ∈ events, (active p).verify n

theorem stabilizes (i : X.I) (events : List (emitted.obj (X.F.obj i))) :
    ∃ (j : X.I) (u : i ⟶ j), ∀ k, ∀ v : j ⟶ k,
      settled X k (events.map (emitted.map (X.F.map (u ≫ v)))) := by
  let _ := finiteComparisons
  let tests := Comparison × Fin events.length × Fin events.length
  obtain ⟨j,legs,_,ok⟩ := together X (fun _ : Unit => i)
    (fun _ : Fin events.length => ()) events.get []
    (fun e : tests => e.2.1) (fun e => e.2.2) (fun e => e.1)
  refine ⟨j,legs (),fun k v => ?_⟩
  obtain ⟨compareAll,N,readyAll⟩ := ok k v
  refine ⟨?_,N,fun n ge => ⟨(readyAll n ge).1,?_⟩⟩
  · intro c p hp q hq
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp hp
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp hq
    obtain ⟨r,rfl⟩ := List.mem_iff_get.mp ma
    obtain ⟨s,rfl⟩ := List.mem_iff_get.mp mb
    erw [submitted_along,submitted_along,Comparison.on_representatives]
    exact compareAll (c,r,s)
  · intro p hp
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp hp
    obtain ⟨r,rfl⟩ := List.mem_iff_get.mp ma
    exact (readyAll n ge).2 r

/-- A specified word of occurrences runs between two typed states
precisely when one stage admits that word with all its comparisons
settled. This also accounts for repeated events and empty paths. -/
theorem history_iff (x y : Compiled X) (events : List (Checked X)) :
    (∃ p : programSpan.History X x y, p.sites _ = events) ↔
    ∃ (i : X.I) (a b : Point (X.F.obj i)) (q : Local (A := X.F.obj i) a b),
      inject (X.F ⋙ programGraph) i a = x ∧ inject (X.F ⋙ programGraph) i b = y ∧
      (q.sites _).map (submitted X i) = events ∧
      ∀ j, ∀ u : i ⟶ j, settled X j ((mapLocal (X.F.map u) q).sites _) := by
  constructor
  · rintro ⟨p,rfl⟩
    obtain ⟨i,a,b,q,left,right,exactly⟩ := localize X p
    obtain ⟨j,u,all⟩ := stabilizes X i (q.sites _)
    refine ⟨j,_,_,mapLocal (X.F.map u) q,
      (inject_along (X.F ⋙ programGraph) u a).symm.trans left,
      (inject_along (X.F ⋙ programGraph) u b).symm.trans right,
      (local_sites X u q).trans exactly,fun k v => ?_⟩
    have later := all k v
    erw [mapLocal_sites,mapLocal_sites,List.map_map]
    rw [X.F.map_comp,emitted.map_comp] at later
    exact later
  · rintro ⟨i,a,b,q,rfl,rfl,rfl,_⟩
    exact ⟨submitHistory X i q,submit_sites X i q⟩

end Replay

section Streams

open IndexedOperational.OperationalColimits (StageTerm Execution)
open IndexedOperational.OperationalColimits renaming project → projectState
open ProofRelevant (StepEvidence)

variable (X)

def localEvidence (A : System) : StepEvidence (programGraph.obj A).theory where
  Evidence x y := {p : emitted.obj A // p.val.ends p.property.1 = (x,y)}
  erases_iff _ _ := ⟨fun ⟨p⟩ => ⟨p.val,p.property⟩,fun ⟨p,h⟩ => ⟨⟨p,h⟩⟩⟩

abbrev Run := Execution (X.F ⋙ programGraph) (fun i => localEvidence (X.F.obj i))

def recorded (run : Run X) (n : ℕ) : Checked X :=
  submitted X (run.state (n+1)).1 (run.fire n).val

theorem recorded_ends (run : Run X) (n : ℕ) : programSpan.boundary X (recorded X run n) =
    (projectState (X.F ⋙ programGraph) (run.state n),
     projectState (X.F ⋙ programGraph) (run.state (n+1))) := by
  have atFire : programSpan.endpoints (X.F.obj (run.state (n+1)).1) (run.fire n).val =
      (sendPoint (X.F.map (run.route n)) (run.state n).2,(run.state (n+1)).2) :=
    (run.fire n).property
  erw [recorded,programSpan.boundary_at,atFire]
  exact Prod.ext (inject_along (X.F ⋙ programGraph) (run.route n) (run.state n).2).symm rfl

theorem advance_event (s : StageTerm (X.F ⋙ programGraph)) (p : Checked X)
    (begins : (programSpan.boundary X p).1 = projectState (X.F ⋙ programGraph) s) :
    ∃ (t : StageTerm (X.F ⋙ programGraph)) (u : s.1 ⟶ t.1)
      (e : (localEvidence (X.F.obj t.1)).Evidence (sendPoint (X.F.map u) s.2) t.2),
      submitted X t.1 e.val = p ∧ (programSpan.boundary X p).2 = projectState (X.F ⋙ programGraph) t := by
  obtain ⟨i,r,rfl⟩ := programSpan.representative X p
  rw [programSpan.boundary_at] at begins ⊢
  let d := programSpan.endpoints _ r
  obtain ⟨k,v,u,same⟩ := (inject_eq_iff_eventually_equal (X.F ⋙ programGraph) d.1 s.2).mp begins
  exact ⟨⟨k,sendPoint (X.F.map v) d.2⟩,u,⟨emitted.map (X.F.map v) r,Prod.ext same rfl⟩,
    submitted_along X v r,inject_along (X.F ⋙ programGraph) v d.2⟩

/-- Every chosen occurrence survives in a single advancing execution,
starting with any representative of its initial state. The stages and
the formation bounds can grow along the run. -/
theorem stream_iff (x : StageTerm (X.F ⋙ programGraph)) (events : ℕ → Checked X) :
    ((programSpan.boundary X (events 0)).1 = projectState (X.F ⋙ programGraph) x ∧
      ∀ n, (Comparison.terms .finish .start).holds (events n) (events (n+1))) ↔
    ∃ run : Run X, run.state 0 = x ∧ ∀ n, recorded X run n = events n := by
  constructor
  · rintro ⟨first,chain⟩
    let Fibre (n : ℕ) := {s : StageTerm (X.F ⋙ programGraph) //
      (programSpan.boundary X (events n)).1 = projectState (X.F ⋙ programGraph) s}
    have advance (n : ℕ) (s : Fibre n) :
        ∃ (t : Fibre (n+1)) (u : s.val.1 ⟶ t.val.1)
          (e : (localEvidence (X.F.obj t.val.1)).Evidence (sendPoint (X.F.map u) s.val.2) t.val.2),
          submitted X t.val.1 e.val = events n := by
      obtain ⟨t,u,e,ok,last⟩ := advance_event X s.val (events n) s.property
      exact ⟨⟨t,((meets_iff X _ _).mp (chain n)).symm.trans last⟩,u,e,ok⟩
    choose next link fire valid using advance
    let state : ∀ n, Fibre n := Nat.rec (motive := Fibre) ⟨x,first⟩ next
    exact ⟨⟨fun n => (state n).val,fun n => link n (state n),fun n => fire n (state n)⟩,
      rfl,fun n => valid n (state n)⟩
  · rintro ⟨run,rfl,seen⟩
    rw [← funext seen]
    refine ⟨congrArg Prod.fst (recorded_ends X run 0),fun n => (meets_iff X _ _).mpr ?_⟩
    rw [recorded_ends,recorded_ends]

variable {X}

/-- Every receiving representative of the initial state supports one
advancing run with exactly the transported event at each index. -/
theorem transport_stream (f : X.value ⟶ Y.value) (run : Run X) (s : StageTerm (Y.F ⋙ programGraph))
    (start : projectState (Y.F ⋙ programGraph) s =
      (transport programGraph f).mapTerm (projectState (X.F ⋙ programGraph) (run.state 0))) :
    ∃ target : Run Y, target.state 0 = s ∧ ∀ n,
      recorded Y target n = move f (recorded X run n) ∧
      projectState (Y.F ⋙ programGraph) (target.state n) =
        (transport programGraph f).mapTerm (projectState (X.F ⋙ programGraph) (run.state n)) := by
  let events := fun n => move f (recorded X run n)
  let states := fun n =>
    (transport programGraph f).mapTerm (projectState (X.F ⋙ programGraph) (run.state n))
  have ends (n : ℕ) : programSpan.boundary Y (events n) = (states n,states (n+1)) := by
    unfold events
    erw [programSpan.boundary_carry,recorded_ends]
    rfl
  have meets (n : ℕ) : (Comparison.terms .finish .start).holds (events n) (events (n+1)) := by
    rw [meets_iff,ends,ends]
  obtain ⟨target,first,seen⟩ :=
    (stream_iff Y s events).mp ⟨(congrArg Prod.fst (ends 0)).trans start.symm,meets⟩
  refine ⟨target,first,fun n => ⟨seen n,?_⟩⟩
  have here := recorded_ends Y target n
  rw [seen] at here
  exact congrArg Prod.fst (here.symm.trans (ends n))

end Streams

#print axioms operationalComparison
#print axioms operationalInd
#print axioms realizedComparison
#print axioms histories
#print axioms positions
#print axioms chronological
#print axioms natural_history
#print axioms meets_iff
#print axioms localize
#print axioms history_iff
#print axioms stream_iff
#print axioms transport_stream

end
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Typed.Event
