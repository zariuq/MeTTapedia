module

public import Mettapedia.GSLT.Control.LocalStrategyOccurrences
public import Mettapedia.GSLT.Control.StagedOccurrenceMenus
public import Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.RootMenuFrontier

/-! # The history policy of the addressed word observer

The edges retain the digit of a source choice. Distinct slots therefore
give distinct paths even when they contract to the same term. A source
frontier supplies permission to publish a return below its remaining
address. The staged policy can enumerate those histories in its own
order. The ordered observer reads their keys at the certified cut.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.History

open Control.LocalStrategy (Language Config eventAt)
open Control.LocalStrategy.Occurrences (Path next value Returns Snapshot Rank rank)
open HistoryResolver (Discovery Menu Policy)
open RootMenuFrontier (MenuPrefix)

variable {T M F E : Type} {root : M}

structure Vertex (l : Language T M F E) (root : M) where
  config : Config T M F E root

instance {l : Language T M F E} : Quiver (Vertex l root) where
  Hom src dst := {slot : Option Nat // (slot,dst.config) ∈ next l src.config}

variable {l : Language T M F E}

def menu : Menu (Vertex l root) := fun src =>
  (next l src.config).attach.map fun ⟨(slot,dst),present⟩ =>
    ⟨⟨dst⟩,⟨slot,present⟩⟩

theorem mem_menu (src : Vertex l root) (edge : Σ dst, src ⟶ dst) :
    edge ∈ menu src := by
  obtain ⟨⟨dst⟩,slot,present⟩ := edge
  exact List.mem_map.mpr ⟨⟨(slot,dst),present⟩,List.mem_attach ..,rfl⟩

/-- A checked menu prefix feeds the staged policy exactly its ready
edges. A witness of future nonemptiness alone does not offer an edge. -/
def available (src : Vertex l root) (prefix_ : MenuPrefix (next l src.config)) :
    List (Σ dst, src ⟶ dst) :=
  prefix_.ready.attach.map fun ⟨(slot,dst),present⟩ =>
    ⟨⟨dst⟩,⟨slot,by
      rw [← prefix_.split]
      exact List.mem_append_left _ present⟩⟩

theorem available_exact (src : Vertex l root) (prefix_ : MenuPrefix (next l src.config))
    (edge : Σ dst, src ⟶ dst) :
    edge ∈ available src prefix_ ↔ (edge.2.val,edge.1.config) ∈ prefix_.ready := by
  obtain ⟨⟨dst⟩,slot,present⟩ := edge
  constructor
  · intro found
    obtain ⟨⟨⟨otherSlot,other⟩,member⟩,_,same⟩ := List.mem_map.mp found
    have key := congrArg (fun (edge : Σ dst, src ⟶ dst) => (edge.2.val,edge.1.config)) same
    exact key ▸ member
  · intro found
    exact List.mem_map.mpr ⟨⟨(slot,dst),found⟩,List.mem_attach ..,rfl⟩

def address {start : Vertex l root} : {stop : Vertex l root} → Quiver.Path start stop → List Nat
  | _, .nil => []
  | _, .cons earlier edge => address earlier ++ edge.val.toList

def trace {start : Vertex l root} : {stop : Vertex l root} → Quiver.Path start stop → List E
  | _, .nil => []
  | _, @Quiver.Path.cons _ _ _ middle _ earlier _ => trace earlier ++ eventAt middle.config

theorem address_comp {start middle stop : Vertex l root} (first : Quiver.Path start middle)
    (last : Quiver.Path middle stop) : address (first.comp last) = address first ++ address last := by
  induction last with
  | nil => simp [address,Quiver.Path.comp]
  | cons _ edge ih => simp [address,Quiver.Path.comp_cons,ih,List.append_assoc]

theorem trace_comp {start middle stop : Vertex l root} (first : Quiver.Path start middle)
    (last : Quiver.Path middle stop) : trace (first.comp last) = trace first ++ trace last := by
  induction last with
  | nil => simp [trace,Quiver.Path.comp]
  | cons _ edge ih => simp [trace,Quiver.Path.comp_cons,ih,List.append_assoc]

/-- Every typed history gives an addressed source path, with the same
occurrences and ordered events. -/
theorem path_of_history {start stop : Vertex l root} (history : Quiver.Path start stop) :
    Path l root start.config (address history) (trace history) stop.config := by
  induction history with
  | nil => exact .nil
  | cons earlier edge ih =>
    exact ih.append (by simpa only [List.append_nil] using Path.cons edge.property .nil)

theorem history_of_path {src dst : Config T M F E root} {key : List Nat} {events : List E}
    (path : Path l root src key events dst) :
    ∃ history : Quiver.Path (⟨src⟩ : Vertex l root) ⟨dst⟩, address history = key ∧ trace history = events := by
  induction path with
  | nil => exact ⟨.nil,rfl,rfl⟩
  | @cons src middle dst tag tail events step path ih =>
    obtain ⟨rest,key,observed⟩ := ih
    let edge : (⟨src⟩ : Vertex l root) ⟶ ⟨middle⟩ := ⟨tag,step⟩
    refine ⟨edge.toPath.comp rest,?_⟩
    simp [address_comp,trace_comp,address,trace,Quiver.Hom.toPath,edge,key,observed]

abbrev Reply (T E : Type) := List Nat × List E × T

/-- Permission follows each actual source edge. Publication depends on
the history's ordered address and terminal source value. -/
def atCut (start : Vertex l root) (cut : WithTop Rank) : Policy start (Reply T E) where
  permit := fun {src dst} _ edge => (edge.val,dst.config) ∈ next l src.config
  publish := fun {stop} h reply =>
    reply.1 = address h ∧ reply.2.1 = trace h ∧ value stop.config = some reply.2.2 ∧
      (rank (address h) : WithTop Rank) < cut

theorem allEdgesLive {start stop : Vertex l root} (cut : WithTop Rank) (history : Quiver.Path start stop) :
    (atCut start cut).Live history := by
  induction history with
  | nil => trivial
  | cons _ edge ih => exact ⟨ih,edge.property⟩

theorem reports_at_cut {start : Vertex l root} (cut : WithTop Rank)
    {key : List Nat} {events : List E} {answer : T} :
    (∃ h : Quiver.Path start ⟨.search (.ret answer .nil)⟩,
      (atCut start cut).Reports h (key,events,answer)) ↔
      Path l root start.config key events (.search (.ret answer .nil)) ∧ (rank key : WithTop Rank) < cut := by
  constructor
  · rintro ⟨h,_,rfl,rfl,_,before⟩
    exact ⟨path_of_history h,before⟩
  · rintro ⟨path,before⟩
    obtain ⟨h,read,traceRead⟩ := history_of_path path
    exact ⟨h,allEdgesLive cut h,read.symm,traceRead.symm,rfl,read.symm ▸ before⟩

/-- A source frontier certifies exactly the addresses whose typed return
can be reported by the same cut policy. -/
theorem snapshot_reports {start : Vertex l root} (snapshot : Snapshot l start.config) (key : List Nat) :
    rank key ∈ snapshot.frontier.publish snapshot.bound ↔
      ∃ (events : List E) (answer : T) (h : Quiver.Path start ⟨.search (.ret answer .nil)⟩),
        (atCut start snapshot.bound).Reports h (key,events,answer) := by
  rw [snapshot.publish_exact]
  constructor
  · rintro ⟨⟨events,stop,answer,path,returned⟩,before⟩
    rw [Control.LocalStrategy.Occurrences.value_eq_return returned] at path
    exact ⟨events,answer,(reports_at_cut _).mpr ⟨path,before⟩⟩
  · rintro ⟨events,answer,h,reported⟩
    obtain ⟨path,before⟩ := (reports_at_cut _).mp ⟨h,reported⟩
    exact ⟨⟨events,_,answer,path,rfl⟩,before⟩

/-- The staged history interpreter can use successive certified cuts of
the ordered observer as its publication evidence. Its depth allowance
counts typed transitions, while the cut counts guest choices. -/
def staged (start : Vertex l root) (cut : Nat → WithTop Rank) (advance : Monotone cut) :
    Discovery start (Reply T E) where
  menu _ := menu
  permit := fun _ {_src _dst} _ _ => true
  publish n q :=
    if (rank (address q.2) : WithTop Rank) < cut n
    then ((value q.1.config).map (fun answer => (address q.2,trace q.2,answer))).toList
    else []
  menu_mono := by intro i j vertex later edge found; exact found
  permit_mono := by intro i j src dst h e later allowed; exact allowed
  publish_mono := by
    intro i j q larger output found
    by_cases earlier : (rank (address q.2) : WithTop Rank) < cut i
    · simpa only [ite_eq_left earlier,ite_eq_left (earlier.trans_le (advance larger))] using found
    · simp [earlier] at found

theorem staged_policy_at (start : Vertex l root) (cut : Nat → WithTop Rank) (advance : Monotone cut)
    {stop : Vertex l root} (history : Quiver.Path start stop) (n : Nat) (reply : Reply T E) :
    ((staged start cut advance).policyAt n).Reports history reply ↔ (atCut start (cut n)).Reports history reply := by
  have live : ((staged start cut advance).policyAt n).Live history := by
    induction history with
    | nil => trivial
    | cons _ edge ih => exact ⟨ih,mem_menu _ ⟨_,edge⟩,rfl⟩
  simp only [Policy.Reports,live,allEdgesLive,true_and]
  obtain ⟨key,events,answer⟩ := reply
  simp only [atCut,Discovery.policyAt,staged]
  split
  · rename_i below
    cases returned : value stop.config <;> simp [below,eq_comm]
  · rename_i above
    simp [above]

/-- Every checked return below a certified cut appears eventually in the
staged interpreter, with its typed path and events. -/
theorem staged_reports_eventually {start : Vertex l root} (cut : Nat → WithTop Rank) (advance : Monotone cut)
    {stop : Vertex l root} (history : Quiver.Path start stop) (reply : Reply T E) :
    (∃ n, (atCut start (cut n)).Reports history reply) ↔
      ∃ n, ∀ k ≥ n, (⟨stop,history⟩,reply) ∈ (staged start cut advance).reportsAt k := by
  rw [← (staged start cut advance).reports_iff_eventually]
  constructor
  · rintro ⟨n,reported⟩
    obtain ⟨live,publication⟩ := (staged_policy_at _ _ _ history n reply).mpr reported
    exact ⟨((staged start cut advance).live_iff history).mpr ⟨n,live⟩,n,publication⟩
  · rintro ⟨live,n,publication⟩
    obtain ⟨i,reached⟩ := ((staged start cut advance).live_iff history).mp live
    exact ⟨max i n,(staged_policy_at _ _ _ history _ reply).mp
      ⟨(staged start cut advance).liveAt_mono (Nat.le_max_left ..) reached,
        (staged start cut advance).publish_mono ⟨stop,history⟩ (Nat.le_max_right ..) publication⟩⟩

theorem snapshot_cuts_mono {start : Vertex l root} (snapshot : Snapshot l start.config) :
    Monotone (fun stage => (snapshot.advanceBy stage).bound) := by
  intro i j le
  obtain ⟨later,rfl⟩ := Nat.exists_eq_add_of_le le
  change (snapshot.advanceBy i).bound ≤ (snapshot.advanceBy (i + later)).bound
  rw [Snapshot.advanceBy_add]
  exact (snapshot.advanceBy i).advanceBy_bound later

/-- The source ordered driver's eventual publications are exactly the
addressed returns of the history interpreter supplied with its bounds. -/
theorem snapshot_staged_reports {start : Vertex l root} (snapshot : Snapshot l start.config) (key : List Nat) :
    (∃ rounds, rank key ∈ (snapshot.advanceBy rounds).frontier.publish (snapshot.advanceBy rounds).bound) ↔
      ∃ (events : List E) (answer : T) (h : Quiver.Path start ⟨.search (.ret answer .nil)⟩),
        ∃ n, ∀ k ≥ n, (⟨_,h⟩,(key,events,answer)) ∈
          (staged start (fun stage => (snapshot.advanceBy stage).bound) (snapshot_cuts_mono snapshot)).reportsAt k := by
  constructor
  · rintro ⟨rounds,ready⟩
    obtain ⟨events,answer,h,reported⟩ := (snapshot_reports (snapshot.advanceBy rounds) key).mp ready
    exact ⟨events,answer,h,(staged_reports_eventually _ _ _ _).mp ⟨rounds,reported⟩⟩
  · rintro ⟨events,answer,h,served⟩
    obtain ⟨rounds,reported⟩ := (staged_reports_eventually _ _ _ _).mpr served
    exact ⟨rounds,(snapshot_reports (snapshot.advanceBy rounds) key).mpr ⟨events,answer,h,reported⟩⟩

end Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.History
