module

public import Mettapedia.Machines.IndexedWorklist
import Batteries.Tactic.OpenPrivate
public import Mettapedia.Validation.GSLT.ScopedEvaluation.Queries.Must.Execution
import all Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.Progress

/-! # Bounded discovery of native call graphs

The seed table supplies the first key. Complete each requested link table
on the same clock, then append its newly discovered keys. A finite cover
of the wire keys bounds the number of menu tables, even when they form
cycles. Each table uses the existing bounded activation construction.
-/
@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Must.Progress

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Control.LocalStrategy (Language inspect)
open Control.LocalStrategy.Must (Call Needs)
open PrivateCalls.Queries.Must.Certificate (Graph GraphRow)
open PrivateCalls.Schedule
open PrivateCalls.Schedule.Progress
open Relation (ReflTransGen)
open Mettapedia.Machines.IndexedWorklist (extend extend_prefix mem_extend extend_unique prefix_with_next)

/-- A schedule positioned between outer queries, on the same clock
that will charge the next query. -/
structure IdleSchedule (limit : Nat) where
  events : List Event
  state : State
  replayed : replay limit events = .ok state
  idle : state.tables = []
  clear : state.denied = false

def IdleSchedule.work {limit : Nat} (clock : IdleSchedule limit) : Nat := Event.work clock.events

variable {limit : Nat} {A : Type}

/-- A local table plan supplies bounded activations and reads the closed
root in its own result type. Opening and draining use the common clock. -/
structure Prepared (clock : IdleSchedule limit) (caps : Bounds) (reads : Finished → A → Prop) where
  key : Key
  room : 0 < caps.requests
  positive : 0 < caps.activationWork
  admitted : Cursor caps limit clock.work → Prop
  ready : admitted (openAfter caps key room clock.replayed clock.idle clock.clear)
  provide : Provider admitted
  observe : ∀ run : Completion admitted (openAfter caps key room clock.replayed clock.idle clock.clear),
    {result : A // reads run.result result}

structure Delivered (clock : IdleSchedule limit) (caps : Bounds) (reads : Finished → A → Prop) where
  after : IdleSchedule limit
  value : A
  receipt : Finished
  read : reads receipt value
  appended : clock.events <+: after.events
  bounded : after.work ≤ clock.work + caps.work
  present : receipt ∈ after.state.finished
  closed : receipt.closed = true
  outermost : receipt.outermost = true
  atEnd : receipt.endEvent + 1 = after.events.length
  grew : clock.events.length + 2 ≤ after.events.length

def Prepared.deliver {clock : IdleSchedule limit} {caps : Bounds} {reads : Finished → A → Prop}
    (plan : Prepared clock caps reads) (credit : clock.work + caps.work ≤ limit) :
    Delivered clock caps reads := by
  let cursor := openAfter caps plan.key plan.room clock.replayed clock.idle clock.clear
  let done := complete plan.positive credit plan.provide cursor plan.ready
  let answer := plan.observe done
  exact ⟨⟨done.events,done.state,done.replayed,done.closedStack,done.uncut⟩,
    answer.val,done.result,answer.property,
    ⟨[.openTable,.request 0 plan.key] ++ done.suffix,by simp [Completion.events,cursor,openAfter,List.append_assoc]⟩,
    done.work,List.mem_of_head? done.last,done.closed,done.outermost,done.completedAt,
    by simp [Completion.events,cursor,openAfter]⟩

structure MenuReceipt (reads : Pattern → Finished → GraphRow → Prop) where
  row : GraphRow
  table : Finished
  decoded : reads row.key table row
  closed : table.closed = true
  outermost : table.outermost = true

def GraphStep (graph : Graph) (source target : Pattern) : Prop :=
  ∃ row ∈ graph.rows.toList, row.key = source ∧ target ∈ row.links

def recordedStep {reads : Pattern → Finished → GraphRow → Prop}
    (rows : Array (MenuReceipt reads)) (source target : Pattern) : Prop :=
  ∃ receipt ∈ rows.toList, receipt.row.key = source ∧ target ∈ receipt.row.links

structure Frontier (support : Finset Pattern) (origin : Pattern)
    (reads : Pattern → Finished → GraphRow → Prop) (clock : IdleSchedule limit) where
  known : Array Pattern
  visited : Array (MenuReceipt reads)
  starts : origin ∈ known.toList
  unique : known.toList.Nodup
  covered : ∀ key ∈ known.toList, key ∈ support
  reached : ∀ key ∈ known.toList, ReflTransGen (recordedStep visited) origin key
  begins : (visited.toList.map (·.row.key)) <+: known.toList
  discovered : ∀ receipt ∈ visited.toList, ∀ link ∈ receipt.row.links, link ∈ known.toList
  trace : ∀ receipt ∈ visited.toList, receipt.table ∈ clock.state.finished
  beforeClock : ∀ receipt ∈ visited.toList, receipt.table.endEvent < clock.events.length
  ordered : visited.toList.Pairwise (fun left right => left.table.endEvent < right.table.endEvent)

variable {support : Finset Pattern} {start : Pattern} {reads : Pattern → Finished → GraphRow → Prop}
variable {clock : IdleSchedule limit}

def Frontier.enter (inScope : start ∈ support) : Frontier support start reads clock := by
  refine ⟨#[start],#[],by simp,by simp,?_,?_,by simp,by simp,by simp,by simp,.nil⟩
  · intro key found
    obtain rfl : key = start := by simpa using found
    exact inScope
  · intro key found
    obtain rfl : key = start := by simpa using found
    exact .refl

abbrev Menu (support : Finset Pattern) (key : Pattern) :=
  {row : GraphRow // row.key = key ∧ ∀ link ∈ row.links, link ∈ support}

def Frontier.record (frontier : Frontier support start reads clock) {key : Pattern} {caps : Bounds}
    (next : frontier.known[frontier.visited.size]? = some key)
    (received : Delivered clock caps (fun table (menu : Menu support key) => reads key table menu.val)) :
    Frontier support start reads received.after := by
  let menu := received.value.val
  have keyMatch : menu.key = key := received.value.property.1
  let receipt : MenuReceipt reads := ⟨menu,received.receipt,keyMatch.symm ▸ received.read,received.closed,received.outermost⟩
  let known := extend frontier.known menu.links
  have extended : frontier.known.toList <+: known.toList := extend_prefix _ _
  have retained := replay_keeps_finished clock.replayed received.after.replayed received.appended
  have longer := List.IsPrefix.length_le received.appended
  have atEnd := received.atEnd
  refine ⟨known,frontier.visited.push receipt,extended.subset frontier.starts,extend_unique _ _ frontier.unique,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · intro found present
    rcases (mem_extend _ _ _).mp present with existing | discovered
    · exact frontier.covered found existing
    · exact received.value.property.2 found discovered
  · have oldSteps : recordedStep frontier.visited ≤ recordedStep (frontier.visited.push receipt) := by
      intro source target step
      obtain ⟨previous,appear,same,link⟩ := step
      exact ⟨previous,by simp [appear],same,link⟩
    intro target present
    rcases (mem_extend _ _ _).mp present with old | new
    · exact ReflTransGen.mono oldSteps start target (frontier.reached target old)
    · obtain ⟨within,current⟩ := Array.getElem?_eq_some_iff.mp next
      have keyKnown : key ∈ frontier.known.toList := current ▸ Array.getElem_mem_toList within
      exact (ReflTransGen.mono oldSteps start key (frontier.reached key keyKnown)).tail
        ⟨receipt,by simp,keyMatch,new⟩
  · have present : frontier.known[(frontier.visited.toList.map (·.row.key)).length]? = some key := by
      simpa only [List.length_map,Array.length_toList] using next
    have before := prefix_with_next frontier.begins present
    simpa only [Array.toList_push,List.map_append,List.map_cons,List.map_nil,receipt,keyMatch] using before.trans extended
  · intro row present found offered
    rw [Array.toList_push,List.mem_append,List.mem_singleton] at present
    rcases present with old | rfl
    · exact extended.subset (frontier.discovered row old found offered)
    · exact (mem_extend _ _ _).mpr (.inr offered)
  · intro row present
    rw [Array.toList_push,List.mem_append,List.mem_singleton] at present
    rcases present with old | rfl
    · exact retained.subset (frontier.trace row old)
    · exact received.present
  · intro row present
    rw [Array.toList_push,List.mem_append,List.mem_singleton] at present
    rcases present with old | rfl
    · exact Nat.lt_of_lt_of_le (frontier.beforeClock row old) longer
    · exact Nat.lt_of_succ_le (Nat.le_of_eq atEnd)
  · rw [Array.toList_push,List.pairwise_append]
    refine ⟨frontier.ordered,by simp,?_⟩
    intro old earlier last singleton
    obtain rfl : last = receipt := List.mem_singleton.mp singleton
    have opened : clock.events.length ≤ receipt.table.endEvent := by
      change clock.events.length ≤ received.receipt.endEvent
      have grew := received.grew
      omega
    exact Nat.lt_of_lt_of_le (frontier.beforeClock old earlier) opened

structure ClosedMenus (support : Finset Pattern) (origin : Pattern)
    (reads : Pattern → Finished → GraphRow → Prop) (before : IdleSchedule limit) (credit : Nat) where
  after : IdleSchedule limit
  frontier : Frontier support origin reads after
  exhausted : frontier.visited.size = frontier.known.size
  appended : before.events <+: after.events
  bounded : after.work ≤ before.work + credit

theorem Frontier.size_le (frontier : Frontier support start reads clock) :
    frontier.known.size ≤ support.card := by
  have subset : frontier.known.toList ⊆ support.toList :=
    fun _ present => Finset.mem_toList.mpr (frontier.covered _ present)
  simpa using frontier.unique.length_le_of_subset subset

theorem Frontier.next_in_scope (frontier : Frontier support start reads clock) {key : Pattern}
    (next : frontier.known[frontier.visited.size]? = some key) : key ∈ support := by
  obtain ⟨within,same⟩ := Array.getElem?_eq_some_iff.mp next
  exact frontier.covered _ (same ▸ Array.getElem_mem_toList within)

/-- Choose each outer table after the previous menu has been decoded.
Only previously unseen keys extend the frontier. -/
def closeMenus (caps : Bounds)
    (provide : ∀ (key : Pattern), key ∈ support → ∀ current : IdleSchedule limit,
      Prepared current caps (fun table (data : Menu support key) => reads key table data.val))
    (current : IdleSchedule limit) (frontier : Frontier support start reads current)
    (credit : current.work + (support.card - frontier.visited.size) * caps.work ≤ limit) :
    ClosedMenus support start reads current ((support.card - frontier.visited.size) * caps.work) :=
  match next : frontier.known[frontier.visited.size]? with
  | none => by
    have enough : frontier.known.size ≤ frontier.visited.size := Array.getElem?_eq_none_iff.mp next
    have ordered : frontier.visited.size ≤ frontier.known.size := by simpa using frontier.begins.length_le
    exact ⟨current,frontier,Nat.le_antisymm ordered enough,List.prefix_refl _,Nat.le_add_right _ _⟩
  | some key => by
    have more := Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp next).1 frontier.size_le
    have split : support.card - frontier.visited.size = (support.card - (frontier.visited.size + 1)) + 1 := by omega
    have budgetSplit : current.work + (support.card - frontier.visited.size) * caps.work =
        current.work + caps.work + (support.card - (frontier.visited.size + 1)) * caps.work := by
      rw [split, Nat.add_mul, Nat.one_mul]
      ac_rfl
    have allowance := budgetSplit ▸ credit
    let delivery := (provide key (frontier.next_in_scope next) current).deliver
      (Nat.le_trans (Nat.le_add_right _ _) allowance)
    let continued := frontier.record next delivery
    have count : continued.visited.size = frontier.visited.size + 1 := Array.size_push _
    have later : delivery.after.work + (support.card - continued.visited.size) * caps.work ≤ limit := by
      rw [count]
      exact Nat.le_trans (Nat.add_le_add_right delivery.bounded _) allowance
    let done := closeMenus caps provide delivery.after continued later
    refine ⟨done.after,done.frontier,done.exhausted,delivery.appended.trans done.appended,?_⟩
    have totals := Nat.le_trans done.bounded (Nat.add_le_add_right delivery.bounded _)
    have charged : done.after.work ≤ current.work + caps.work +
        (support.card - (frontier.visited.size + 1)) * caps.work := by
      simpa only [count] using totals
    exact charged.trans_eq budgetSplit.symm
termination_by support.card - frontier.visited.size
decreasing_by
  rw [count]
  omega

abbrev SeedRead (support : Finset Pattern) (readsSeed : Finished → Pattern → Prop) :=
  fun table (root : {key // key ∈ support}) => readsSeed table root.val

structure CompletedGraph (support : Finset Pattern) (readsSeed : Finished → Pattern → Prop)
    (readsMenu : Pattern → Finished → GraphRow → Prop) (before : IdleSchedule limit) (seedCap menuCap : Bounds) where
  seed : Delivered before seedCap (SeedRead support readsSeed)
  menus : ClosedMenus support seed.value.val readsMenu seed.after (support.card * menuCap.work)

/-- Close the seed, then discover and close the graph on the same clock.
The allowance uses a cover of the native keys and the per-table bounds.
No list of discovered requests is supplied to the construction. -/
def completeGraph (seedCap menuCap : Bounds) {readsSeed : Finished → Pattern → Prop}
    (seedPlan : Prepared clock seedCap (SeedRead support readsSeed))
    (provide : ∀ (key : Pattern), key ∈ support → ∀ current : IdleSchedule limit,
      Prepared current menuCap (fun table (data : Menu support key) => reads key table data.val))
    (credit : clock.work + seedCap.work + support.card * menuCap.work ≤ limit) :
    CompletedGraph support readsSeed reads clock seedCap menuCap := by
  let seed := seedPlan.deliver (Nat.le_trans (Nat.le_add_right _ _) credit)
  let frontier : Frontier support seed.value.val reads seed.after := Frontier.enter seed.value.property
  have available : seed.after.work + (support.card - frontier.visited.size) * menuCap.work ≤ limit := by
    simpa [frontier,Frontier.enter] using Nat.le_trans (Nat.add_le_add_right seed.bounded _) credit
  have completed := closeMenus menuCap provide seed.after frontier available
  exact ⟨seed,by simpa [frontier,Frontier.enter] using completed⟩

variable {readsSeed : Finished → Pattern → Prop} {seedCap menuCap : Bounds}

def CompletedGraph.graph (done : CompletedGraph support readsSeed reads clock seedCap menuCap) : Graph :=
  ⟨done.seed.value.val,done.menus.frontier.visited.map (·.row),done.menus.after.work - clock.work⟩

theorem CompletedGraph.work_le (done : CompletedGraph support readsSeed reads clock seedCap menuCap) :
    done.graph.work ≤ seedCap.work + support.card * menuCap.work := by
  have upper := Nat.le_trans done.menus.bounded (Nat.add_le_add_right done.seed.bounded _)
  change done.menus.after.work - clock.work ≤ _
  omega

theorem CompletedGraph.includes_seed (done : CompletedGraph support readsSeed reads clock seedCap menuCap) :
    done.seed.receipt ∈ done.menus.after.state.finished :=
  (replay_keeps_finished done.seed.after.replayed done.menus.after.replayed done.menus.appended).subset done.seed.present

theorem CompletedGraph.menu_count (done : CompletedGraph support readsSeed reads clock seedCap menuCap) :
    done.graph.rows.size ≤ support.card := by
  simpa [CompletedGraph.graph,done.menus.exhausted] using done.menus.frontier.size_le

private theorem CompletedGraph.keys (done : CompletedGraph support readsSeed reads clock seedCap menuCap) :
    done.graph.rows.toList.map GraphRow.key = done.menus.frontier.known.toList := by
  simpa only [CompletedGraph.graph,Array.toList_map,List.map_map,Function.comp_def] using
    done.menus.frontier.begins.eq_of_length (by simpa using done.menus.exhausted)

theorem CompletedGraph.distinct (done : CompletedGraph support readsSeed reads clock seedCap menuCap) :
    (done.graph.rows.toList.map GraphRow.key).Nodup := by
  rw [done.keys]
  exact done.menus.frontier.unique

theorem CompletedGraph.closed (done : CompletedGraph support readsSeed reads clock seedCap menuCap) :
    done.graph.origin ∈ done.graph.rows.toList.map GraphRow.key ∧
      ∀ row ∈ done.graph.rows.toList, ∀ link ∈ row.links, link ∈ done.graph.rows.toList.map GraphRow.key := by
  let frontier := done.menus.frontier
  rw [done.keys]
  constructor
  · exact frontier.starts
  · intro row listed link edge
    simp only [CompletedGraph.graph,Array.toList_map] at listed
    obtain ⟨receipt,found,rfl⟩ := List.mem_map.mp listed
    exact frontier.discovered receipt found link edge

theorem CompletedGraph.reachable_iff (done : CompletedGraph support readsSeed reads clock seedCap menuCap)
    (key : Pattern) : key ∈ done.graph.rows.toList.map GraphRow.key ↔ ReflTransGen (GraphStep done.graph) done.graph.origin key := by
  constructor
  · intro listed
    let frontier := done.menus.frontier
    have known : key ∈ frontier.known.toList := done.keys ▸ listed
    apply ReflTransGen.mono (r := recordedStep frontier.visited)
    · intro source target edge
      obtain ⟨receipt,present,same,link⟩ := edge
      exact ⟨receipt.row,by simp only [CompletedGraph.graph,Array.toList_map]; exact List.mem_map_of_mem present,same,link⟩
    · exact frontier.reached key known
  · intro reachable
    induction reachable with
    | refl => exact done.closed.1
    | tail _ step _ =>
      obtain ⟨row,present,_,link⟩ := step
      exact done.closed.2 row present _ link

/-- Local correctness of the completed tables suffices for acceptance of
the discovered graph. Closure is supplied by the worklist construction,
including calls introduced by the menus themselves. -/
theorem CompletedGraph.checkGraph {T M F E : Type} [DecidableEq T] [DecidableEq M] [DecidableEq F]
    (done : CompletedGraph support readsSeed reads clock seedCap menuCap)
    (source : Language T M F E) (decode : Pattern → Call T M F)
    (correct : ∀ (row : GraphRow) table, reads row.key table row →
      let request := decode row.key
      (row.value = true ↔ Call.IsValue source request) ∧
      (∀ q, Needs source request q ↔ ∃ key ∈ row.links, decode key = q) ∧
      inspect source request.mode request.term request.word ≠ .pending) :
    let read := fun (i : Fin done.graph.rows.size) => decode done.graph.rows[i].key
    let edges := fun (i : Fin done.graph.rows.size) =>
      Finset.univ.filter fun (j : Fin done.graph.rows.size) => done.graph.rows[j].key ∈ done.graph.rows[i].links
    let marks := Finset.univ.filter fun (i : Fin done.graph.rows.size) => done.graph.rows[i].value
    ∃ checked, EvaluationLocalCallMust.checkGraph source read edges marks = .ok ⟨checked⟩ := by
  have localRead (i : Fin done.graph.rows.size) : ∃ table, reads done.graph.rows[i].key table done.graph.rows[i] := by
    have actual := Array.getElem_mem (xs := done.graph.rows) i.isLt
    obtain ⟨receipt,_,eq⟩ := Array.mem_map.mp actual
    exact ⟨receipt.table,eq ▸ receipt.decoded⟩
  have localCorrect (i : Fin done.graph.rows.size) := by
    let request := decode done.graph.rows[i].key
    have wanted : (done.graph.rows[i].value = true ↔ Call.IsValue source request) ∧
        (∀ q, Needs source request q ↔ ∃ key ∈ done.graph.rows[i].links, decode key = q) ∧
        inspect source request.mode request.term request.word ≠ .pending := by
      obtain ⟨table,recorded⟩ := localRead i
      exact correct _ table recorded
    exact wanted
  apply EvaluationLocalCallMust.checkGraph_complete
  · intro i
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using (localCorrect i).1
  · intro i q
    rw [(localCorrect i).2.1 q]
    constructor
    · rintro ⟨key,offered,same⟩
      obtain ⟨row,present,encoded⟩ := List.mem_map.mp (done.closed.2 _ (Array.getElem_mem_toList i.isLt) _ offered)
      obtain ⟨j,within,found⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp present)
      let index : Fin done.graph.rows.size := ⟨j,within⟩
      have keyAt : done.graph.rows[index].key = key :=
        (congrArg GraphRow.key found).trans encoded
      have selected : done.graph.rows[index].key ∈ done.graph.rows[i].links := keyAt.symm ▸ offered
      refine ⟨index,?_,?_⟩
      · simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using selected
      · exact (congrArg decode keyAt).trans same
    · rintro ⟨j,edge,same⟩
      exact ⟨done.graph.rows[j].key,by simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using edge,same⟩
  · exact fun i => (localCorrect i).2.2

end Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Must.Progress
