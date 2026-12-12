module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaClauseOrder
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaHeadReplayAdmission

/-! # Reuse a head-order licence, never yesterday's hits or bodies
A plan names ordinals in one named clause block, not old physical space
ranks. A checked plan stores just its pattern vectors and proposed order.
The current entry supplies every occurrence, RHS and binding. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaRelativeClauseOrder
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics
open PeTTaStoredApplication (Slot Hit named select hits activate arities dispatch)
open PeTTaClauseOrder (Descriptor descriptor Conflict analyse diagnose Earlier)

def gather {A : Type} (xs : List A) (indices : List Nat) : List A :=
  let v := xs.toArray
  indices.filterMap (fun n => v[n]?)

private theorem gather_eq {A : Type} (xs : List A) (indices : List Nat) :
    gather xs indices=indices.filterMap (fun n => xs[n]?) := by simp [gather]
theorem gather_all {A : Type} (xs : List A) : gather xs (List.range xs.length)=xs := by
  rw [gather_eq,List.range_eq_range',← List.zipIdx_map_snd 0 xs,List.filterMap_map]
  calc
    _ = xs.zipIdx.filterMap (fun x => some x.1) := List.filterMap_congr fun _ h => List.mem_zipIdx_iff_getElem?.mp h
    _ = xs := by simp
theorem gather_map {A B : Type} (f : A → B) (xs : List A) (ns : List Nat) :
    (gather xs ns).map f=gather (xs.map f) ns := by
  simp only [gather_eq,List.map_filterMap,List.getElem?_map]
private theorem gather_perm {A : Type} (xs : List A) {ns} (ord : ns.Perm (List.range xs.length)) :
    (gather xs ns).Perm xs := by
  conv_rhs => rw [← gather_all xs]
  simp only [gather_eq]; exact ord.filterMap _

def shape (ss : List Slot) := ss.map (fun x => x.2.arguments)
def numbered (ss : List Slot) := ss.zipIdx.map (fun (s,i) => (i,s.2))
def descriptors (heads : List (List Atom)) : List Descriptor := heads.zipIdx.map Prod.swap
private theorem shaped (ss : List Slot) :
    (numbered ss).map descriptor = descriptors (shape ss) := by
  simp [numbered,descriptors,shape,List.zipIdx_map,List.map_map,Function.comp_def,descriptor]
private theorem numbered_order (ss : List Slot) : (numbered ss).Pairwise (fun a b => a.1<b.1) :=
  List.pairwise_map.mpr (Mettapedia.Util.StableCandidatePostings.ordinal_order ss)

def shapeCheck (heads : List (List Atom)) (ns : List Nat) := analyse (gather (descriptors heads) ns)
private theorem shapeCheck_eq (ss : List Slot) (ns : List Nat) :
    shapeCheck (shape ss) ns=diagnose (gather (numbered ss) ns) := by
  rw [PeTTaClauseOrder.diagnose,gather_map,shaped,shapeCheck]

def relabel (ss : List Slot) (h : Hit) : Hit :=
  {h with id := ((ss[h.id]?).map Prod.fst).getD h.id}

private theorem from_dense (ss : List Slot) (ns : List Nat) (vs : List Atom) :
    ((gather (numbered ss) ns).filterMap (select vs)).map (relabel ss) =
      (gather ss ns).filterMap (select vs) := by
  simp only [gather_eq,List.map_filterMap,List.filterMap_filterMap]
  apply List.filterMap_congr; intro i _
  simp only [numbered,List.getElem?_map,List.getElem?_zipIdx]
  cases h : ss[i]? with
  | none => rfl
  | some s =>
    cases matched : matchValue.matchValues [] s.2.arguments vs <;>
      simp [select,relabel,h,matched]

private theorem source_dense (ss : List Slot) (vs : List Atom) :
    ((numbered ss).filterMap (select vs)).map (relabel ss)=ss.filterMap (select vs) := by
  have n : (numbered ss).length=ss.length := by simp [numbered]
  have full : gather (numbered ss) (List.range ss.length)=numbered ss := n ▸ gather_all (numbered ss)
  simpa only [full,gather_all] using from_dense ss (List.range ss.length) vs

structure Prepared where
  heads : List (List Atom)
  order : List Nat
  permutation : order.Perm (List.range heads.length)
  separated : shapeCheck heads order=none

inductive Verdict where
  | invalidOrder | conflict (witness : Conflict) | ready (plan : Prepared)

def prepare (ss : List Slot) (ns : List Nat) : Verdict :=
  let heads := shape ss
  if perm : ns.Perm (List.range heads.length) then
    match good : shapeCheck heads ns with
    | none => .ready ⟨heads,ns,perm,good⟩
    | some w => .conflict w
  else .invalidOrder

theorem prepared_word (p : Prepared) (ss : List Slot) (unchanged : shape ss=p.heads) (vs : List Atom) :
    (gather ss p.order).filterMap (select vs)=ss.filterMap (select vs) := by
  have safe := p.separated; rw [← unchanged,shapeCheck_eq] at safe
  have nd : p.order.Perm (List.range (numbered ss).length) := by
    simpa [← unchanged,shape,numbered] using p.permutation
  have order := (PeTTaClauseOrder.all_inputs ..).mp safe vs
  have base : ((numbered ss).filterMap (select vs)).Pairwise Earlier := by
    apply (numbered_order ss).filterMap
    intro a b lt x hx y hy
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hy
    exact lt
  have same := ((gather_perm _ nd).filterMap (select vs)).eq_of_pairwise
    (fun _ _ _ _ l r => False.elim (Nat.lt_asymm l r)) order base
  exact (from_dense ss p.order vs).symm.trans ((congrArg (List.map (relabel ss)) same).trans (source_dense ss vs))

/-- Missing, changed, or active head evidence declines the route. An empty
hit list is classified with *all* source arities. -/
def enterWith (p : Prepared) (observed : PeTTaHeadReplayAdmission.Recorded) (atoms : List Atom) (h : String)
    (vs : List Atom) (visit : List Slot → List Hit) : Option Eval.Control :=
  let ss := named atoms h
  if shape ss≠p.heads || !(PeTTaHeadReplayAdmission.reads atoms h).all (fun (i,k) => observed i k == some .data) then none else
    some (match visit (gather ss p.order) with
    | first::rest => .sequence (activate first :: rest.map activate) []
    | [] =>
      let widths := arities atoms h
      if vs.length ∈ widths then .sequence [] []
      else if widths.all (· < vs.length) && !widths.isEmpty then
        .fault (.overApplication h (widths.foldr Eval.insertArity []) vs.length)
      else .returned [Eval.partialValue h vs])

def execute (p : Prepared) (observed : PeTTaHeadReplayAdmission.Recorded) (atoms : List Atom) (h : String)
    (vs : List Atom) := enterWith p observed atoms h vs (List.filterMap (select vs))

theorem execute_exact (p : Prepared) (log : PeTTaHeadReplayAdmission.Recorded) (atoms : List Atom)
    (h : String) (vs : List Atom) : execute p log atoms h vs =
      if shape (named atoms h)=p.heads then PeTTaHeadReplayAdmission.checked log atoms h vs else none := by
  by_cases same : shape (named atoms h)=p.heads
  · simp only [execute,enterWith,same,ne_eq,not_true_eq_false,decide_false,Bool.false_or,ite_true,prepared_word p _ same]
    unfold PeTTaHeadReplayAdmission.checked dispatch hits
    cases (PeTTaHeadReplayAdmission.reads atoms h).all (fun (i,k) => log i k == some .data) <;> rfl
  · simp [execute,enterWith,same]

private def current (ss : List Slot) (s : Slot) : Slot := ss[s.1]?.getD s

private theorem current_word (ss : List Slot) (ns : List Nat) :
    (gather (numbered ss) ns).map (current ss)=gather ss ns := by
  simp only [gather_eq,List.map_filterMap]
  apply List.filterMap_congr; intro i _
  simp only [numbered,List.getElem?_map,List.getElem?_zipIdx]
  cases h : ss[i]? <;> simp [current,h]

private theorem at_current {ss : List Slot} {ns a} (mem : a ∈ gather (numbered ss) ns) :
    ss[a.1]?=some (current ss a) ∧ (current ss a).2=a.2 := by
  rw [gather_eq] at mem
  obtain ⟨i,_,at_⟩ := List.mem_filterMap.mp mem
  simp only [numbered,List.getElem?_map,List.getElem?_zipIdx] at at_
  cases h : ss[i]? with
  | none => simp [h] at at_
  | some s =>
    have eq : (i,s.2)=a := by simpa [h] using at_
    subst a; simp [current,h]

/-- A conflict in relative head ordinals has a *ground* counterexample
at the original physical occurrences of the present store. It need not
change a projection that discards origins and binding identity. -/
theorem offending_word (atoms : List Atom) (h : String) (indices : List Nat) {w : Conflict}
    (bad : shapeCheck (shape (named atoms h)) indices=some w) :
    Mettapedia.Languages.ProcessCalculi.MORK.isGroundAtom (.expression w.arguments)=true ∧
      (gather (named atoms h) indices).filterMap (select w.arguments) ≠ hits atoms h w.arguments := by
  let ss := named atoms h
  change shapeCheck (shape ss) indices=some w at bad
  rw [shapeCheck_eq] at bad
  refine ⟨PeTTaClauseOrder.conflict_ground bad,?_⟩
  intro same
  obtain ⟨a,b,pair,_,_,inv,⟨x,hx⟩,⟨y,hy⟩⟩ := PeTTaClauseOrder.conflict_pair bad
  have ⟨sa,ea⟩ := at_current (pair.subset (List.mem_cons_self ..))
  have ⟨sb,eb⟩ := at_current (pair.subset (List.mem_cons_of_mem _ (List.mem_singleton_self b)))
  have origPair := pair.map (current ss)
  rw [current_word] at origPair
  have yes : (hits atoms h w.arguments).Pairwise Earlier := by
    apply (PeTTaClauseOrder.named_order atoms h).filterMap
    intro l r lt u hu v hv
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hu
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hv
    exact lt
  rw [← same] at yes
  have sep := (List.pairwise_filterMap.mp yes).forall_sublist origPair
  have lt : (current ss a).1 < (current ss b).1 := sep ⟨(current ss a).1,a.2,x⟩ (by simp [select,ea,hx])
    ⟨(current ss b).1,b.2,y⟩ (by simp [select,eb,hy])
  obtain ⟨ia,atA⟩ := List.getElem?_eq_some_iff.mp sa
  obtain ⟨ib,atB⟩ := List.getElem?_eq_some_iff.mp sb
  rcases Nat.eq_or_lt_of_le inv with eq|less
  · have eqSlot := Option.some.inj (sa.symm.trans (eq ▸ sb))
    exact Nat.lt_irrefl _ (eqSlot ▸ lt)
  · have gt := List.pairwise_iff_getElem.mp (PeTTaClauseOrder.named_order atoms h) b.1 a.1 ib ia less
    change ss[b.1].1 < ss[a.1].1 at gt
    rw [atA,atB] at gt; exact Nat.lt_asymm lt gt

theorem invalid_exact (ss : List Slot) (route : List Nat) :
    prepare ss route=.invalidOrder ↔ ¬route.Perm (List.range ss.length) := by
  unfold prepare; dsimp only
  split <;> rename_i perm
  · have good : route.Perm (List.range ss.length) := by simpa [shape] using perm
    split <;> simp [good]
  · simp_all [shape]

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaRelativeClauseOrder

