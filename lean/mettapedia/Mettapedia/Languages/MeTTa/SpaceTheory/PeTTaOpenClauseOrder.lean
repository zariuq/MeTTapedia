module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaClausePostings
public import Mettapedia.Machines.VisiblePrefixAdapter.AttemptWords
public import Mettapedia.Languages.MeTTa.PeTTa.ValuePatternOpenCalls
public import Mettapedia.Languages.MeTTa.PeTTa.ValuePatternOpenProbes

/-! # Three distinct licences for reordering passive head selection
Fixed proper values, fixed cells (possibly improper), and open calls do
not have the same overlap test. On unrestricted open calls the only
universally safe inversions are across different arities. These are
completed original offer words, not cut budgets or failed inspections. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenClauseOrder
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open ValuePatternLanguage.Cells (eval_ actual overlapCells BothCells)
open ListView (Valuation patternReading tellArguments)
open PeTTaStoredApplication (Slot named)
open PeTTaClauseOrder (Descriptor descriptor Conflict scan)
open PeTTaClausePostings (Probe field Allow)
open ValuePatternProbes (openObserve keep Answer)

abbrev Frames := Nat → patternReading.Frame
abbrev Offer := Nat × patternReading.Frame
def attempt (saved : Frames) (vs : List Atom) (s : Slot) : Option Offer :=
  (tellArguments (saved s.1) s.2.arguments vs).map (fun b => (s.1,b))
abbrev Ordered (a b : Offer) := a.1 < b.1

def freeOrder (p : List Slot) := decide (p.Pairwise (fun a b =>
  a.2.arguments.length=b.2.arguments.length → a.1<b.1))
private theorem present {frame ps vs out} (m : tellArguments frame ps vs=some out) :
    (tellArguments frame ps vs).isSome=true := by simp [m]

private theorem open_sorted (p : List Slot) : freeOrder p=true ↔
    ∀ saved vs, (p.filterMap (attempt saved vs)).Pairwise Ordered := by
  simp only [freeOrder,decide_eq_true_eq]
  constructor
  · intro order saved vs; apply order.filterMap
    intro a b width x hx y hy
    obtain ⟨_,left,rfl⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨_,right,rfl⟩ := Option.map_eq_some_iff.mp hy
    exact width (((ListView.arguments_accept_iff ..).mp (present left)).1.trans
      ((ListView.arguments_accept_iff ..).mp (present right)).1.symm)
  · intro words; apply List.pairwise_of_forall_sublist; intro a b pair arity
    obtain ⟨vs,la,lb⟩ := (ValuePatternLanguage.Cells.open_overlap_iff a.2.arguments b.2.arguments).mpr arity
    let empty : Frames := fun _ => patternReading.empty
    have order := (List.pairwise_filterMap.mp (words empty vs)).forall_sublist pair
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp la
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp lb
    exact order (a.1,x) (by simp [attempt,empty,hx]) (b.1,y) (by simp [attempt,empty,hy])

private theorem source_order (as : List Atom) (h : String) (fs : Frames) (vs : List Atom) :
    ((named as h).filterMap (attempt fs vs)).Pairwise Ordered := by
  apply (PeTTaClauseOrder.named_order as h).filterMap
  intro a b order x hx y hy
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hy
  exact order

theorem open_exact (as : List Atom) (h : String) (p : List Slot) (original : p.Perm (named as h)) :
    freeOrder p=true ↔ ∀ saved vs, p.filterMap (attempt saved vs)=(named as h).filterMap (attempt saved vs) := by
  rw [open_sorted]; constructor
  · intro good saved vs
    exact (original.filterMap (attempt saved vs)).eq_of_pairwise
      (fun _ _ _ _ a b => False.elim (Nat.lt_asymm a b)) (good saved vs) (source_order as h saved vs)
  · intro same saved vs; rw [same]; exact source_order as h saved vs

def conflict (a b : Descriptor) : Option Conflict :=
  if a.1<b.1 then none else (overlapCells a.2 b.2).map (fun cells => ⟨a.1,b.1,cells⟩)
def fixedOrder (p : List Slot) := scan conflict (p.map descriptor)

theorem fixed_exact (p : List Slot) : fixedOrder p=none ↔
    ∀ cells, p.Pairwise (fun a b => BothCells a.2.arguments b.2.arguments cells → a.1 < b.1) := by
  rw [fixedOrder,PeTTaClauseOrder.scan_clean,List.pairwise_map]
  constructor
  · intro clean cells; apply clean.imp
    intro a b no both
    by_contra inverted
    obtain ⟨w,ok⟩ := ValuePatternLanguage.Cells.cells_complete both
    simp [conflict,descriptor,inverted,ok] at no
  · intro all_; apply List.pairwise_of_forall_sublist; intro a b both
    by_cases ok : a.1<b.1
    · simp [conflict,descriptor,ok]
    · cases hw : overlapCells a.2.arguments b.2.arguments with
      | none => simp [conflict,descriptor,ok,hw]
      | some cells =>
        exact (ok ((all_ cells).forall_sublist both (ValuePatternLanguage.Cells.cells_sound hw))).elim

/-- All alternatives see the same cell values in this call. Private
clause bindings and the post-unification frames themselves may differ. -/
theorem anchored (as : List Atom) (h : String) (p : List Slot) (original : p.Perm (named as h))
    (ok : fixedOrder p=none) (frames : Frames) (vs cells : List Atom)
    (held : ∀ s ∈ p, ∀ v ∈ patternReading.Denotes (frames s.1), vs.map (actual v)=cells) :
    p.filterMap (attempt frames vs)=(named as h).filterMap (attempt frames vs) := by
  apply (original.filterMap (attempt frames vs)).eq_of_pairwise
    (fun _ _ _ _ a b => False.elim (Nat.lt_asymm a b)) _ (source_order as h frames vs)
  apply List.pairwise_filterMap.mpr; apply List.pairwise_of_forall_sublist
  intro a b pair x hx y hy
  obtain ⟨_,left,rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨_,right,rfl⟩ := Option.map_eq_some_iff.mp hy
  obtain ⟨v,hv,one⟩ := (ValuePatternLanguage.Cells.call_iff ..).mp (present left)
  obtain ⟨w,hw,two⟩ := (ValuePatternLanguage.Cells.call_iff ..).mp (present right)
  exact ((fixed_exact p).mp ok cells).forall_sublist pair
    ⟨⟨v,one.trans (held a (pair.subset (by simp)) v hv)⟩,
      ⟨w,two.trans (held b (pair.subset (by simp)) w hw)⟩⟩

def observeOpen (q : Probe) (vs : List Atom) :=
  ((vs[q.argument]?).map (fun x => openObserve x q.path)).getD .absent

theorem open_posting (allow : Allow) (rank : Nat) (q : Probe) {frames : Frames} {s : Slot} {vs out}
    (issued : attempt frames vs s=some out) (reply : Answer) (live : reply=.pending ∨ reply=observeOpen q vs) :
    keep (field allow rank s.2.arguments q) reply=true := by
  obtain ⟨_,ok,_⟩ := Option.map_eq_some_iff.mp issued
  obtain ⟨v,_,eq⟩ := (ValuePatternLanguage.Cells.call_iff ..).mp (present ok)
  cases at_ : s.2.arguments[q.argument]? with
  | none => simp [field,at_,keep]
  | some p =>
    have pos := congrArg (fun (ts : List Atom) => ts[q.argument]?) eq
    simp only [List.getElem?_map,at_,Option.map_some] at pos
    cases right : vs[q.argument]? with
    | none => simp [right] at pos
    | some x =>
      have model : eval_ v p=actual v x := by simpa [right] using pos
      have obs : observeOpen q vs=openObserve x q.path := by simp [observeOpen,right]
      simpa [field,at_] using ValuePatternProbes.open_safe (allow rank q.argument) v v model q.path reply (obs ▸ live)

theorem indexed_attempts {n : Nat} (hash : ValuePatternProbes.Key → Fin n) (allow : Allow) (ss : List Slot)
    (frames : Frames) (vs : List Atom) (axes : List Probe) (reply : Probe → Answer)
    (trusted : ∀ q ∈ axes, reply q=.pending ∨ reply q=observeOpen q vs) :
    PeTTaClausePostings.collect hash (PeTTaClausePostings.compiled hash allow (PeTTaRelativeClauseOrder.shape ss) axes)
      ss (attempt frames vs) reply=ss.filterMap (attempt frames vs) :=
  PeTTaClausePostings.collect_exact hash allow ss _ axes reply (fun q mem i _ _ _ h => open_posting allow i q h _ (trusted q mem))

open Mettapedia.Machines.VisiblePrefixAdapter (run start answers all_budgets_iff)

/-- Even moving a different-arity failure across a live alternative is
observable when an unrestricted open caller can limit raw attempts. -/
theorem open_budgets (atoms : List Atom) (h : String) (p : List Slot) (original : p.Perm (named atoms h)) :
    (∀ frames vs demand fuel, answers (run (attempt frames vs) fuel (start demand p)) =
      answers (run (attempt frames vs) fuel (start demand (named atoms h)))) ↔ p=named atoms h := by
  constructor
  · intro all_
    let ss := named atoms h
    have nd : (ss.map Prod.fst).Nodup := List.pairwise_map.mpr ((PeTTaClauseOrder.named_order atoms h).imp (fun lt => Nat.ne_of_lt lt))
    apply List.ext_getElem original.length_eq
    intro i hi hj
    let a := p[i]
    let b := ss[i]
    apply List.inj_on_of_nodup_map nd (original.mem_iff.mp (List.getElem_mem hi)) (List.getElem_mem hj)
    let empty : Frames := fun _ => patternReading.empty
    obtain ⟨vs,ready,_⟩ := (ValuePatternLanguage.Cells.open_overlap_iff a.2.arguments a.2.arguments).mpr rfl
    obtain ⟨frame,solved⟩ := Option.isSome_iff_exists.mp ready
    have one : attempt empty vs a=some (a.1,frame) := by simp [attempt,empty,solved]
    have word := (all_budgets_iff (attempt empty vs) _ p ss original.length_eq).mp (all_ empty vs)
    change p.map (attempt empty vs)=ss.map (attempt empty vs) at word
    have lookupA : p[i]?=some a := List.getElem?_eq_getElem hi
    have lookupB : ss[i]?=some b := List.getElem?_eq_getElem hj
    have at_ := congrArg (fun xs => xs[i]?) word
    simp only [List.getElem?_map,lookupA,lookupB,Option.map_some,Option.some.injEq] at at_
    have other : attempt empty vs b=some (a.1,frame) := at_.symm.trans one
    obtain ⟨_,_,id⟩ := Option.map_eq_some_iff.mp other
    exact (congrArg Prod.fst id).symm
  · rintro rfl; intros; rfl

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenClauseOrder

