module

public import Mettapedia.Logic.TierZero.CheckedProofSlice
public import Mettapedia.Logic.TierZero.ChronologicalClosure

/-! # The least dependency-closed slice of a chronological proof
Minimality refers to the submitted proof and its explicit edges. A different
derivation of the same theorem can have a different set of dependencies. -/

@[expose] public section
namespace Mettapedia.Logic.TierZero.CheckedProofSlice
open Mettapedia.Logic.DerivationGraph
universe u v w
variable {J : Type u} {W : Type v} {O : Type w}

abbrev Earlier := ChronologicalClosure.Earlier (@Node.parents J W O)
abbrev Closed := ChronologicalClosure.Closed (@Node.parents J W O)
abbrev live := ChronologicalClosure.live (@Node.parents J W O)

theorem least_closed (wanted : Finset Nat) (pc : Nat) (ns : List (Node J W O)) (valid : Earlier pc ns) :
    wanted ⊆ live wanted pc ns ∧ Closed (live wanted pc ns) pc ns ∧
      ∀ s, wanted ⊆ s → Closed s pc ns → live wanted pc ns ⊆ s :=
  ChronologicalClosure.least_closed Node.parents wanted pc ns valid

private def Defined (s : Finset Nat) (ids : Map) :=
  ∀ i ∈ s, i < ids.size → ∃ j, ids[i]? = some (some j)

private theorem push_defined (s : Finset Nat) (ids : Map) (d : Defined s ids) (k : Nat) :
    Defined s (ids.push (if ids.size ∈ s then some k else none)) := by
  intro i mem lt
  by_cases last : i = ids.size
  · subst i; exact ⟨k,by simp [mem]⟩
  · have old : i < ids.size := by simp at lt; omega
    obtain ⟨j,h⟩ := d i mem old
    exact ⟨j,by simp [Array.getElem?_push,last,h]⟩

private theorem remap (s : Finset Nat) (ids : Map) (d : Defined s ids) (ps : List Nat)
    (earlier : ∀ i ∈ ps, i < ids.size) (kept : ∀ i ∈ ps, i ∈ s) :
    ∃ qs, relocate ids ps = some qs := by
  induction ps with
  | nil => exact ⟨[],rfl⟩
  | cons i ps ih =>
    obtain ⟨j,h⟩ := d i (kept i List.mem_cons_self) (earlier i List.mem_cons_self)
    obtain ⟨qs,tail⟩ := ih (fun i m => earlier i (List.mem_cons_of_mem _ m))
      (fun i m => kept i (List.mem_cons_of_mem _ m))
    exact ⟨j::qs,by simp [relocate,h,tail]⟩

private theorem total (s : Finset Nat) (ids : Map) (next : Nat) (ns : List (Node J W O))
    (prev : Defined s ids) (earlier : Earlier ids.size ns) (closed : Closed s ids.size ns) :
    ∃ rows finalIds, emit (fun i => decide (i ∈ s)) ids next ns = some (rows,finalIds) ∧
      Defined s finalIds ∧ finalIds.size = ids.size + ns.length := by
  induction ns generalizing ids next with
  | nil => exact ⟨[],ids,rfl,prev,by simp⟩
  | cons n rest ih =>
    by_cases selected : ids.size ∈ s
    · obtain ⟨ps,psOK⟩ := remap s ids prev n.parents earlier.1 (closed.1 selected)
      obtain ⟨rs,m,compiled,h,size⟩ := ih (ids.push (some next)) (next+1)
        (by simpa [selected] using push_defined s ids prev next)
        (by simpa using earlier.2) (by simpa using closed.2)
      exact ⟨{n with parents := ps}::rs,m,by simp [emit,selected,psOK,compiled],h,by simp at size ⊢; omega⟩
    · obtain ⟨rs,m,compiled,h,size⟩ := ih (ids.push none) next
        (by simpa [selected] using push_defined s ids prev next)
        (by simpa using earlier.2) (by simpa using closed.2)
      exact ⟨rs,m,by simp [emit,selected,compiled],h,by simp at size ⊢; omega⟩

def payload (n : Node J W O) := (n.conclusion,n.witness,n.origin)

def retained (keep : Nat → Bool) (pc : Nat) : List (Node J W O) → List (J × W × O)
  | [] => []
  | n :: rest =>
    let tail := retained keep (pc+1) rest
    if keep pc then payload n :: tail else tail

/-- The order, multiplicity, witness and origin of every retained row are
unchanged. Its outgoing parent addresses are reindexed by relocate. -/
theorem emitted_rows (keep : Nat → Bool) (ids : Map) (next : Nat)
    (src dst : List (Node J W O)) (finalIds : Map) (out : emit keep ids next src = some (dst,finalIds)) :
    dst.map (fun n => (n.conclusion,n.witness,n.origin)) = retained keep ids.size src := by
  induction src generalizing next ids dst with
  | nil => cases out; rfl
  | cons n rest ih =>
    cases h : keep ids.size with
    | false =>
      simp [emit,h] at out
      simpa [retained,h] using ih _ _ _ out
    | true =>
      simp only [emit,h,↓reduceIte] at out
      obtain ⟨ps,_,remaining⟩ := Option.bind_eq_some_iff.mp out
      obtain ⟨⟨rows,_⟩,built,eq⟩ := Option.bind_eq_some_iff.mp remaining
      cases eq
      simpa [retained,h,payload] using congrArg (payload n :: ·) (ih _ _ rows built)

variable {r : List J → J → Prop} (I : Mettapedia.Logic.RuleWitness.{u,v} r)

theorem earlier_replay (ns : List (Node J I.W O)) (before after : Array J)
    (h : replayFrom I before ns = some after) : Earlier before.size ns := by
  induction ns generalizing before with
  | nil => trivial
  | cons n rest ih =>
    obtain ⟨_,head,tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ps,found,_,rfl⟩ := (Node.replay_eq_some_iff ..).mp head
    exact ⟨lookupPremises_indices_lt found,by simpa using ih _ tail⟩

def exportRoot (ns : List (Node J I.W O)) (root : Nat) :=
  slice I (fun i => decide (i ∈ live {root} 0 ns)) ns root

/-- An eligible source root always exports, and refusal anywhere in the
submitted certificate prevents export. The retained set is least_closed. -/
theorem export_iff (ns : List (Node J I.W O)) (root : Nat) :
    (exportRoot I ns root).isSome ↔ ∃ cert j, replayFrom I #[] ns = some cert ∧ cert[root]? = some j := by
  constructor
  · intro ok
    obtain ⟨⟨dst,k⟩,good⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨a,_,j,ok,_,atRoot,_⟩ := checked I _ ns root dst k good
    exact ⟨a,j,ok,atRoot⟩
  · rintro ⟨a,j,ok,atRoot⟩
    have top := earlier_replay I ns #[] a ok
    obtain ⟨rootLive,closed,_⟩ := least_closed {root} 0 ns top
    obtain ⟨rows,ids,mapped,defined,size⟩ := total (live {root} 0 ns) #[] 0 ns (by simp [Defined]) top closed
    have bound := (Array.getElem?_eq_some_iff.mp atRoot).choose
    have width := replayFrom_size I ok
    have n : root < ids.size := by simp at size width; omega
    obtain ⟨k,kept⟩ := defined root (rootLive (Finset.mem_singleton_self _)) n
    simp [exportRoot,slice,ok,atRoot,mapped,kept]

#print axioms least_closed
#print axioms export_iff
end Mettapedia.Logic.TierZero.CheckedProofSlice
