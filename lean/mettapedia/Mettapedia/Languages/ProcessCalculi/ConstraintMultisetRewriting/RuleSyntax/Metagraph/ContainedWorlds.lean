module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionPublication
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagMemberSearch

/-! # Transferring one member or consuming a contained world
A closed collection of contents under a named constructor is a world *value*.
The caller supplies the authority for transferring or dropping it; membership
alone does not grant that authority. Distinct slots may hold equal values.
No heap node is erased globally. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ContainedWorlds
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (canon)
open CollectionMembers
def bag (xs : List Pattern) : Pattern := .collection .hashBag xs none
def world (key : Pattern) (xs : List Pattern) := Pattern.apply "world" [key,bag xs]

/-- Selection of one value in a bag is by occurrence. Residual lists keep
their peers and do not collapse other copies of the chosen value. -/
def takeOne (key : Pattern) (xs : List Pattern) : List (Pattern × List Pattern) :=
  (split xs).filterMap fun (l,v,r) => if canon v = canon key then some (v,l++r) else none

theorem take_exact (key v : Pattern) (xs rest : List Pattern) :
    (v,rest) ∈ takeOne key xs ↔ ∃ l r, xs = l ++ v::r ∧ rest = l++r ∧ canon v = canon key := by
  simp only [takeOne,List.mem_filterMap,Prod.exists]
  constructor
  · rintro ⟨l,a,r,hit,result⟩
    split at result
    · obtain ⟨rfl,rfl⟩ := Option.some.inj result
      exact ⟨l,r,(split_exact ..).mp hit,rfl,‹_›⟩
    · contradiction
  · rintro ⟨l,r,rfl,rfl,eq⟩
    exact ⟨l,v,r,(split_exact ..).mpr rfl,by simp [eq]⟩

theorem take_conserves {key v : Pattern} {xs rest : List Pattern} (take : (v,rest) ∈ takeOne key xs) :
    (xs : Multiset Pattern) = v ::ₘ (rest : Multiset Pattern) := by
  obtain ⟨l,r,rfl,rfl,_⟩ := (take_exact ..).mp take
  simp only [← Multiset.coe_add,← Multiset.cons_coe,Multiset.add_cons]

structure Grant where
  transfer : Pattern → Pattern → Pattern → Bool
  discard : Pattern → Bool

def unpack : Pattern → Option (Pattern × List Pattern)
  | .apply "world" [key,.collection .hashBag xs none] => some (key,xs)
  | _ => none

theorem unpack_exact (w k : Pattern) (xs : List Pattern) : unpack w = some (k,xs) ↔ w = world k xs := by
  constructor
  · intro h; unfold unpack at h; split at h
    · obtain ⟨rfl,rfl⟩ := Option.some.inj h; rfl
    · contradiction
  · rintro rfl; rfl

def movePair (rights : Grant) (from_ to_ item : Pattern) (vs peers : List Pattern) : List Pattern := Id.run do
  let [w,z] := vs | return []
  let some (a,xs) := unpack w | return []
  let some (b,ys) := unpack z | return []
  if canon a ≠ canon from_ ∨ canon b ≠ canon to_ then return []
  return (takeOne item xs).filterMap fun (value,rest) => if rights.transfer a b value then
    some (bag (world a rest :: world b (value::ys) :: peers)) else none

def transfer (rights : Grant) (from_ to_ item : Pattern) : Pattern → List Pattern
  | .collection .hashBag xs none => (search 2 xs).flatMap fun (chosen,peers) => movePair rights from_ to_ item chosen peers
  | _ => []

def discard (rights : Grant) (key : Pattern) : Pattern → List Pattern
  | .collection .hashBag xs none => (split xs).filterMap fun (l,w,r) =>
    (unpack w).bind fun contents => if canon contents.1 = canon key ∧ rights.discard contents.1
      then some (bag (l++r)) else none
  | _ => []

/-- Every transfer has *two distinct member selections*, exactly one
moved value, unchanged other worlds and a positive authority verdict. -/
theorem transfer_effect (rights : Grant) (from_ to_ item : Pattern) (xs : List Pattern) (after : Pattern)
    (step : after ∈ transfer rights from_ to_ item (bag xs)) :
    ∃ (a b : Pattern) (input output : List Pattern) (v : Pattern) (left peers : List Pattern), rights.transfer a b v = true ∧
      canon a = canon from_ ∧ canon b = canon to_ ∧ canon v = canon item ∧
      (xs : Multiset Pattern) = world a input ::ₘ world b output ::ₘ (peers : Multiset Pattern) ∧
      (input : Multiset Pattern) = v ::ₘ (left : Multiset Pattern) ∧
      after = bag (world a left :: world b (v::output) :: peers) := by
  obtain ⟨⟨chosen,ps⟩,selected,moved⟩ := List.mem_flatMap.mp step
  cases chosen with
  | nil => cases moved
  | cons w tail => cases tail with
    | nil => cases moved
    | cons z more => cases more with
      | cons => cases moved
      | nil =>
        cases hw : unpack w with
        | none => simp [movePair,hw] at moved
        | some a => cases hz : unpack z with
          | none => simp [movePair,hw,hz] at moved
          | some b =>
            rcases a with ⟨a,src⟩; rcases b with ⟨b,dst⟩
            simp only [movePair,hw,hz,Id.run,pure] at moved
            by_cases ok : canon a ≠ canon from_ ∨ canon b ≠ canon to_
            · simp [ok] at moved
            · rw [ite_eq_right ok] at moved
              obtain ⟨⟨v,left⟩,take,pub⟩ := List.mem_filterMap.mp moved
              by_cases grant : rights.transfer a b v = true
              swap
              · simp [grant] at pub
              have eq := Option.some.inj (by simpa [grant] using pub : some (bag (world a left :: world b (v::dst) ::ps)) = some after)
              have labels := (selections_mem 2 (xs : Multiset Pattern) [w,z] (ps : Multiset Pattern)).mp
                (by rw [← search_exact]; exact List.mem_map_of_mem (f := observe) selected)
              rw [(unpack_exact ..).mp hw,(unpack_exact ..).mp hz] at labels
              obtain ⟨l,r,_,_,same⟩ := (take_exact ..).mp take
              exact ⟨a,b,src,dst,v,left,ps,grant,by tauto,by tauto,same,
                by simpa only [← Multiset.cons_coe,Multiset.cons_add,Multiset.coe_nil,zero_add] using labels.2,
                take_conserves take,eq.symm⟩

theorem discard_exact (rights : Grant) (key : Pattern) (xs : List Pattern) (after : Pattern) :
    after ∈ discard rights key (bag xs) ↔ ∃ l k contents r,
      xs = l ++ world k contents :: r ∧ canon k = canon key ∧ rights.discard k = true ∧ after = bag (l++r) := by
  constructor
  · intro step
    obtain ⟨⟨l,w,r⟩,pos,yes⟩ := List.mem_filterMap.mp step
    cases hw : unpack w with
    | none => simp [hw] at yes
    | some c =>
      rcases c with ⟨k,contents⟩
      simp [hw] at yes
      obtain ⟨⟨eq,ok⟩,rfl⟩ := yes
      exact ⟨l,k,contents,r,by simpa only [(unpack_exact ..).mp hw] using (split_exact ..).mp pos,eq,ok,rfl⟩
  · rintro ⟨l,k,contents,r,rfl,eq,ok,rfl⟩
    apply List.mem_filterMap.mpr
    exact ⟨(l,world k contents,r),(split_exact ..).mpr rfl,by simp [world,bag,unpack,eq,ok]⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ContainedWorlds
