module

public import Mettapedia.Logic.TierZero.SharedPayload
public import Mettapedia.Logic.TierZero.ScopedTransform

/-! Ordinary consuming Transform steps for the addressed constructor carrier.
A cursor serializes publication, while both child ports are persistent reads.
The two schemas apply at any address and over any constructor values. -/

@[expose] public section
namespace Mettapedia.Logic.TierZero.SharedPayload.Physical
open Mettapedia.OSLF.Binding.WireCodec
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Scoped.Physical (Store bag)
open IndexedOccurrences (label)

inductive Cell where
  | cursor (pc : Nat)
  | value (atRow : Nat) (v : Data)
  deriving DecidableEq

def values (vs : Array Data) : Multiset Cell :=
  (vs.toList.zipIdx.map fun (v,i) => Cell.value i v : List Cell)

def image (vs : Array Data) := {Cell.cursor vs.size} + values vs

private theorem value_mem (vs : Array Data) (i : Nat) (v : Data) :
    Cell.value i v ∈ values vs ↔ vs[i]? = some v := by
  simp [values,List.mk_mem_zipIdx_iff_getElem?]

theorem image_injective : Function.Injective image := by
  intro xs ys h
  apply Array.ext_getElem?
  intro i
  have same (v : Data) : xs[i]? = some v ↔ ys[i]? = some v := by
    have H : Cell.value i v ∈ image xs ↔ Cell.value i v ∈ image ys := by rw [h]
    simpa [image,value_mem] using H
  cases hx : xs[i]? with
  | none =>
    cases hy : ys[i]? with
    | none => rfl
    | some v => simp [hx] at *; exact False.elim (same v hy)
  | some v => exact ((same v).mp hx).symm

private theorem push_values (vs : Array Data) (v : Data) :
    values (vs.push v) = values vs + {Cell.value vs.size v} := by
  simp [values,Array.toList_push,List.zipIdx_append,← Multiset.coe_add]

/-- Constructor matching exposes the two field values in a proposed pair.
The fired rule must still find them at exactly the requested addresses. -/
def inputs : Row → Data → Option (List Cell)
  | .atom n,.atom m => if n = m then some [] else none
  | .pair l r,.pair x y => some [.value l x,.value r y]
  | _,_ => none

def publish (pc : Nat) (reads : List Cell) (v : Data) : RuleInstance Cell :=
  ⟨[.cursor pc],reads,[],[],[.cursor (pc+1),.value pc v]⟩

def Fire (pc : Nat) (r : Row) (v : Data) (s t : Store Cell) : Prop :=
  ∃ ps, inputs r v = some ps ∧ Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step (GroundAtomEffects.action Cell) label (publish pc ps v) s t

private theorem admits (vs : Array Data) (ps : List Cell) (v : Data) :
    GroundAtomEffects.Admits (publish vs.size ps v) (image vs) ↔ ∀ a ∈ ps, a ∈ values vs := by
  have discard : image vs - ↑(publish vs.size ps v).take = values vs := by simp [image,publish]
  constructor
  · intro h a m
    simpa [discard] using h.reads a m
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · simp [publish,image]
    · intro a ha
      rw [discard]
      exact h a ha
    · simp [publish,SubstitutionAction.Models]
    · simp [publish]

private theorem output (vs : Array Data) (ps : List Cell) (v : Data) :
    GroundAtomEffects.output (publish vs.size ps v) (image vs) = image (vs.push v) := by
  have discard : image vs - ↑(publish vs.size ps v).take = values vs := by simp [image,publish]
  rw [GroundAtomEffects.output,discard,image,push_values,Array.size_push]
  change values vs + ({Cell.cursor (vs.size + 1)} + {Cell.value vs.size v}) = _
  ac_rfl

private theorem inputs_iff (vs : Array Data) (r : Row) (v : Data) :
    (∃ ps, inputs r v = some ps ∧ ∀ x ∈ ps, x ∈ values vs) ↔ r.read vs = some v := by
  cases r with
  | atom n =>
    cases v <;> simp [inputs,Row.read]
  | pair l r =>
    cases hl : vs[l]? <;> cases hr : vs[r]? <;> cases v <;>
      simp [inputs,Row.read,value_mem,hl,hr,and_comm]

theorem firing_iff (vs : Array Data) (s : Store Cell) (store : bag s = image vs)
    (consistent : (GroundAtomEffects.action Cell).Consistent s.equations) (r : Row) (v : Data) :
    (∃ t, Fire vs.size r v s t ∧ bag t = image (vs.push v)) ↔ r.read vs = some v := by
  rw [← inputs_iff]
  constructor
  · rintro ⟨t,⟨ps,ip,f⟩,out⟩
    have effects := (GroundAtomEffects.step_exists_iff label s (publish vs.size ps v) consistent IndexedOccurrences.supply (image (vs.push v))).mp ⟨t,f,out⟩
    change GroundAtomEffects.Admits _ (bag s) ∧ _ at effects
    rw [store] at effects
    exact ⟨ps,ip,(admits vs ps v).mp effects.1⟩
  · rintro ⟨ps,ip,ok⟩
    have effects := (GroundAtomEffects.step_exists_iff label s (publish vs.size ps v)
      consistent IndexedOccurrences.supply (image (vs.push v))).mpr
    change (GroundAtomEffects.Admits _ (bag s) ∧ image (vs.push v) = GroundAtomEffects.output _ (bag s)) → _ at effects
    rw [store] at effects
    obtain ⟨t,f,out⟩ := effects ⟨(admits vs ps v).mpr ok,(output vs ps v).symm⟩
    exact ⟨t,⟨ps,ip,f⟩,out⟩

private theorem effect {vs : Array Data} {s t : Store Cell} (store : bag s = image vs)
    {r : Row} {v : Data} (f : Fire vs.size r v s t) :
    r.read vs = some v ∧ bag t = image (vs.push v) ∧ (GroundAtomEffects.action Cell).Consistent t.equations := by
  obtain ⟨ps,ip,sel,valid,rfl⟩ := f
  have allowed := GroundAtomEffects.admits_of_valid valid
  change GroundAtomEffects.Admits _ (bag s) at allowed
  rw [store] at allowed
  refine ⟨(inputs_iff ..).mp ?_,?_,valid.consistent⟩
  · exact ⟨ps,ip,(admits vs ps v).mp allowed⟩
  · exact (GroundAtomEffects.output_of_valid valid).trans
      ((congrArg (GroundAtomEffects.output _) store).trans (output ..))

inductive Path : Nat → Store Cell → List Row → Store Cell → Prop
  | nil : Path pc s [] s
  | cons : Fire pc r v s t → Path (pc+1) t rs u → Path pc s (r::rs) u

theorem path_sound (vs : Array Data) {s t : Store Cell} {rs : List Row} (store : bag s = image vs)
    (path : Path vs.size s rs t) : ∃ ws, run vs rs = some ws ∧ bag t = image ws := by
  induction rs generalizing vs s with
  | nil => cases path; exact ⟨vs,rfl,store⟩
  | cons r rs ih =>
    cases path with
    | cons h tail =>
      obtain ⟨ok,nextStore,_⟩ := effect store h
      obtain ⟨out,done,final⟩ := ih _ nextStore (by simpa using tail)
      exact ⟨out,by simpa [run,ok] using done,final⟩

theorem path_complete (vs ws : Array Data) (s : Store Cell) (rs : List Row)
    (store : bag s = image vs) (consistent : (GroundAtomEffects.action Cell).Consistent s.equations)
    (ok : run vs rs = some ws) : ∃ t, Path vs.size s rs t ∧ bag t = image ws := by
  induction rs generalizing vs s with
  | nil => cases Option.some.inj ok; exact ⟨s,.nil,store⟩
  | cons r rs ih =>
    obtain ⟨v,read,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨t,step,nextStore⟩ := (firing_iff vs s store consistent r v).mpr read
    obtain ⟨u,path,final⟩ := ih (vs.push v) t nextStore (effect store step).2.2 tail
    exact ⟨u,.cons step (by simpa using path),final⟩

#print axioms path_sound
#print axioms path_complete
#print axioms firing_iff
end Mettapedia.Logic.TierZero.SharedPayload.Physical
