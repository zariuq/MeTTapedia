import Mettapedia.GSLT.Compilation.Correctness.CertifiedEvents
import Mettapedia.GSLT.Compilation.Correctness.DerivedInstalledEntries

/-!
# From a selected document to the received proof

All three entries use the same parsed file. The two orientations of
Ask have the same endpoints. The exact premise witness of the source
decides which transport to run even when the target identifies them.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.EntryFirings

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open CertifiedStages (ModuleAt)
open CertifiedStages.Partitions (files first request first_entry)
open CollectionSelections (Split)

abbrev Input (k : CollType) := ModuleAt files (request (owner k))

variable {k : CollType}

theorem received (k : CollType) :
    ∃ a : Input k, first (owner k) = some a ∧ a.definition = language k := by
  have eq := installed k
  rw [← first_entry,Option.map_map] at eq
  exact Option.map_eq_some_iff.mp eq

/-- The order of the machine's visits is independent of the order of
the linked premise and its result. -/
theorem text_to_firings (k : CollType) :
    ∃ a : Input k, first (owner k) = some a ∧
      ∀ (r : Row k) (order : Nat → Bool),
        let hit := ScopedContexts.fires .equational order (a.result .empty).program
        hit r.source.expose r.source.observe r.source.result ∧
        hit r.source.call r.source.ask done ∧
        hit (r.image r.source.expose) r.observe (r.image r.source.result) ∧
        hit (r.image r.source.request) r.give (r.image r.source.subject) ∧
        hit (r.image r.source.call) r.ask (r.image done) ∧
        r.transported = {r.descendant} := by
  obtain ⟨a,yes,eq⟩ := received k
  refine ⟨a,yes,fun r order => ?_⟩
  have known {x w y} (check : checkStep .empty (language k) x w = some y) :
      ScopedContexts.fires .equational order (a.result .empty).program x w y := by
    apply (a.firings _ _ _ _ _ _).mpr
    rw [eq]
    exact stepValid_equational_of_presentation _ _
      ((checkStep_eq_some_iff _ _ _).mp check)
  obtain ⟨_,_,give,subject,expose,result⟩ := equivariant r
  exact ⟨known (accepted r.source).1,known (accepted r.source).2.2,
    by rw [expose,result]; exact known (accepted r).1,
    by rw [give,subject]; exact known (accepted r).2.1,emitted a order r eq,r.exact_image⟩

/-- A proof alternative carries the origin and the actual receiving
witness. Identical witnesses can occur at distinct origins. -/
structure Image where
  position : Split
  proof : Witness

def produce (a : Input k) (r : Row k) (source : Witness) : Option Image :=
  letI : DecidableEq Witness := witnessEq
  if source = r.source.ask ∧
      checkStep .empty a.definition r.source.call source = some done ∧
      checkStep .empty a.definition (r.image r.source.call) r.ask = some (r.image done) then
    some ⟨r.descendant,r.ask⟩
  else none

theorem produce_iff {a : Input k} (choice : first (owner k) = some a)
    (r : Row k) (source : Witness) (i : Image) :
    produce a r source = some i ↔
      source = r.source.ask ∧ i.position ∈ r.transported ∧ i.proof = r.ask := by
  obtain ⟨b,hb,lang⟩ := received k
  obtain rfl := Option.some.inj (hb.symm.trans choice)
  unfold produce
  rw [r.exact_image,Finset.mem_singleton]
  split
  · rename_i h
    cases i
    simp [h.1,eq_comm]
  · rename_i h
    constructor
    · intro no
      cases no
    · intro ok
      exfalso
      apply h
      rw [ok.1,lang,(equivariant r).1,(equivariant r).2.1]
      exact ⟨rfl,(accepted r.source).2.2,(accepted r).2.2⟩

theorem wrong_proof :
    ∃ a : Input .hashBag, first "BagEntry" = some a ∧
      let f : Row .hashBag := ⟨.expand,false,by decide⟩
      let g : Row .hashBag := ⟨.expand,true,by decide⟩
      checkStep .empty a.definition f.source.call g.source.ask = some done ∧
      produce a f f.source.ask = some ⟨f.descendant,f.ask⟩ ∧ produce a f g.source.ask = none := by
  obtain ⟨a,h,lang⟩ := received .hashBag
  let f : Row .hashBag := ⟨.expand,false,by decide⟩
  let g : Row .hashBag := ⟨.expand,true,by decide⟩
  refine ⟨a,h,?_,(produce_iff h f _ _).mpr ⟨rfl,?_,rfl⟩,?_⟩
  · rw [lang]
    exact source_occurrences.2.2.2
  · rw [f.exact_image]
    exact Finset.mem_singleton_self _
  · cases e : produce a f g.source.ask with
    | none => rfl
    | some i => exact (source_occurrences.2.1 ((produce_iff h f _ i).mp e).1.symm).elim

/-- Two original Ask matches share one receiving set position. Recording
only the received proof permits the merge. Keeping the original field
assignment as part of the proof refuses it. -/
def setRows (i : Descent.Slot (Finset.range 2)) : Row .hashSet :=
  ⟨.identify,decide (i.val = 1),by cases h : decide (i.val = 1) <;> decide⟩

def keeps {T : Type} (observe : Row .hashSet → T) :=
  ∃ v, ((Descent.identification .hashSet).alignment
    (p := Finset.range 2) (by unfold Descent.OccurrenceMap.Maps; decide +kernel)).Sends
      (fun r t : Row .hashSet => observe r = observe t) (Descent.atOccurrences setRows) v

theorem set_identification :
    (∀ i, checkStep .empty (language .hashSet) (setRows i).call (setRows i).ask = some done) ∧
    keeps Row.ask ∧ ¬ keeps (fun r => (r.source.bindings,r.ask)) := by
  refine ⟨fun i => (accepted (setRows i)).2.2,?_,?_⟩
  · have same (r : Row .hashSet) (h : r.view = .identify) :
        r.ask = (setRows ⟨0,by decide⟩).ask := by
      obtain ⟨v,b,ok⟩ := r
      change v = .identify at h
      subst v
      cases b <;> rfl
    unfold keeps
    apply (Descent.OccurrenceMap.sends_iff id Row.ask (fun _ _ => Iff.rfl) _ _).mpr
    intro c hc d hd eq
    exact (same _ rfl).trans (same _ rfl).symm
  · unfold keeps
    apply Descent.OccurrenceMap.merge_refused id (fun r : Row .hashSet => (r.source.bindings,r.ask))
      (fun _ _ => Iff.rfl) _ _ (c := 0) (c' := 1) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (a := ⟨0,by decide⟩) (a' := ⟨1,by decide⟩)
      (by decide +kernel) (by decide +kernel)
    intro eq
    have ne : (setRows ⟨0,by decide⟩).source.bindings ≠ (setRows ⟨1,by decide⟩).source.bindings := by
      decide +kernel
    exact ne (congrArg Prod.fst eq)

#print axioms set_identification
#print axioms text_to_firings
#print axioms produce_iff
#print axioms wrong_proof

end Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.EntryFirings
