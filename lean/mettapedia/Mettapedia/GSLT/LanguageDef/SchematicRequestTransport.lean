module

public import Mettapedia.GSLT.LanguageDef.SchematicResultTransport

/-!
# Transport of shared unknowns in a request

Variables first supplied by a premise are read from the same assignment
on both sides. A reply is brought back to the original binding site
before it is compared or shared with a later premise.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SchematicTransport

open Mettapedia.OSLF.MeTTaIL
open Syntax Match ReferenceStep
open StructuralRenamingSemantics (mapBindings)
open SymbolMapSimulation (lookup_mapBindings mergeBindings_mapBindings_of_some)

variable (s : LanguageDefSymbolMap)

theorem missing (bs x) :
    Inputs.missing (mapBindings s bs) (mapPattern s x) = Inputs.missing bs x := by
  simp only [Inputs.missing,names,lookup_mapBindings,Option.isNone_map]

theorem additions (xs : List String) (bs) :
    Supports (mapBindings s) (Inputs.additions xs bs) (Inputs.additions xs (mapBindings s bs)) := by
  induction xs with
  | nil => exact Supports.pure rfl
  | cons x xs ih =>
    unfold Inputs.additions at ih ⊢
    rw [List.mapM_cons,List.mapM_cons,lookup_mapBindings]
    cases bs.lookup x with
    | none => exact fun _ h => by cases h
    | some p =>
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
      exact ih.bind fun _ => Supports.pure rfl

theorem enter (bs x result) :
    Supports (mapBindings s) (Inputs.schematic.enter? bs x result)
      (Inputs.schematic.enter? (mapBindings s bs) (mapPattern s x) (mapBindings s result)) := by
  simp only [Inputs.enter?,missing]
  exact (additions s _ _).bind fun _ _ => mergeBindings_mapBindings_of_some s

theorem resolve (bs x out result) :
    Supports (mapBindings s) (Inputs.schematic.resolve? bs x out result)
      (Inputs.schematic.resolve? (mapBindings s bs) (mapPattern s x)
        (mapBindings s out) (mapBindings s result)) :=
  (enter s bs x result).bind fun _ _ => (agrees s).merge

variable {s} {f g : Frame} (m : Frames s f g) (role : Reserved s)

theorem Addresses.none_iff {a b} (h : Addresses s a b) : a = .none ↔ b = .none := by
  cases h <;> simp

include m role in
theorem Frames.send (bs d x) :
    Supports (mapPattern s) (Inputs.schematic.send f bs d x)
      (Inputs.schematic.send g (mapBindings s bs) d (mapPattern s x)) := by
  simp only [Inputs.send]
  by_cases h : f.address = none
  · rw [m.address.none_iff.mp h,h]
    exact applyMoved s m.sites bs d x
  · have j := mt m.address.none_iff.mpr h
    obtain ⟨_,atF⟩ := Option.ne_none_iff_exists'.mp h
    obtain ⟨_,atG⟩ := Option.ne_none_iff_exists'.mp j
    rw [atF,atG]
    exact m.instantiate role _ _ _ _ _

include m role in
theorem Frames.request (bs d x result) :
    Supports (mapPattern s) (Inputs.schematic.request? f bs d x result)
      (Inputs.schematic.request? g (mapBindings s bs) d (mapPattern s x) (mapBindings s result)) :=
  (enter s bs x result).bind fun extra => m.send role extra d x

include m role in
theorem Frames.outputs (d x value bs) {newer : Option Bindings} (ready : Supports (mapBindings s) bs newer) :
    Included s (Inputs.schematic.outputs f d x value bs)
      (Inputs.schematic.outputs g d (mapPattern s x) (mapPattern s value) newer) := by
  simp only [Inputs.outputs]
  by_cases h : f.address = none
  · rw [m.address.none_iff.mp h,h]
    refine term (agrees s) ?_ _ _ _ _
    intro y path e t u
    simp only [Inputs.atBinding,m.sites _]
    exact move s
  · have j := mt m.address.none_iff.mpr h
    obtain ⟨_,atF⟩ := Option.ne_none_iff_exists'.mp h
    obtain ⟨_,atG⟩ := Option.ne_none_iff_exists'.mp j
    rw [atF,atG]
    cases bs with
    | none => exact List.nil_sublist _
    | some values =>
      rw [ready rfl]
      exact term (agrees s) (m.compareAt role values 1) _ _ _ _

include m role in
theorem Frames.offer (bs : Bindings) : ∀ i args,
    Supports (List.map (mapPattern s)) (f.offer bs i args)
      (g.offer (mapBindings s bs) i (args.map (mapPattern s)))
  | _, [] => Supports.pure rfl
  | i,x::xs => by
    simp only [Frame.offer,List.map_cons,m.depth]
    exact (m.instantiate role i bs [] f.depth x).cons (Frames.offer bs (i+1) xs)

include m in
theorem Frames.backwards (port : Nat) :
    Reads s (fun x path d => (f.backward port x path d).act)
      (fun x path d => (g.backward port x path d).act) := by
  intro x path d t u
  simp only [Frame.backward,m.address.usage m.sites]
  exact act s _

include m role in
theorem Frames.receive (bs i p v) :
    Included s (f.receive bs i p v)
      (g.receive (mapBindings s bs) i (mapPattern s p) (mapPattern s v)) := by
  have cmp := term (agrees s) (m.compareAt role bs i) [] f.depth p v
  cases p <;> simp only [Frame.receive,mapPattern,lookup_mapBindings,m.depth] <;> try exact cmp
  rename_i x
  cases bs.lookup x with
  | none => exact term (equal s) (m.backwards i) [] f.depth (.fvar x) v
  | some held =>
    simp only [Option.map_some]
    split
    · rename_i ok
      cases seen : (f.sending bs i x [] f.depth).act held with
      | none => rw [seen] at ok; cases ok
      | some w =>
        rw [seen] at ok
        rw [m.sending role i bs x [] _ held seen]
        simp only [Option.any_some,agrees s v w ok,ite_true]
        exact .refl _
    · exact List.nil_sublist _

include m role in
theorem Frames.fields : ∀ bs i xs ys,
    Included s (f.readFields bs i xs ys)
      (g.readFields (mapBindings s bs) i (xs.map (mapPattern s)) (ys.map (mapPattern s)))
  | _,_,[],[] => by simp only [Frame.readFields,List.map_nil]; exact .refl _
  | _,_,[],_::_ | _,_,_::_,[] => by simp only [Frame.readFields,List.map_nil,List.map_cons]; exact .refl _
  | bs,i,x::xs,y::ys => by
    rw [Frame.readFields,List.map_cons,List.map_cons,Frame.readFields]
    apply (m.receive role bs i x y).extend
    intro first
    cases joined : mergeBindings bs first with
    | none => exact List.nil_sublist _
    | some current =>
      rw [mergeBindings_mapBindings_of_some s joined]
      exact (Frames.fields current (i+1) xs ys).filter fun _ _ => mergeBindings_mapBindings_of_some s
termination_by _ _ xs _ => xs.length

#print axioms Frames.request
#print axioms Frames.outputs
#print axioms Frames.fields

end Mettapedia.GSLT.LanguageDef.SchematicTransport
