module

public import Mettapedia.GSLT.Control.TemplateFrames
public import Mettapedia.GSLT.Control.SelectedFiring

/-!
# Transport of a selected witness through operation templates

The new address follows the chosen image of the operation. The same
sequence of fresh openings remains available. The selected root proof
can change, so long as it establishes the image of the actual redex
and contractum. All other fresh openings are justified separately.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.OperatorTemplates

open Mettapedia.OSLF.MeTTaIL Syntax
open LanguageDef.NamedFreeContext (openNames)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Selector Address partOf_map restOf_map)

universe u v

variable {D : Type u} {E : Type v} {F G : FrameSet} {f : Action}
    {P : Pattern → D → Pattern → Prop} {Q : Pattern → E → Pattern → Prop}

def retain (f : Action) (p : Focus D) (d : E) : Focus E :=
  ⟨p.openings,term f p.first,d,term f p.last⟩

namespace Frames

variable (m : Frames f F G)
include m

theorem surround {w : Focus E} (c left right x y p) (inside : Selected G Q x p y w) :
    Selected G Q (.apply c (left ++ x :: right)) (.argument left.length :: p)
      (.apply c (left ++ y :: right)) w := by
  have hit := Selected.argument (i := left.length)
    (m.argument c (left ++ x :: right) _)
    (by rw [List.getElem?_append_right le_rfl,Nat.sub_self]; rfl) inside
  rwa [List.set_append_right _ _ le_rfl,Nat.sub_self,List.set_cons_zero] at hit

end Frames

theorem Slices.selected (m : Slices f F G (enabled P)) (root : ∀ x y, enabled P x y → enabled Q (term f x) (term f y))
    {x y : Pattern} {a : Address} {p : Focus D} (hit : Selected F P x a y p)
    {d : E} (chosen : Q (term f p.first) d (term f p.last)) :
    Selected G Q (term f x) (address f x a) (term f y) (retain f p d) := by
  induction hit with
  | root => exact .root chosen
  | @argument c xs i x y a p _ atX _ ih =>
    simp only [term,args,List.map_set,address,descend,atX,Option.map_some]
    rw [show xs.length = (xs.map (term f)).length by simp]
    refine lift_build (R := fun u r v => Selected G Q u r v (retain f p d))
      Selector.argument Selector.argument m.ordinary.surround m.ordinary.linear c
      (xs := xs.map (term f)) (i := i) (x := term f x) (by rw [List.getElem?_map,atX];rfl) ?_
    exact fun _ _ _ => m.ordinary.surround _ _ _ _ _ _ (ih chosen)
  | @port c xs i b n body out a p opened avoid ns _ atB binder all len distinct fresh _ ih =>
    simp only [term,args,List.map_set,address,descend,atB,Option.bind_eq_bind,Option.bind_some,binder,
      Option.pure_def,replace f binder]
    rw [show xs.length = (xs.map (term f)).length by simp]
    refine lift_build (R := fun u r v => Selected G Q u r v (retain f (p.under ns) d))
      Selector.argument Selector.port m.ordinary.surround m.ordinary.linear c
      (xs := xs.map (term f)) (i := i) (x := term f b) (by rw [List.getElem?_map,atB];rfl) ?_
    intro op left right
    have generic : ∀ ys : List String, ys.length = n → ys.Nodup → (∀ z ∈ ys, z ∉ avoid) →
        FramedAt G (enabled Q) (openNames 0 ys (term f body)) (address f body a)
          (openNames 0 ys (term f out)) :=
      fun ys count unique free => by
        simpa only [names,address_names] using m.addressed root (all ys count unique free)
    have one := ih chosen
    rw [names,address_names,names] at one
    have step := Selected.port (i := left.length) avoid ns
      (m.ordinary.port op (left ++ term f b :: right) _)
      (by rw [List.getElem?_append_right le_rfl,Nat.sub_self]; rfl)
      (bind f binder) generic len distinct fresh one
    rw [List.set_append_right _ _ le_rfl,Nat.sub_self,List.set_cons_zero] at step
    exact step
  | consume ok atX _ ih =>
    simp only [term,args,List.map_set,address,descend,atX,Option.map_some,List.singleton_append]
    exact .consume (m.ordinary.element ok) (by rw [List.getElem?_map,atX]; rfl) (ih chosen)
  | keep ok atX _ ih =>
    simp only [term,args,List.map_cons,address,descend,atX,Option.map_some,List.singleton_append]
    exact .keep (m.ordinary.element ok) (by rw [List.getElem?_map,atX]; rfl) (ih chosen)
  | group ok kind cut h =>
    obtain ⟨v,frame,law⟩ := m.group ok
    obtain ⟨pack,splice⟩ := law ⟨_,h⟩
    simp only [term,args,List.map_append,← restOf_map,splice,retain,pack,← partOf_map] at chosen ⊢
    exact .group frame kind (by rwa [List.length_map]) chosen
  | segment ok seg h =>
    obtain ⟨v,frame,law⟩ := m.group ok
    obtain ⟨pack,splice⟩ := law ⟨_,h⟩
    simp only [term,args,List.map_append,List.map_take,List.map_drop,splice,retain,pack] at chosen ⊢
    exact .segment frame (by rwa [List.length_map]) chosen

theorem Frames.selected (m : Frames f F G) (root : ∀ x y, enabled P x y → enabled Q (term f x) (term f y))
    {x y : Pattern} {a : Address} {p : Focus D} (hit : Selected F P x a y p)
    {d : E} (chosen : Q (term f p.first) d (term f p.last)) :
    Selected G Q (term f x) (address f x a) (term f y) (retain f p d) :=
  (m.slices (enabled P)).selected root hit chosen

#print axioms Slices.selected
#print axioms Frames.selected

end Mettapedia.GSLT.Control.OperatorTemplates
