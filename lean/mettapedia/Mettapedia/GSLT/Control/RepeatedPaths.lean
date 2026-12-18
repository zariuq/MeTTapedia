module

public import Mettapedia.GSLT.Control.RepeatedArguments
public import Mettapedia.GSLT.Control.FrameEnumeration
public import Mettapedia.GSLT.Control.FramedCoherence

/-!
# Lifting a copied computation through a binder

A step under a binder has to be available for all sufficiently fresh
openings. To transport a path we take one fresh opening for the whole
path and reclose each intermediate. The same finite support argument
as for a single contraction gives every other fresh opening at each
new address. No closure assumption on the ambient terms is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.OperatorTemplates.Repetition

open Mettapedia.OSLF.MeTTaIL Syntax
open Substitution (freeVars)
open LanguageDef.NamedFreeContext (closeNames openNames closeNames_openNames)
open Relation (TransGen ReflTransGen)

structure Places (G : FrameSet) : Prop where
  arg : ∀ c xs i, G.argument () c xs i = some ()
  binder : ∀ c xs i, G.port () c xs i = some (fun _ => ())
  member : ∀ k xs tail i, G.element () k xs tail i = some ()

variable (G : FrameSet) (R : Pattern → Pattern → Prop) (n : Nat)

def Move (x y : Pattern) :=
  Vacant 0 n x ∧ Vacant 0 n y ∧ ∃ a, FramedAt G R x a y

def AtArgument (x y : Pattern) :=
  Vacant 0 n x ∧ Vacant 0 n y ∧
  ∀ c left right, ∃ a, FramedAt G R (.apply c (left ++ x :: right)) a
    (.apply c (left ++ y :: right))

abbrev Clear (xs : List Pattern) := ∀ x ∈ xs, Vacant 0 n x

variable {G R n} {x y b t : Pattern} {m : Nat}

theorem underArg (places : Places G) (h : TransGen (Move G R n) x y) :
    TransGen (AtArgument G R n) x y := by
  refine TransGen.closed (fun a z one => ?_) _ _ h
  obtain ⟨left,right,p,hit⟩ := one
  refine .single ⟨left,right,fun c pre post => ?_⟩
  have seen := FramedAt.argument (i := pre.length) (places.arg c (pre ++ a :: post) _)
    (by rw [List.getElem?_append_right le_rfl,Nat.sub_self]; rfl) hit
  rw [List.set_append_right _ _ le_rfl,Nat.sub_self,List.set_cons_zero] at seen
  exact ⟨_,seen⟩

theorem underPort (places : Places G) {literals : List String}
    (names : FrameEnumeration.Supported G R literals)
    (binder : binderOf b = some (m,t)) (xs : List String) (len : xs.length = m)
    (unique : xs.Nodup)
    (fresh : ∀ a ∈ xs, a ∉ literals ∧ a ∉ freeVars t ∧ a ∉ freeVars y)
    (h : TransGen (Move G R (n+m)) (openNames 0 xs t) (openNames 0 xs y)) :
    TransGen (AtArgument G R n) b (withBody b y) := by
  subst m
  let back (u : Pattern) := withBody b (closeNames 0 xs u)
  have project (u : Pattern) (ok : Vacant 0 (n+xs.length) u) :
      Vacant 0 n (back u) ∧ openNames 0 xs (closeNames 0 xs u) = u := by
    obtain ⟨closed,opened⟩ := Vacant.closing xs ok
    refine ⟨?_,opened⟩
    rcases binderOf_eq_some binder with ⟨tag,rfl,depth⟩ | ⟨nms,rfl⟩
    · simp only [back,withBody_lambda,Vacant.lambda_iff]
      rwa [depth] at closed
    · exact (Vacant.multi_iff _ _ _).mpr closed
  have lifts (u v : Pattern) (one : Move G R (n+xs.length) u v) :
      AtArgument G R n (back u) (back v) := by
    obtain ⟨here,there,p,step⟩ := one
    obtain ⟨first,enter⟩ := project u here
    obtain ⟨last,leave⟩ := project v there
    refine ⟨first,last,fun c pre post => ?_⟩
    have read : binderOf (back u) = some (xs.length,closeNames 0 xs u) := by
      rcases binderOf_eq_some binder with ⟨_,rfl,depth⟩ | ⟨_,rfl⟩
      · simp [back,depth]
      · rfl
    have site := FrameEnumeration.enter names (i := pre.length) (out := closeNames 0 xs v)
      (places.binder c (pre ++ back u :: post) _)
      (by rw [List.getElem?_append_right le_rfl,Nat.sub_self];rfl)
      read unique (enter.symm ▸ step : FramedAt G R (openNames 0 xs (closeNames 0 xs u)) p v)
      ((FrameEnumeration.close_iff _ _ _ _ _ unique).mpr
        ⟨fun z hz => ⟨(fresh z hz).1,not_mem_freeVars_closeNames _ _ _ _ hz,
          not_mem_freeVars_closeNames _ _ _ _ hz⟩,leave⟩)
    rw [List.set_append_right _ _ le_rfl,Nat.sub_self,List.set_cons_zero] at site
    have equal : withBody (back u) (closeNames 0 xs v) = back v := by
      rcases binderOf_eq_some binder with ⟨_,rfl,_⟩ | ⟨_,rfl⟩ <;> rfl
    rw [equal] at site
    exact ⟨_,site⟩
  have start : back (openNames 0 xs t) = b := by
    unfold back
    rw [closeNames_openNames _ _ _ unique (fun a h => (fresh a h).2.1)]
    rcases binderOf_eq_some binder with ⟨_,rfl,_⟩ | ⟨_,rfl⟩ <;> rfl
  have finish : back (openNames 0 xs y) = withBody b y := by
    unfold back
    rw [closeNames_openNames _ _ _ unique (fun a h => (fresh a h).2.2)]
  have moved : TransGen (AtArgument G R n) (back (openNames 0 xs t)) (back (openNames 0 xs y)) :=
    TransGen.lift back lifts _ _ h
  rwa [start,finish] at moved

#print axioms underPort

end Mettapedia.GSLT.Control.OperatorTemplates.Repetition
