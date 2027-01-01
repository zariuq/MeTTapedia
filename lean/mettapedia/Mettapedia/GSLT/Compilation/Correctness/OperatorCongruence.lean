module

public import Mettapedia.GSLT.Compilation.Correctness.OperatorEquations

/-!
# Congruence of an interpreted operation

Primitive equation images give the full conversion action. A context
over a source operation may become a longer context over the target
operations. The application case asks for congruence in each
argument. A single use lifts at the same place as a contraction.
Repeated uses can move successively. Other constructors act directly.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.HeadRule

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open EquationClosure (Theory Instance Edge level generate)
open DerivedContexts (OneHoleContext)
open Control.OperatorTemplates (Action Linear term build lift_build args)
open LanguageDef.EquationSemantics (DerivedInstance no_derivedInstance_of_no_derived_laws)

variable {env next : Engine.RelationEnv} {l k : Syntax.LanguageDef.Source}
  {f : Action} {x y : Pattern} {T : Theory} {paths : Routes}

private theorem under (c : OneHoleContext) (eq : (generate .schematic next k T).r x y) :
    (generate .schematic next k T).r (c.fill x) (c.fill y) := by
  exact Expansion.under next k T c eq

private theorem argument (linear : Linear f) (c : String) (left right : List Pattern)
    (yes : (generate .schematic next k T).r x y) :
    (generate .schematic next k T).r (build f c (left ++ x :: right))
      (build f c (left ++ y :: right)) := by
  let R := (generate .schematic next k T).r
  have action : R (build f c (left ++ x :: right))
      (build f c ((left ++ x :: right).set left.length y)) := by
    refine lift_build (R := fun a (_ : List Unit) b => R a b) (p := []) (fun _ => ()) (fun _ => ())
      ?_ linear c (xs := left ++ x :: right) (i := left.length) (x := x)
      (by rw [List.getElem?_append_right le_rfl,Nat.sub_self];rfl) ?_
    · exact fun op pre post _ _ _ h => under (.apply op pre .hole post) h
    · exact fun op pre post => under (.apply op pre .hole post) yes
  rwa [List.set_append_right _ _ le_rfl,Nat.sub_self,List.set_cons_zero] at action

def Congruent (f : Action) :=
  ∀ {next : Engine.RelationEnv} {k : Syntax.LanguageDef.Source} {T : Theory}
    {x y : Pattern} (c : String) (left right : List Pattern),
    (generate .schematic next k T).r x y →
    (generate .schematic next k T).r (build f c (left ++ x :: right))
      (build f c (left ++ y :: right))

theorem linear_congruent (yes : Linear f) : Congruent f :=
  fun _ _ _ h => argument yes _ _ _ h

theorem contextual (congruent : Congruent f) (c : OneHoleContext)
    (yes : (generate .schematic next k T).r (term f x) (term f y)) :
    (generate .schematic next k T).r (term f (c.fill x)) (term f (c.fill y)) := by
  induction c with
  | hole => exact yes
  | apply op pre u post ih =>
    simp only [OneHoleContext.fill,term,args,List.map_append,List.map_cons]
    exact congruent op _ _ ih
  | lambda hint u ih => exact under (.lambda hint .hole) ih
  | multiLambda n ns u ih => exact under (.multiLambda n ns .hole) ih
  | substBody u value ih => exact under (.substBody .hole (term f value)) ih
  | substReplacement body u ih => exact under (.substReplacement (term f body) .hole) ih
  | collection c pre u post tail ih =>
    simp only [OneHoleContext.fill,term,args,List.map_append,List.map_cons]
    exact under (.collection c _ .hole _ tail) ih

def NoAlgebras (l : Syntax.LanguageDef.Source) :=
  !l.usesCollection .hashBag && !l.usesCollection .hashSet && !l.hasAlgebraDeclarations

def Carriers (f : Action) (l k : Syntax.LanguageDef.Source) :=
  ∀ x y, DerivedInstance l x y → DerivedInstance k (term f x) (term f y)

theorem noCarriers (h : NoAlgebras l) : Carriers f l k := by
  simp only [NoAlgebras,Bool.and_eq_true,Bool.not_eq_true'] at h
  exact fun x y proof => False.elim
    (no_derivedInstance_of_no_derived_laws h.1.1 h.1.2 h.2 x y proof)

theorem layer (congruent : Congruent f) (checks : laws f paths l k) (carry : Carriers f l k) (n : Nat)
    (eq : (level .schematic env l n).r x y) :
    (level .schematic next k n).r (term f x) (term f y) := by
  cases n with
  | zero => exact congrArg (term f) eq
  | succ n =>
    change Relation.EqvGen (Edge .schematic env l (level .schematic env l n)) x y at eq
    induction eq with
    | rel a b h =>
      cases h with
      | apply ctx work =>
        apply contextual congruent ctx
        rcases work with struct | ⟨e,inside,d,depth,actual⟩
        · exact .rel _ _ (.apply .hole (.inl (carry _ _ struct)))
        · obtain ⟨route,ok⟩ := obligation checks inside d
          exact discharge ok actual
    | refl => exact .refl _
    | symm _ _ _ a => exact .symm _ _ a
    | trans _ _ _ _ _ a b => exact .trans _ _ _ a b

theorem conversion (congruent : Congruent f) (checks : laws f paths l k) (carry : Carriers f l k)
    (eq : Equivalent env l x y) : Equivalent next k (term f x) (term f y) := by
  obtain ⟨n,h⟩ := eq
  exact ⟨n,layer congruent checks carry _ h⟩

#print axioms layer
#print axioms conversion

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.HeadRule
