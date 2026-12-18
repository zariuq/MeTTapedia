module

public import Mettapedia.GSLT.LanguageDef.SortExtension

/-!
# Collection splices in an open signature

A collection with a remainder has one slot for each explicit member,
then a slot for a collection of the same kind at the same element sort.
These structural sites are disjoint from all authored operation sites,
including one whose display text is the ellipsis. Closed terms need only
the original collection operator.

The arity and the result sort commute with a change of sort parameters.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Parametric.CollectionSplices

open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
variable {H : Sorts} {V W : Type}

structure Splice where
  kind : CollType
  length : Nat

def scheme (H : Sorts) (p : Splice) : Scheme H Constructor :=
  let a := (Ty.param ⟨"A",by simp⟩ : Ty H (Parameter ["A"]))
  let whole := Ty.collection p.kind a
  let members := List.replicate p.length (Field.mk "member" [] a)
  ⟨["A"], by decide, ⟨"...",members ++ [⟨"rest",[],whole⟩],whole,[]⟩⟩

variable (cs : Schemes H Constructor)

def extend : Schemes H Constructor where
  Site := cs.Site ⊕ Splice
  entry := Sum.elim cs.entry (scheme H)

def inclusion : Inclusion (H := H) (K := H) (fun _ _ h => h) cs (extend cs) where
  site := Sum.inl
  injective := fun _ _ h => Sum.inl.inj h
  entry i := by
    change cs.entry i = _
    cases cs.entry i with
    | mk vars distinct body =>
      have identity : Ty.weaken (H := H) (K := H) (V := Parameter vars) (fun _ _ h => h) = id :=
        by funext a; rfl
      have fields : Field.map (S := Ty H (Parameter vars)) id = id := by
        funext p; exact Field.map_id p
      simp [Scheme.weaken, identity, fields, Constructor.map]

/-- Every old application has the same site, arguments and sorts on
the left arm. -/
def authored (u : Occurrence cs V) : Occurrence (extend cs) V :=
  ⟨.inl u.index,u.arguments⟩

def spread (p : Splice) (a : Ty H V) : Occurrence (extend cs) V :=
  ⟨.inr p,fun _ => a⟩

theorem disjoint (u : Occurrence cs V) (p : Splice) (a : Ty H V) :
    authored cs u ≠ spread cs p a := by
  intro eq
  have clash := congrArg Occurrence.index eq
  contradiction

theorem spread_arity (p : Splice) (a : Ty H V) :
    (spread cs p a).arity Constructor.fields =
      List.replicate p.length ([],a) ++ [([],Ty.collection p.kind a)] := by
  simp [Occurrence.arity,Occurrence.fields,spread,extend,scheme,Field.arity,Field.map]

theorem spread_result (p : Splice) (a : Ty H V) :
    Constructor.resultAt (spread cs p a) = Ty.collection p.kind a := by
  simp [Constructor.resultAt,spread,extend,scheme]

theorem spread_subst (p : Splice) (a : Ty H V) (σ : V → Ty H W) :
    (spread cs p a).subst σ = spread cs p (a.subst σ) := by
  simp [spread,Occurrence.subst,Function.comp_def]

end Mettapedia.GSLT.LanguageDef.Parametric.CollectionSplices
