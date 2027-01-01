module

public import Mettapedia.GSLT.Compilation.Correctness.MovementOrigins

/-!
# All readings of a mixed declaration

An omitted type can be any well-formed sort over the declared
vocabulary. At an ambiguous occurrence of a collection, every
compatible presentation stays available. A shared sort unknown
has one assignment for the whole declaration.

Under a binder, a bare step or path premise inherits the input
telescope computed at the chosen sorts. The producer uses the
unifier to decide determined sorts and enumerates its residual
variables. Each such assignment is checked again for formation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Movements

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource.Movements (Movement Section)
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern TypeExpr)
open ParametricDecode (Rule Context heads)
open JudgmentViews (views)
open CollectionViews (term)
open SortEnumeration (choices sorts)

variable (l : LanguageDef.Source)

def written := l.terms.flatMap (fun rule => rule.params.map (·.typeExpr))

def Available (s : TypeExpr) :=
  s ∈ written l ∨
    ∃ t : Ty (heads (SortEnumeration.ordinaryFamilies l.typeNames)) (Parameter []),
      t.expr.toTypeExpr? = some s

def stock (n : Nat) := (SortEnumeration.ordinary l.typeNames n ++ written l).eraseDups

theorem stocked {s : TypeExpr} {n} (found : s ∈ stock l n) : Available l s := by
  simp only [stock,List.mem_eraseDups,List.mem_append] at found
  rcases found with issued | present
  · obtain ⟨t,_,ok⟩ := List.mem_filterMap.mp issued
    exact .inr ⟨t,ok⟩
  · exact .inl present

theorem stocked_from {s : TypeExpr} (ready : Available l s) :
    ∃ n, ∀ k ≥ n, s ∈ stock l k := by
  rcases ready with declared | ⟨t,ok⟩
  · exact ⟨0,fun _ _ => by simp [stock,declared]⟩
  · obtain ⟨n,h⟩ := SortEnumeration.sorts_eventually _ _ t
    refine ⟨n,fun k le => List.mem_eraseDups.mpr (List.mem_append_left _ ?_)⟩
    exact List.mem_filterMap.mpr ⟨t,h k le,ok⟩

def Expresses (m v : Movement) :=
  ∃ (δ : List (String × TypeExpr)), δ.map Prod.fst = missing m ∧
    (∀ a ∈ δ, Available l a.2) ∧
    ∃ ps ∈ m.premises.mapM (conditions l), ∃ x ∈ term (views l) m.left,
      ∃ y ∈ term (views l) m.right,
        {m with context := m.context ++ δ,premises := ps,left := x,right := y} = v

theorem expressed {m v : Movement} {n : Nat} (found : v ∈ readings l m n) :
    Expresses l m v := by
  simp only [readings,bind,pure,List.mem_flatMap,List.mem_singleton] at found
  obtain ⟨δ,used,ps,hps,x,hx,y,hy,rfl⟩ := found
  obtain ⟨names,types⟩ := FormationChoices.mem_contexts.mp used
  exact ⟨δ,names,fun a h => stocked l (types a h),ps,hps,x,hx,y,hy,rfl⟩

theorem expressed_from {m v : Movement} (valid : Expresses l m v) :
    ∃ n, ∀ k ≥ n, v ∈ readings l m k := by
  obtain ⟨δ,names,types,ps,hps,x,hx,y,hy,rfl⟩ := valid
  obtain ⟨n,seen⟩ := SortEnumeration.together (P := fun a k => a.2 ∈ stock l k)
    (xs := δ) (fun a h => stocked_from l (types a h))
  refine ⟨n,fun k le => ?_⟩
  simp only [readings,bind,pure,List.mem_flatMap,List.mem_singleton]
  exact ⟨δ,FormationChoices.mem_contexts.mpr ⟨names,seen k le⟩,ps,hps,x,hx,y,hy,rfl⟩

variable (c : Context)

abbrev Declaration := Scheme (heads c.families) Rule

def place (s : Declaration c) (p : SortInference.Problem (heads c.families) (Parameter s.names))
    (ts : List (Ty (heads c.families) (Parameter s.names))) : Option (Declaration c) := do
  let atSite ← ImplicitArguments.readScopes p ts
  return {s with body := {s.body with hypotheses := inheritScope atSite.inputs s.body.hypotheses}}

def placements (n : Nat) (m : Movement) : List (Declaration c) :=
  match prepare _ m with
  | .error _ => []
  | .ok s =>
    match SortInference.constraints c.signature s.body with
    | .error _ => []
    | .ok p => (choices p (sorts c.families s.names n)).filterMap (place c s p)

def Placed (m : Movement) (r : Declaration c) :=
  ∃ s : Declaration c, prepare _ m = .ok s ∧
    ∃ p, SortInference.constraints c.signature s.body = .ok p ∧
      ∃ ts, FamilyFormation.Solved p ts ∧ place c s p ts = some r

theorem placed {m : Movement} {r : Declaration c} {n} (found : r ∈ placements c n m) :
    Placed c m r := by
  unfold placements at found
  split at found
  · contradiction
  · rename_i s read
    split at found
    · contradiction
    · rename_i p constrained
      obtain ⟨ts,seen,put⟩ := List.mem_filterMap.mp found
      exact ⟨s,read,p,constrained,ts,SortEnumeration.solves _ seen,put⟩

theorem placed_from {m : Movement} {r : Declaration c} (ok : Placed c m r) :
    ∃ n, ∀ k ≥ n, r ∈ placements c k m := by
  obtain ⟨s,read,p,constrained,ts,solved,put⟩ := ok
  obtain ⟨n,h⟩ := SortEnumeration.choices_eventually c.families s.names solved
  refine ⟨n,fun k le => ?_⟩
  simp only [placements,read,constrained]
  exact List.mem_filterMap.mpr ⟨ts,h k le,put⟩

def alternativesAt (n : Nat) : Statement → List (Declaration c)
  | .inference r => (JudgmentFormation.options l c.signature r).filterMap fun candidate =>
    (JudgmentFormation.inference _ candidate).toOption
  | .movement m => (readings l m n).flatMap (placements c n)

def Reading : Statement → Declaration c → Prop
  | .inference r,t => ∃ v ∈ JudgmentViews.alternatives l r,
    JudgmentFormation.inference _ v = .ok t
  | .movement m,t => ∃ v, Expresses l m v ∧ Placed c v t

theorem listed {s : Statement} {r : Declaration c} {n : Nat}
    (seen : r ∈ alternativesAt l c n s) : Reading l c s r := by
  cases s with
  | inference h =>
    obtain ⟨v,choice,read⟩ := List.mem_filterMap.mp seen
    exact ⟨v,(JudgmentFormation.options_iff ..).mp choice,(option_iff ..).mp read⟩
  | movement m =>
    obtain ⟨v,choice,put⟩ := List.mem_flatMap.mp seen
    exact ⟨v,expressed l choice,placed c put⟩

theorem listed_from {s : Statement} {r : Declaration c} (ok : Reading l c s r) :
    ∃ n, ∀ k ≥ n, r ∈ alternativesAt l c k s := by
  cases s with
  | inference h =>
    obtain ⟨v,choice,read⟩ := ok
    exact ⟨0,fun _ _ => List.mem_filterMap.mpr
      ⟨v,(JudgmentFormation.options_iff ..).mpr choice,(option_iff ..).mpr read⟩⟩
  | movement m =>
    obtain ⟨v,choice,put⟩ := ok
    obtain ⟨i,one⟩ := expressed_from l choice
    obtain ⟨j,two⟩ := placed_from c put
    exact ⟨max i j,fun k le => List.mem_flatMap.mpr
      ⟨v,one k (le_trans (le_max_left ..) le),two k (le_trans (le_max_right ..) le)⟩⟩

theorem reading_name {s : Statement} {r : Declaration c} (ok : Reading l c s r) :
    r.body.label = s.name := by
  cases s with
  | inference h =>
    obtain ⟨a,choice,read⟩ := ok
    exact (Proofs.inference_label _ a r read).trans (JudgmentViews.positions l choice).1
  | movement m =>
    obtain ⟨v,view,a,read,p,_,ts,_,placedAt⟩ := ok
    obtain ⟨i,visible⟩ := expressed_from l view
    simp only [place,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at placedAt
    obtain ⟨_,_,rfl⟩ := placedAt
    exact (label v read).trans (shape l (visible i le_rfl)).1

end Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Movements

#print axioms Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Movements.listed_from
#print axioms Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Movements.reading_name
