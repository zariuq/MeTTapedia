module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedNativeTyped
public import Mettapedia.GSLT.Compilation.Correctness.TypedConversionExecution
public import Mettapedia.GSLT.Compilation.Correctness.TypedConversionReplay

/-!
# Transporting the selected answers and internal conversions

The ordinary Witness forgets the chosen provider tuple as well as a
child's redex, contractum and matching representative. A typed receipt
retains these values. Interpret every one of them before asking the
receiving machine to replay this same tree. Equation proofs between a
fixed pair of representatives are a further observation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Image

open Mettapedia.OSLF.MeTTaIL Syntax
open TypedConversion (Query Passage)
open TypedConversion renaming Tree → Receipt
open ConversionReads (Ports)
open ContextSubstitution (substitute lift)

variable {I J K : Type} (f g : Image) (site : I → J)

/-- An arbitrary simultaneous substitution may act below any number
of local binders. Apply naturality to the enclosing abstraction. -/
theorem binder (σ : ContextSubstitution.Assignment) (depth : Nat) (t : Pattern) :
    f.plan.term (substitute (lift depth σ) t) =
      substitute (lift depth (f.plan.term ∘ σ)) (f.plan.term t) := by
  have same := f.plan.natural.substituteAt σ (.multiLambda depth [] t)
  rw [ContextSubstitution.substitute,f.plan.natural.groupAt,f.plan.natural.groupAt,
    ContextSubstitution.substitute] at same
  exact (Pattern.multiLambda.inj same).2.2

def use (q : RelationReads.Use) : RelationReads.Use :=
  ⟨f.relation q.relation,q.request.map f.plan.term,q.result.map f.plan.term⟩

def query (q : Query) : Query :=
  ⟨f.use q.use,q.shown.map f.plan.term,Expansion.values f.plan.term q.extra,
    q.filled.map f.plan.term⟩

def passage (p : Passage) : Passage :=
  ⟨f.plan.term p.input,f.plan.term p.redex,f.plan.term p.contractum,
    f.plan.term p.output,f.plan.term p.shown⟩

def ports (qs : Ports) : Ports :=
  ⟨qs.queries.map f.use,qs.equalities.map (Prod.map f.plan.term f.plan.term)⟩

mutual
def tree : Receipt I → Receipt J
  | .rule i bs ws => .rule (site i) (Expansion.values f.plan.term bs) (forest ws)
  | .fresh bs => .fresh (Expansion.values f.plan.term bs)
  | .query q bs => .query (f.query q) (Expansion.values f.plan.term bs)
  | .call p w matched z =>
    .call (f.passage p) (tree w) (Expansion.values f.plan.term matched)
      (Expansion.values f.plan.term z)
  | .each ws => .each (forest ws)

def forest : List (Receipt I) → List (Receipt J)
  | [] => []
  | w :: ws => tree w :: forest ws
end

theorem use_comp (q : RelationReads.Use) : (f.comp g).use q = g.use (f.use q) := by
  simp only [use,List.map_map]
  rfl

theorem query_comp (q : Query) : (f.comp g).query q = g.query (f.query q) := by
  simp only [query,use_comp,List.map_map,show (f.comp g).plan = f.plan.comp g.plan from rfl,
    Plan.values_comp]
  rfl

theorem passage_comp (p : Passage) : (f.comp g).passage p = g.passage (f.passage p) := rfl

variable (next : J → K)

mutual
theorem tree_comp : ∀ w, (f.comp g).tree (next ∘ site) w = g.tree next (f.tree site w)
  | .rule .. => by
    simp only [tree,forest_comp,Function.comp_apply,show (f.comp g).plan = f.plan.comp g.plan from rfl,
      Plan.values_comp]
  | .fresh .. => by simp only [tree,comp,Plan.values_comp]
  | .query .. => by
    simp only [tree,query_comp,show (f.comp g).plan = f.plan.comp g.plan from rfl,Plan.values_comp]
  | .call .. => by
    simp only [tree,passage_comp,tree_comp,show (f.comp g).plan = f.plan.comp g.plan from rfl,
      Plan.values_comp]
  | .each .. => by simp only [tree,forest_comp]

theorem forest_comp : ∀ ws,
    (f.comp g).forest (next ∘ site) ws = g.forest next (f.forest site ws)
  | [] => rfl
  | _ :: _ => by simp only [forest,tree_comp,forest_comp]
end

theorem query_id (q : Query) : identity.query q = q := by
  obtain ⟨⟨_,_,_⟩,_,_,_⟩ := q
  simp [query,use,show identity.plan.term = id from rfl,Expansion.values_id,
    show identity.relation = id from rfl]

mutual
theorem tree_id : ∀ w : Receipt I, identity.tree id w = w
  | .rule .. => by
    simp only [tree,forest_id,show identity.plan.term = id from rfl,Expansion.values_id,id_eq]
  | .fresh .. => by simp only [tree,show identity.plan.term = id from rfl,Expansion.values_id]
  | .query .. => by
    simp only [tree,query_id,show identity.plan.term = id from rfl,Expansion.values_id]
  | .call p .. => by
    simp only [tree,tree_id,show identity.plan.term = id from rfl,Expansion.values_id]
    rfl
  | .each .. => by simp only [tree,forest_id]

theorem forest_id : ∀ ws : List (Receipt I), identity.forest id ws = ws
  | [] => rfl
  | _ :: _ => by simp only [forest,tree_id,forest_id]
end

mutual
theorem visits : ∀ w, (f.tree site w).visits = w.visits.map site
  | .rule .. => by simp only [tree,TypedConversion.Tree.visits,sites,List.map_cons]
  | .fresh .. | .query .. => rfl
  | .call _ w .. => visits w
  | .each ws => sites ws

theorem sites : ∀ ws, TypedConversion.Tree.sites (f.forest site ws) = (TypedConversion.Tree.sites ws).map site
  | [] => rfl
  | _ :: _ => by simp only [forest,TypedConversion.Tree.sites,visits,sites,List.map_append]
end

section Ordinals
variable (before : I → Nat) (after : J → Nat)

mutual
theorem witness (position : ∀ i, after (site i) = f.plan.site (before i)) : ∀ w, (f.tree site w).witness after = f.plan.proof (w.witness before)
  | .rule .. => by simp only [tree,TypedConversion.Tree.witness,Plan.proof,position,witnesses position]
  | .fresh .. | .query .. => rfl
  | .call .. => by simp only [tree,TypedConversion.Tree.witness,Plan.proof,witness position,passage]
  | .each ws => by simp only [tree,TypedConversion.Tree.witness,Plan.proof,witnesses position]

theorem witnesses (position : ∀ i, after (site i) = f.plan.site (before i)) : ∀ ws,
    TypedConversion.Tree.witnesses after (f.forest site ws) = f.plan.proofs (TypedConversion.Tree.witnesses before ws)
  | [] => rfl
  | _ :: _ => by simp only [forest,TypedConversion.Tree.witnesses,witness position,witnesses position,Plan.proofs]
end

end Ordinals

theorem ports_join (s t : Ports) :
    f.ports (TypedConversion.Tree.join s t) = TypedConversion.Tree.join (f.ports s) (f.ports t) := by
  simp [ports,TypedConversion.Tree.join]

theorem zip (xs ys : List Pattern) :
    (xs.map f.plan.term).zip (ys.map f.plan.term) =
      (xs.zip ys).map (Prod.map f.plan.term f.plan.term) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih => cases ys <;> simp [ih]

mutual
theorem port_order : ∀ w, (f.tree site w).ports = f.ports w.ports
  | .rule .. | .each .. => by simp only [tree,TypedConversion.Tree.ports,port_list]
  | .fresh .. => rfl
  | .query .. => by simp [tree,TypedConversion.Tree.ports,query,use,ports,zip]
  | .call .. => by
    simp only [tree,TypedConversion.Tree.ports,ports_join,port_order]
    rfl

theorem port_list : ∀ ws,
    TypedConversion.Tree.obligations (f.forest site ws) = f.ports (TypedConversion.Tree.obligations ws)
  | [] => rfl
  | _ :: _ => by simp only [forest,TypedConversion.Tree.obligations,ports_join,port_order,port_list]
end

#print axioms binder
#print axioms tree_comp
#print axioms tree_id
#print axioms witness
#print axioms port_order

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Image
