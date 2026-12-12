module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphCheck

/-! # Cold validation of physical scopes and open term occurrences

A binder scope carries its own physical row even when another binder has the
same parent and type. Each occurrence checks the type requirements of its
template at its explicit owner. No term tree is materialized.
-/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph
open Mettapedia.Languages.OpenTheory

inductive ScopeAt (g : Graph) : Id → List Id → Prop where
  | root : ScopeAt g 0 []
  | push {pc : Id} {row : ScopeNode} (read : g.scopes[pc]? = some row) (older : row.parent < pc+1)
      (live : row.domain < g.types.size) (parent : ScopeAt g row.parent ctx) :
      ScopeAt g (pc+1) (row.domain::ctx)

structure ScopePrefix (g : Graph) where
  rows : Array (List Id)
  nonempty : 0 < rows.size
  checked {i : Id} {ctx : List Id} : rows[i]? = some ctx → ScopeAt g i ctx

def ScopePrefix.root (g : Graph) : ScopePrefix g :=
  ⟨#[[]],by simp,by
    intro i ctx read
    cases i <;> simp_all
    exact .root⟩

def nextScope (g : Graph) (s : ScopePrefix g) : Option (ScopePrefix g) := do
  match read : g.scopes[s.rows.size-1]? with
  | none => none
  | some node =>
    match parent : s.rows[node.parent]? with
    | none => none
    | some ctx =>
      if live : node.domain < g.types.size then
        return ⟨s.rows.push (node.domain::ctx),by simp,by
          intro i xs seen
          by_cases fresh : i = s.rows.size
          · subst i
            have eq : node.domain::ctx = xs := by simpa using seen
            subst xs
            have size : s.rows.size - 1 + 1 = s.rows.size := by have := s.nonempty; omega
            have earlier := (Array.getElem?_eq_some_iff.mp parent).1
            simpa only [size] using ScopeAt.push read (size ▸ earlier) live (s.checked parent)
          · exact s.checked (by simpa [Array.getElem?_push,fresh] using seen)⟩
      else none

def scopeRows (g : Graph) : Nat → ScopePrefix g → Option (ScopePrefix g)
  | 0,s => some s
  | n+1,s => do scopeRows g n (← nextScope g s)

def useOK (scopes : Array (List Id)) (summaries : Array Summary) (u : Occurrence) : Bool :=
  ((scopes[u.scope]?).bind (fun ctx => (summaries[u.term]?).map (fun s =>
    decide (∀ p ∈ s.demands, ctx[p.1]? = some p.2)))).getD false

def checkUses (g : Graph) (summaries : Array Summary) : Bool :=
  (scopeRows g g.scopes.size (.root g)).any (fun table => g.uses.toList.all (useOK table.rows summaries))

theorem checkUses_sound (terms : checkTerms g = some summaries) (uses : checkUses g summaries = true)
    {i : Id} {u : Occurrence} (read : g.uses[i]? = some u) (operators : Id → TypeOp)
    (τ : Id → Ty) (κ : Id → Const) (model : TypeModel g operators τ)
    (arrow : operators g.ops.fnOp = TypeOp.function) :
    ∃ ctx s t, ScopeAt g u.scope ctx ∧ summaries[u.term]? = some s ∧ Located τ κ g ctx u.term t ∧
      t.inferType (ctx.map τ) = some (τ s.ty) := by
  obtain ⟨table,_,allOK⟩ := (Option.any_eq_true _ _).mp uses
  have here := List.all_eq_true.mp allOK u (by exact List.mem_of_getElem? (by simpa using read))
  cases scope : table.rows[u.scope]? with
  | none => simp [useOK,scope] at here
  | some ctx =>
    cases entry : summaries[u.term]? with
    | none => simp [useOK,scope,entry] at here
    | some s =>
      have meets : Meets ctx s.demands := by simpa [useOK,scope,entry,Meets] using here
      obtain ⟨_,_,_,good⟩ := checkTerms_spec terms
      obtain ⟨t,loc,typed⟩ := (good _ _ entry).describes operators τ κ model arrow ctx meets
      exact ⟨ctx,s,t,table.checked scope,rfl,loc,typed⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph
