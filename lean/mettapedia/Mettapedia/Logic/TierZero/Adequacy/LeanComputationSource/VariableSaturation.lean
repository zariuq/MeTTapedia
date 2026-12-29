module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingSaturation
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicIndices

/-!
# Recovering the number of indices at every family occurrence

In the header context a local variable has the exact telescope of
its family. Every recursive field and constructor result ending in
that variable's application must use all and only those indices.
Under product inversion and disjointness from sorts, this removes
the arity condition on the submitted group.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean
open Spec
open Revision (Theory familyJ)
open Lean4Lean (VLevel)
open TypeGeneration (Generation Splits Principal SortsApart)
open ConstructorEvidence (External)

namespace FamilyReading

variable {N : Type} {t : Theory} {d : InductDecl} {U j k : Nat} {Γ before is : List Expr}
    {fs : List Spec.Field} {us : List VLevel} {f : Spec.Field} {a : Features} {u : VLevel}
    {R : CoreReadback.Book N U} {mark : Nat → Option Bool}

def ProductDomains (t : Theory) (U : Nat) :=
  ∀ Γ, Introduced t U Γ → Splits t U .safe (Γ.map LocalDecl.cdecl)

theorem ProductDomains.variables (split : ProductDomains t U) (ok : Generation t .safe) :
    VariableDomains t U := by
  intro Γ ctx i A atVar
  exact Principal.domains ok ctx (split Γ ctx) (Principal.variableAt ok ctx atVar)

variable (ok : Generation t .safe) (split : ProductDomains t d.uvars)
    (apart : SortsApart t d.uvars)
include ok split apart

theorem call_length (ctx : Introduced t d.uvars (before ++ (binders d).reverse))
    (position : j < d.ntypes)
    (typed : (familyJ t .safe).HasType d.uvars (before ++ (binders d).reverse)
      (localCall d j before.length is) (.sort u)) :
    is.length = (d.indicesOf j).length := by
  have declared := Principal.variableAt ok ctx (variable_type d before position)
  have size := declared.saturated ok ctx (split _ ctx) apart
    (xs := is.map (fun x : Expr => x.liftN d.ntypes before.length)) (u := u) typed
  rwa [List.length_map,Expr.length_liftTel] at size

theorem field_length (ctx : Introduced t d.uvars (before ++ (binders d).reverse))
    (external : External d f)
    (typed : (familyJ t .safe).HasType d.uvars (before ++ (binders d).reverse)
      (localField d before.length f) (.sort u)) : IndexCount d f := by
  intro xs j is tag
  rw [External,tag] at external
  rw [localField,tag] at typed
  obtain ⟨under,v,body⟩ := ok.under_telescope (ds := Expr.liftTel d.ntypes before.length xs)
    (B := localCall d j (before.length + xs.length) is) (u := u) ctx typed
  let extra := (Expr.liftTel d.ntypes before.length xs).reverse ++ before
  have size : before.length + xs.length = extra.length := by
    simp only [extra,List.length_append,List.length_reverse,Expr.length_liftTel,Nat.add_comm]
  rw [← List.append_assoc] at under body
  rw [size] at body
  exact call_length ok split apart (before := extra) (u := v) under external.1 body

theorem Row.lengths (row : Row t d.uvars .safe d a j is k Γ fs us)
    (ctx : Introduced t d.uvars Γ) (position : j < d.ntypes)
    (external : ∀ f ∈ fs, External d f)
    (atField : Γ = before ++ (binders d).reverse) (count : k = before.length) :
    (∀ f ∈ fs, IndexCount d f) ∧ is.length = (d.indicesOf j).length := by
  induction row generalizing before with
  | @result k Γ typed =>
    subst Γ k
    exact ⟨(fun _ bad => nomatch bad),call_length ok split apart (u := d.resultLevel) ctx position typed⟩
  | @field k Γ f fs u us wf typed permitted _ ih =>
    subst Γ k
    have first := field_length ok split apart (u := u) ctx (external _ List.mem_cons_self) typed
    obtain ⟨more,last⟩ := ih (before := localField d before.length f :: before)
      (.formed ctx typed) (fun _ m => external _ (.tail _ m)) rfl rfl
    exact ⟨List.forall_mem_cons.mpr ⟨first,more⟩,last⟩

omit ok split apart in
theorem Questions.indexing (q : Questions R d mark a)
    (safe : R.safety = .safe) (width : U = d.uvars)
    (ok : Generation R.theory .safe) (split : ProductDomains R.theory d.uvars)
    (apart : SortsApart R.theory d.uvars) (free : Free d) : Indexing R.theory d := by
  subst U
  have tel := q.telescope
  rw [safe] at tel
  have ctx := extend (Γ := []) .initial tel
  rw [List.append_nil] at ctx
  have lengths (p) (member : p ∈ d.ctors) :
      (∀ f ∈ p.2.fields, IndexCount d f) ∧ p.2.ret.length = (d.indicesOf p.1).length := by
    obtain ⟨i,c⟩ := p
    obtain ⟨_,atType,_⟩ := InductDecl.mem_ctors.mp member
    obtain ⟨_,row⟩ := q.constructors _ member
    rw [safe] at row
    exact row.lengths (before := []) ok split apart ctx
      (List.getElem?_eq_some_iff.mp atType).1 (free.fields _ member) rfl rfl
  exact .dependent ⟨fun _ m => (lengths _ m).1,fun _ m => (lengths _ m).2⟩ (split.variables ok)

end FamilyReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
