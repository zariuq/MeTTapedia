module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.VariableIndices
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndexInference

/-!
# Recovering indices at every recursive occurrence

Each recursive field can introduce its own dependent telescope.
Inverting this telescope exposes the local family application.
The surrounding family variables are then replaced simultaneously.
The argument order in the result is that of the reference declaration.
For indices that can be inferred directly, the proof needs no
assumption about the domains of composite terms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean
open Spec
open Revision (Theory familyJ)
open ProductFormation (region)
open FamilyAssignment (headers)
open ConstructorFormation (FieldArgs Direct Indices Unindexed)

namespace FamilyReading

def IndexCount (d : InductDecl) (f : Spec.Field) :=
  ∀ xs j is, f.kind = .recursive xs j is → is.length = (d.indicesOf j).length

structure Lengths (d : InductDecl) : Prop where
  recursive : ∀ p ∈ d.ctors, ∀ f ∈ p.2.fields, IndexCount d f
  terminal : ∀ p ∈ d.ctors, p.2.ret.length = (d.indicesOf p.1).length

/-- The empty-index case has no domain coherence requirement. -/
inductive Indexing (t : Theory) (d : InductDecl) : Prop where
  | simple (empty : Unindexed d)
  | inferred (fuel : Nat) (ok : IndexInference.whole t d fuel = true)
  | dependent (arities : Lengths d) (domains : VariableDomains t d.uvars)

variable {N : Type} {t : Theory} {d : InductDecl} {U i j k : Nat}
    {Γ before is : List Expr} {fs : List Spec.Field} {us : List Lean4Lean.VLevel}
    {f : Spec.Field} {a : Features} {u : Lean4Lean.VLevel}
    {R : CoreReadback.Book N U} {mark : Nat → Option Bool}

theorem gap_domains (d : InductDecl) (k : Nat) (xs : List Expr) :
    ProductFormation.domains (ProductFormation.values d) k (Expr.liftTel d.ntypes k xs) = xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons _ xs ih =>
    rw [Expr.liftTel_cons,ProductFormation.domains,ih,← ProductFormation.values_length d,ProductFormation.fillGap]

theorem more_binders (d : InductDecl) (before xs : List Expr) :
    region d ((Expr.liftTel d.ntypes before.length xs).reverse ++ before) =
      xs.reverse ++ region d before := by
  rw [region,ProductFormation.under_telescope,gap_domains,List.append_assoc,region]

variable (head : Heading t d) (known : TypedSpine.Signature t .safe)
    (agree : VariableDomains t d.uvars)
include head known agree

theorem recursive_indices (ctx : Introduced t d.uvars (before ++ (binders d).reverse))
    (external : ConstructorEvidence.External d f) (size : IndexCount d f)
    (typed : (familyJ t .safe).HasType d.uvars (before ++ (binders d).reverse)
      (localField d before.length f) (.sort u)) :
    FieldArgs (headers t d) d before.length (region d before) f := by
  unfold FieldArgs
  cases shape : f.kind with
  | nonrecursive => trivial
  | recursive xs j is =>
    have number := size xs j is shape
    rw [ConstructorEvidence.External,shape] at external
    rw [localField,shape] at typed
    let ds := Expr.liftTel d.ntypes before.length xs
    let extra := ds.reverse ++ before
    have length : before.length + xs.length = extra.length := by
      simp only [extra,ds,List.length_append,List.length_reverse,Expr.length_liftTel,Nat.add_comm]
    obtain ⟨tel,T,body⟩ := RevisionProducts.telescope head.valid.hidden head.products
      (terms := before ++ (binders d).reverse) (ds := ds)
      (B := localCall d j (before.length + xs.length) is) typed
    have under := extend ctx tel
    rw [← List.append_assoc] at under body
    change (familyJ (headers t d) .safe).ArgsWF d.uvars (xs.reverse ++ region d before) is
      (Expr.liftTel (before.length + xs.length) 0 (d.indicesOf j))
    rw [length] at body ⊢
    have valid := local_arguments head known agree (before := extra) (T := T)
      under external.1 number body
    dsimp only [extra,ds] at valid
    rwa [more_binders] at valid

theorem Row.indices (row : Row t d.uvars .safe d a j is k Γ fs us)
    (ctx : Introduced t d.uvars Γ) (position : j < d.ntypes)
    (external : ∀ f ∈ fs, ConstructorEvidence.External d f) (direct : Direct d k fs)
    (sizes : ∀ f ∈ fs, IndexCount d f) (terminal : is.length = (d.indicesOf j).length)
    (atField : Γ = before ++ (binders d).reverse) (count : k = before.length) :
    ConstructorFormation.Arguments (headers t d) d k (region d before) fs ∧
    (familyJ (headers t d) .safe).ArgsWF d.uvars
      ((fs.map Spec.Field.type).reverse ++ region d before) is
      (Expr.liftTel (k + fs.length) 0 (d.indicesOf j)) := by
  induction row generalizing before with
  | @result k Γ typed =>
    subst Γ k
    exact ⟨by trivial,local_arguments head known agree (T := .sort d.resultLevel)
      ctx position terminal typed⟩
  | @field k Γ f fs u us wf typed permitted _ ih =>
    subst Γ k
    have first := external f List.mem_cons_self
    have atHead := recursive_indices head known agree (u := u) ctx first (sizes f List.mem_cons_self) typed
    obtain ⟨dom,rest⟩ := List.cons.inj direct.1
    have tail := (List.cons.inj direct.2).2
    obtain ⟨inside,final⟩ := ih (before := localField d before.length f :: before)
      (.formed ctx typed) (fun _ m => external _ (.tail _ m)) ⟨rest,tail⟩
      (fun _ m => sizes _ (.tail _ m)) rfl rfl
    rw [preceding d first,← dom] at inside final
    refine ⟨⟨atHead,inside⟩,?_⟩
    rw [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      ← Nat.add_assoc,Nat.add_right_comm before.length fs.length]
    exact final

omit head known agree in
theorem Questions.indices (q : Questions R d mark a)
    (safe : R.safety = .safe) (width : U = d.uvars) (header : Heading R.theory d)
    (spines : TypedSpine.Signature R.theory .safe)
    (free : Free d) (direct : ∀ p ∈ d.ctors, ConstructorFormation.Pattern d p.2)
    (index : Indexing R.theory d) : HasIndices R.theory d := by
  rcases index with empty | ⟨_,checked⟩ | ⟨arities,domains⟩
  · exact automatic R.theory empty
  · exact IndexInference.sound checked
  subst U
  have tel := q.telescope
  rw [safe] at tel
  have ctx := extend (Γ := []) .initial tel
  rw [List.append_nil] at ctx
  rintro ⟨i,c⟩ mem
  obtain ⟨_,atType,_⟩ := InductDecl.mem_ctors.mp mem
  obtain ⟨_,row⟩ := q.constructors _ mem
  rw [safe] at row
  obtain ⟨fields,last⟩ := row.indices (before := []) header spines domains ctx
    (List.getElem?_eq_some_iff.mp atType).1 (free.fields _ mem) (direct _ mem).direct
    (arities.recursive _ mem) (arities.terminal _ mem) rfl rfl
  rw [Nat.zero_add] at last
  exact ⟨fields,last⟩

end FamilyReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
