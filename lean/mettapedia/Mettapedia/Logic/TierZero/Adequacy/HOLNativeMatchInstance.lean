module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeMatchTypeCompleteness
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTypeSubstitution

public meta import Mettapedia.Logic.TierZero.Adequacy.HOLNativeMatchTypeCompleteness
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativeMatchTypeCompleteness
public meta import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTypeSubstitution
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativeTypeSubstitution
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
public section

/-! # Physical type matches from semantic HOL type instances

A source substitution uniquely determines the target address of each
reachable schema node. Only addressed subtrees of the matched occurrence
need to be resident. The finite lookup below provides witnesses for the
proof of native matcher success; the native matcher itself only reads graph
keys and addresses.
-/
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeMatchInstance
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open HOLNativeTermGraph HOLNativeSignature

/-- Only rows below the schema root can become active in descending dispatch. -/
structure Shape (g : Graph) (schema actual : Id) where
  reached : Id → Prop
  image : Id → Id
  assignment : Name → Id
  rootImage : image schema = actual
  hom : HOLNativeDeclarationCompleteness.TypeHom g schema reached image assignment

private def address (size : Nat) (τ : Id → Ty) (t : Ty) : Id :=
  ((List.range size).find? fun j => (τ j).same t).getD 0

private theorem address_of {size : Nat} {τ : Id → Ty} {t : Ty} {j : Id}
    (faithful : ∀ a b, a < size → b < size → τ a = τ b → a = b) (live : j < size) (same : τ j = t) :
    address size τ t = j := by
  unfold address
  cases h : (List.range size).find? (fun n => (τ n).same t) with
  | none =>
    have r := List.find?_eq_none.mp h j (List.mem_range.mpr live)
    simp [same] at r
  | some k =>
    have picked : (τ k).same t = true := List.find?_some (p := fun n : Id => (τ n).same t) h
    have kk := (Ty.same_eq_true_iff ..).mp picked
    exact faithful _ _ (List.mem_range.mp (List.mem_of_find?_eq_some h)) live (kk.trans same.symm)

private theorem pairs {σ : TypeSubst} {τ : Id → Ty} {xs ys : List Id}
    (eq : (xs.map τ).map σ.apply = ys.map τ) : List.Forall₂ (fun x y => τ y = σ.apply (τ x)) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at eq
    | cons y ys =>
      obtain ⟨hd,tl⟩ := List.cons.inj eq
      exact .cons hd.symm (ih tl)

private theorem targets {τ : Id → Ty} {σ : TypeSubst} {size : Nat} {xs ys : List Id}
    (faithful : ∀ a b, a < size → b < size → τ a = τ b → a = b)
    (live : ∀ y ∈ ys, y < size) (xy : List.Forall₂ (fun x y => τ y = σ.apply (τ x)) xs ys) :
    ys = xs.map (fun x => address size τ (σ.apply (τ x))) ∧
    ∀ x ∈ xs, ∃ y < size, τ y = σ.apply (τ x) := by
  induction xy with
  | nil => simp
  | @cons x y xs ys hd tl ih =>
    have bound := live y List.mem_cons_self
    obtain ⟨tail,sub⟩ := ih (fun z hz => live z (List.mem_cons_of_mem _ hz))
    refine ⟨by simp [←tail,address_of faithful bound hd],?_⟩
    intro a m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨y,bound,hd⟩
    · exact sub a m

/-- Build the physical matching diagram from any simultaneous HOL type
substitution witnessing a source instance. Repeated schema addresses get
the same physical target, including repeated operator subtrees. -/
def of_source {g : Graph} {ops : Id → TypeOp} {τ : Id → Ty} (model : TypeModel g ops τ)
    (order : TypeOrder g) (canonical : Canonical g) (opInjective : Function.Injective ops)
    (σ : TypeSubst) {schema actual : Id} (src : schema < g.types.size) (dst : actual < g.types.size)
    (eq : σ.apply (τ schema) = τ actual) : Shape g schema actual := by
  let R := fun i : Id => i ≤ schema ∧ i < g.types.size ∧ ∃ j < g.types.size, τ j = σ.apply (τ i)
  let f := fun i : Id => address g.types.size τ (σ.apply (τ i))
  have faith := model.injective_on_rows canonical order opInjective
  have found {i j : Id} (h : j < g.types.size) (same : τ j = σ.apply (τ i)) : f i = j := address_of faith h same
  have selected {i : Id} (r : R i) : f i < g.types.size ∧ τ (f i) = σ.apply (τ i) := by
    obtain ⟨_,_,j,hj,atJ⟩ := r
    rw [found hj atJ]
    exact ⟨hj,atJ⟩
  have root : R schema := ⟨le_rfl,src,_,dst,eq.symm⟩
  refine ⟨R,f,(fun n => address g.types.size τ (σ.apply (.var n))),found dst eq.symm,
    ⟨src,(selected root).1,root,fun _ hi => hi.2.1,?_,?_⟩⟩
  · intro i n hi r
    refine ⟨?_,(selected hi).1⟩
    change address _ _ (σ.apply (τ i)) = _
    rw [model i _ r]
  · intro i op xs r atI
    obtain ⟨live,m⟩ := selected r
    let row := g.types[f i]'live
    have read : g.types[f i]? = some row := Array.getElem?_eq_getElem live
    have means := m
    rw [model _ _ read,model i _ atI] at means
    cases tag : row with
    | var n => simp [tag] at means
    | op sym ys =>
      rw [tag] at read
      have eqOp : Ty.op (ops sym) (ys.map τ) = .op (ops op) ((xs.map τ).map σ.apply) := by
        simpa [tag,TypeSubst.apply_op] using means
      obtain ⟨symEq,childEq⟩ := Ty.op.inj eqOp
      cases opInjective symEq
      have inBounds (y : Id) (hy : y ∈ ys) : y < g.types.size := lt_trans (order _ _ _ read _ hy) live
      obtain ⟨actualXs,children⟩ := targets faith inBounds (pairs childEq.symm)
      refine ⟨by simpa [f,←actualXs] using read,?_⟩
      intro x hx
      have smaller := order _ _ _ atI x hx
      exact ⟨smaller,le_trans (Nat.le_of_lt smaller) r.1,lt_trans smaller r.2.1,children x hx⟩

/-- The native matcher constructs a witness for every source type instance
on registered resident operands. Shared schema variables cannot split. -/
theorem matchType_complete {g : Graph} {ops : Id → TypeOp} {τ : Id → Ty} (model : TypeModel g ops τ)
    (order : TypeOrder g) (canonical : Canonical g) (opInjective : Function.Injective ops)
    (σ : TypeSubst) {schema actual : Id} (src : schema < g.types.size) (dst : actual < g.types.size)
    (eq : σ.apply (τ schema) = τ actual) : ∃ p, matchType g schema actual = some p := by
  let shape := of_source model order canonical opInjective σ src dst eq
  obtain ⟨p,worked⟩ := HOLNativeDeclarationCompleteness.matchType_of_hom shape.hom
  exact ⟨p,shape.rootImage ▸ worked⟩

theorem matchType_iff {g : Graph} {ops : Id → TypeOp} {τ : Id → Ty} (model : TypeModel g ops τ)
    (order : TypeOrder g) (canonical : Canonical g) (opInjective : Function.Injective ops)
    {schema actual : Id} (src : schema < g.types.size) (dst : actual < g.types.size) :
    (matchType g schema actual).isSome = true ↔ ∃ σ : TypeSubst, σ.apply (τ schema) = τ actual := by
  constructor
  · intro positive
    obtain ⟨p,found⟩ := Option.isSome_iff_exists.mp positive
    exact ⟨subst τ p,matched_instance τ ops model found⟩
  · rintro ⟨σ,same⟩
    exact Option.isSome_iff_exists.mpr (matchType_complete model order canonical opInjective σ src dst same)

theorem licensed_iff {reg : Registry} {g : Graph} {sig ops consts τ} (authority : Interprets reg sig ops consts τ)
    (model : TypeModel g ops τ) (order : TypeOrder g) (canonical : Canonical g) (opInjective : Function.Injective ops)
    {c schema actual : Id} (registered : reg.schemes[c]? = some schema)
    (liveSchema : schema < g.types.size) (liveActual : actual < g.types.size)
    {row : TermNode} (key : row.key = .const c actual) :
    termLicensed reg g row = true ↔ SignatureFormation.ConstantInstance sig (consts c) (τ actual) := by
  refine ⟨licensed_instance authority model row key,?_⟩
  rintro ⟨ty,σ,found,yes⟩
  have same := Option.some.inj ((authority.schema c schema registered).symm.trans found)
  have matched := (matchType_iff model order canonical opInjective liveSchema liveActual).mpr ⟨σ,same.symm ▸ yes⟩
  simpa [termLicensed,key,registered] using matched

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeMatchInstance

end
