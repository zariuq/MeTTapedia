module

public import Mettapedia.GSLT.Poly.CollectionInitialControls
public import Mettapedia.GSLT.Poly.CollectionPatternReading

/-!
# Scoped syntax in the language definition and in the quotient algebra

The language has variables, abstraction and application to a collection.
One declaration of application serves for bags and finite sets. The
ordinary grammar reads scoped terms with ordered lists. Its indexed tree
congruence then gives exactly the initial algebra with quotient fields.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Poly.CollectionInitial.ScopedSyntax

open _root_.CategoryTheory
open scoped _root_.CategoryTheory.Prod
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.TypeTheory.IndexedPolynomial
open ListExpansion ListExpansion.Examples.Scoped
open BindingLanguage CollectionIndexed CollectionIndexedEquiv CollectionLanguage
open Patterns Controls

noncomputable section

def layout : Layout signature where
  head {_ _} := fun
    | .var i => .inl i.val
    | .lam => .inr "Lam"
    | .app => .inr "App"
  unique := by
    intro b n x y h
    cases (x : Constructor n) <;> cases (y : Constructor n) <;> simp_all <;> try rfl
    exact congrArg Constructor.var (Fin.ext h)
  order {_ _} := fun
    | .var _ => []
    | .lam => [()]
    | .app => [()]
  once := by
    intro b i s
    cases (s : Constructor i)
    · exact List.nodup_nil
    · exact List.nodup_singleton ()
    · exact List.nodup_singleton ()
  complete := by
    intro b i s p
    cases (s : Constructor i) with
    | var => exact nomatch (p : Empty)
    | lam | app => cases (p : Unit); exact List.mem_cons_self
  binders {_ _} := fun
    | .var _, p => nomatch (p : Empty)
    | .lam, _ => ["Tm"]
    | .app, _ => []
  variable_empty := by
    intro b n s k h
    cases (s : Constructor n) with
    | var => exact inferInstanceAs (IsEmpty Empty)
    | lam | app => cases h

variable (kind : CollType)

def showTerm {n : Nat} (t : Tm n) : Pattern := layout.render kind arguments () n t

private theorem render (n : Nat) (z : Shape n) :
    showTerm kind ((nestedAlgebra signature arguments).str () n z) =
    (layout.raw kind arguments).str () n
      ((F signature arguments).map
        (layout.render kind arguments ×ₘ listsMap (layout.render kind arguments)) () n z) := by
  let f := (initialNested signature arguments).to (layout.raw kind arguments)
  have h := f.h.symm
  change _ = (F signature arguments).map
    (f.f ×ₘ (Mettapedia.CategoryTheory.Bekic.helper _ (listAlgebra signature arguments)
      (listInitial signature arguments)).map f.f) ≫ _ at h
  erw [helper_map] at h
  exact congrArg (fun m => m () n z) h

theorem show_var {n : Nat} (i : Fin n) : showTerm kind (var i) = .bvar i := by
  rw [← build_var, render]
  rfl

theorem show_lam {n : Nat} (t : Tm (n+1)) :
    showTerm kind (lam t) = .apply "Lam" [.lambda none (showTerm kind t)] := by
  rw [← build_lam, render]
  rfl

theorem show_app {n : Nat} (xs : List (Tm n)) :
    showTerm kind (app xs) = .apply "App" [.collection kind (xs.map (showTerm kind)) none] := by
  rw [← build_app, render]
  rfl

/-- Induction with the intended variable, binder and list premises.
There is no auxiliary list motive in the public statement. -/
theorem induction {motive : ∀ n, Tm n → Prop}
    (variableCase : ∀ n (i : Fin n), motive n (var i))
    (binderCase : ∀ n t, motive (n+1) t → motive n (lam t))
    (listCase : ∀ n xs, (∀ t ∈ xs, motive n t) → motive n (app xs)) :
    ∀ n t, motive n t := by
  let A := nestedAlgebra signature arguments
  let s : InitialEmbedding.Parts A.a := fun _ n => {x | motive n x}
  have closed : InitialEmbedding.next A s ≤ s := by
    intro b n t h
    cases b
    obtain ⟨z,rfl⟩ := h
    let j := InitialEmbedding.inclusion s
    change motive n (A.str () n ((F signature arguments).map
      (j ×ₘ (Mettapedia.CategoryTheory.Bekic.helper _ (listAlgebra signature arguments)
        (listInitial signature arguments)).map j) () n z))
    erw [helper_map]
    obtain ⟨c,u⟩ := z
    cases (c : Constructor n) with
    | var i =>
      have empty : (F signature arguments).map (j ×ₘ listsMap j) () n
          ⟨Constructor.var i,u⟩ = variableAt i := by
        apply congrArg (Sigma.mk (Constructor.var i))
        funext p
        exact nomatch (p : Empty)
      erw [empty,build_var]
      exact variableCase n i
    | lam =>
      let child : {x : Tm (n+1) // motive (n+1) x} := u ()
      have step := binderCase n child.val child.property
      rw [← build_lam] at step
      exact step
    | app =>
      let children : List {x : Tm n // motive n x} := u ()
      have step := listCase n (children.map Subtype.val) (by
        intro x hx
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
        exact a.property)
      rw [← build_app] at step
      exact step
  have full : ⊤ ≤ s := (InitialEmbedding.generated A (initialNested _ _)).symm.le.trans
    ((InitialEmbedding.next A).lfp_le closed)
  exact fun n t => full () n (Set.mem_univ t)

def abstractionRule : GrammarRule :=
  { label := "Lam", category := "Tm", params := [.abstraction "body" (.base "Tm")],
    syntaxPattern := [], collectionRepresentation := .wrapped }

def applicationRule : GrammarRule :=
  { label := "App", category := "Tm", params := [.simple "args" (.collection kind (.base "Tm"))],
    syntaxPattern := [], collectionRepresentation := .wrapped }

def language : LanguageDef.Source :=
  { name := "Scoped", types := [{name := "Tm"}], terms := [abstractionRule, applicationRule kind],
    equations := [], rewrites := [] }

theorem fragment : ∀ r ∈ (language kind).terms, FragmentRule r := by
  simp only [language,List.mem_cons,List.not_mem_nil,or_false]
  rintro r (rfl | rfl) <;> simp [FragmentRule,abstractionRule,applicationRule,
    bindingDecl?,baseCollection?]

theorem labels : ((language kind).terms.map (·.label)).Nodup := by
  simp [language,abstractionRule,applicationRule]

theorem wrapped {r : GrammarRule} (h : r ∈ (language kind).terms) :
    r.collectionRepresentation = .wrapped := by
  simp only [language,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> rfl

theorem unique : UniqueBare (language kind) := by
  intro r _ _ _ _ h _ _ bare
  simp only [language,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> cases bare

abbrev context (n : Nat) := List.replicate n (TypeExpr.base "Tm")

def Typed (n : Nat) (p : Pattern) : Prop :=
  HasType (language kind) FreeTypeContext.empty (context n) p (.base "Tm") ∧
  isObjectPattern p = true ∧ p.hasCanonicalBinderMetadata = true

private theorem elements (n : Nat) (xs : List Pattern) :
    (ElementsHaveType (language kind) FreeTypeContext.empty (context n) xs (.base "Tm") ∧
      isObjectPatternList xs = true ∧ Pattern.hasCanonicalBinderMetadataList xs = true) ↔
      ∀ p ∈ xs, Typed kind n p := by
  induction xs with
  | nil => exact ⟨fun _ _ h => (nomatch h), fun _ => ⟨.nil _ _,rfl,rfl⟩⟩
  | cons p ps ih =>
    rw [isObjectPatternList, Pattern.hasCanonicalBinderMetadataList, Bool.and_eq_true_iff,
      Bool.and_eq_true_iff]
    constructor
    · rintro ⟨t,⟨a,b⟩,⟨c,d⟩⟩ x h
      cases t with
      | cons head tail =>
        rcases List.mem_cons.mp h with rfl | m
        · exact ⟨head,a,c⟩
        · exact ih.mp ⟨tail,b,d⟩ _ m
    · intro h
      obtain ⟨head,a,c⟩ := h p List.mem_cons_self
      obtain ⟨tail,b,d⟩ := ih.mpr fun x hx => h _ (List.mem_cons_of_mem _ hx)
      exact ⟨.cons head tail,⟨a,b⟩,c,d⟩

private theorem ordinary {r : GrammarRule} (h : r ∈ (language kind).terms) :
    ¬ UsesBareCollection r := by
  simp [UsesBareCollection,GrammarRule.bareParams,wrapped kind h]

theorem typed (n : Nat) (t : Tm n) : Typed kind n (showTerm kind t) := by
  refine induction (motive := fun n t => Typed kind n (showTerm kind t)) ?_ ?_ ?_ n t
  · intro n i
    rw [show_var]
    exact ⟨.bvar (by simp [context,i.isLt]),rfl,rfl⟩
  · intro n x hx
    rw [show_lam]
    obtain ⟨step,a,c⟩ := hx
    have mem : abstractionRule ∈ (language kind).terms := List.mem_cons_self
    have body : HasType (language kind) FreeTypeContext.empty (context n)
        (.lambda none (showTerm kind x)) (.arrow (.base "Tm") (.base "Tm")) :=
      .lambda (by simpa only [context,List.replicate_succ] using step)
    refine ⟨.constructor mem (ordinary kind mem) (.cons (by trivial) rfl body .nil),?_⟩
    simp [isObjectPattern,isObjectPatternList,Pattern.hasCanonicalBinderMetadata,
      Pattern.hasCanonicalBinderMetadataList,a,c]
  · intro n xs ih
    rw [show_app]
    obtain ⟨ts,a,c⟩ := (elements kind n (xs.map (showTerm kind))).mpr (by
      intro p hp
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
      exact ih x hx)
    have mem : applicationRule kind ∈ (language kind).terms := List.mem_cons_of_mem _ List.mem_cons_self
    refine ⟨.constructor mem (ordinary kind mem)
      (.cons (by trivial) rfl (.collection ts) .nil),?_⟩
    simp [isObjectPattern,isObjectPatternList,Pattern.hasCanonicalBinderMetadata,
      Pattern.hasCanonicalBinderMetadataList,a,c]

private theorem view (n : Nat) (p : Pattern) (ok : Typed kind n p) :
    (∃ i : Fin n, p = .bvar i.val) ∨
    (∃ body, p = .apply "Lam" [.lambda none body] ∧ Typed kind (n+1) body) ∨
    (∃ xs, p = .apply "App" [.collection kind xs none] ∧ ∀ x ∈ xs, Typed kind n x) := by
  obtain ⟨t,o,c⟩ := ok
  generalize he : TypeExpr.base "Tm" = result at t
  cases t with
  | bvar h =>
    simp only [context,List.getElem?_replicate] at h
    split at h
    · exact .inl ⟨⟨_,by assumption⟩,rfl⟩
    · contradiction
  | fvar h => cases h
  | lambda | multiLambda | collection => cases he
  | subst => cases o
  | collectionConstructor h shape _ =>
    exact (ordinary kind h ⟨_,_,_,shape⟩).elim
  | constructor h _ args =>
    simp only [language,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · cases args with
      | cons rep spec body rest =>
        cases rest
        cases spec
        obtain ⟨binder,x,rfl⟩ := (matchesParameterRepresentation_abstractionNamed_iff _ _ _ _).mp rep
        cases body with
        | lambda tx =>
          simp [isObjectPattern,isObjectPatternList] at o
          simp [Pattern.hasCanonicalBinderMetadata,Pattern.hasCanonicalBinderMetadataList] at c
          obtain ⟨rfl,c⟩ := c
          exact .inr (.inl ⟨x,rfl,by simpa only [context,List.replicate_succ] using tx,o,c⟩)
    · cases args with
      | cons _ spec list rest =>
        cases rest
        cases spec
        cases list with
        | fvar h => cases h
        | bvar h =>
          simp only [context,List.getElem?_replicate] at h
          split at h <;> cases h
        | collection ts =>
          simp [isObjectPattern,isObjectPatternList] at o
          simp [Pattern.hasCanonicalBinderMetadata,Pattern.hasCanonicalBinderMetadataList] at c
          obtain ⟨rfl,o⟩ := o
          exact .inr (.inr ⟨_,rfl,(elements kind _ _).mp ⟨ts,o,c⟩⟩)
        | subst => cases o

private theorem map_onto {X Y : Type} (f : X → Y) (ys : List Y)
    (h : ∀ y ∈ ys, ∃ x, f x = y) : ∃ xs : List X, xs.map f = ys := by
  induction ys with
  | nil => exact ⟨[],rfl⟩
  | cons y ys ih =>
    obtain ⟨x,rfl⟩ := h _ List.mem_cons_self
    obtain ⟨xs,rfl⟩ := ih (fun z hz => h _ (List.mem_cons_of_mem _ hz))
    exact ⟨x :: xs,rfl⟩

theorem onto (n : Nat) (p : Pattern) (h : Typed kind n p) :
    ∃ t : Tm n, showTerm kind t = p := by
  rcases view kind n p h with ⟨i,rfl⟩ | ⟨body,rfl,good⟩ | ⟨xs,rfl,children⟩
  · exact ⟨var i,show_var kind i⟩
  · obtain ⟨t,ht⟩ := onto (n+1) body good
    exact ⟨lam t,by rw [show_lam,ht]⟩
  · obtain ⟨ts,eq⟩ := map_onto (@showTerm kind n) xs fun x hx => onto n x (children _ hx)
    exact ⟨app ts,by rw [show_app,eq]⟩
termination_by sizeOf p
decreasing_by
  · subst_vars
    simp_wf
    omega
  · have := List.sizeOf_lt_of_mem hx
    subst_vars
    simp_wf
    omega

def closed (x : Tm 0) : ClosedObject (language kind) "Tm" :=
  ⟨showTerm kind x,typed kind 0 x⟩

theorem all_closed : Function.Surjective (closed kind) := by
  rintro ⟨p,h⟩
  obtain ⟨x,rfl⟩ := onto kind 0 p h
  exact ⟨x,rfl⟩

def syntaxEquiv (M : Type → Type) [q : QPF.{0,0,0} M] (e : q.P = listPolynomial)
    (rep : Represents M e kind) :
    (model M e signature arguments).a () 0 ≃
      Quotient (treeSetoid (language := language kind) "Tm") :=
  layout.closedEquiv M e kind arguments rep () 0 (fragment kind) (labels kind)
    (unique kind) (closed kind) (fun _ => rfl) (all_closed kind)

def bagEquiv := syntaxEquiv .hashBag Multiset rfl bags
def setEquiv := syntaxEquiv .hashSet Finset rfl sets

/-- Duplicate children are visible only after recursively permuting an
inner collection. The bag retains the duplicate, the set removes it. -/
theorem nested_duplicates (x y : Tm 1) :
    let a := lam (app [app [x,y],app [y,x]])
    let b := lam (app [app [x,y]])
    PatternCong (showTerm .hashSet a) (showTerm .hashSet b) ∧
      ¬ PatternCong (showTerm .hashBag a) (showTerm .hashBag b) := by
  intro a b
  constructor
  · apply (layout.agrees Finset rfl .hashSet arguments sets () 0 a b).mpr
    change image Finset rfl (lam _) = image Finset rfl (lam _)
    have swap : image Finset rfl (app [x,y]) = image Finset rfl (app [y,x]) := by
      classical
      rw [application_iff, set_read, set_read]
      ext
      simp [or_comm]
    classical
    rw [abstraction_iff, application_iff, set_read, set_read]
    simp [swap]
  · intro h
    have same := (layout.agrees Multiset rfl .hashBag arguments bags () 0 a b).mp h
    change image Multiset rfl (lam _) = image Multiset rfl (lam _) at same
    rw [abstraction_iff,application_iff,bag_read,bag_read] at same
    have count := congrArg Multiset.card same
    simp at count

end
end Mettapedia.GSLT.Poly.CollectionInitial.ScopedSyntax
