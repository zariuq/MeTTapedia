module

public import Mettapedia.GSLT.Compilation.Correctness.ResolvedSteps
public import Mettapedia.GSLT.Compilation.Correctness.HeadSeparation
public import Mettapedia.GSLT.Compilation.Correctness.MemberReplay

/-!
# Collection visits modulo declared equations

A visit has three lists. First come the original operands. Each can
move along the declared equality to a representative. The structural
laws then allow reordering a bag or a set and removing set duplicates.
The result is the actual list supplied to the premise.

For a set a positive receipt also distinguishes the surviving members.
A failure to find a conversion never establishes a distinction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.MemberConversion

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Engine
open DerivedContexts (OneHoleContext)
open ResolvedEquations (Tables equality)
open MemberPresentations (Visit carrier View key)
open OpenTypingSearch (Test)

variable {l : LanguageDef.Source} (base : LanguageDef.Source) (R : TypedOccurrenceReader.Reading l)
  (env : RelationEnv)

abbrev equivalent (s t : Pattern) := (equality base R env).r s t

/-- Display names stay on the operands, including the ones handed to
a premise. Equivalence compares the corresponding binding structures. -/
def same (s t : Pattern) := equivalent base R env s.eraseBinderMetadata t.eraseBinderMetadata

theorem contextual (c : OneHoleContext) {s t : Pattern} (h : equivalent base R env s t) :
    equivalent base R env (c.fill s) (c.fill t) := by
  obtain ⟨B,h⟩ := h
  refine ⟨B,?_⟩
  rw [← equivalent_fixed] at h ⊢
  change Relation.EqvGen _ s t at h
  induction h with
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jk => exact .trans _ _ _ ih jk
  | rel _ _ e =>
    cases e with
    | apply inner step =>
      exact Relation.EqvGen.rel _ _ (by simpa only [OneHoleContext.fill_comp] using
        (EquationClosure.Edge.apply (c.comp inner) step))

theorem operands (k : CollType) (pre : List Pattern) {xs ys}
    (pairs : List.Forall₂ (same base R env) xs ys) :
    equivalent base R env (carrier k (pre ++ xs)).eraseBinderMetadata
      (carrier k (pre ++ ys)).eraseBinderMetadata := by
  induction pairs generalizing pre with
  | nil => exact (equality base R env).iseqv.refl _
  | @cons x y xs ys first rest ih =>
    refine (equality base R env).iseqv.trans (y := (carrier k (pre ++ y :: xs)).eraseBinderMetadata)
      ?_ (by simpa only [List.append_assoc,List.singleton_append] using ih (pre ++ [y]))
    let c := OneHoleContext.collection k (pre.map Pattern.eraseBinderMetadata) .hole
      (xs.map Pattern.eraseBinderMetadata) none
    simpa only [carrier,Pattern.eraseBinderMetadata,Pattern.eraseBinderMetadataList_eq_map,
      List.map_append,List.map_cons,c,OneHoleContext.fill] using contextual base R env c first

variable (xs : List Pattern) (site : Visit)

structure Reading : Prop where
  assigned : List.Forall₂ (same base R env) xs site.written
  declared : SourceCollections l (carrier site.kind site.written).eraseBinderMetadata
  structural : View site.kind site.written site.observed
  distinct : site.kind = .hashSet → site.observed.Pairwise (fun a b => ¬ same base R env a b)

theorem Reading.converted (h : Reading base R env xs site) :
    equivalent base R env (site.comparison xs) (site.comparison site.observed) := by
  let B : Tables base R := ⟨[],[]⟩
  have declared : SourceCollections B.language (carrier site.kind site.written).eraseBinderMetadata :=
    SourceCollections.of_terms_subset (first := l) (second := B.language) (fun _ x => x) h.declared
  have moved := operands base R env site.kind [] h.assigned
  exact (equality base R env).iseqv.trans (contextual base R env site.context moved)
    ⟨B,h.structural.reference site.context declared⟩

private theorem structural_member {k : CollType} {as : List Pattern}
    (registered : SourceCollections l (carrier k as).eraseBinderMetadata)
    {x y : Pattern} (mem : x ∈ as) (eq : key x = key y) :
    same base R env x y := by
  let B : Tables base R := ⟨[],[]⟩
  have here : SourceCollections l x.eraseBinderMetadata := by
    simp only [carrier,Pattern.eraseBinderMetadata,Pattern.eraseBinderMetadataList_eq_map] at registered
    cases registered with
    | collection _ nodes => exact nodes _ (List.mem_map_of_mem mem)
  have read : SourceCollections B.language x.eraseBinderMetadata :=
    SourceCollections.of_terms_subset (first := l) (second := B.language) (fun _ a => a) here
  rw [MemberPresentations.key_eq,MemberPresentations.key_eq] at eq
  exact ⟨B,MemberPresentations.structural .hole read eq⟩

private theorem pair {A : Type} {S : A → A → Prop} {as bs : List A} {x : A}
    (pairs : List.Forall₂ S as bs) (mem : x ∈ as) : ∃ y ∈ bs, S x y := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
  obtain ⟨len,held⟩ := List.forall₂_iff_get.mp pairs
  have inside := i.isLt.trans_eq len
  exact ⟨_,List.get_mem bs ⟨i.val,inside⟩,held _ i.isLt inside⟩

/-- Every surviving call is justified by an original member, and each
original member is represented by a surviving call. -/
theorem Reading.coverage (h : Reading base R env xs site) (a : Pattern) :
    (∃ x ∈ xs, same base R env a x) ↔ (∃ y ∈ site.observed, same base R env a y) := by
  let e := (equality base R env).iseqv
  have mem := h.structural.contents.mem
  constructor
  · rintro ⟨x,hx,ax⟩
    obtain ⟨y,hy,xy⟩ := pair h.assigned hx
    obtain ⟨z,hz,zy⟩ := List.mem_map.mp ((mem (key y)).mp (List.mem_map_of_mem hy))
    exact ⟨z,hz,e.trans (e.trans ax xy) (structural_member base R env h.declared hy zy.symm)⟩
  · rintro ⟨z,hz,az⟩
    obtain ⟨y,hy,yz⟩ := List.mem_map.mp ((mem (key z)).mpr (List.mem_map_of_mem hz))
    obtain ⟨x,hx,xy⟩ := pair h.assigned.flip hy
    exact ⟨x,hx,e.trans az (e.symm (e.trans xy (structural_member base R env h.declared hy yz)))⟩

/-- A class predicate has the same universal truth value on the
actual calls and on the source operands. -/
theorem Reading.universal (h : Reading base R env xs site) (P : Pattern → Prop)
    (respects : ∀ a b, same base R env a b → P b → P a) :
    (∀ y ∈ site.observed, P y) ↔ (∀ x ∈ xs, P x) := by
  constructor
  · intro test x hx
    obtain ⟨y,hy,e⟩ := (Reading.coverage base R env xs site h x).mp ⟨x,hx,(equality base R env).iseqv.refl _⟩
    exact respects x y e (test _ hy)
  · intro test y hy
    obtain ⟨x,hx,e⟩ := (Reading.coverage base R env xs site h y).mpr ⟨y,hy,(equality base R env).iseqv.refl _⟩
    exact respects y x e (test _ hx)

/-- For bags there is an occurrence pairing, and vectors use the
original order. This also covers repeated, convertible members. -/
theorem Reading.pairing (h : Reading base R env xs site) (notSet : site.kind ≠ .hashSet) :
    ∃ ys, ys.Perm site.observed ∧ (site.kind = .vec → ys = site.observed) ∧
      List.Forall₂ (same base R env) xs ys := by
  have source : View site.kind site.written site.written :=
    ⟨CanonicalBags.Presents.refl ..,fun set => (notSet set).elim⟩
  let byKey := fun k y => k = key y
  have indexed : List.Forall₂ byKey (site.observed.map key) site.observed := by
    rw [List.forall₂_map_left_iff]
    exact List.forall₂_same.mpr (fun _ _ => rfl)
  have finish {ys} (links : List.Forall₂ byKey (site.written.map key) ys) :
      List.Forall₂ (same base R env) xs ys := by
    obtain ⟨sizeX,reads⟩ := List.forall₂_iff_get.mp h.assigned
    obtain ⟨sizeY,atKey⟩ := List.forall₂_iff_get.mp (List.forall₂_map_left_iff.mp links)
    refine List.forall₂_iff_get.mpr ⟨sizeX.trans sizeY,fun i hx hy => ?_⟩
    have mid := hx.trans_eq sizeX
    exact (equality base R env).iseqv.trans (reads _ hx mid)
      (structural_member base R env h.declared (List.get_mem _ ⟨i,mid⟩) (atKey _ mid hy))
  by_cases vector : site.kind = .vec
  · have eq := h.structural.contents
    rw [vector] at eq
    change site.written.map key = site.observed.map key at eq
    exact ⟨_,.refl _,fun _ => rfl,finish (eq.symm ▸ indexed)⟩
  · obtain ⟨ys,links,perm⟩ := List.perm_comp_forall₂ (source.order h.structural) indexed
    exact ⟨ys,perm,fun h => (vector h).elim,finish links⟩

/-- Only use predicates proved invariant on the entire equation family.
Two different symbols can share every bit of this finite observation. -/
abbrev Marks := List (String → Bool)

def profile (base l : LanguageDef.Source) (marks : Marks) (x : Pattern) : List Bool :=
  (marks.filter fun f => HeadSeparation.check f base l).map fun f =>
    HeadSeparation.observes f x.eraseBinderMetadata

theorem profile_same {x y : Pattern} (eq : same base R env x y) (marks : Marks) :
    profile base l marks x = profile base l marks y := by
  apply List.map_congr_left
  intro f inside
  exact HeadSeparation.invariant f (List.mem_filter.mp inside).2 eq

def separates (base l : LanguageDef.Source) (marks : Marks) (site : Visit) : Bool :=
  site.kind != .hashSet || decide (site.observed.map (profile base l marks)).Nodup

theorem irredundant {marks} (ok : separates base l marks site) (set : site.kind = .hashSet) :
    site.observed.Pairwise (fun a b => ¬ same base R env a b) := by
  have clean : (site.observed.map (profile base l marks)).Nodup := by
    simpa [separates,set] using ok
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map] at clean
  exact clean.imp (fun diff eq => diff (profile_same base R env eq marks))

def assign : (as bs : List Pattern) → Test (List.Forall₂ (same base R env) as bs)
  | [],[] => .known .nil
  | x :: tx, y :: ty =>
    ((ResolvedSteps.conversion base R env x.eraseBinderMetadata y.eraseBinderMetadata).both
      (assign tx ty)).via (by rw [List.forall₂_cons]; rfl)
  | [],_ :: _ | _ :: _,[] => .impossible (by intro h; cases h)

/-- The test is complete for the distinctions made by the supplied
observations. The assignments need only positive evidence of equality. -/
def inspect (marks : Marks) : Test (Reading base R env xs site ∧ separates base l marks site) :=
  ((assign base R env xs site.written).both <|
    (MemberPresentations.admitted l site.kind site.written site.observed).both
      (.exactTest (separates base l marks site = true))).via (by
        constructor
        · rintro ⟨eq,⟨registered,v⟩,distinct⟩
          exact ⟨⟨eq,registered,v,irredundant base R env site distinct⟩,distinct⟩
        · rintro ⟨proof,distinct⟩
          exact ⟨proof.assigned,⟨proof.declared,proof.structural⟩,distinct⟩)

#print axioms Reading.universal
#print axioms Reading.pairing
#print axioms irredundant
#print axioms inspect
#print axioms Reading.converted
#print axioms Reading.coverage

end Mettapedia.GSLT.Compilation.Correctness.MemberConversion
