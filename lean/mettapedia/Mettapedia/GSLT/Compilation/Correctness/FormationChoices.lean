module

public import Mettapedia.GSLT.Compilation.Correctness.FamilyEnumeration
public import Mettapedia.GSLT.Compilation.Correctness.TypedOccurrenceReader
public import Mettapedia.GSLT.Compilation.Correctness.CollectionChoices
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredCarriers

/-!
# Every formation of a rewrite occurrence

A missing context, a surface collection, and a sort variable in a
constructor application describe three independent kinds of choices.
At a fixed finite supply each produces a list. A candidate is issued
only after reconstructing the terms and checking their actual scopes.
Every such site is issued at all sufficiently large finite stages.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationChoices

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Mettapedia.GSLT.LanguageDef
open Parametric
open ModuleSource
open ParametricDecode (heads)
open TypedOccurrenceReader (Reading Annotations specialize written issue)
open TypedSourceContexts (missing accepts Context)
open FamilyFormation (Solved)
open SortEnumeration (ordinary sorts choices together)
open LbnfDecode (Decode)

variable {l : LanguageDef.Source}

/-- One sort per name, selected once for all occurrences of the name. -/
def contexts (stock : List TypeExpr) : List String → List Context
  | [] => [[]]
  | x :: xs => stock.flatMap fun t =>
      (contexts stock xs).map fun rest => (x,t) :: rest

theorem mem_contexts {stock xs} {δ : Context} :
    δ ∈ contexts stock xs ↔
      δ.map Prod.fst = xs ∧ ∀ pair ∈ δ, pair.2 ∈ stock := by
  induction xs generalizing δ with
  | nil => cases δ <;> simp [contexts]
  | cons x xs ih =>
    cases δ with
    | nil => simp [contexts]
    | cons hd δ =>
      obtain ⟨y,a⟩ := hd
      simp only [contexts,List.mem_flatMap,List.mem_map,List.cons.injEq,Prod.mk.injEq,
        List.map_cons,List.forall_mem_cons]
      constructor
      · rintro ⟨t,here,tail,seen,⟨rfl,rfl⟩,rfl⟩
        obtain ⟨order,covered⟩ := ih.mp seen
        exact ⟨⟨rfl,order⟩,here,covered⟩
      · rintro ⟨⟨rfl,order⟩,here,covered⟩
        exact ⟨a,here,δ,ih.mpr ⟨order,covered⟩,⟨rfl,rfl⟩,rfl⟩

abbrev schema (r : RewriteRule) :=
  SchemaSortInference.Schema.ofRule (CoreReduction.bindNamesRule r)

theorem contexts_eventually {r : RewriteRule} {δ : Context}
    (valid : accepts l (schema r) δ) :
    ∃ n, ∀ m ≥ n, δ ∈ contexts (ordinary l.typeNames m) (missing (schema r)) := by
  obtain ⟨⟨_,order⟩,valid⟩ := (TypedSourceContexts.accepts_iff ..).mp valid
  obtain ⟨n,h⟩ := together (P := fun pair m => pair.2 ∈ ordinary l.typeNames m)
    (xs := δ) (fun pair inside =>
       SortEnumeration.ordinary_eventually pair.2 (valid _ (List.mem_append_right _ inside)))
  exact ⟨n,fun m le => mem_contexts.mpr ⟨order,h m le⟩⟩

theorem specialized {r : RewriteRule} {a : Annotations l} {p q}
    (ok : specialize l r a p = .ok q) :
    accepts l (schema r) a.extra ∧ a.collections ∈ CollectionViews.options l p := by
  unfold specialize at ok
  dsimp only at ok
  split at ok
  · rename_i h
    cases checked : CollectionViews.apply (l := l) p a.collections with
    | error msg => simp [checked,bind,Except.bind] at ok
    | ok prepared => exact ⟨h,CollectionViews.mem_options checked⟩
  · contradiction

variable (R : Reading l)

abbrev Position (l : LanguageDef.Source) := Fin l.rewrites.length
abbrev problem := SortInference.Problem (heads R.source.families) (Parameter [])

def constraints (r : RewriteRule) (raw : DeclaredApplications.Prepared)
    (a : Annotations l) : Decode (problem R) := do
  let s ← ParametricImports.preparedRule (heads R.source.families)
    (← specialize l r a raw)
  SortInference.constraints R.source.signature s

private theorem bind_ok {A B : Type} {m : Except String A} {f : A → Except String B} {b : B}
    (ok : (m >>= f) = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error msg => contradiction
  | ok a => exact ⟨a,rfl,ok⟩

/-- The constraints are checked on the actual body of a declaration,
including every constructor inserted when reading a literal. -/
theorem issued {r : RewriteRule} {a : Annotations l} {ts : TypedOccurrenceReader.SortChoices
    (heads R.source.families)} {code : R.code}
    (checked : (issue l R.source.signature r a ts).map Subtype.val = .ok code) :
    code.source = r ∧ ∃ p, written r = .ok p ∧ accepts l (schema r) a.extra ∧
      a.collections ∈ CollectionViews.options l p.val ∧
      ∃ q, constraints R r p.val a = .ok q ∧ Solved q ts := by
  cases ok : issue l R.source.signature r a ts with
  | error msg => rw [ok] at checked; contradiction
  | ok c =>
    rw [ok] at checked
    obtain rfl : c.val = code := Except.ok.inj checked
    refine ⟨c.property,?_⟩
    unfold issue at ok
    obtain ⟨p,h,ok⟩ := bind_ok ok
    obtain ⟨prepared,hp,ok⟩ := bind_ok ok
    obtain ⟨body,ready,ok⟩ := bind_ok ok
    obtain ⟨q,found,ok⟩ := bind_ok ok
    obtain ⟨ctx,carriers⟩ := specialized hp
    refine ⟨p,h,ctx,carriers,q,?_,?_⟩
    · simp only [constraints,hp,ready,found,bind,Except.bind]
    · rw [FamilyFormation.solved_iff]
      split at ok
      · assumption
      · contradiction

theorem accepted (s : R.Selection) :
    let r := l.rewrites.get s.position
    ∃ p, written r = .ok p ∧ accepts l (schema r) s.annotations.extra ∧
      s.annotations.collections ∈ CollectionViews.options l p.val ∧
      ∃ q, constraints R r p.val s.annotations = .ok q ∧ Solved q s.supplied :=
  (issued R s.checked).2

def check (i : Position l) (a : Annotations l) (ts : TypedOccurrenceReader.SortChoices
    (heads R.source.families)) : Option R.Selection :=
  match h : R.checkAs i a ts with
  | .error _ => none
  | .ok code => some ⟨i,a,ts,code,h⟩

theorem check_self (s : R.Selection) :
    check R s.position s.annotations s.supplied = some s := by
  unfold check
  split <;> rename_i eq
  · rw [s.checked] at eq
    contradiction
  · obtain rfl := Except.ok.inj (s.checked.symm.trans eq)
    rfl

def usingSorts (i : Position l) (ordinarySorts : List TypeExpr)
    (types : TypedOccurrenceReader.SortChoices (heads R.source.families)) : List R.Selection :=
  let r := l.rewrites.get i
  match written r with
  | .error _ => []
  | .ok p =>
    let carriers := CollectionViews.options l p.val
    (contexts ordinarySorts (missing (schema r))).flatMap fun ctx =>
      carriers.flatMap fun cs =>
        let a : Annotations l := ⟨ctx,cs⟩
        match constraints R r p.val a with
        | .error _ => []
        | .ok q => (choices q types).filterMap (check R i a)

def stage (i : Position l) (n : Nat) : List R.Selection :=
  usingSorts R i (ordinary l.typeNames n) (sorts R.source.families [] n)

theorem eventually (s : R.Selection) :
    ∃ n, ∀ m ≥ n, s ∈ stage R s.position m := by
  obtain ⟨p,hp,ok,carriers,q,hq,solved⟩ := accepted R s
  obtain ⟨j,ctx⟩ := contexts_eventually ok
  obtain ⟨k,types⟩ := SortEnumeration.choices_eventually R.source.families [] solved
  refine ⟨max j k,fun m le => ?_⟩
  simp only [stage,usingSorts,hp]
  refine List.mem_flatMap.mpr ⟨s.annotations.extra,ctx m (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨s.annotations.collections,carriers,?_⟩
  change s ∈ match constraints R _ p.val s.annotations with
    | .error _ => []
    | .ok x => (choices x (sorts R.source.families [] m)).filterMap (check R s.position s.annotations)
  rw [hq]
  exact List.mem_filterMap.mpr ⟨s.supplied,types m (by omega),check_self R s⟩

/-- The extra constraint imposed by a source file is the constructor
written at each collection, when there is one. An unlabelled source
position admits every view validated in the signature. -/
def within (e : ModuleGrammar.Entry) (source : LanguageDef.Source) (i : Position l) (n : Nat) : List R.Selection :=
  (stage R i n).filter fun s => e.permitsAt l source s.position.val s.annotations.collections

def authored (e : ModuleGrammar.Entry) (i : Position l) (n : Nat) : List R.Selection :=
  within R e e.labelled i n

theorem authored_iff (e : ModuleGrammar.Entry) (s : R.Selection) :
    (∃ n, s ∈ authored R e s.position n) ↔
      e.RespectsAt l s.position.val s.annotations.collections := by
  constructor
  · rintro ⟨_,mem⟩
    exact (e.retainsAt_iff l _ _).mp (List.mem_filter.mp mem).2
  · intro retained
    obtain ⟨n,h⟩ := eventually R s
    exact ⟨n,List.mem_filter.mpr ⟨h n (Nat.le_refl _),(e.retainsAt_iff l _ _).mpr retained⟩⟩

theorem all_visits (e : ModuleGrammar.Entry) (ids : List R.Selection)
    (ok : ∀ s ∈ ids, e.RespectsAt l s.position.val s.annotations.collections) :
    ∃ n, ∀ m ≥ n, ∀ s ∈ ids, s ∈ authored R e s.position m := by
  refine together (P := fun s n => s ∈ authored R e s.position n) (xs := ids) ?_
  intro s mem
  obtain ⟨n,seen⟩ := eventually R s
  exact ⟨n,fun m le =>
    List.mem_filter.mpr ⟨seen m le,(e.retainsAt_iff l _ _).mpr (ok s mem)⟩⟩

def complete (n : Nat) :=
  (List.finRange l.rewrites.length).all fun i => (stage R i n).any fun s => decide (s.position = i)

theorem covered_iff : Function.Surjective R.sites.index ↔ ∃ n, complete R n :=
  SortEnumeration.covers _ Reading.Selection.position (stage R) (eventually R) (fun _ => List.mem_finRange _)

end Mettapedia.GSLT.Compilation.Correctness.FormationChoices

#print axioms Mettapedia.GSLT.Compilation.Correctness.FormationChoices.eventually
#print axioms Mettapedia.GSLT.Compilation.Correctness.FormationChoices.covered_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.FormationChoices.all_visits
