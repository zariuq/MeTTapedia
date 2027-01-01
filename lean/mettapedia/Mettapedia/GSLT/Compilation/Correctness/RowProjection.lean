module

public import Mettapedia.GSLT.Compilation.Correctness.ResolvedCollections
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredFormation
public import Mettapedia.GSLT.Compilation.Correctness.SourceSortChoices
public import Mettapedia.GSLT.Compilation.Correctness.StaticRequests

/-!
# Reading dependencies in the scope of a typed application

The written declaration fixes the order of its premises and all
explicit arguments. Each selected operation supplies a telescope at
the occurrence. Infer the remaining arguments in these telescopes.
An ordinary capture stays implicit. If an exchange refers to slots
inherited by a step, expose its local telescope at that step.

The resulting body has to typecheck in the original signature with
the same input, output and surviving premise demands. An exclusion
on a lexical binder contributes to the dependency selection itself.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ResolvedCollections

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef
open Parametric ModuleSource
open ParametricDecode (heads)
open TypedOccurrenceReader (Annotations SortChoices written issue)
open TypedOccurrences (Formation Demand)
open FormationChoices (constraints schema)
open LbnfDecode (Decode)
open RequestFormation (inputs)

variable {l : LanguageDef.Source} (R : TypedOccurrenceReader.Reading l)

/-- Constructor names have already been inserted. There is only the
structural reading of each remaining collection in this signature. -/
def structural (l : LanguageDef.Source) (p : DeclaredApplications.Prepared)
    (extra : TypedSourceContexts.Context) : Annotations l :=
  ⟨extra,(CollectionViews.fields p).map fun _ => none⟩

abbrev SortsAt := SortChoices (heads R.source.families)

def form (r : RewriteRule) (δ : TypedSourceContexts.Context) (ts : SortsAt R) : Decode R.code := do
  let p ← written r
  (issue l R.source.signature r (structural l p.val δ) ts).map Subtype.val

def solutions (r : RewriteRule) (δ : TypedSourceContexts.Context) (n : Nat) :
    List (SortsAt R) :=
  match written r with
  | .error _ => []
  | .ok p =>
    match constraints R r p.val (structural l p.val δ) with
    | .error _ => []
    | .ok q => SortEnumeration.choices q (SortEnumeration.sorts R.source.families [] n)

theorem formed {r δ ts c} (ok : form R r δ ts = .ok c) :
    c.source = r ∧ TypedSourceContexts.accepts l (schema r) δ ∧
      ∃ k, ∀ n ≥ k, ts ∈ solutions R r δ n := by
  unfold form at ok
  cases h : written r with
  | error msg => rw [h] at ok; contradiction
  | ok p =>
    simp only [h,bind,Except.bind] at ok
    obtain ⟨same,q,prep,ctx,_,key,done,solved⟩ := FormationChoices.issued R ok
    cases Except.ok.inj (prep.symm.trans h)
    obtain ⟨k,types⟩ := SortEnumeration.choices_eventually R.source.families [] solved
    exact ⟨same,ctx,k,fun n enough => by simpa only [solutions,h,done] using types n enough⟩

theorem form_operands {r δ ts c} (ok : form R r δ ts = .ok c) :
    ContextualApplications.validOperands r := by
  unfold form at ok
  cases h : written r with
  | error msg => rw [h] at ok; contradiction
  | ok p => exact TypedOccurrenceReader.written_operands h

/-- Only applications referring outside the explicit argument
site require a premise to expose its inherited scope. -/
def needsScope (r : RewriteRule) (binding : Option RuleBindingSpec) (i : Nat) : Bool :=
  binding.any fun b => b.occurrences.any fun o =>
    match o.site with
    | .premise j 0 _ => i == j && CoreReduction.inheritedArgument r o
    | _ => false

def expose (showScope : Bool) (p : Premise) (d : Demand) : Premise :=
  match p,d with
  | .congruence s t, .call (v :: vs) a b =>
    if showScope && a == b then .scopedStep ⟨v :: vs,a,s,t⟩ else p
  | _,_ => p

theorem expose_endpoints (showScope : Bool) (p : Premise) (d : Demand) :
    stepEndpoints (expose showScope p d) = stepEndpoints p := by
  unfold expose
  split
  · split <;> rfl
  · rfl

def expand (r : RewriteRule) (d : Option RuleBindingSpec) (goals : List Demand) :=
  (r.premises.zipIdx.zip goals).map fun ((p,i),g) => expose (needsScope r d i) p g

theorem expand_endpoints (r : RewriteRule) (d : Option RuleBindingSpec) (goals : List Demand)
    (len : goals.length = r.premises.length) :
    (expand r d goals).map stepEndpoints = r.premises.map stepEndpoints := by
  rw [expand,List.map_map]
  have same : (r.premises.zipIdx.zip goals).map Prod.fst = r.premises.zipIdx :=
    by simp [List.map_fst_zip,len]
  simp only [Function.comp_def,expose_endpoints]
  have endpoints := congrArg (fun ys : List (Premise × Nat) => (ys.map Prod.fst).map stepEndpoints) same
  simpa only [List.zipIdx_map_fst,List.map_map,Function.comp_def] using endpoints

def visible (r : RewriteRule) := LocalFreshness.attach .rewrite r r.bindings

def demands (r : RewriteRule) (f : Formation) :=
  ((r.premises.zip f.premises).filter fun z =>
    LocalFreshness.retain .rewrite r z.1).map Prod.snd

def bodyAt (r : RewriteRule) (δ : TypedSourceContexts.Context) (f : Formation)
    (b : RuleBindingSpec) : RewriteRule :=
  let d := AuthoredFormation.binding r b
  let row := { r with premises := expand r d f.premises }
  { LocalFreshness.attach .rewrite row d with typeContext := r.typeContext ++ δ }

/-- An actual binding declaration is read before a call is given
any additional scope. This keeps local names out of the caller. -/
def project (c : R.code) (δ : TypedSourceContexts.Context) : Decode RewriteRule := do
  let r := c.source
  let b ← BinderArguments.infer r.bindings .rewrite c.scopedUses
  let t := bodyAt r δ c.formation b
  unless c.formation.premises.length = r.premises.length ∧
      inputs (visible r) = inputs t do
    throw s!"a fixed request of {r.name} changed under the binding declaration"
  return t

variable {R}

/-- The two formation problems can differ: an implicit captured
body becomes an application when its arguments are exchanged. -/
structure Projected (c : R.code) (δ : TypedSourceContexts.Context) (t : RewriteRule) : Prop where
  inferred : ∃ b, BinderArguments.infer c.source.bindings .rewrite c.scopedUses = .ok b ∧
    t = bodyAt c.source δ c.formation b
  arity : c.formation.premises.length = c.source.premises.length
  fixed : inputs (visible c.source) = inputs t

theorem projected {c : R.code} {δ t} (ok : project R c δ = .ok t) : Projected (R := R) c δ t := by
  unfold project at ok
  simp only [bind,Except.bind] at ok
  split at ok
  · contradiction
  · rename_i b supplied
    split at ok
    · rename_i valid
      cases ok
      exact ⟨⟨b,supplied,rfl⟩,valid.1,valid.2⟩
    · contradiction

theorem Projected.shape {c : R.code} {δ t} (h : Projected (R := R) c δ t) :
    t.name = c.source.name ∧ t.typeContext = c.source.typeContext ++ δ ∧
      t.left = c.source.left ∧ t.right = c.source.right := by
  obtain ⟨_,_,rfl⟩ := h.inferred
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem Projected.recover {c : R.code} {δ t} (h : Projected (R := R) c δ t) :
    ∃ places groups, t = bodyAt c.source δ c.formation
        (BinderArguments.augment (BinderArguments.explicit c.source.bindings) groups) ∧
      List.Forall₂ (fun v p => BinderArguments.locate c.source.bindings
        (TypedOccurrenceReader.captureTable c.scopedUses.sites) v = .ok p)
        (c.scopedUses.sites.filter (BinderArguments.pending .rewrite c.source.bindings)) places ∧
      List.Forall₂ (fun name g => g.name = name ∧ BinderArguments.Supported .rewrite places g)
        (places.map BinderArguments.Place.name).eraseDups groups := by
  obtain ⟨b,seen,rfl⟩ := h.inferred
  obtain ⟨places,groups,hb,origins,supported⟩ := BinderArguments.supported seen
  exact ⟨places,groups,by rw [hb],origins,supported⟩

#print axioms formed
#print axioms expose_endpoints
#print axioms Projected.shape
#print axioms Projected.recover

end Mettapedia.GSLT.Compilation.Correctness.ResolvedCollections
