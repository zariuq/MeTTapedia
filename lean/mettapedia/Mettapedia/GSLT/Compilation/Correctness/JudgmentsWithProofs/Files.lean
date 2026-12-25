module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.WaysBack
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Definitions
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.SortsForParameters
public import Mettapedia.GSLT.LanguageDef.UnchangedTerms

/-!
# Files over a page

A file declares constants and says something about them: definitions as equations, axioms and proved theorems. Both can
have sort parameters. For a page the constants are names of the caller, one for every choice of sorts for the
parameters (`Constants.frame`), and what the file says are lines, at every choice of sorts (`File.lines`).

* In a larger vocabulary the parameters range over more sorts. `File.linesIn` is what the same file says there, beside
  further constants. `File.derivesWith_back` takes back every derivation from it: a constant at new sorts becomes the
  constant at the sorts to which they go, and so does every line.
* A derivation from the lines of a file can mention sort parameters, and it stays a derivation when these parameters get
  sorts (`File.derivesWith_at`). The constants of the file are then used at the new sorts, and so is every line.
  `Page.derivesWith_atSorts` says this for every caller whose names become names at the new sorts.
* `File.derived_line_by_line`: let every line of a file be assumed, or derivable from the lines before it. Then every
  line is derivable from the assumed ones.
-/

@[expose] public section

set_option autoImplicit false

/-! ## A map of signatures with a map of names -/

namespace Mettapedia.OSLF.Binding

open Mettapedia.OSLF.Binding.CommonABT (changeHead Head)
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs (arity_unknown head_unknown)

variable {S T : Signature} {N M : Type} {d : N → MetaArity S} {e : M → MetaArity T}

/-- **A map of signatures together with a map of names.** -/
def SigMor.withNames (F : SigMor S T) (g : N → M) (sorts : ∀ n, e (g n) = mapArity F.sortMap (d n)) :
    SigMor (ContextualFamily.signature S d) (ContextualFamily.signature T e) where
  sortMap := F.sortMap
  opMap := fun {sort} operation => match sort, operation with
    | _, .inl operation => .inl (F.opMap operation)
    | _, .inr (.mk n) =>
        .inr ((show (e (g n)).2 = F.sortMap (d n).2 from congrArg Prod.snd (sorts n)) ▸ .mk (g n))
  carriesArity := fun {sort} operation => match sort, operation with
    | _, .inl operation => F.carriesArity operation
    | _, .inr (.mk n) => by
        refine (arity_unknown (g n) _).trans ?_
        rw [sorts n]
        exact (mapFlatArity F.sortMap (d n).1).symm

theorem changeHead_name (F : SigMor S T) (g : N → M) (sorts : ∀ n, e (g n) = mapArity F.sortMap (d n)) (n : N) :
    changeHead (F.withNames g sorts) ⟨(d n).2, .inr (.mk n)⟩ =
      (⟨(e (g n)).2, .inr (.mk (g n))⟩ : Head (ContextualFamily.signature T e)) :=
  head_unknown (S := T) (d := e) (g n) (show (e (g n)).2 = F.sortMap (d n).2 from congrArg Prod.snd (sorts n))

end Mettapedia.OSLF.Binding

namespace Mettapedia.GSLT.LanguageDef.SignatureIndexedABT

variable {A B C : Type} {image : B → C ⊕ Term C} {change : A → B} {change' : A → C}

mutual
/-- Two changes of the heads of a tree, one after the other. -/
theorem replace_changed (agrees : ∀ head, image (change head) = .inl (change' head)) (t : Term A) :
    replace image (mapHeads change t) = mapHeads change' t := by
  match t with
  | .idx i => rfl
  | .node head fields => simp only [mapHeads, replace, agrees, replaceFields_changed agrees fields]

theorem replaceFields_changed (agrees : ∀ head, image (change head) = .inl (change' head)) (fields : Fields A) :
    replaceFields image (mapFieldHeads change fields) = mapFieldHeads change' fields := by
  match fields with
  | .nil => rfl
  | .cons depth t rest =>
      simp only [mapFieldHeads, replaceFields, replace_changed agrees t, replaceFields_changed agrees rest]
end

end Mettapedia.GSLT.LanguageDef.SignatureIndexedABT

/-! ## Constants with sort parameters -/

namespace Mettapedia.GSLT.LanguageDef.Parametric

open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.GSLT.Compilation.Correctness.ParametricSource (ParameterTerms)

variable {H K : Sorts} {U V : Type}

/-- **Constants with sort parameters**, such as those that a file declares. -/
structure Constants (H : Sorts) where
  Name : Type
  Parameters : Name → Type
  sort : ∀ c, Ty H (Parameters c)

namespace Constants

/-- The constants as names of a caller, one at every choice of sorts for the parameters. -/
abbrev frame (E : Constants H) (cs : Schemes H Constructor) (V : Type) : Frame (Constructor.signature cs V) :=
  ⟨Σ c, E.Parameters c → Ty H V, fun n => ([], (E.sort n.1).subst n.2)⟩

/-- A constant at these sorts. -/
def constant (E : Constants H) (cs : Schemes H Constructor) {Γ : List (Ty H V)} (c : E.Name)
    (τ : E.Parameters c → Ty H V) : Term (ParameterTerms cs (E.frame cs V)) Γ ((E.sort c).subst τ) :=
  .op (S := ParameterTerms cs (E.frame cs V)) (.inr (.mk (⟨c, τ⟩ : (E.frame cs V).Names))) .nil

/-- The same constants, over more sorts. -/
def weaken (h : Extends H K) (E : Constants H) : Constants K := ⟨E.Name, E.Parameters, fun c => (E.sort c).weaken h⟩

/-- The constants of two collections. -/
def beside (E P : Constants H) : Constants H where
  Name := E.Name ⊕ P.Name
  Parameters := Sum.elim E.Parameters P.Parameters
  sort
    | .inl c => E.sort c
    | .inr k => P.sort k

/-- **Sorts for the parameters**, in a term over the constants. -/
def change (E : Constants H) (cs : Schemes H Constructor) (σ : U → Ty H V) :
    SigMor (ParameterTerms cs (E.frame cs U)) (ParameterTerms cs (E.frame cs V)) :=
  (Constructor.change cs σ).withNames (fun n => (⟨n.1, Ty.subst σ ∘ n.2⟩ : (E.frame cs V).Names))
    fun n => Prod.ext rfl (Ty.subst_comp n.2 σ (E.sort n.1)).symm

variable {h : Extends H K} {cs : Schemes H Constructor} {ds : Schemes K Constructor}

/-- **Sorts of a larger vocabulary for the parameters**, beside further constants. -/
def into (E : Constants H) (f : Inclusion h cs ds) (P : Constants K) (σ : U → Ty K V) :
    SigMor (ParameterTerms cs (E.frame cs U)) (ParameterTerms ds (((E.weaken h).beside P).frame ds V)) :=
  ((f.morphism U).comp (Constructor.change ds σ)).withNames
    (fun n => (⟨.inl n.1, fun x => ((n.2 x).weaken h).subst σ⟩ : (((E.weaken h).beside P).frame ds V).Names))
    fun n => Prod.ext rfl (by
      refine Eq.symm ((congrArg (Ty.subst σ) (Ty.weaken_subst h n.2 (E.sort n.1))).trans ?_)
      exact Ty.subst_comp _ σ _)

end Constants
end Mettapedia.GSLT.LanguageDef.Parametric

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields mapHeads mapFieldHeads replace_changed
  replaceFields_changed replaceFields_eq)
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.CommonABT (Translation lower lowerArgs lowerArgs_cast lowerArgs_mapArgs changeHead Head)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities)
open GuardedPremises (Facts Query)
open ParametricSource (ParameterTerms)
open FamilyImports (RelationMap)
open RecordedProofs (tree tree_injective)
open FamilyFormation (Instances DerivesWith)

variable {H K : Sorts} {h : Extends H K} {U V : Type}

/-! ## Closed judgments over the constants -/

section Moved
variable {W : Type} {cs : Schemes H Constructor} {ds : Schemes K Constructor} {rs : Schemes H Relation}
  {ts : Schemes K Relation} {B : Frame (Constructor.signature cs V)} {B' : Frame (Constructor.signature ds W)}

/-- A closed judgment along a map of its terms and a map of its forms. -/
def mapped (F : SigMor (ParameterTerms cs B) (ParameterTerms ds B')) (form : Occurrence rs V → Occurrence ts W)
    (arity : ∀ o, arities ds ts W (form o) = mapArities F.sortMap (arities cs rs V o)) (j : ClosedJudgment rs B) :
    ClosedJudgment ts B' :=
  ⟨form j.head, castArgsArity (T := ParameterTerms ds B') (arity j.head).symm
    (mapArgs F (fun _ (v : Var [] _) => nomatch v) j.arguments)⟩

theorem tree_mapped (F : SigMor (ParameterTerms cs B) (ParameterTerms ds B')) (form : Occurrence rs V → Occurrence ts W)
    (arity : ∀ o, arities ds ts W (form o) = mapArities F.sortMap (arities cs rs V o)) (j : ClosedJudgment rs B) :
    tree (mapped F form arity j) = (form j.head, mapFieldHeads (changeHead F) (tree j).2) :=
  Prod.ext rfl ((lowerArgs_cast (S := ParameterTerms ds B') _ _).trans
    (lowerArgs_mapArgs F _ (fun _ (v : Var [] _) => nomatch v) j.arguments))
end Moved

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

namespace Mettapedia.GSLT.LanguageDef.Parametric

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (mapHeads mapFieldHeads replace_changed replaceFields_changed
  replaceFields_eq Fields)
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.CommonABT (Translation lower changeHead Head)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open ParametricSource (ParameterTerms)
open FamilyImports (RelationMap)

variable {H K : Sorts} {h : Extends H K} {U V : Type}

section Judgments
variable (E : Constants H) {cs : Schemes H Constructor} {ds : Schemes K Constructor} {rs : Schemes H Relation}

/-- **A closed judgment over the constants, with sorts for its parameters.** -/
def Constants.at (σ : U → Ty H V) (j : ClosedJudgment rs (E.frame cs U)) : ClosedJudgment rs (E.frame cs V) :=
  mapped (E.change cs σ) (Occurrence.subst σ) (Occurrence.arity_subst Relation.fields σ) j

variable {ts : Schemes K Relation}

/-- **The same with sorts of a larger vocabulary**, beside further constants. -/
def Constants.within (f : Inclusion h cs ds) (g : RelationMap h rs ts) (P : Constants K) (σ : U → Ty K V)
    (j : ClosedJudgment rs (E.frame cs U)) : ClosedJudgment ts (((E.weaken h).beside P).frame ds V) :=
  mapped (E.into f P σ) (fun o => (g.occurrence o).subst σ)
    (fun o => (Occurrence.arity_subst Relation.fields σ (g.occurrence o)).trans
      ((congrArg (mapArities (Ty.subst σ)) (g.arity o)).trans (mapArities_comp _ _ _))) j
end Judgments

/-! ## The way back for constants -/

section Back
variable (E : Constants H) {cs : Schemes H Constructor} {ds : Schemes K Constructor} (f : Inclusion h cs ds)
  (r : Retraction h V) (P : Constants K) (given : Replacements f r (E.frame cs V))
  (closed : ∀ k (τ : P.Parameters k → Ty K V), Term (ParameterTerms cs (E.frame cs V)) []
    (r.back ((P.sort k).subst τ)))

/-- **A constant at new sorts becomes the constant at the sorts to which they go**, and a further constant becomes a
closed term. -/
def Constants.namesBack : NamesBack r (((E.weaken h).beside P).frame ds V) (E.frame cs V)
  | ⟨.inl c, τ⟩ => .inl ⟨.inr ((show ((E.sort c).subst (r.back ∘ τ)) = r.back (((E.sort c).weaken h).subst τ) from
      (r.natural (E.sort c) τ).symm) ▸ .mk (⟨c, r.back ∘ τ⟩ : (E.frame cs V).Names)), arity_unknown _ _⟩
  | ⟨.inr k, τ⟩ => .inr (closed k τ)

/-- A term over the constants, first with new sorts for its parameters and then taken back, is the term with the sorts
to which they go. -/
theorem Constants.head_back (σ : U → Ty K V) (head : Head (ParameterTerms cs (E.frame cs U))) :
    Translation.imageHead r.back (callerHead f r given (E.namesBack r P closed)) (changeHead (E.into f P σ) head) =
      .inl (changeHead (E.change cs (r.back ∘ σ)) head) := by
  match head with
  | ⟨_, .inl ⟨o, rfl⟩⟩ =>
      refine (congrArg (Sum.map _ lower) (operationBack_old f r given (r.operator_moved f o σ) _ rfl)).trans ?_
      exact congrArg Sum.inl ((packed _ _ _).trans (packed _ _ _).symm)
  | ⟨_, .inr (.mk ⟨c, τ⟩)⟩ =>
      have sorts : (r.back ∘ fun x => ((τ x).weaken h).subst σ) = Ty.subst (r.back ∘ σ) ∘ τ :=
        funext fun x => r.natural (τ x) σ
      rw [show changeHead (E.into f P σ) _ = _ from changeHead_name _ _ _ (⟨c, τ⟩ : (E.frame cs U).Names),
        show changeHead (E.change cs (r.back ∘ σ)) _ = _ from changeHead_name _ _ _ (⟨c, τ⟩ : (E.frame cs U).Names)]
      refine congrArg Sum.inl ((head_unknown (S := Constructor.signature cs V) (d := (E.frame cs V).arity)
        (⟨c, r.back ∘ fun x => ((τ x).weaken h).subst σ⟩ : (E.frame cs V).Names) _).trans ?_)
      rw [sorts]
end Back

/-! ## Files -/

/-- **A file over a page**: constants, and closed judgments about them. Both can have sort parameters. -/
structure File (cs : Schemes H Constructor) (rs : Schemes H Relation) where
  constants : Constants H
  Line : Type
  Parameters : Line → Type
  statement : ∀ l, ClosedJudgment rs (constants.frame cs (Parameters l))

namespace File

section Lines
variable {cs : Schemes H Constructor} {ds : Schemes K Constructor} {rs : Schemes H Relation} {ts : Schemes K Relation}
  (F : File cs rs)

/-- **The lines of a file**: what it says, at every choice of sorts. -/
def lines (V : Type) (j : ClosedJudgment rs (F.constants.frame cs V)) : Prop :=
  ∃ l σ, F.constants.at σ (F.statement l) = j

/-- What it says in a larger vocabulary, beside further constants, at every choice of sorts. -/
def linesIn (f : Inclusion h cs ds) (g : RelationMap h rs ts) (P : Constants K) (V : Type)
    (j : ClosedJudgment ts (((F.constants.weaken h).beside P).frame ds V)) : Prop :=
  ∃ l σ, F.constants.within f g P σ (F.statement l) = j
end Lines

section Back
variable {cs : Schemes H Constructor} {ds : Schemes K Constructor} {decl tests : Schemes H Relation}
  (F : File (CollectionSplices.extend cs) (table decl tests))
  (f : Inclusion h (CollectionSplices.extend cs) (CollectionSplices.extend ds)) (r : Retraction h V) (P : Constants K)
  (given : Replacements f r (F.constants.frame (CollectionSplices.extend cs) V))
  (closed : ∀ k (τ : P.Parameters k → Ty K V),
    Term (ParameterTerms (CollectionSplices.extend cs) (F.constants.frame (CollectionSplices.extend cs) V)) []
      (r.back ((P.sort k).subst τ)))

/-- The way back for the terms over the constants of a file and over further constants. -/
noncomputable abbrev back : Along (table (weakened h decl) (weakened h tests)) (table decl tests)
    (((F.constants.weaken h).beside P).frame (CollectionSplices.extend ds) V)
    (F.constants.frame (CollectionSplices.extend cs) V) :=
  callerBack f r given (F.constants.namesBack r P closed) decl tests

/-- **A judgment with new sorts for its parameters, taken back, is the judgment with the sorts to which they go.** -/
theorem judgment_back (σ : U → Ty K V)
    (j : ClosedJudgment (table decl tests) (F.constants.frame (CollectionSplices.extend cs) U)) :
    (F.back f r P given closed).judgment (RecordedProofs.tree (F.constants.within f (both h decl tests) P σ j)) =
      RecordedProofs.tree (F.constants.at (r.back ∘ σ) j) := by
  refine (congrArg (F.back f r P given closed).judgment (tree_mapped (F.constants.into f P σ) _ _ j)).trans ?_
  refine Eq.trans ?_ (tree_mapped (F.constants.change (CollectionSplices.extend cs) (r.back ∘ σ)) _ _ j).symm
  refine Prod.ext (form_moved r j.head σ) ?_
  exact (replaceFields_eq _ _).symm.trans (replaceFields_changed (F.constants.head_back f r P given closed σ) _)

/-- **What a file derives in a larger vocabulary, it derives**: a closed judgment about its constants, with any sorts
for its parameters, goes back to the judgment with the sorts to which they go. -/
theorem derivesWith_back [DecidableEq V] (L : Page cs decl tests)
    {E' : Laws (weakened h tests) (((F.constants.weaken h).beside P).frame (CollectionSplices.extend ds) V)}
    {E : Laws tests (F.constants.frame (CollectionSplices.extend cs) V)}
    (laws : (F.back f r P given closed).CarriesLaws E' E) {C' : GuardedPremises.Interpretation _}
    {C : GuardedPremises.Interpretation _} (σ : U → Ty K V)
    (j : ClosedJudgment (table decl tests) (F.constants.frame (CollectionSplices.extend cs) U))
    (derived : FamilyFormation.DerivesWith (L.along f).logic _ C'
      (E'.instances (weakened h decl) ⊔ Lines (F.linesIn f (both h decl tests) P V))
        ⟨[], [], F.constants.within f (both h decl tests) P σ j⟩) :
    FamilyFormation.DerivesWith L.logic _ C (E.instances decl ⊔ Lines (F.lines V))
      ⟨[], [], F.constants.at (r.back ∘ σ) j⟩ :=
  L.derivesWith_back f r given (F.constants.namesBack r P closed) laws
    (by
      rintro _ ⟨l, τ, rfl⟩
      exact ⟨_, ⟨l, r.back ∘ τ, rfl⟩, (F.judgment_back f r P given closed τ _).symm⟩)
    ⟨rfl, rfl, (F.judgment_back f r P given closed σ j).symm⟩ derived
end Back

end File

end Mettapedia.GSLT.LanguageDef.Parametric

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields)
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.CommonABT (Translation Head changeHead)
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.OSLF.Binding.ContextualFamily.CommonABT (skeletonArgs)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt HypotheticalPremise)
open SortInstantiation (arities change)
open GuardedPremises (Query)
open ParametricSource (ParameterTerms)
open RecordedProofs (tree treeAt value chosen)
open FamilyFormation (Instances DerivesWith derivesWith_closed)

variable {H : Sorts} {U V W : Type}

/-! ## The caller's names at chosen sorts -/

section Sorts
variable {cs : Schemes H Constructor} (rs : Schemes H Relation) {B : Frame (Constructor.signature cs V)}
  {B' : Frame (Constructor.signature cs W)} (τ : V → Ty H W) (g : B.Names → B'.Names)
  (sorts : ∀ n, B'.arity (g n) = mapArity (Ty.subst τ) (B.arity n))

/-- **Judgments with sorts for the parameters of the caller**, whose names become names at these sorts. -/
def atSorts : Along rs rs B B' where
  terms := Translation.strict ((Constructor.change cs τ).withNames g sorts)
  form := Occurrence.subst τ
  arity := Occurrence.arity_subst Relation.fields τ

/-- An operation at chosen sorts, when the parameters in these sorts get sorts. -/
theorem changeHead_atSorts (σ : U → Ty H V) (p : Head (Constructor.signature cs U)) :
    changeHead ((Constructor.change cs τ).withNames g sorts) (chosen B σ p) =
      chosen B' (fun u => (σ u).subst τ) p := by
  obtain ⟨_, o, rfl⟩ := p
  refine (packed (cs := cs) (B := B') ((o.change σ).change τ) _ _).trans (Eq.trans ?_
    (packed (cs := cs) (B := B') (o.change fun u => (σ u).subst τ) _ _).symm)
  rw [Constructor.Operator.change_comp]

/-- An instance of a judgment, when the parameters of the caller get sorts. -/
theorem treeAt_atSorts {A : Frame (Constructor.signature cs U)} {Ω : List (Ty H V)} {Ω' : List (Ty H W)}
    {σ : U → Ty H V} {θ : OpenAssignment ((change cs rs σ).frame A).arity B.arity Ω}
    {θ' : OpenAssignment ((change cs rs fun u => (σ u).subst τ).frame A).arity B'.arity Ω'}
    (values : ∀ n, value (rs := rs) (A := A) (B := B') ⟨fun u => (σ u).subst τ, θ'⟩ n =
      (atSorts rs τ g sorts).terms.tree (value (rs := rs) (A := A) (B := B) ⟨σ, θ⟩ n)) (n : Nat) {Ξ : List (Ty H U)}
    (j : JudgmentAt (arities cs rs U) A Ξ) :
    treeAt (rs := rs) (B := B') ⟨fun u => (σ u).subst τ, θ'⟩ n j =
      (atSorts rs τ g sorts).judgment (treeAt (rs := rs) (B := B) ⟨σ, θ⟩ n j) := by
  refine Prod.ext (Occurrence.subst_comp σ τ j.head).symm ?_
  refine Eq.trans ?_ ((atSorts rs τ g sorts).terms.map_fillFields
    (operation' := chosen B' fun u => (σ u).subst τ)
    (fun p fields => (Translation.strict_node _ _ _).trans
      (congrArg (fun p => Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Term.node p _)
        (changeHead_atSorts τ g sorts σ p))) _ n (skeletonArgs j.arguments)).symm
  exact congrArg (fun v => Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme.fillFields _ v n _) (funext values)
end Sorts

/-! ## Pages -/

section Pages
variable {cs : Schemes H Constructor} {decl tests : Schemes H Relation}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}
  {B' : Frame (Constructor.signature (CollectionSplices.extend cs) W)} (τ : V → Ty H W) (g : B.Names → B'.Names)
  (sorts : ∀ n, B'.arity (g n) = mapArity (Ty.subst τ) (B.arity n))

/-- **An instance of an inference stays one when the parameters in it get sorts.** -/
theorem carries_atSorts (L : Page cs decl tests) : (atSorts (table decl tests) τ g sorts).Carries L L := by
  intro s Ω σ θ
  obtain ⟨θ', values⟩ := exists_values (atSorts (table decl tests) τ g sorts).terms
    (d := ((change (CollectionSplices.extend cs) (table decl tests) σ).frame (L.frame s)).arity)
    (d' := ((change (CollectionSplices.extend cs) (table decl tests) fun u => (σ u).subst τ).frame (L.frame s)).arity)
    (fun n => (congrArg (fun f => mapArity f ((L.frame s).arity n)) (funext fun t => (Ty.subst_comp σ τ t).symm)).trans
      (mapArity_comp (Ty.subst σ) (Ty.subst τ) ((L.frame s).arity n)).symm) θ
  have trees (n : Nat) {Ξ : List (Ty H (L.Parameters s))} (j) :=
    treeAt_atSorts (table decl tests) τ g sorts (A := L.frame s) (σ := σ) (θ := θ) (θ' := θ') values n (Ξ := Ξ) j
  have asks (p : HypotheticalPremise (arities (CollectionSplices.extend cs) (table decl tests) _) (L.frame s) []) :
      (atSorts (table decl tests) τ g sorts).Asks ⟨σ, θ⟩ ⟨fun u => (σ u).subst τ, θ'⟩ p p :=
    ⟨(List.map_congr_left fun t _ => (Ty.subst_comp σ τ t).symm).trans
      (List.map_map (g := Ty.subst τ) (f := Ty.subst σ) (l := p.binders)).symm,
      List.map_congr_left fun h _ => trees _ h, trees _ _⟩
  exact ⟨s, _, θ', trees 0 _, fun a mem => ⟨a, mem, asks _⟩, fun c mem => ⟨c, mem, asks _⟩⟩

/-- **A derivation from lines is one at all sorts for its parameters.** -/
theorem Page.derivesWith_atSorts [DecidableEq V] [DecidableEq W] (L : Page cs decl tests)
    {E : Laws tests B} {E' : Laws tests B'} (laws : (atSorts (table decl tests) τ g sorts).CarriesLaws E E')
    {A : ClosedJudgment (table decl tests) B → Prop} {A' : ClosedJudgment (table decl tests) B' → Prop}
    (lines : (atSorts (table decl tests) τ g sorts).CarriesLines A A') {C : GuardedPremises.Interpretation B}
    {C' : GuardedPremises.Interpretation B'} {q : Query (table decl tests) B} {q' : Query (table decl tests) B'}
    (image : (atSorts (table decl tests) τ g sorts).Image q q')
    (derived : DerivesWith L.logic B C (E.instances decl ⊔ Lines A) q) :
    DerivesWith L.logic B' C' (E'.instances decl ⊔ Lines A') q' := by
  refine Along.derivesWith_along (carries_atSorts τ g sorts L) (fun D holds => ?_) image derived
  obtain ⟨first, second⟩ := (Instances.holds_sup _ _ _).mp holds
  exact (Instances.holds_sup _ _ _).mpr ⟨Along.holds_pulled laws D first, Along.lines_pulled lines D second⟩

/-- Equality is the same at all sorts. -/
theorem equality_atSorts : (atSorts (table decl (claims H)) τ g sorts).CarriesLaws (equality (B := B)) equality :=
  Along.equality_along (φ := atSorts (table decl (claims H)) τ g sorts) (fun _ _ => rfl)
    (Translation.strict_uniform _)

/-- **Lines that are derivable from other lines can be replaced by them.** -/
theorem Page.derivesWith_replaced [DecidableEq V] (L : Page cs decl tests) (C : GuardedPremises.Interpretation B)
    {E : Laws tests B} (stable : E.Stable) {A A' : ClosedJudgment (table decl tests) B → Prop}
    (lines : ∀ j, A j → DerivesWith L.logic B C (E.instances decl ⊔ Lines A') ⟨[], [], j⟩)
    {q : Query (table decl tests) B} (derived : DerivesWith L.logic B C (E.instances decl ⊔ Lines A) q) :
    DerivesWith L.logic B C (E.instances decl ⊔ Lines A') q := by
  obtain ⟨closed, further⟩ := derivesWith_closed L.logic B C (E.instances decl ⊔ Lines A')
  refine derived _ closed ((Instances.holds_sup _ _ _).mpr ⟨((Instances.holds_sup _ _ _).mp further).1, ?_⟩)
  rintro _ _ @⟨Γ, hs, j, line⟩ -
  have moved := L.derivesWith_cuts C stable A' (Γ := []) (Δ := Γ) (fun _ v => nomatch v) (hs := []) (hs' := hs)
    (lines j line) fun _ none => (List.not_mem_nil none).elim
  exact cast (congrArg (fun j => DerivesWith L.logic B C (E.instances decl ⊔ Lines A') ⟨Γ, hs, j⟩)
    (moved_closed _ j)) moved
end Pages

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

/-! ## Files -/

namespace Mettapedia.GSLT.LanguageDef.Parametric

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (mapFieldHeads mapFieldHeads_eq mapFieldHeads_comp mapHeads_same)
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.CommonABT (lower_injective castSort lower_castSort lower_mapTerm changeHead Head)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open ParametricSource (ParameterTerms)

variable {H : Sorts} {U V W : Type}

section Constants
variable (E : Constants H) {cs : Schemes H Constructor} {rs : Schemes H Relation}

/-- Sorts for the parameters can be chosen in two steps, in every operation and constant. -/
theorem Constants.changeHead_change (σ : U → Ty H V) (τ : V → Ty H W)
    (head : Head (ParameterTerms cs (E.frame cs U))) :
    changeHead (E.change cs τ) (changeHead (E.change cs σ) head) =
      changeHead (E.change cs fun x => (σ x).subst τ) head := by
  match head with
  | ⟨_, .inl ⟨o, rfl⟩⟩ =>
      refine (packed (cs := cs) (B := E.frame cs W) ((o.change σ).change τ) _ _).trans (Eq.trans ?_
        (packed (cs := cs) (B := E.frame cs W) (o.change fun u => (σ u).subst τ) _ _).symm)
      rw [Constructor.Operator.change_comp]
  | ⟨_, .inr (.mk ⟨c, ρ⟩)⟩ =>
      rw [show changeHead (E.change cs σ) _ = _ from changeHead_name _ _ _ (⟨c, ρ⟩ : (E.frame cs U).Names),
        show changeHead (E.change cs fun x => (σ x).subst τ) _ = _ from
          changeHead_name _ _ _ (⟨c, ρ⟩ : (E.frame cs U).Names)]
      refine (changeHead_name _ _ _ (⟨c, Ty.subst σ ∘ ρ⟩ : (E.frame cs V).Names)).trans ?_
      rw [show (Ty.subst τ ∘ (Ty.subst σ ∘ ρ) : E.Parameters c → Ty H W) = (Ty.subst fun x => (σ x).subst τ) ∘ ρ from
        funext fun x => Ty.subst_comp σ τ (ρ x)]

/-- The judgment with sorts for its parameters is its translation. -/
theorem Constants.tree_at (σ : U → Ty H V) (j : ClosedJudgment rs (E.frame cs U)) :
    RecordedProofs.tree (E.at σ j) = (atSorts rs (B := E.frame cs U) (B' := E.frame cs V) σ
      (fun n => ⟨n.1, Ty.subst σ ∘ n.2⟩) fun n => Prod.ext rfl (Ty.subst_comp n.2 σ (E.sort n.1)).symm).judgment
        (RecordedProofs.tree j) :=
  (tree_mapped _ _ _ j).trans (Prod.ext rfl (mapFieldHeads_eq _ _))

/-- Sorts for the parameters of a judgment can be chosen in two steps. -/
theorem Constants.at_at (σ : U → Ty H V) (τ : V → Ty H W) (j : ClosedJudgment rs (E.frame cs U)) :
    E.at τ (E.at σ j) = E.at (fun x => (σ x).subst τ) j := by
  refine RecordedProofs.tree_injective ?_
  refine (tree_mapped (E.change cs τ) _ _ (E.at σ j)).trans
    ((congrArg (fun t => (Occurrence.subst τ (E.at σ j).head, mapFieldHeads (changeHead (E.change cs τ)) t.2))
      (tree_mapped (E.change cs σ) (Occurrence.subst σ) _ j)).trans ?_)
  refine Eq.trans ?_ (tree_mapped (E.change cs fun x => (σ x).subst τ) _ _ j).symm
  refine Prod.ext (Occurrence.subst_comp σ τ j.head) ?_
  refine (mapFieldHeads_comp _ _ _).trans ?_
  exact congrArg (fun f => mapFieldHeads f (RecordedProofs.tree j).2) (funext (E.changeHead_change σ τ))
end Constants

/-- **What a file derives with sort parameters, it derives at all sorts for them.** -/
theorem File.derivesWith_at [DecidableEq U] [DecidableEq V] {cs : Schemes H Constructor}
    {decl tests : Schemes H Relation} (F : File (CollectionSplices.extend cs) (table decl tests))
    (L : Page cs decl tests) {E : Laws tests (F.constants.frame (CollectionSplices.extend cs) U)}
    {E' : Laws tests (F.constants.frame (CollectionSplices.extend cs) V)} (σ : U → Ty H V)
    (laws : (atSorts (table decl tests) (B := F.constants.frame (CollectionSplices.extend cs) U)
      (B' := F.constants.frame (CollectionSplices.extend cs) V) σ (fun n => ⟨n.1, Ty.subst σ ∘ n.2⟩)
      fun n => Prod.ext rfl (Ty.subst_comp n.2 σ (F.constants.sort n.1)).symm).CarriesLaws E E')
    {C : GuardedPremises.Interpretation _} {C' : GuardedPremises.Interpretation _}
    {j : ClosedJudgment (table decl tests) (F.constants.frame (CollectionSplices.extend cs) U)}
    (derived : FamilyFormation.DerivesWith L.logic _ C (E.instances decl ⊔ Lines (F.lines U)) ⟨[], [], j⟩) :
    FamilyFormation.DerivesWith L.logic _ C' (E'.instances decl ⊔ Lines (F.lines V)) ⟨[], [], F.constants.at σ j⟩ :=
  L.derivesWith_atSorts σ _ _ laws
    (by
      rintro _ ⟨l, τ, rfl⟩
      exact ⟨_, ⟨l, fun x => (τ x).subst σ, F.constants.at_at τ σ _ |>.symm⟩, F.constants.tree_at σ _⟩)
    ⟨rfl, rfl, F.constants.tree_at σ j⟩ derived

/-- The file with some of its lines. -/
def File.taking {cs : Schemes H Constructor} {rs : Schemes H Relation} (F : File cs rs) (A : F.Line → Prop) :
    File cs rs where
  constants := F.constants
  Line := {l // A l}
  Parameters l := F.Parameters l.1
  statement l := F.statement l.1

/-- **A file is derived line by line.** Let every line be assumed, or derivable from the lines before it, at its own
sort parameters. Then every line is derivable from the assumed ones, at all sorts. "Before" is any well-founded
relation. -/
theorem File.derived_line_by_line {cs : Schemes H Constructor} {decl tests : Schemes H Relation}
    (F : File (CollectionSplices.extend cs) (table decl tests)) [∀ l, DecidableEq (F.Parameters l)]
    (L : Page cs decl tests) (E : ∀ V, Laws tests (F.constants.frame (CollectionSplices.extend cs) V))
    (stable : ∀ V, (E V).Stable) (laws : ∀ {U V : Type} (σ : U → Ty H V),
      (atSorts (table decl tests) (B := F.constants.frame (CollectionSplices.extend cs) U)
        (B' := F.constants.frame (CollectionSplices.extend cs) V) σ (fun n => ⟨n.1, Ty.subst σ ∘ n.2⟩)
        fun n => Prod.ext rfl (Ty.subst_comp n.2 σ (F.constants.sort n.1)).symm).CarriesLaws (E U) (E V))
    (assumed : F.Line → Prop) {before : F.Line → F.Line → Prop} (order : WellFounded before)
    (derived : ∀ l, assumed l ∨ ∃ C, FamilyFormation.DerivesWith L.logic _ C
      ((E (F.Parameters l)).instances decl ⊔ Lines ((F.taking (before · l)).lines (F.Parameters l)))
        ⟨[], [], F.statement l⟩) [DecidableEq V] (C : GuardedPremises.Interpretation _) (l : F.Line)
    (σ : F.Parameters l → Ty H V) :
    FamilyFormation.DerivesWith L.logic _ C ((E V).instances decl ⊔ Lines ((F.taking assumed).lines V))
      ⟨[], [], F.constants.at σ (F.statement l)⟩ := by
  induction l using order.induction with
  | _ l hypothesis =>
    rcases derived l with assumption | ⟨C', derived⟩
    · exact derivesWith_line L.logic C ⟨⟨l, assumption⟩, σ, rfl⟩
    · refine L.derivesWith_replaced C (stable V) ?_ ((F.taking (before · l)).derivesWith_at L σ (laws σ) derived)
      rintro _ ⟨⟨k, earlier⟩, τ, rfl⟩
      exact hypothesis k earlier τ

/-! ## Terms over constants -/

namespace Constants
variable {K : Sorts} {h : Extends H K} (E : Constants H) {cs : Schemes H Constructor} {ds : Schemes K Constructor}

/-- **A closed term over the constants, with sorts for its parameters.** -/
def term (σ : U → Ty H V) {a : Ty H U} (t : Term (ParameterTerms cs (E.frame cs U)) [] a) :
    Term (ParameterTerms cs (E.frame cs V)) [] (a.subst σ) :=
  mapTerm (E.change cs σ) (fun _ (v : Var [] _) => nomatch v) t

/-- **The same with sorts of a larger vocabulary**, beside further constants. -/
def termIn (f : Inclusion h cs ds) (P : Constants K) (σ : U → Ty K V) {a : Ty H U}
    (t : Term (ParameterTerms cs (E.frame cs U)) [] a) :
    Term (ParameterTerms ds (((E.weaken h).beside P).frame ds V)) [] ((a.weaken h).subst σ) :=
  mapTerm (E.into f P σ) (fun _ (v : Var [] _) => nomatch v) t

variable (cs) in
/-- A constant at its own parameters. -/
def itself (c : E.Name) : Term (ParameterTerms cs (E.frame cs (E.Parameters c))) [] (E.sort c) :=
  castSort (S := ParameterTerms cs (E.frame cs (E.Parameters c))) (Ty.subst_id (E.sort c)) (E.constant cs c Ty.param)

theorem term_itself (c : E.Name) (σ : E.Parameters c → Ty H V) :
    E.term σ (E.itself cs c) = E.constant cs c σ := by
  refine lower_injective _ _ ((lower_mapTerm (E.change cs σ) _ (fun _ (v : Var [] _) => nomatch v) _).trans ?_)
  rw [itself, lower_castSort]
  exact congrArg (SignatureIndexedABT.Term.node · .nil)
    (changeHead_name _ _ _ (⟨c, Ty.param⟩ : (E.frame cs (E.Parameters c)).Names))

theorem termIn_itself (f : Inclusion h cs ds) (P : Constants K) (c : E.Name) (σ : E.Parameters c → Ty K V) :
    E.termIn f P σ (E.itself cs c) = ((E.weaken h).beside P).constant ds (.inl c) σ := by
  refine lower_injective _ _ ((lower_mapTerm (E.into f P σ) _ (fun _ (v : Var [] _) => nomatch v) _).trans ?_)
  rw [itself, lower_castSort]
  exact congrArg (SignatureIndexedABT.Term.node · .nil)
    (changeHead_name _ _ _ (⟨c, Ty.param⟩ : (E.frame cs (E.Parameters c)).Names))

/-- With the parameters themselves for the parameters, a term stays what it is. -/
theorem term_param {a : Ty H V} (t : Term (ParameterTerms cs (E.frame cs V)) [] a) :
    E.term Ty.param t = castSort (S := ParameterTerms cs (E.frame cs V)) (Ty.subst_id a).symm t := by
  refine lower_injective _ _ ((lower_mapTerm (E.change cs Ty.param) _ (fun _ (v : Var [] _) => nomatch v) t).trans ?_)
  rw [lower_castSort]
  refine mapHeads_same (fun head => ?_) _
  match head with
  | ⟨_, .inl ⟨o, rfl⟩⟩ =>
      refine .trans (packed (cs := cs) (B := E.frame cs V) (o.change Ty.param) _ _) ?_
      rw [o.change_param]
  | ⟨_, .inr (.mk ⟨c, τ⟩)⟩ =>
      refine (changeHead_name _ _ _ (⟨c, τ⟩ : (E.frame cs V).Names)).trans ?_
      rw [show (Ty.subst Ty.param ∘ τ : E.Parameters c → Ty H V) = τ from funext fun x => Ty.subst_id (τ x)]
end Constants

end Mettapedia.GSLT.LanguageDef.Parametric
