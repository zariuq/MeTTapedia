module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Conservativity
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.NewSorts
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.RecordsAlong
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Legible

/-!
# The checker that is computed from a page

`Page.checker` needs a sort for the proofs and a way of writing them. Here both are computed from the page:

* the vocabulary gets one new sort, the sort of proofs;
* every inference that concludes a proved judgment gets an operation. It takes what the inference has to record
  (`Page.recorded`) and a proof for each premise that is not a test, which may use the fresh variables of the premise and
  one proof variable for each of its hypotheses.

`Page.computed` is the page with these proofs, and `Page.Accepted` says that it derives a sequent with some proof of the
conclusion, from a variable for the proof of each hypothesis. `Page.accepted_iff` says that the checker checks the logic:
it accepts a sequent exactly when the page derives it. `Page.computed_unique` says that a proof has only one statement.
All that is asked of the page is that there is some sort.

The sort of proofs is new for a reason. A derivation of the page with proofs has variables for the proofs of hypotheses.
A variable of a new sort stands for nothing that the page could use, and it goes back to `^x. x`. With an old sort the
page can derive more tests (`ProofsOfAnOldSort`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.CommonABT.Translation (strict_uniform partial_uniform)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt HypotheticalPremise)
open SortInstantiation (arities)
open GuardedPremises (Facts Query)
open ParametricSource (ParameterTerms)
open RecordedProofs (Known)
open SuppliedJudgments
open FamilyFormation (ElaboratedFamily Instances DerivesWith derivesWith_closed)

/-- Weakening by `bs`, and then by one more variable. -/
theorem moved_succ_weaken {H : Sorts} {V : Type} {cs : Schemes H Constructor} {rs : Schemes H Relation}
    {B : Frame (Constructor.signature cs V)} {Γ : List (Ty H V)} (s : Ty H V) (bs : List (Ty H V))
    (j : JudgmentAt (arities cs rs V) B Γ) :
    moved (B := B) (Δ := s :: (bs ++ Γ)) (fun _ v => .var (S := ParameterTerms cs B) (.succ v)) (j.weaken bs) =
      j.weaken (s :: bs) := by
  rw [weaken_eq, moved_renamed]
  exact ((weaken_eq (cs := cs) (B := B) (s :: bs) j).trans (renamed_eq_moved _ j)).symm

namespace Page

variable {H : Sorts} {name : String} {cs : Schemes H Constructor} {decl tests : Schemes H Relation}
  (L : Page cs decl tests)

/-- How the inferences and their sort parameters are written. -/
structure Spelling where
  label : L.Site → String
  names : L.Site → List String
  distinct : ∀ s, (names s).Nodup
  read : ∀ s, Parameter (names s) → L.Parameters s
  write : ∀ s, L.Parameters s → Parameter (names s)
  read_write : ∀ s u, read s (write s u) = u

/-- The new sort, as the sort of proofs. -/
abbrev proofSort (H : Sorts) (name : String) : ProofSort (withSort H name) := ⟨name, withSort_self⟩

variable (fresh : H name = none) [∀ s, DecidableEq (L.Parameters s)] [∀ s, DecidableEq (L.frame s).Names]
  (rest : ∀ s, Known (L.Parameters s) (L.frame s).Names) (N : L.Spelling)

/-! ## The operations -/

omit [∀ s, DecidableEq (L.Parameters s)] [∀ s, DecidableEq (L.frame s).Names] in
/-- The unknowns for the proofs of the premises, one after the other. -/
theorem proofs_listed (P : ProofSort H) (s : L.Site) :
    (List.finRange (L.asks s).length).map (L.proofs P s) =
      (L.asks s).map fun a => (guarded P a.hypotheses.length a.binders, P.at _) :=
  (List.map_map (g := fun a : Claim _ _ _ _ => (guarded P a.hypotheses.length a.binders, P.at _))
    (f := (L.asks s).get)).symm.trans (congrArg (List.map _) (List.map_get_finRange _))

/-- What a proof contains when `s` was used last: the recorded unknowns and a proof of every premise. -/
def contents (s : L.Site) :
    List (List (Ty (withSort H name) (L.Parameters s)) × Ty (withSort H name) (L.Parameters s)) :=
  ((L.recorded rest s).terms.map fun n => mapArity (Ty.weaken (extends_withSort fresh)) ((L.frame s).arity n)) ++
    (L.asks s).map fun a =>
      (guarded (proofSort H name) a.hypotheses.length (a.binders.map (Ty.weaken (extends_withSort fresh))),
        (proofSort H name).at _)

/-- The operation for the proofs that end with the inference `s`. -/
def operationFor (s : L.Site) : Scheme (withSort H name) Constructor where
  names := N.names s
  distinct := N.distinct s
  body :=
    { label := N.label s
      fields := (L.contents fresh rest s).map fun a =>
        ⟨"_", a.1.map fun t => (none, t.subst fun u => .param (N.write s u)), a.2.subst fun u => .param (N.write s u)⟩
      result := (proofSort H name).at _ }

/-- **The operations for the proofs of a page**: one for every inference that concludes a proved judgment. -/
def operations : Schemes (withSort H name) Constructor where
  Site := {s : L.Site // Proved (L.conclusion s)}
  entry s := L.operationFor fresh rest N s.1

/-- The vocabulary of the page and its proofs. -/
abbrev vocabulary : Schemes (withSort H name) Constructor :=
  further (extends_withSort fresh) cs (L.operations fresh rest N)

abbrev included : Inclusion (extends_withSort fresh) (CollectionSplices.extend cs)
    (CollectionSplices.extend (L.vocabulary fresh rest N)) :=
  inside (extends_withSort fresh) cs (L.operations fresh rest N)

/-- The page, read in the vocabulary with proofs. -/
abbrev enlarged : Page (L.vocabulary fresh rest N) (weakened (extends_withSort fresh) decl)
    (weakened (extends_withSort fresh) tests) :=
  L.along (L.included fresh rest N)

omit [∀ s, DecidableEq (L.Parameters s)] [∀ s, DecidableEq (L.frame s).Names] in
theorem read_written (s : L.Site) (t : Ty (withSort H name) (L.Parameters s)) :
    (t.subst fun u => Ty.param (N.write s u)).subst (fun x => Ty.param (N.read s x)) = t := by
  rw [Ty.subst_comp]
  simp only [Ty.subst_param, N.read_write]
  exact Ty.subst_id t

/-- The use of an operation in the proof of its own inference. -/
def useAt (s : L.Site) (proved : Proved (L.conclusion s)) :
    Occurrence (CollectionSplices.extend (L.vocabulary fresh rest N)) (L.Parameters s) :=
  ⟨.inl (.inr ⟨s, proved⟩), fun x => .param (N.read s x)⟩

theorem arity_useAt (s : L.Site) (proved : Proved (L.conclusion s)) :
    (L.useAt fresh rest N s proved).arity Constructor.fields = L.contents fresh rest s := by
  refine (List.map_map.trans List.map_map).trans ((List.map_congr_left fun a _ => ?_).trans (List.map_id _))
  refine Prod.ext ?_ (L.read_written N s a.2)
  refine (List.map_map.trans List.map_map).trans ((List.map_congr_left fun t _ => ?_).trans (List.map_id _))
  exact L.read_written N s t

/-- What a proof shows: the recorded unknowns and the proofs of the premises. -/
def shownAt (s : L.Site) : List ((L.frame s).Names ⊕ Fin ((L.enlarged fresh rest N).asks s).length) :=
  (L.recorded rest s).terms.map Sum.inl ++ (List.finRange ((L.enlarged fresh rest N).asks s).length).map Sum.inr

theorem arity_shownAt (s : L.Site) :
    (L.shownAt fresh rest N s).map (extended ((L.enlarged fresh rest N).frame s)
      ((L.enlarged fresh rest N).proofs (proofSort H name) s)).arity = L.contents fresh rest s := by
  refine List.map_append.trans (congrArg₂ (· ++ ·) List.map_map (List.map_map.trans ?_))
  refine (proofs_listed (L.enlarged fresh rest N) (proofSort H name) s).trans
    (List.map_map.trans (List.map_congr_left fun a _ => ?_))
  exact Prod.ext (congrArg (guarded (proofSort H name) · _) (List.length_map _)) rfl

omit [∀ s, DecidableEq (L.Parameters s)] [∀ s, DecidableEq (L.frame s).Names] in
theorem parameters_useAt (s : L.Site) (u : L.Parameters s) :
    u ∈ (N.names s).attach.flatMap fun x => (Ty.param (H := withSort H name) (N.read s x)).parameters := by
  refine List.mem_flatMap.mpr ⟨N.write s u, List.mem_attach _ _, ?_⟩
  change u ∈ [N.read s (N.write s u)]
  rw [N.read_write]
  exact List.mem_singleton_self u

/-- These operations write the proofs. -/
def writing : (L.enlarged fresh rest N).Operations (proofSort H name) rest where
  operation s proved := L.useAt fresh rest N s proved
  result _ _ := rfl
  shown s := L.shownAt fresh rest N s
  arity s proved := (L.arity_useAt fresh rest N s proved).trans (L.arity_shownAt fresh rest N s).symm
  distinct _ _ _ _ same := congrArg Subtype.val (Sum.inr.inj (Sum.inl.inj same))
  sorts s _ u _ := L.parameters_useAt N s u
  terms s _ mem := List.mem_append_left _
    (List.mem_map_of_mem (congrArg Known.terms (L.recorded_along (L.included fresh rest N) rest s) ▸ mem))
  premises _ k := List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange k))

/-! ## The checker -/

/-- **The checker of a page**: every declared judgment has a proof as its first argument, and every inference makes a
proof of its conclusion from proofs of its premises. -/
def computed : ElaboratedFamily (L.vocabulary fresh rest N)
    (table (withProofs (proofSort H name) (weakened (extends_withSort fresh) decl))
      (weakened (extends_withSort fresh) tests)) :=
  (L.enlarged fresh rest N).checker (L.writing fresh rest N).proofs

section Theorems
variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}
  {C : GuardedPremises.Interpretation B} (C' : GuardedPremises.Interpretation (movedFrame (L.included fresh rest N) B))

/-- For the way back, new proofs become `^x. x` at a sort `a -> a`. -/
abbrev standing (a : Ty H V) (B : Frame (Constructor.signature (CollectionSplices.extend cs) V)) :
    Replacements (L.included fresh rest N) (.replacing fresh (a.arrow a)) B :=
  identities fresh a (new := L.operations fresh rest N) (fun _ => rfl) B

/-- A judgment of the page, in the vocabulary with proofs. -/
abbrev restated {Γ : List (Ty H V)}
    (j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) V) B Γ) :
    JudgmentAt (arities (CollectionSplices.extend (L.vocabulary fresh rest N))
      (table (weakened (extends_withSort fresh) decl) (weakened (extends_withSort fresh) tests)) V)
        (movedFrame (L.included fresh rest N) B) (Γ.map (Ty.weaken (extends_withSort fresh))) :=
  JudgmentsWithProofs.enlarged (L.included fresh rest N) (both (extends_withSort fresh) decl tests) j

/-- The same for a declared judgment. -/
abbrev declaredThere {Γ : List (Ty H V)} (j : JudgmentAt (arities (CollectionSplices.extend cs) decl V) B Γ) :
    JudgmentAt (arities (CollectionSplices.extend (L.vocabulary fresh rest N)) (weakened (extends_withSort fresh) decl) V)
      (movedFrame (L.included fresh rest N) B) (Γ.map (Ty.weaken (extends_withSort fresh))) :=
  JudgmentsWithProofs.enlarged (L.included fresh rest N) (same (extends_withSort fresh) decl) j

/-- The proofs of `n` hypotheses. -/
abbrev proofVariables (H : Sorts) (name : String) (V : Type) (n : Nat) : List (Ty (withSort H name) V) :=
  List.replicate n ((proofSort H name).at V)

/-- **The computed checker accepts the sequent `q`**: it derives the sequent with some proof in front of its conclusion,
and with a variable in front of each hypothesis. A test stands without a proof. The tests have the further inferences
`E'`. -/
def Accepted (E' : Laws (weakened (extends_withSort fresh) tests) (movedFrame (L.included fresh rest N) B))
    (q : Query (table decl tests) B) : Prop :=
  ∃ j', forget j' = (L.restated fresh rest N q.conclusion).weaken
      (proofVariables H name V (q.hypotheses.map (L.restated fresh rest N)).length) ∧
    DerivesWith (L.computed fresh rest N) (movedFrame (L.included fresh rest N) B) C' (E'.instances _)
      ⟨_, assumed (proofSort H name) (q.hypotheses.map (L.restated fresh rest N)), j'⟩

/-- For a declared judgment: the checker accepts some proof of it. -/
theorem accepted_plain_iff {E' : Laws (weakened (extends_withSort fresh) tests) (movedFrame (L.included fresh rest N) B)}
    {Γ : List (Ty H V)} (hs : Facts (table decl tests) B Γ)
    (j : JudgmentAt (arities (CollectionSplices.extend cs) decl V) B Γ) :
    L.Accepted fresh rest N C' E' ⟨Γ, hs, plain j⟩ ↔
      ∃ p, DerivesWith (L.computed fresh rest N) (movedFrame (L.included fresh rest N) B) C' (E'.instances _)
        ⟨_, assumed (proofSort H name) (hs.map (L.restated fresh rest N)),
          asked p ((L.declaredThere fresh rest N j).weaken
            (proofVariables H name V (hs.map (L.restated fresh rest N)).length))⟩ := by
  constructor
  · rintro ⟨j', same, proved⟩
    obtain ⟨p, rfl⟩ := forget_eq_plain (j := (L.declaredThere fresh rest N j).weaken
      (proofVariables H name V (hs.map (L.restated fresh rest N)).length)) same
    exact ⟨p, proved⟩
  · rintro ⟨p, proved⟩
    exact ⟨_, rfl, proved⟩

section Laws
variable {E : Laws tests B} {E' : Laws (weakened (extends_withSort fresh) tests) (movedFrame (L.included fresh rest N) B)}
  (a : Ty H V)
  (forth : (into (L.included fresh rest N) B decl tests).CarriesLaws E E')
  (back : (backward (L.included fresh rest N) _ (L.standing fresh rest N a B) decl tests).CarriesLaws E' E)
include forth back

/-- **The computed checker checks the logic**: it accepts a sequent exactly when the page derives it. Here the tests have
any further inferences that respect substitution and are carried into the larger vocabulary and back. -/
theorem accepted_iff_of_laws (stable : E.Stable) (stable' : E'.Stable) (q : Query (table decl tests) B) :
    L.Accepted fresh rest N C' E' q ↔ DerivesWith L.logic B C (E.instances decl) q := by
  obtain ⟨Γ, hs, j⟩ := q
  let P := proofSort H name
  let closed : Term (ParameterTerms (CollectionSplices.extend cs) B) []
      ((Retraction.replacing fresh (a.arrow a)).back (P.at V)) :=
    Eq.mpr (congrArg (Term (ParameterTerms (CollectionSplices.extend cs) B) []) (Retraction.back_new fresh _))
      (identity B a)
  let ks := hs.map (L.restated fresh rest N)
  have along (n : Nat) := L.derivesWith_along_weaken_iff (L.included fresh rest N) _ (L.standing fresh rest N a B)
    (C := C) (C' := C') stable stable' forth back (s := P.at V) closed n hs j
  have hypotheses : (hs.map fun k => (L.restated fresh rest N k).weaken (List.replicate ks.length (P.at V))) =
      (assumed P ks).map forget := by
    rw [forget_assumed, List.map_map]
    rfl
  constructor
  · -- in a context with one more variable for a proof
    rintro ⟨j', same, proved⟩
    refine (along (ks.length + 1)).mpr ?_
    obtain ⟨rules, further⟩ := derivesWith_closed (L.enlarged fresh rest N).logic (movedFrame (L.included fresh rest N) B)
      C' (E'.instances (weakened (extends_withSort fresh) decl))
    have derived := (L.enlarged fresh rest N).lower (L.writing fresh rest N).proofs C' E' stable'
      (((L.enlarged fresh rest N).closed_logic _ C' _).mp rules) further proved
      (P.at V :: (List.replicate ks.length (P.at V) ++ Γ.map (Ty.weaken (extends_withSort fresh))))
      (fun _ v => .var (.succ v))
      (hs.map fun k => (L.restated fresh rest N k).weaken (List.replicate (ks.length + 1) (P.at V)))
      ⟨.var .zero⟩ fun h' mem => by
        have inside : forget h' ∈ (assumed P ks).map forget := List.mem_map_of_mem mem
        rw [← hypotheses] at inside
        obtain ⟨k, present, same⟩ := List.mem_map.mp inside
        rw [← same]
        exact List.mem_map.mpr ⟨k, present, (moved_succ_weaken _ _ _).symm⟩
    dsimp only at same derived
    rw [same] at derived
    exact cast (congrArg (fun j => DerivesWith (L.enlarged fresh rest N).logic _ C' _ ⟨_, _, j⟩) (moved_succ_weaken _ _ _))
      derived
  · intro derived
    have derived := (along ks.length).mp derived
    rw [hypotheses] at derived
    exact (L.enlarged fresh rest N).has_proof (L.writing fresh rest N).proofs C' E' stable' derived
end Laws

/-- **A proof has one statement**: the checker does not accept it for two judgments, in one context and under named
hypotheses. -/
theorem computed_unique {B' : Frame (Constructor.signature (CollectionSplices.extend (L.vocabulary fresh rest N)) V)}
    {C : GuardedPremises.Interpretation B'} {E : Laws (weakened (extends_withSort fresh) tests) B'}
    {Γ : List (Ty (withSort H name) V)}
    {hs : Facts (table (withProofs (proofSort H name) (weakened (extends_withSort fresh) decl))
      (weakened (extends_withSort fresh) tests)) B' Γ} (named : Named hs) {p} {j j'}
    (first : DerivesWith (L.computed fresh rest N) B' C (E.instances _) ⟨Γ, hs, asked p j⟩)
    (second : DerivesWith (L.computed fresh rest N) B' C (E.instances _) ⟨Γ, hs, asked p j'⟩) : j = j' :=
  (L.enlarged fresh rest N).statement_unique ((L.writing fresh rest N).legible.shows B') named first second
end Theorems

end Page

/-! ## With the inferences of equality -/

/-- **The computed checker accepts a sequent exactly when the page derives it**, where both have the inferences of
equality for `l == r`. -/
theorem Page.accepted_iff {H : Sorts} {name : String} {cs : Schemes H Constructor} {decl : Schemes H Relation}
    (L : Page cs decl (JudgmentsWithProofs.claims H)) (fresh : H name = none) [∀ s, DecidableEq (L.Parameters s)]
    [∀ s, DecidableEq (L.frame s).Names] (rest : ∀ s, Known (L.Parameters s) (L.frame s).Names) (N : L.Spelling)
    {V : Type} [DecidableEq V] {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}
    {C : GuardedPremises.Interpretation B} (C' : GuardedPremises.Interpretation (movedFrame (L.included fresh rest N) B))
    (a : Ty H V) (q : Query (table decl (JudgmentsWithProofs.claims H)) B) :
    L.Accepted fresh rest N C' equality q ↔ DerivesWith L.logic B C (equality.instances decl) q :=
  L.accepted_iff_of_laws fresh rest N C' a (Along.equality_along (fun _ _ => rfl) (strict_uniform _))
    (Along.equality_along (fun _ _ => rfl) (partial_uniform _ _)) equality_stable equality_stable q

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
