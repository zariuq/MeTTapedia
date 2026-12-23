module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.EqualityAsLaws

/-!
# Definitions whose judgments have proofs

`pageOf d` is the page of a definition `d`: the inferences that the library reads from it, with the premises divided
into declared judgments and claims about computation. `fits d` computes whether the theorem about proofs applies to it:

* the reader reads every inference;
* every premise is a declared judgment or an equation `l == r`.

`derivesWith_iff` is the theorem for a definition that passes the check. Let every declared judgment get a proof as its
first argument, a term of any declared sort without parameters, and let the conclusion of every inference be given some
proof, written with the unknowns of the inference and the proofs of its premises. A declared judgment is derivable,
together with the inferences of equality, exactly when the definition with proofs derives it with some proof.
`derivesOf_iff` is the same without equality.

A page has no place for a premise such as `x # t`, a literal or an iteration, and without it the theorem is false
(`ConditionOnVariables`). For the other claims the theorem would be true and say too little. Nothing concludes `l /= r`
or `l ~>* r`, and `l ~> r` is concluded only by the rewrites of the definition, as they are written. So the check refuses
them. Other laws for claims can be given to the general theorem (`Page.derives_iff`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open GuardedPremises (Facts Query)
open ParametricDecode (Declarations)
open ParametricSource (objects relations arities Condition)
open FamilyFormation

variable {H : Sorts} {V : Type}

/-! ## The page of a definition -/

set_option smartUnfolding false in
/-- The inferences that the library reads from a definition, over its declared judgments and the claims. -/
abbrev inferences (d : Declarations H) :
    ElaboratedFamily (.ofList d.constructors) (table (declared d.judgments) (claims H)) := reconstructed d

/-- **The page of a definition.** -/
abbrev pageOf (d : Declarations H) : Page (.ofList d.constructors) (declared d.judgments) (claims H) :=
  split (inferences d)

/-! ## The check -/

section Check
variable {d : Declarations H}

/-- Whether an inference asks only for declared judgments and equations. -/
def fitting (r : Reading d) : Bool :=
  r.body.1.all fun
    | .claim q => match q.judgment.head.index with
      | .inl _ => true
      | .inr (.holds .equation) => true
      | .inr _ => false
    | _ => false

/-- **The check**: the reader reads every inference of the definition, and all of them are fitting. -/
def fits (d : Declarations H) : Bool :=
  match readings d with
  | .ok rs => rs.all fitting
  | .error _ => false

theorem claims_of_fitting {r : Reading d} (fit : fitting r = true) : ∀ p ∈ r.body.1, ∃ q, p = .claim q := by
  intro p mem
  have here := List.all_eq_true.mp fit p mem
  cases p with
  | claim q => exact ⟨q, rfl⟩
  | _ => cases here

/-- The readings are the inferences of the sites, and every position has one. -/
theorem reading_mem {rs : List (Reading d)} (read : readings d = .ok rs) (r : Reading d) :
    r ∈ rs ↔ ∃ s : Site d, s.reading = r := by
  have all := List.forall₂_iff_get.mp (List.mapM_eq_ok_iff_forall₂.mp read)
  constructor
  · intro mem
    obtain ⟨n, rfl⟩ := List.mem_iff_get.mp mem
    exact site_of_reading (all.2 n (all.1.symm ▸ n.isLt) n.isLt)
  · rintro ⟨s, rfl⟩
    have inside : s.position.val < (List.finRange d.rules.length).length := by simp
    have found := all.2 s.position.val inside (all.1 ▸ inside)
    simp only [List.get_eq_getElem, List.getElem_finRange, Fin.cast_mk, Fin.eta] at found
    exact reading_site s found ▸ List.getElem_mem (all.1 ▸ inside)

/-- Every inference of a definition that is read has a site. -/
theorem admissible_of_readings {rs : List (Reading d)} (read : readings d = .ok rs) : Admissible d := by
  have all := List.forall₂_iff_get.mp (List.mapM_eq_ok_iff_forall₂.mp read)
  intro i
  have inside : i.val < (List.finRange d.rules.length).length := by simp
  have found := all.2 i.val inside (all.1 ▸ inside)
  simp only [List.get_eq_getElem, List.getElem_finRange, Fin.cast_mk, Fin.eta] at found
  unfold FamilyFormation.reading at found
  cases hp : SortInference.constraints d (d.rules.get i).body with
  | error msg => rw [hp] at found; contradiction
  | ok p =>
    simp only [hp, Bind.bind, Except.bind] at found
    cases proposed : ParametricSource.choices p with
    | error msg => rw [proposed] at found; contradiction
    | ok ts =>
      simp only [proposed] at found
      cases checked : validate d i ts with
      | error msg => rw [checked] at found; contradiction
      | ok body => exact ⟨ts, body, (validate_iff d i ts body).mp checked⟩

set_option smartUnfolding false in
/-- The readings show whether all premises of a definition are judgments. -/
theorem ofClaims_iff {rs : List (Reading d)} (read : readings d = .ok rs) :
    OfClaims (inferences d) ↔ ∀ r ∈ rs, ∀ p ∈ r.body.1, ∃ q, p = .claim q := by
  refine ⟨fun of r mem => ?_, fun all s => all _ ((reading_mem read _).mpr ⟨s, rfl⟩)⟩
  obtain ⟨s, rfl⟩ := (reading_mem read r).mp mem
  exact of s

theorem read_of_fits (fit : fits d = true) : ∃ rs, readings d = .ok rs := by
  unfold fits at fit
  split at fit
  · exact ⟨_, ‹_›⟩
  · contradiction

/-- All premises of a definition that passes the check are judgments. -/
theorem ofClaims_of_fits (fit : fits d = true) : OfClaims (inferences d) := by
  obtain ⟨rs, read⟩ := read_of_fits fit
  have all : rs.all fitting = true := by
    unfold fits at fit
    rwa [read] at fit
  exact (ofClaims_iff read).mpr fun r mem => claims_of_fitting (List.all_eq_true.mp all r mem)
end Check

/-! ## The theorem for a definition -/

section Judgments
variable {d : Declarations H} {B : Frame (objects d V)} {P : ProofSort H} {Γ : List (Ty H V)}

/-- The declared judgments of a definition, over the names of a frame. -/
abbrev DeclaredAt (d : Declarations H) (B : Frame (objects d V)) (Γ : List (Ty H V)) :=
  JudgmentAt (SortInstantiation.arities (ParametricSource.constructors d) (declared d.judgments) V) B Γ

/-- The judgments of a definition in which every declared judgment has a proof of the sort `P`. -/
abbrev ProvedAt (d : Declarations H) (P : ProofSort H) (B : Frame (objects d V)) (Γ : List (Ty H V)) :=
  JudgmentAt (SortInstantiation.arities (ParametricSource.constructors d)
    (table (withProofs P (declared d.judgments)) (claims H)) V) B Γ

set_option smartUnfolding false in
/-- A declared judgment, among the judgments of the definition. -/
abbrev stated (j : DeclaredAt d B Γ) : JudgmentAt (arities d V) B Γ := plain (tests := claims H) j

set_option smartUnfolding false in
/-- **The judgment of the definition that a judgment with a proof is about.** -/
abbrev judged (j : ProvedAt d P B Γ) : JudgmentAt (arities d V) B Γ := forget j

/-- A declared judgment with its proof. -/
abbrev proved (p : Term (ParametricSource.ParameterTerms (ParametricSource.constructors d) B) Γ (P.at V))
    (j : DeclaredAt d B Γ) : ProvedAt d P B Γ := asked p j

end Judgments

section Theorem
variable [DecidableEq V] {d : Declarations H} {B : Frame (objects d V)} {P : ProofSort H} {Γ : List (Ty H V)}

set_option smartUnfolding false in
/-- **A declared judgment is derivable exactly when it has a proof**, under hypotheses that carry proofs, and together
with the inferences of equality. This holds for every declared sort of proofs `P` and for every way `W` of writing the
proofs. -/
theorem derivesWith_iff (fit : fits d = true) (W : (pageOf d).Proofs P) (C : GuardedPremises.Interpretation B)
    (hs : List (ProvedAt d P B Γ)) (j : DeclaredAt d B Γ) :
    DerivesWith (reconstructed d) B C EqualityLaw ⟨Γ, hs.map judged, stated j⟩ ↔
      ∃ p, DerivesWith ((pageOf d).checker W) B C (equality.instances _) ⟨Γ, hs, proved p j⟩ := by
  refine Iff.trans ?_ ((pageOf d).derives_iff W C equality equality_stable hs j)
  rw [equality_instances]
  exact (derivesWith_split (inferences d) C _ (ofClaims_of_fits fit) _).symm

/-- Without further inferences, a family derives what it derives by itself. -/
theorem derivesWith_none {cs : Schemes H Constructor} {rs : Schemes H Relation} (F : ElaboratedFamily cs rs)
    {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} (C : GuardedPremises.Interpretation B)
    (q : Query rs B) : DerivesWith F B C (fun _ _ => False) q ↔ DerivesOf F B C q :=
  ⟨fun h D closed => h D closed fun _ _ none => none.elim, fun h => DerivesWith.of_derives F B C _ h⟩

set_option smartUnfolding false in
/-- **The same without equality**: what the inferences of the definition derive by themselves. -/
theorem derivesOf_iff (fit : fits d = true) (W : (pageOf d).Proofs P) (C : GuardedPremises.Interpretation B)
    (hs : List (ProvedAt d P B Γ)) (j : DeclaredAt d B Γ) :
    DerivesOf (reconstructed d) B C ⟨Γ, hs.map judged, stated j⟩ ↔
      ∃ p, DerivesOf ((pageOf d).checker W) B C ⟨Γ, hs, proved p j⟩ := by
  have given := (pageOf d).derives_iff W C (noLaws _) noLaws_stable hs j
  simp only [noLaws_instances, derivesWith_none] at given
  refine Iff.trans ?_ given
  refine (derivesWith_none (inferences d) C _).symm.trans (Iff.trans ?_ (derivesWith_none (pageOf d).logic C _))
  exact (derivesWith_split (inferences d) C _ (ofClaims_of_fits fit) _).symm
end Theorem

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
