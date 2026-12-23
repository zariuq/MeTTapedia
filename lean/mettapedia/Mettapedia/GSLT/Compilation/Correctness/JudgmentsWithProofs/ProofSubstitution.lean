module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.DefinitionCheckers

/-!
# A proof in the place of a variable for a proof

A checker of a page is a page again (`Page.logic_checkingPage`): its declared judgments are those of the first page, each
with a proof as its first argument. So everything that is proved about pages holds for checkers. With cut this says how
proofs are put together.

* `Page.proof_substituted`: let `p` be a proof of `j` in which variables stand for the proofs of some hypotheses, and let
  every hypothesis have a proof somewhere else. Then `p` with these proofs in the place of the variables is a proof of
  `j` there.
* `Page.proof_composed`: the same for the hypotheses `assumed P ks`, which have the variables `h₁, …, hₙ` for their
  proofs.
* `accepts_composed`: the same for the checker of a language definition. A theorem is proved once, from its hypotheses,
  and its proof can be used wherever the hypotheses have proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities)
open GuardedPremises (Local Facts Query)
open ParametricDecode (Declarations)
open ParametricSource (objects ParameterTerms)
open SuppliedJudgments
open FamilyFormation (DerivesWith)

variable {H : Sorts} {V : Type} {P : ProofSort H}

section Judgments
variable {cs : Schemes H Constructor} {decl tests : Schemes H Relation} {B : Frame (Constructor.signature cs V)}
  {Γ Δ : List (Ty H V)}

/-- A judgment with its proof, in the table of the judgments with proofs. -/
def provedBy (p : Term (ParameterTerms cs B) Γ (P.at V)) (j : JudgmentAt (arities cs decl V) B Γ) :
    JudgmentAt (arities cs (withProofs P decl) V) B Γ :=
  ⟨⟨j.head.index, j.head.arguments⟩, .cons (bs := []) p j.arguments⟩

/-- Substitution goes into the proof and into the judgment. -/
theorem moved_decorate (δ : Local B Γ Δ) (p : Term (ParameterTerms cs B) Γ (P.at V)) :
    ∀ j : JudgmentAt (arities cs (table decl tests) V) B Γ,
      moved δ (decorate p j) = decorate (bind δ p) (moved δ j)
  | ⟨⟨.inl _, _⟩, _⟩ => rfl
  | ⟨⟨.inr _, _⟩, _⟩ => rfl
end Judgments

/-! ## The checker as a page -/

namespace Page
variable {cs : Schemes H Constructor} {decl tests : Schemes H Relation} (L : Page cs decl tests)

/-- **The checker of a page, as a page**: its declared judgments are the declared judgments with proofs. -/
def checkingPage (W : L.Proofs P) : Page cs (withProofs P decl) tests where
  Site := L.Site
  Parameters := L.Parameters
  frame s := extended (L.frame s) (L.proofs P s)
  asks s := List.ofFn fun k : Fin (L.asks s).length =>
    ⟨guarded P ((L.asks s).get k).hypotheses.length ((L.asks s).get k).binders,
      decorated P (L.proofs P s) ((L.asks s).get k).hypotheses,
      provedBy (unknown (L.proofs P s) k) (lifted (L.proofs P s) P _ ((L.asks s).get k).judgment)⟩
  checks s := (L.checks s).map fun c =>
    ⟨guarded P c.hypotheses.length c.binders, decorated P (L.proofs P s) c.hypotheses,
      lifted (L.proofs P s) P _ c.judgment⟩
  conclusion := W.answer

theorem logic_checkingPage (W : L.Proofs P) : (L.checkingPage W).logic = L.checker W := by
  unfold logic checker
  refine congrArg (fun ps => FamilyFormation.ElaboratedFamily.mk L.Site L.Parameters
    (fun s => extended (L.frame s) (L.proofs P s)) ps W.answer) (funext fun s => ?_)
  exact congrArg₂ (· ++ ·) List.map_ofFn List.map_map

/-! ## Proofs for variables -/

section Substitution
variable [DecidableEq V] (W : L.Proofs P) {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}
  (C : GuardedPremises.Interpretation B) (E : Laws tests B) (stable : E.Stable) {Γ Δ : List (Ty H V)}

include stable in
/-- **Proofs can be put in the place of variables for proofs.** If `p` proves `j` from the hypotheses `hs`, and a
substitution gives every hypothesis a proof, then `p` after this substitution proves `j` after it. -/
theorem proof_substituted {hs : Facts (table (withProofs P decl) tests) B Γ}
    {p : Term (ParameterTerms (CollectionSplices.extend cs) B) Γ (P.at V)}
    {j : JudgmentAt (arities (CollectionSplices.extend cs) decl V) B Γ}
    (proved : DerivesWith (L.checker W) B C (E.instances _) ⟨Γ, hs, asked p j⟩) (δ : Local B Γ Δ)
    {hs' : Facts (table (withProofs P decl) tests) B Δ}
    (given : ∀ h ∈ hs, DerivesWith (L.checker W) B C (E.instances _) ⟨Δ, hs', moved δ h⟩) :
    DerivesWith (L.checker W) B C (E.instances _) ⟨Δ, hs', asked (bind δ p) (moved δ j)⟩ := by
  rw [← L.logic_checkingPage W] at proved given ⊢
  exact (L.checkingPage W).derivesWith_cut C E stable proved Δ δ hs' given
end Substitution
end Page

/-! ## The variables `h₁, …, hₙ` -/

section Filled
variable {cs : Schemes H Constructor} {B : Frame (Constructor.signature cs V)} {Γ Δ : List (Ty H V)} {s : Ty H V}
  (κ : Local B Γ Δ)

/-- A substitution, and values for `n` further variables of one sort. -/
def filled : (n : Nat) → (Fin n → Term (ParameterTerms cs B) Δ s) → Local B (List.replicate n s ++ Γ) Δ
  | 0, _, _, v => κ _ v
  | _ + 1, ts, _, .zero => ts 0
  | n + 1, ts, _, .succ v => filled n (fun i => ts i.succ) _ v

theorem filled_newVariable : ∀ (n : Nat) (ts : Fin n → Term (ParameterTerms cs B) Δ s) (i : Fin n),
    filled κ n ts s (newVariable s Γ n i) = ts i
  | _ + 1, _, ⟨0, _⟩ => rfl
  | n + 1, ts, ⟨i + 1, below⟩ => filled_newVariable n (fun i => ts i.succ) ⟨i, Nat.lt_of_succ_lt_succ below⟩

theorem filled_weakenVar : ∀ (n : Nat) (ts : Fin n → Term (ParameterTerms cs B) Δ s) (s' : Ty H V) (v : Var Γ s'),
    filled κ n ts s' (weakenVar (S := ParameterTerms cs B) (List.replicate n s) v) = κ s' v
  | 0, _, _, _ => rfl
  | n + 1, ts, s', v => filled_weakenVar n (fun i => ts i.succ) s' v

/-- A judgment without the further variables does not notice their values. -/
theorem moved_filled {rs : Schemes H Relation} (n : Nat) (ts : Fin n → Term (ParameterTerms cs B) Δ s)
    (j : JudgmentAt (arities cs rs V) B Γ) :
    moved (filled κ n ts) (j.weaken (List.replicate n s)) = moved κ j := by
  rw [weaken_eq, moved_renamed]
  exact congrArg (moved · j) (funext fun s' => funext fun v => filled_weakenVar κ n ts s' v)
end Filled

section Composed
variable [DecidableEq V] {cs : Schemes H Constructor} {decl tests : Schemes H Relation} (L : Page cs decl tests)
  (W : L.Proofs P) {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}
  (C : GuardedPremises.Interpretation B) (E : Laws tests B) (stable : E.Stable) {Γ Δ : List (Ty H V)}

include stable in
/-- **Proofs compose.** Let `p` prove `j` from variables `h₁, …, hₙ` for the proofs of the hypotheses `ks`. Let `κ` be a
substitution, and let `qs i` prove the hypothesis number `i` after it. Then `p` with `qs i` for `hᵢ` proves `j` after the
substitution. -/
theorem Page.proof_composed (ks : Facts (table decl tests) B Γ)
    {p : Term (ParameterTerms (CollectionSplices.extend cs) B) (List.replicate ks.length (P.at V) ++ Γ) (P.at V)}
    {j : JudgmentAt (arities (CollectionSplices.extend cs) decl V) B Γ}
    (proved : DerivesWith (L.checker W) B C (E.instances _)
      ⟨_, assumed P ks, asked p (j.weaken (List.replicate ks.length (P.at V)))⟩)
    (κ : Local B Γ Δ) {hs : Facts (table (withProofs P decl) tests) B Δ}
    (qs : Fin ks.length → Term (ParameterTerms (CollectionSplices.extend cs) B) Δ (P.at V))
    (each : ∀ i, DerivesWith (L.checker W) B C (E.instances _) ⟨Δ, hs, decorate (qs i) (moved κ (ks.get i))⟩) :
    DerivesWith (L.checker W) B C (E.instances _) ⟨Δ, hs, asked (bind (filled κ ks.length qs) p) (moved κ j)⟩ := by
  have composed := L.proof_substituted W C E stable proved (filled κ ks.length qs) (hs' := hs) fun h mem => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    refine cast (congrArg (fun h => DerivesWith (L.checker W) B C (E.instances _) ⟨Δ, hs, h⟩) ?_) (each i)
    refine ((moved_decorate _ _ _).trans (congrArg₂ decorate ?_ (moved_filled κ _ qs (ks.get i)))).symm
    exact filled_newVariable κ _ qs i
  exact cast (congrArg (fun j => DerivesWith (L.checker W) B C (E.instances _) ⟨Δ, hs, asked _ j⟩)
    (moved_filled κ _ qs j)) composed
end Composed

/-! ## For the checker of a definition -/

section Definitions
set_option smartUnfolding false

variable {name : String} {d : Declarations H} {fresh : H name = none} [DecidableEq V] {B : Frame (objects d V)}
  {C : GuardedPremises.Interpretation (checkerFrame d fresh B)} {Γ : List (Ty H V)}

/-- **Accepted proofs compose.** Let the checker accept the proof `p` of `j` from the hypotheses `hs`, and for each of
them a proof from the hypotheses `hs'`. Then it accepts `p`, with these proofs in the place of its variables, as a proof
of `j` from `hs'`. -/
theorem accepts_composed {hs hs' : Facts (ParametricSource.relations d) B Γ} {p} {j : DeclaredAt d B Γ}
    (accepted : Accepts d fresh C (proves d fresh hs p j))
    (qs : Fin (hs.map ((pageOf d).restated fresh (shownOf d) (spelling d))).length →
      Term (ParameterTerms (CollectionSplices.extend ((pageOf d).vocabulary fresh (shownOf d) (spelling d)))
        (checkerFrame d fresh B)) (contextOf d fresh hs') ((Page.proofSort H name).at V))
    (each : ∀ i, Accepts d fresh C ⟨contextOf d fresh hs', suppositions d fresh hs',
      decorate (qs i) (((hs.map ((pageOf d).restated fresh (shownOf d) (spelling d))).get i).weaken
        (Page.proofVariables H name V _))⟩) :
    Accepts d fresh C (proves d fresh hs' (bind (filled (fun _ v => .var (weakenVar
      (S := ParameterTerms (CollectionSplices.extend ((pageOf d).vocabulary fresh (shownOf d) (spelling d)))
        (checkerFrame d fresh B)) (Page.proofVariables H name V _) v)) _ qs) p) j) := by
  have same {rs : Schemes (withSort H name) Relation} (n : Nat) (k : JudgmentAt (arities (CollectionSplices.extend
      ((pageOf d).vocabulary fresh (shownOf d) (spelling d))) rs V) (checkerFrame d fresh B)
        (Γ.map (Ty.weaken (extends_withSort fresh)))) :
      moved (fun _ v => .var (weakenVar (S := ParameterTerms (CollectionSplices.extend
        ((pageOf d).vocabulary fresh (shownOf d) (spelling d))) (checkerFrame d fresh B))
          (Page.proofVariables H name V n) v)) k = k.weaken (Page.proofVariables H name V n) :=
    (renamed_eq_moved _ k).symm.trans (weaken_eq _ k).symm
  have composed := ((pageOf d).enlarged fresh (shownOf d) (spelling d)).proof_composed
    ((pageOf d).writing fresh (shownOf d) (spelling d)).proofs C equality equality_stable _ accepted _ qs
    fun i => cast (congrArg (fun h => Accepts d fresh C ⟨contextOf d fresh hs', suppositions d fresh hs',
      decorate (qs i) h⟩) (same _ _).symm) (each i)
  exact cast (congrArg (fun j => Accepts d fresh C ⟨contextOf d fresh hs', suppositions d fresh hs', asked _ j⟩)
    (same _ _)) composed
end Definitions

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
