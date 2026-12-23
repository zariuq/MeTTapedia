module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ComputedTests
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.EquationsByNormalForms
public import Mettapedia.Logic.TierZero.Adequacy.SystemCheckers

/-!
# A checker that compares normal forms

An inference of Megalodon's page asks that two propositions are equal, and a proof for the checker computed from the
page leaves such equations. Megalodon's kernel computes normal forms and compares them. The same is done here for the
equations that a proof leaves. The program finds the statement of the proof and its equations. It takes the two sides of
each equation back to the page and writes them as terms of the kernel, where one fixed proposition stands for every
proof in them. Then it compares their normal forms (`comparesNormalForms`).

**The kernel accepts a sequent exactly when this program approves some proof of it**
(`Transcription.accepts_iff_approvedByNormalForms`), for every theory of the page that states an environment of the
kernel. For the two theories of the preamble these are `Logic.accepts_iff_approvedByNormalForms` and
`SetTheory.accepts_iff_approvedByNormalForms`.

The reason is that the comparison adds nothing to the page. A theory that is given the equation of every two terms with
the same normal form is still the logic of the environment (`Transcription.presents_comparing`). It derives an equation
from theorems only if both sides have the same normal form (`Transcription.compared_of_derives`).
-/

@[expose] public section

set_option autoImplicit false
-- one of the two theories is called `Logic`, like the directory
set_option linter.dupNamespace false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric (Constructor Parameter)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.CommonABT (Trees)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.Megalodon MathdataKernel
open GuardedPremises (Query Facts)
open FamilyFormation (Equality EqualityLaw Instances DerivesWith equation)
open JudgmentsWithProofs (IsTerm related withRelated approvesByComparison declared tested)

variable {ks : List (Parametric.Scheme H Constructor)} {rs : List (Parametric.Scheme H ParametricDecode.Rule)}
  {d : Nat} {environment : Environment} {B : Frame (Constructor.signature (Terms ks) (Params d))}

/-! ## Trees as terms of the kernel -/

mutual
/-- **The kernel's term for a tree**, with a given term for each symbol. -/
def writeTree (heads : Heads B) : Trees (Ops B) → Tm
  | .idx i => .db i
  | .node ⟨_, o⟩ fields => form heads o (writeFields heads fields)

def writeFields (heads : Heads B) : SignatureIndexedABT.Fields (CommonABT.Head (Ops B)) → List Tm
  | .nil => []
  | .cons _ x xs => writeTree heads x :: writeFields heads xs
end

theorem index_tree : ∀ {Γ : List (Srt d)} {s : Srt d} (x : Var Γ s), CommonABT.index (S := Ops B) x = index x
  | _, _, .zero => rfl
  | _, _, .succ x => congrArg (· + 1) (index_tree x)

mutual
/-- For the tree of a term it is the kernel's term for this term. -/
theorem writeTree_lower (heads : Heads B) : ∀ {Γ : List (Srt d)} {s : Srt d} (t : T B Γ s),
    writeTree heads (CommonABT.lower t) = write heads t
  | _, _, .var x => congrArg Tm.db (index_tree x)
  | _, _, .op o xs => congrArg (form heads o) (writeFields_lowerArgs heads xs)

theorem writeFields_lowerArgs (heads : Heads B) : ∀ {places : List (List (Srt d) × Srt d)} {Γ : List (Srt d)}
    (xs : Args (Ops B) places Γ), writeFields heads (CommonABT.lowerArgs xs) = writeArgs heads xs
  | _, _, .nil => rfl
  | _, _, .cons x xs => congrArg₂ List.cons (writeTree_lower heads x) (writeFields_lowerArgs heads xs)
end

/-- The kernel computes the same normal form for two trees. -/
def SameNormalForm (environment : Environment) (heads : Heads B) (t u : Trees (Ops B)) : Prop :=
  SameNormal environment (writeTree heads t) (writeTree heads u)

theorem sameNormalForm_lower {heads : Heads B} {Γ : List (Srt d)} {s : Srt d} {l r : T B Γ s} :
    SameNormalForm environment heads (CommonABT.lower l) (CommonABT.lower r) ↔
      SameNormal environment (write heads l) (write heads r) := by
  rw [SameNormalForm, writeTree_lower, writeTree_lower]

section
variable {heads : Heads B} (total : ∀ {Γ : List (Srt d)} {s : Srt d} (t : T B Γ s), Ends environment (write heads t))
include total

theorem ends_tree {t : Trees (Ops B)} (one : IsTerm t) : Ends environment (writeTree heads t) := by
  obtain ⟨_, _, t', rfl⟩ := one
  exact (writeTree_lower heads t').symm ▸ total t'

/-- **Whether the kernel computes the same normal form for two terms**, as a program. The kernel's normalizer has to end
on every term of the page. -/
def comparesNormalForms (t u : Trees (Ops B)) (one : IsTerm t) (two : IsTerm u) : Bool :=
  sameNormalForm (ends_tree total one) (ends_tree total two)

theorem comparesNormalForms_iff (t u : Trees (Ops B)) (one : IsTerm t) (two : IsTerm u) :
    comparesNormalForms total t u one two = true ↔ SameNormalForm environment heads t u := sameNormalForm_iff _ _
end

/-! ## Substitution preserves the comparison -/

/-- Terms with the same value still have the same value when their variables get values. -/
theorem Alike.subst {Δ Δ' : HOL.Ctx (Fin d ⊕ Nat)} {a : Simple d} {m m' : STerm environment Δ a} (h : Alike m m')
    (σ : HOL.Subst (Constant environment) Δ Δ') : Alike (HOL.subst σ m) (HOL.subst σ m') := by
  have moved (t : STerm environment Δ a) :
      expand (HOL.subst σ t) = HOL.subst (fun {_} v => expand (σ v)) (expand t) := (HOL.substConst_subst _ σ t).symm
  rw [Alike, moved, moved]
  exact HOL.BetaEtaSubstitution.subst _ h

section
variable (checked : Checked environment) {g : Meanings B environment} {heads : Heads B}
  (agree : ∀ y, Codes (g y) (heads y))
include checked agree

theorem sameNormal_bind {Γ Δ : List (Srt d)} (δ : Sub (Ops B) Γ Δ) {s : Srt d} {l r : T B Γ s}
    (same : SameNormal environment (write heads l) (write heads r)) :
    SameNormal environment (write heads (bind δ l)) (write heads (bind δ r)) := by
  have alike := (sameNormal_iff_alike checked (codes_write agree l) (codes_write agree r)).mp same
  refine (sameNormal_iff_alike checked (codes_write agree (bind δ l)) (codes_write agree (bind δ r))).mpr ?_
  rw [mean_bind, mean_bind]
  exact alike.subst _

/-- **Terms with the same normal form still have one when their variables get values.** -/
theorem sameNormalForm_stable : (related (SameNormalForm environment heads)).Stable :=
  JudgmentsWithProofs.related_stable fun δ _ _ _ same =>
    sameNormalForm_lower.mpr (sameNormal_bind checked agree δ (sameNormalForm_lower.mp same))
end

/-! ## A page with the comparison -/

section
-- the page's claims are the further tests of its judgments only after unfolding
set_option smartUnfolding false

variable {heads : Heads B} {D : Query Judged B → Prop}

/-- A set of sequents has the inferences of equality and the equations of all terms with the same normal form. -/
theorem holds_withRelated :
    (withRelated (d := extension ks rs) (SameNormalForm environment heads)).Holds D ↔ EqualityLaw.Holds D ∧
      ∀ {Γ : List (Srt d)} (hs : Facts Judged B Γ) {s : Srt d} (l r : T B Γ s),
        SameNormal environment (write heads l) (write heads r) → D ⟨Γ, hs, equation (js := judgments) l r⟩ := by
  have both : withRelated (d := extension ks rs) (SameNormalForm environment heads) =
      (EqualityLaw : Instances Judged B) ⊔
        (JudgmentsWithProofs.granted (related (SameNormalForm environment heads))).instances (declared judgments) :=
    (JudgmentsWithProofs.Laws.instances_sup _ _).trans
      (congrArg (· ⊔ _) JudgmentsWithProofs.equality_instances.symm)
  rw [both]
  refine (FamilyFormation.Instances.holds_sup _ _ _).trans (and_congr_right' ?_)
  refine JudgmentsWithProofs.granted_holds.trans ?_
  constructor
  · exact fun holds Γ hs s l r same => holds hs ⟨s, l, r, rfl, sameNormalForm_lower.mpr same⟩
  · rintro holds Γ hs _ ⟨s, l, r, rfl, same⟩
    exact holds hs l r (sameNormalForm_lower.mp same)

/-- These go along with the instances of sequents. -/
theorem stable_withRelated (checked : Checked environment) {g : Meanings B environment}
    (agree : ∀ y, Codes (g y) (heads y))
    (holds : (withRelated (d := extension ks rs) (SameNormalForm environment heads)).Holds D) :
    (withRelated (d := extension ks rs) (SameNormalForm environment heads)).Holds (Stable D) := by
  obtain ⟨equal, same⟩ := holds_withRelated.mp holds
  exact holds_withRelated.mpr ⟨stable_equalityLaw equal, fun _ _ l r normal _ κ hs _ =>
    same hs (bind κ l) (bind κ r) (sameNormal_bind checked agree κ normal)⟩
end

/-! ## Theorems and equations -/

section
variable {Γ : List (Srt d)}

/-- A theorem, or an equation between terms of one sort. The page has also claims about terms of two sorts. -/
def Stated (j : J B Γ) : Prop :=
  (∃ p, j = «theorem» p) ∨ ∃ (s : Srt d) (l r : T B Γ s), j = equation (js := judgments) l r

theorem exists_argument {a : Srt d} : ∀ xs : Args (Ops B) [([], a)] Γ, ∃ x, xs = .cons x .nil
  | .cons x .nil => ⟨x, rfl⟩

/-- The page has one judgment. -/
theorem exists_theorem : ∀ {j : J B Γ}, j.head.index.isLeft = true → ∃ p, j = «theorem» p
  | ⟨⟨.inl (0 : Fin 1), τ⟩, xs⟩, _ => by
      obtain ⟨p, same⟩ := exists_argument (a := prop) (kernel! xs : Args (Ops B) [([], prop)] Γ)
      refine ⟨p, Eq.trans ?_ (theoremAt_eq τ p)⟩
      exact kernel! congrArg
        (fun ys : Args (Ops B) [([], prop)] Γ => (⟨⟨.inl (0 : Fin 1), τ⟩, kernel! ys⟩ : J B Γ)) same
  | ⟨⟨.inr _, _⟩, _⟩, no => nomatch no

theorem exists_theorems : ∀ {hs : Facts Judged B Γ}, (∀ h ∈ hs, h.head.index.isLeft = true) →
    ∃ ps : List (T B Γ prop), hs = ps.map «theorem»
  | [], _ => ⟨[], rfl⟩
  | _ :: _, all => by
      obtain ⟨p, rfl⟩ := exists_theorem (all _ List.mem_cons_self)
      obtain ⟨ps, rfl⟩ := exists_theorems fun k mem => all k (List.mem_cons_of_mem _ mem)
      exact ⟨p :: ps, rfl⟩
end

/-- The conclusion is a theorem or an equation if all hypotheses are. -/
def StatedSequent (q : Query Judged B) : Prop := (∀ h ∈ q.hypotheses, Stated h) → Stated q.conclusion

theorem stated_closed : Closed (StatedSequent (B := B)) where
  hypothesis mem given := given _ mem
  beta _ _ _ _ _ _ := .inr ⟨_, _, _, rfl⟩
  eta _ _ _ _ _ := .inr ⟨_, _, _, rfl⟩
  proofLam _ _ _ _ _ := .inl ⟨_, rfl⟩
  proofApp _ _ _ _ _ _ := .inl ⟨_, rfl⟩
  termLam _ _ _ _ _ := .inl ⟨_, rfl⟩
  termApp _ _ _ _ _ _ := .inl ⟨_, rfl⟩
  conversion _ _ _ _ _ _ := .inl ⟨_, rfl⟩

theorem stated_equality : Equality (js := judgments) (StatedSequent (B := B)) where
  refl _ _ _ _ := .inr ⟨_, _, _, rfl⟩
  symm _ _ := .inr ⟨_, _, _, rfl⟩
  trans _ _ _ := .inr ⟨_, _, _, rfl⟩
  congr _ _ _ _ _ := .inr ⟨_, _, _, rfl⟩

set_option smartUnfolding false in
/-- **In the logic of an environment a claim holds under theorems only if it is an equation between terms with the same
normal form**, when only theorems and equations hold there. -/
theorem Presents.related_of_stated {D : Query Judged B → Prop} {heads : Heads B} {κ : Written B environment}
    (presents : Presents environment D heads κ) (stated : ∀ {q}, D q → StatedSequent q) {Γ : List (Srt d)}
    {hs : Facts Judged B Γ} (given : ∀ h ∈ hs, h.head.index.isLeft = true) {j}
    (derived : D ⟨Γ, hs, tested (decl := declared judgments) j⟩) : related (SameNormalForm environment heads) j := by
  obtain ⟨ps, rfl⟩ := exists_theorems given
  have said : Stated (Γ := Γ) (tested (decl := declared judgments) j) :=
    stated derived fun _ mem => have ⟨p, _, same⟩ := List.mem_map.mp mem; .inl ⟨p, same.symm⟩
  rcases said with ⟨p, same⟩ | ⟨s, l, r, same⟩
  · exact nomatch congrArg (fun j => j.head.index) same
  · obtain rfl : j = JudgmentsWithProofs.equal l r := JudgmentsWithProofs.tested_injective same
    exact ⟨s, l, r, rfl, sameNormalForm_lower.mpr (presents.sameNormal derived)⟩

/-! ## The program is the kernel -/

namespace Transcription
set_option smartUnfolding false

variable {names : List Name} (page : Transcription ks rs environment names)

/-- What the theory derives when it is given the equation of every two terms with the same normal form. -/
abbrev Compared (_ : Transcription ks rs environment names)
    (C : GuardedPremises.Interpretation (noNames ks (Params d))) : Query Judged (noNames ks (Params d)) → Prop :=
  DerivesWith (FamilyFormation.reconstructed (extension ks rs)) (noNames ks (Params d)) C
    (withRelated (d := extension ks rs) (SameNormalForm environment (calls names)))

include page

/-- The normalizer ends on every term of the theory. -/
theorem ends {Γ : List (Srt d)} {s : Srt d} (t : T (noNames ks (Params d)) Γ s) :
    Ends environment (write (calls names) t) := by
  obtain ⟨C⟩ := exists_interpretation (noNames ks (Params d))
  exact (page.presents C).ends t

variable (C : GuardedPremises.Interpretation (noNames ks (Params d)))

/-- **With these equations the theory is still the logic of the environment.** -/
theorem presents_comparing :
    Presents environment (page.Compared C) (calls names) (operationOf page.dictionary) :=
  have agree := codes_calls (d := d) page.dictionary.named
  presents_of_lines page.read
    (fun _ mem => by
      obtain ⟨_, one⟩ := page.states mem
      cases one <;> rfl)
    (stable_withRelated page.admitted.checked agree) page.admitted.checked agree
    (fun theory => ⟨fun _ mem =>
        have ⟨_, one⟩ := page.states mem
        one.valid page.dictionary page.admitted.checked theory,
      holds_withRelated.mpr ⟨(FamilyFormation.equality_iff _).mpr valid_equality, fun _ _ l r same =>
        .of_equation fun _ _ =>
          (sameNormal_iff_alike page.admitted.checked (codes_write agree l) (codes_write agree r)).mp same⟩⟩)
    (fun closed holds further => stores_of_lines page.dictionary page.admitted.checked page.transcribed
      page.definitions page.theorems closed
        ((FamilyFormation.equality_iff _).mp (holds_withRelated.mp further).1) holds)
    (shown_operations page.dictionary)

/-- From theorems and equations it derives only theorems and equations. -/
theorem stated {q : Query Judged (noNames ks (Params d))} (derived : page.Compared C q) : StatedSequent q := by
  refine (derives_iff page.read _ q).mp derived _ stated_closed (fun r mem => ?_) (holds_withRelated.mpr
    ⟨(FamilyFormation.equality_iff _).mpr stated_equality, fun _ _ _ _ _ _ => .inr ⟨_, _, _, rfl⟩⟩)
  obtain ⟨_, one⟩ := page.states mem
  cases one with
  | definition E l r =>
    exact (equational_iff E stated_closed stated_equality l r).mpr fun _ _ _ _ => .inr ⟨_, _, _, rfl⟩
  | known E p => exact (axiomatic_iff E stated_closed stated_equality p).mpr fun _ _ _ _ => .inl ⟨_, rfl⟩

/-- **From theorems it derives a claim only if this is an equation between terms with the same normal form.** -/
theorem compared_of_derives {Γ : List (Srt d)} {hs : Facts Judged (noNames ks (Params d)) Γ}
    (given : ∀ h ∈ hs, h.head.index.isLeft = true) {j}
    (derived : page.Compared C ⟨Γ, hs, tested (decl := declared judgments) j⟩) :
    related (SameNormalForm environment (calls names)) j :=
  (page.presents_comparing C).related_of_stated (page.stated C) given derived

/-- **The checker computed from the page, which compares the normal forms** of the two sides of each equation. -/
abbrev approvesByNormalForms {q : Query Judged (noNames ks (Params d))}
    (p : JudgmentsWithProofs.ProofIn (d := extension ks rs) no_proofs q) : Bool :=
  approvesByComparison (d := extension ks rs) no_proofs prop (comparesNormalForms page.ends) q p

/-- **The kernel accepts a sequent exactly when the program approves some proof of it.** The program finds the statement
of the proof and compares the normal forms of the two sides of each equation that is left. -/
theorem accepts_iff_approvedByNormalForms (fits : JudgmentsWithProofs.fits (extension ks rs) = true)
    (none : JudgmentsWithProofs.assumesNoEquation (extension ks rs) = true) {Γ : List (Simple d)}
    (hs : List (T (noNames ks (Params d)) (Γ.map sort) prop)) (p : T (noNames ks (Params d)) (Γ.map sort) prop)
    (plain : ∀ q ∈ p :: hs, Plain q) :
    Accepts environment ⟨d, Γ.map reify, hs.map (write (calls names))⟩ (write (calls names) p) ↔
      ∃ proof, page.approvesByNormalForms (q := ⟨Γ.map sort, hs.map «theorem», «theorem» p⟩) proof = true := by
  obtain ⟨C⟩ := exists_interpretation (noNames ks (Params d))
  refine ((page.presents_comparing C).agreement hs p plain).symm.trans ?_
  refine JudgmentsWithProofs.derivesWith_related_iff_approves no_proofs prop (comparesNormalForms_iff page.ends)
    (sameNormalForm_stable page.admitted.checked (codes_calls page.dictionary.named)) fits none C
    (fun _ _ given derived => page.compared_of_derives C given derived) _ rfl fun h mem => ?_
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
  rfl
end Transcription

/-! ## The two theories -/

/-- **`Logic()`: the kernel accepts a sequent exactly when the program approves some proof of it.** -/
theorem Logic.accepts_iff_approvedByNormalForms {Γ : List (Simple d)} (hs : List (Logic.T (Γ.map sort) prop))
    (p : Logic.T (Γ.map sort) prop) (plain : ∀ q ∈ p :: hs, Plain q) :
    Accepts connectives ⟨d, Γ.map reify, hs.map Logic.code⟩ (Logic.code p) ↔ ∃ proof,
      Logic.transcription.approvesByNormalForms (q := ⟨Γ.map sort, hs.map «theorem», «theorem» p⟩) proof = true :=
  Logic.transcription.accepts_iff_approvedByNormalForms Logic.fits (by kernel_rfl) hs p plain

/-- **`SetTheory()`: the same.** -/
theorem SetTheory.accepts_iff_approvedByNormalForms {Γ : List (Simple d)} (hs : List (SetTheory.T (Γ.map sort) prop))
    (p : SetTheory.T (Γ.map sort) prop) (plain : ∀ q ∈ p :: hs, Plain q) :
    Accepts egal ⟨d, Γ.map reify, hs.map SetTheory.code⟩ (SetTheory.code p) ↔ ∃ proof,
      SetTheory.transcription.approvesByNormalForms (q := ⟨Γ.map sort, hs.map «theorem», «theorem» p⟩) proof = true :=
  SetTheory.transcription.accepts_iff_approvedByNormalForms SetTheory.fits (by kernel_rfl) hs p plain

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
