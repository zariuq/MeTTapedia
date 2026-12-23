module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Conservativity

/-!
# Examples for the page's later theories

* The checker accepts proofs of `p /\ q -> q /\ p`, of `x = x` at every type, of `X c= X` and of `Empty c= X`. So
  `Logic()` and `SetTheory()` derive these (`swap_derived`, `reflexivity_derived`, `subset_refl_derived`,
  `empty_subset_derived`).
* A page with one letter exchanged, `p` for `q` in the definition of `p \/ q` (`changed_read`), derives `p \/ q -> p`
  (`changed_derives`). `Logic()` does not, and the kernel refuses it with the preamble's definition
  (`first_not_derived`, `first_not_accepted`). So this page does not transcribe the preamble
  (`changed_not_transcribed`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Examples
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding (weaken)
open Mettapedia.Languages.Megalodon MathdataKernel
open FamilyFormation (Reading equation)

/-! ## Running the checker -/

/-- A term with its defined names replaced, where `inside` gives what a definition stands for. -/
def replaced (environment : Environment) (inside : Tm → Option Tm) : Tm → Option Tm
  | .named name => match environment.lookupTerm? name with
    | some ⟨_, _, some definition⟩ => inside definition
    | _ => some (.named name)
  | .app f x => return .app (← replaced environment inside f) (← replaced environment inside x)
  | .lam a t => return .lam a (← replaced environment inside t)
  | .imp p q => return .imp (← replaced environment inside p) (← replaced environment inside q)
  | .all a p => return .all a (← replaced environment inside p)
  | .typeApp f a => return .typeApp (← replaced environment inside f) a
  | .typeLam t => return .typeLam (← replaced environment inside t)
  | .typeAll p => return .typeAll (← replaced environment inside p)
  | t => some t

/-- The kernel's replacement of definitions, by recursion on the bound and on the term in turn. In this form Lean's
kernel computes it. -/
def unfolded (environment : Environment) : Nat → Tm → Option Tm
  | 0 => replaced environment fun _ => none
  | fuel + 1 => replaced environment (unfolded environment fuel)

theorem deltaNormalize_eq (environment : Environment) (fuel : Nat) (t : Tm) :
    deltaNormalize environment fuel t = unfolded environment fuel t := by
  induction fuel generalizing t with
  | zero =>
    rw [unfolded]
    induction t with
    | named name => simp only [deltaNormalize, replaced]; split <;> simp_all
    | _ => simp_all [deltaNormalize, replaced]
  | succ fuel inside =>
    rw [unfolded]
    induction t with
    | named name => simp only [deltaNormalize, replaced]; split <;> simp_all
    | _ => simp_all [deltaNormalize, replaced]

/-- Unfold the checker on a proof, and let Lean's kernel compute the normal forms. -/
local macro "run_checker " proof:ident : tactic =>
  `(tactic| (simp only [checkProof, checkNormalizedProof, inferProof, $proof:ident, MathdataKernel.normalize,
    deltaNormalize_eq]; decide +kernel))

/-- A term is plain when the sorts in it are those of simple types. -/
theorem plain_of_sorts {ks : List (Parametric.Scheme H Parametric.Constructor)} {d : Nat} {Γ : List (Srt d)}
    {s : Srt d} {t : T (noNames ks (Params d)) Γ s} (as : List (Simple d))
    (sorts : sortsIn t = some (as.map sort)) : Plain t :=
  ⟨_, sorts, fun a mem => by
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
    exact ⟨b, rfl⟩⟩

/-! ## Two theorems of `Logic()` -/

/-- `forall p q, p /\ q -> q /\ p`. -/
def swap : Logic.T (d := 0) [] prop := All (a := prop) (All (a := prop) (Imp (conj v₁ v₀) (conj v₀ v₁)))

/-- Its proof in the kernel: `fun p q (h : p /\ q) r (k : q -> p -> r) => h r (fun a b => k b a)`. -/
def swapProof : Pf :=
  .termLam .prop <| .termLam .prop <| .proofLam (.app (.app (.named "and") (.db 1)) (.db 0)) <|
    .termLam .prop <| .proofLam (.imp (.db 1) (.imp (.db 2) (.db 0))) <|
      .proofApp (.termApp (.hyp 1) (.db 0)) <| .proofLam (.db 2) <| .proofLam (.db 1) <|
        .proofApp (.proofApp (.hyp 2) (.hyp 0)) (.hyp 1)

theorem swap_derived (C : GuardedPremises.Interpretation (Logic.frame 0)) : Logic.Derives C [] swap :=
  (Logic.agreement_proof C swap (plain_of_sorts [.prop, .prop] (by kernel_rfl))).mpr
    ⟨20, swapProof, by simp [swapProof, TypeArguments], by run_checker swapProof⟩

/-- `forall x : A, x = x`, for a type variable `A`. -/
def reflexivity : Logic.T (d := 1) [] prop := All (a := sort (.base (.inl 0))) (equal v₀ v₀)

/-- Its proof in the kernel: `fun A (x : A) (r : A -> A -> prop) (h : r x x) => h`. -/
def reflexivityProof : Pf :=
  .typeLam <| .termLam (.var 0) <| .termLam (.arr (.var 0) (.arr (.var 0) .prop)) <|
    .proofLam (.app (.app (.db 0) (.db 1)) (.db 1)) (.hyp 0)

theorem reflexivity_derived (C : GuardedPremises.Interpretation (Logic.frame 1)) : Logic.Derives C [] reflexivity :=
  (Logic.agreement_proof C reflexivity
    (plain_of_sorts [.base (.inl 0), .base (.inl 0)] (by kernel_rfl))).mpr
      ⟨20, reflexivityProof, by simp [reflexivityProof, TypeArguments], by run_checker reflexivityProof⟩

/-! ## Two theorems of `SetTheory()` -/

/-- `forall X : Set, X c= X`. -/
def subsetRefl : SetTheory.T (d := 0) [] prop := All (a := sets) (subset v₀ v₀)

/-- Its proof in the kernel: `fun X x (h : x :e X) => h`. -/
def subsetReflProof : Pf :=
  .termLam (.base 0) <| .termLam (.base 0) <| .proofLam (.app (.app (.named "In") (.db 0)) (.db 1)) (.hyp 0)

theorem subset_refl_derived (C : GuardedPremises.Interpretation (SetTheory.frame 0)) :
    SetTheory.Derives C [] subsetRefl :=
  (SetTheory.agreement_proof C subsetRefl (plain_of_sorts [.base (.inr 0)] (by kernel_rfl))).mpr
    ⟨20, subsetReflProof, by simp [subsetReflProof, TypeArguments], by run_checker subsetReflProof⟩

/-- `forall X : Set, Empty c= X`. -/
def emptySubset : SetTheory.T (d := 0) [] prop := All (a := sets) (subset emptySet v₀)

/-- Its proof in the kernel uses an axiom:
`fun X x (h : x :e Empty) => EmptyAx (fun q (k : forall y, y :e Empty -> q) => k x h) (x :e X)`. -/
def emptySubsetProof : Pf :=
  .termLam (.base 0) <| .termLam (.base 0) <| .proofLam (.app (.app (.named "In") (.db 0)) (.named "Empty")) <|
    .termApp (.proofApp (.known "EmptyAx") <| .termLam .prop <|
        .proofLam (.all (.base 0) (.imp (.app (.app (.named "In") (.db 0)) (.named "Empty")) (.db 1))) <|
          .proofApp (.termApp (.hyp 0) (.db 1)) (.hyp 1))
      (.app (.app (.named "In") (.db 0)) (.db 1))

theorem empty_subset_derived (C : GuardedPremises.Interpretation (SetTheory.frame 0)) :
    SetTheory.Derives C [] emptySubset :=
  (SetTheory.agreement_proof C emptySubset (plain_of_sorts [.base (.inr 0)] (by kernel_rfl))).mpr
    ⟨20, emptySubsetProof, by simp [emptySubsetProof, TypeArguments], by run_checker emptySubsetProof⟩

/-! ## A changed page -/

/-- `p \/ q == forall r, (p -> r) -> (p -> r) -> r`, with the second `q` of the definition replaced by `p`. -/
def changedGoal : ParametricDecode.Goal :=
  .equation (.apply "Or" [.fvar "p", .fvar "q"]) (.apply "All" [.lambda (some "r")
    (.apply "Imp" [.apply "Imp" [.fvar "p", .fvar "r"],
      .apply "Imp" [.apply "Imp" [.fvar "p", .fvar "r"], .fvar "r"]])])

/-- The lines of `Logic()` in the file, with this equation as `or_def`. -/
def changedRules : List (Parametric.Scheme H ParametricDecode.Rule) :=
  Logic.rules.map fun r =>
    if r.body.label = "or_def" then ⟨r.names, r.distinct, { r.body with goal := changedGoal }⟩ else r

/-- The changed line as it is read. -/
def changedLine {rs : List (Parametric.Scheme H ParametricDecode.Rule)} : Reading (extension (logical ++ []) rs) :=
  let E := scope (names := []) [("p", prop), ("q", prop)] []
  let p {Γ} : T (ParametricSource.frame E) Γ prop := .op (.inr (.mk (0 : Fin 2))) .nil
  let q {Γ} : T (ParametricSource.frame E) Γ prop := .op (.inr (.mk (1 : Fin 2))) .nil
  equational E (disj p q) (All (Imp (Imp p v₀) (Imp (Imp p v₀) v₀)))

/-- **One line of the changed page differs from those of `Logic()`.** -/
theorem changed_read : FamilyFormation.readings (extension (logical ++ []) changedRules) =
    .ok (inferences ++ [trueLine, falseLine, notLine, andLine, changedLine, iffLine, eqLine, exLine]) := by
  kernel_reflexivity

/-- What the changed page derives from hypotheses in a context. -/
abbrev ChangedDerives (C : GuardedPremises.Interpretation (Logic.frame 0)) {Γ : List (Srt 0)}
    (hs : List (Logic.T Γ prop)) (p : Logic.T Γ prop) : Prop :=
  TheoryDerives (logical ++ []) changedRules C ⟨Γ, hs.map «theorem», «theorem» p⟩

/-- `forall p q, p \/ q -> p`. -/
def first : Logic.T (d := 0) [] prop := All (a := prop) (All (a := prop) (Imp (disj v₁ v₀) v₁))

/-- `p \/ q`, after a change of sorts. -/
theorem disj_changed {Γ : List (Srt 0)} (σ : Parametric.Parameter [] → Srt 0) {p p' q q' : Logic.T Γ prop} (hp : p = p')
    (hq : q = q') : (Use ⟨4, logical_lt (by decide)⟩ (image σ [] [] rfl) (.cons p (.cons q .nil)) : Logic.T Γ prop) =
      disj p' q' := by
  subst hp hq
  generalize image σ [] [] rfl = τ
  obtain rfl := sorts_none τ
  rfl

/-- What the changed page says about `p \/ q`. -/
theorem changed_equation {C : GuardedPremises.Interpretation (Logic.frame 0)}
    {D : GuardedPremises.Query Judged (Logic.frame 0) → Prop}
    (holds : (changedLine (rs := changedRules)).Holds (Logic.frame 0) C D) {Γ : List (Srt 0)} (hs)
    (p q : Logic.T Γ prop) :
    let p' : Logic.T (prop :: Γ) prop := weaken (S := Ops (Logic.frame 0)) p
    D ⟨Γ, hs, equation (js := judgments) (disj p q) (All (a := prop) (Imp (Imp p' v₀) (Imp (Imp p' v₀) v₀)))⟩ := by
  intro p'
  let σ : Parametric.Parameter [] → Srt 0 := sortsAt [] [] rfl
  refine (imp_congr FamilyFormation.forall_nil (FamilyFormation.conclusion_strict σ _ hs _ ?_)).mp
    (holds Γ σ (FamilyFormation.two (kernel! p) (kernel! q)) hs) trivial
  have below := FamilyFormation.writtenBelow_eq prop p
  exact .trans (by kernel_rfl) (equated σ prop
    (disj_changed σ (FamilyFormation.written_eq p) (FamilyFormation.written_eq q))
    (quantified σ prop (implied σ (implied σ below rfl) (implied σ (implied σ below rfl) rfl))))

/-- **The changed page derives `forall p q, p \/ q -> p`.** -/
theorem changed_derives (C : GuardedPremises.Interpretation (Logic.frame 0)) : ChangedDerives C [] first := by
  obtain ⟨closed, holds, -⟩ := derives_closed (C := C) changed_read FamilyFormation.EqualityLaw
  refine closed.termLam _ _ (closed.termLam _ _ (closed.proofLam _ _ _ ?_))
  let p : Logic.T (d := 0) [prop, prop] prop := v₁
  let hs := [«theorem» (disj p v₀)]
  have same := closed.proofLam hs p p (closed.hypothesis (.head _))
  have opened := closed.termApp hs _ p (closed.conversion hs (disj p v₀) _ (closed.hypothesis (.head _))
    (changed_equation (holds _ (by simp)) hs p v₀))
  exact closed.proofApp _ _ _ (closed.proofApp _ _ _ opened same) same

/-- **`Logic()` does not derive it**: it is false when `p` is false and `q` is true. -/
theorem first_not_derived (C : GuardedPremises.Interpretation (Logic.frame 0)) : ¬ Logic.Derives C [] first := by
  intro derived
  have holds := Logic.true_of_derives (standard_interprets fun _ => PUnit) derived (fun v => nomatch v)
    (fun v => nomatch v) (fun _ mem => nomatch mem)
  exact holds (ULift.up False) trivial (ULift.up True) trivial fun _ _ _ right => right trivial

/-- **The kernel refuses it** with the definitions of the preamble. -/
theorem first_not_accepted : ¬ HasProof connectives (Logic.code first) := by
  intro proved
  obtain ⟨C⟩ := exists_interpretation (Logic.frame 0)
  exact first_not_derived C ((Logic.agreement_proof C first (plain_of_sorts [.prop, .prop] (by kernel_rfl))).mpr proved)

/-- **The changed page does not transcribe the preamble.** -/
theorem changed_not_transcribed :
    ¬ Nonempty (Transcription (logical ++ []) changedRules connectives connectiveNames) := by
  rintro ⟨page⟩
  obtain ⟨C⟩ := exists_interpretation (Logic.frame 0)
  exact first_not_accepted
    (((page.presents C).agreement_proof first (plain_of_sorts [.prop, .prop] (by kernel_rfl))).mp (changed_derives C))

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Examples
