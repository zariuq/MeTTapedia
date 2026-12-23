module

public import Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.Developments
public import Mettapedia.Logic.TierZero.Adequacy.SystemPrograms

/-!
# HOL Light proves `T`

A proof of `⊢ T` for the checker that is computed from HOL Light's page. HOL Light defines `T` as `(λp. p) = (λp. p)`.
This equation holds by reflexivity, and the definition, read from right to left, turns it into `T`.

HOL Light has no inference for symmetry. It is a derived inference, and here it is a function from proofs to proofs
(`symmetric`), as in HOL Light itself.

The page asks for no equation `l == r`, because equality is a judgment there. So nothing is left when the program has
gone through the proof (`truth_approved`), and by `proves_iff_approved` HOL Light proves `T` (`truth_proved`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.WrittenProofs

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.OpenTheory
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ParametricSource (ParameterTerms objects)
open FamilyFormation (Site Position)
open JudgmentsWithProofs

/-! ## The language of the proofs -/

/-- The sorts of the checker: those of the page, and `Proof`. -/
abbrev S := Ty (withSort standard.H "Proof") AtomicTy

/-- The sort of the proofs. -/
abbrev proof : S := (Page.proofSort standard.H "Proof").at _

/-- A sort of the page. -/
abbrev old (a : Srt standard) : S := a.weaken (extends_withSort no_proofs)

/-- The sort of a formula. -/
abbrev formula : S := old bool

/-- The vocabulary of the page and its proofs. -/
abbrev Vocabulary :=
  CollectionSplices.extend ((pageOf (signature standard)).vocabulary no_proofs (shownOf (signature standard))
    (spelling (signature standard)))

/-- The arguments of an operation of the checker, over the constants of `B`. -/
abbrev Parts (B : Frame (objects (signature standard) AtomicTy)) (shown : List (List S × S)) (Γ : List S) :=
  Args (ParameterTerms Vocabulary (checkerFrame (signature standard) no_proofs B)) shown Γ

/-- The terms of the checker. -/
abbrev E (B : Frame (objects (signature standard) AtomicTy)) (Γ : List S) (s : S) :=
  Term (ParameterTerms Vocabulary (checkerFrame (signature standard) no_proofs B)) Γ s

/-- The inference at a position of the page. -/
def site (i : Position (signature standard)) : Site (signature standard) :=
  (siteAt (signature standard) i).toOption.get (by revert i; decide +kernel)

/-- The number of an inference. -/
abbrev place (i : Nat) (inside : i < (signature standard).rules.length := by decide +kernel) :
    Position (signature standard) := ⟨i, inside⟩

variable {B : Frame (objects (signature standard) AtomicTy)} {Γ : List S}

/-- The proof that ends with the inference at a position, for the sorts `a` and `b` in the place of `A` and `B`. -/
def step (i : Position (signature standard))
    (proved : ((pageOf (signature standard)).conclusion (site i)).head.index.isLeft = true) (a b : S)
    (shown : List (List S × S))
    (contents : (((pageOf (signature standard)).useAt no_proofs (shownOf (signature standard))
      (spelling (signature standard)) (site i) proved).subst fun x => if x.val = "A" then a else b).arity
        Constructor.fields = shown) (parts : Parts B shown Γ) : E B Γ proof :=
  (pageOf (signature standard)).proofBy no_proofs (shownOf (signature standard)) (spelling (signature standard))
    (site i) proved _ contents parts

/-- From `s ≡ t`, a proof of `(=) s t`. -/
def mkEq {a : S} (h : E B Γ proof) : E B Γ proof :=
  step (place 0) (by kernel_rfl) a a [([], proof)] (by kernel_rfl) (show Parts B [([], proof)] Γ from .cons h .nil)

/-- From `(=) s t`, a proof of `s ≡ t`. -/
def destEq {a : S} (h : E B Γ proof) : E B Γ proof :=
  step (place 1) (by kernel_rfl) a a [([], proof)] (by kernel_rfl) (show Parts B [([], proof)] Γ from .cons h .nil)

/-- `t ≡ t`. -/
def reflexive {a : S} (t : E B Γ a) : E B Γ proof :=
  step (place 3) (by kernel_rfl) a a [([], a)] (by kernel_rfl) (show Parts B [([], a)] Γ from .cons t .nil)

/-- From `s ≡ t` and `t ≡ u`, a proof of `s ≡ u`. -/
def transitive {a : S} (h k : E B Γ proof) : E B Γ proof :=
  step (place 4) (by kernel_rfl) a a [([], proof), ([], proof)] (by kernel_rfl)
    (show Parts B [([], proof), ([], proof)] Γ from .cons h (.cons k .nil))

/-- From `f ≡ g` and `x ≡ y`, a proof of `f x ≡ g y`. -/
def mkComb {a b : S} (h k : E B Γ proof) : E B Γ proof :=
  step (place 5) (by kernel_rfl) a b [([], proof), ([], proof)] (by kernel_rfl)
    (show Parts B [([], proof), ([], proof)] Γ from .cons h (.cons k .nil))

/-- From `p ≡ q` and `p`, a proof of `q`. -/
def eqMp (h k : E B Γ proof) : E B Γ proof :=
  step (place 8) (by kernel_rfl) formula formula [([], proof), ([], proof)] (by kernel_rfl)
    (show Parts B [([], proof), ([], proof)] Γ from .cons h (.cons k .nil))

/-- `(s = t) ≡ (=) s t`: the definition of `=` between its arguments. -/
def equalityUnfolded {a : S} (s t : E B Γ a) : E B Γ proof :=
  step (place 10) (by kernel_rfl) a a [([], a), ([], a)] (by kernel_rfl)
    (show Parts B [([], a), ([], a)] Γ from .cons s (.cons t .nil))

/-- `T ≡ ((λp. p) = (λp. p))`: the definition of `T`. -/
def truthUnfolded : E B Γ proof := step (place 11) (by kernel_rfl) formula formula [] (by kernel_rfl) .nil

/-- A closed term of the page, in the vocabulary of the checker and in any context. -/
def closed {s : Srt standard} (t : T B [] s) : E B Γ (old s) :=
  mapTerm ((((pageOf (signature standard)).included no_proofs (shownOf (signature standard))
    (spelling (signature standard))).morphism AtomicTy).withFamily B.arity) (fun _ x => by cases x) t

/-! ## The proof -/

/-- **Symmetry is derived**: from a proof of `p ≡ q`, one of `q ≡ p`. The formula `p` is given. By congruence
`(=) p p ≡ (=) q p`, and `(=) p p` holds. -/
def symmetric (p : E B Γ formula) (h : E B Γ proof) : E B Γ proof :=
  destEq (a := formula) (eqMp
    (mkComb (a := formula) (b := formula)
      (mkComb (a := formula) (b := old (fn bool bool)) (reflexive (closed (Equal bool))) h) (reflexive p))
    (mkEq (a := formula) (reflexive p)))

/-- **A proof of `T`.** -/
def truth : E B Γ proof :=
  let identity : E B Γ (old (fn bool bool)) := closed (Abs (.var .zero))
  eqMp (symmetric (closed Page.T) (transitive (a := formula) truthUnfolded (equalityUnfolded identity identity)))
    (mkEq (a := old (fn bool bool)) (reflexive identity))

/-- **The program approves it**, as a proof of `T` without hypotheses. -/
theorem truth_approved [DecidableEq AtomicTy] [DecidableEq B.Names] :
    approves (d := signature standard) (B := B) no_proofs ⟨[], [], «theorem» Page.T⟩ truth = true := by kernel_rfl

/-- **HOL Light proves `T`.** -/
theorem truth_proved [DecidableEq AtomicTy] (S : Constants standard) : Proves Standard ∅ (noVariables.term S Page.T) :=
  (proves_iff_approved S noVariables [] Page.T fun _ mem => List.mem_singleton.mp mem ▸ plain_truth S).mpr
    ⟨truth, truth_approved⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.WrittenProofs
