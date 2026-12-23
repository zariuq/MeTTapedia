module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ComputedCheckers

/-!
# The way back from the checker, as a function

The vocabulary of a computed checker has one more sort and more operations than the page. `termsBack` takes every term
of it to a term of the page: a new operation becomes a closed term that is given for it, and everything else stays. Its
definition uses choice, since it asks whether some old operation is the one at hand.

When the larger vocabulary consists of the old operations and new ones, the place of an operation answers this
(`Retraction.oldOperator`). So the same translation is a function on the trees of terms, and Lean compiles it
(`treeBack`, `termsBack_eq_treeBack`). `Page.takenBack` is this function for the checker of a page. There `^x. x` stands
for every proof.
-/

@[expose] public section

set_option autoImplicit false

/-! ## Operations -/

namespace Mettapedia.GSLT.LanguageDef.Parametric.Retraction

variable {H K : Sorts} {h : Extends H K} {V : Type} {cs : Schemes H Constructor} {new : Schemes K Constructor}
  (r : Retraction h V)

/-- **The old operation from which an operation of the larger vocabulary comes**, if it is not one of the new ones. The
place of its declaration says so. -/
def oldOperator : Constructor.Operator (CollectionSplices.extend (further h cs new)) V →
    Option (Constructor.Operator (CollectionSplices.extend cs) V)
  | .declared ⟨.inl (.inl i), τ⟩ =>
      some (.declared (r.occurrence (inside h cs new) ⟨.inl (.inl i), τ⟩ (.inl i) rfl))
  | .declared ⟨.inl (.inr _), _⟩ => none
  | .declared ⟨.inr p, τ⟩ => some (.declared (r.occurrence (inside h cs new) ⟨.inr p, τ⟩ (.inr p) rfl))
  | .lambda a b => some (.lambda (r.back a) (r.back b))
  | .multiLambda a b n => some (.multiLambda (r.back a) (r.back b) n)
  | .substitute a b => some (.substitute (r.back a) (r.back b))
  | .collection k a n => some (.collection k (r.back a) n)

theorem operator_at {o : Occurrence (CollectionSplices.extend (further h cs new)) V}
    {i : (CollectionSplices.extend cs).Site} (found : (inside h cs new).site i = o.index) :
    r.operator (inside h cs new) (.declared o) = some (.declared (r.occurrence (inside h cs new) o i found)) := by
  have some_site : ∃ i, (inside h cs new).site i = o.index := ⟨i, found⟩
  refine (dite_eq_left some_site).trans (congrArg (fun o => some (Constructor.Operator.declared o)) ?_)
  have only : ∀ j (e : (inside h cs new).site j = o.index),
      r.occurrence (inside h cs new) o j e = r.occurrence (inside h cs new) o i found := by
    intro j e
    obtain rfl : j = i := (inside h cs new).injective (e.trans found.symm)
    rfl
  exact only _ _

/-- **It is the operation that the way back finds by choice.** -/
theorem operator_eq_oldOperator : ∀ o : Constructor.Operator (CollectionSplices.extend (further h cs new)) V,
    r.operator (inside h cs new) o = r.oldOperator o
  | .declared ⟨.inl (.inl _), _⟩ => r.operator_at rfl
  | .declared ⟨.inl (.inr _), _⟩ => dite_eq_right fun
      | ⟨.inl _, found⟩ => by cases found
      | ⟨.inr _, found⟩ => by cases found
  | .declared ⟨.inr _, _⟩ => r.operator_at rfl
  | .lambda _ _ | .multiLambda _ _ _ | .substitute _ _ | .collection _ _ _ => rfl

end Mettapedia.GSLT.LanguageDef.Parametric.Retraction

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (replace)
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.CommonABT (Translation lower Head Trees)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ParametricSource (ParameterTerms)
open RecordedProofs (Known)

/-! ## Trees -/

section Trees
variable {H K : Sorts} {h : Extends H K} {V : Type} {cs : Schemes H Constructor} {new : Schemes K Constructor}
  (r : Retraction h V) {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}
  (stand : Trees (ParameterTerms (CollectionSplices.extend cs) B))

/-- What is written for an old operation, and for none. -/
def headOr : Option (Constructor.Operator (CollectionSplices.extend cs) V) →
    Head (ParameterTerms (CollectionSplices.extend cs) B) ⊕ Trees (ParameterTerms (CollectionSplices.extend cs) B)
  | some o => .inl ⟨o.result, .inl ⟨o, rfl⟩⟩
  | none => .inr stand

/-- What the head of a tree becomes on the way back: another head, or the tree `stand` in place of the whole. -/
def headBack : Head (ParameterTerms (CollectionSplices.extend (further h cs new)) (movedFrame (inside h cs new) B)) →
    Head (ParameterTerms (CollectionSplices.extend cs) B) ⊕ Trees (ParameterTerms (CollectionSplices.extend cs) B)
  | ⟨_, .inl ⟨o, _⟩⟩ => headOr stand (r.oldOperator o)
  | ⟨_, .inr (.mk n)⟩ => .inl ⟨(B.arity n).2, .inr (.mk n)⟩

/-- **The way back for trees.** A new operation becomes `stand`, with all its arguments. -/
def treeBack : Trees (ParameterTerms (CollectionSplices.extend (further h cs new)) (movedFrame (inside h cs new) B)) →
    Trees (ParameterTerms (CollectionSplices.extend cs) B) :=
  replace (headBack r stand)

/-- **It is the translation of terms**, if the same tree is given for every new operation. -/
theorem termsBack_eq_treeBack (given : Replacements (inside h cs new) r B)
    (same : ∀ o missing, lower (given o missing) = stand)
    (t : Trees (ParameterTerms (CollectionSplices.extend (further h cs new)) (movedFrame (inside h cs new) B))) :
    (termsBack (inside h cs new) r given).tree t = treeBack r stand t := by
  refine congrFun (congrArg replace (funext fun head => ?_)) t
  match head with
  | ⟨s, .inl ⟨o, sorted⟩⟩ =>
      have each : ∀ x (e : r.operator (inside h cs new) o = x),
          Sum.map (fun o' => (⟨r.back s, o'.val⟩ : Head (ParameterTerms (CollectionSplices.extend cs) B))) lower
            (imageOf (inside h cs new) r given o sorted x e) = headOr stand x := by
        intro x e
        cases x with
        | some o' => exact congrArg Sum.inl (packed o' _ _)
        | none =>
            subst sorted
            exact congrArg Sum.inr (same o e)
      exact (each _ rfl).trans (congrArg (headOr stand) (r.operator_eq_oldOperator o))
  | ⟨_, .inr (.mk n)⟩ =>
      exact congrArg Sum.inl
        (head_unknown (S := Constructor.signature (CollectionSplices.extend cs) V) (d := B.arity) n (r.restored _).symm)
end Trees

/-! ## For the checker of a page -/

theorem lower_mpr {S : Signature} {Γ : Ctx S} {s s' : S.Srt} (e : s = s') (t : Term S Γ s') :
    lower (Eq.mpr (congrArg (Term S Γ) e) t) = lower t := by
  subst e
  rfl

/-- Every new operation of the sort of proofs becomes the same tree. -/
theorem lower_identities {H : Sorts} {name : String} {V : Type} {cs : Schemes H Constructor} (fresh : H name = none)
    (a : Ty H V) {new : Schemes (withSort H name) Constructor}
    (concludes : ∀ e, (new.entry e).body.result = .con name [] withSort_self)
    (B : Frame (Constructor.signature (CollectionSplices.extend cs) V))
    (o : Constructor.Operator (CollectionSplices.extend (further (extends_withSort fresh) cs new)) V)
    (missing : (Retraction.replacing fresh (a.arrow a)).operator (inside (extends_withSort fresh) cs new) o = none) :
    lower (identities fresh a concludes B o missing) = lower (identity B a) := by
  have sort : (Retraction.replacing fresh (a.arrow a)).back o.result = a.arrow a := by
    obtain ⟨e, τ, rfl⟩ := Retraction.operator_new _ missing
    exact (congrArg (Retraction.replacing fresh (a.arrow a)).back (congrArg (Ty.subst τ) (concludes e))).trans
      (Retraction.back_new fresh _)
  exact lower_mpr sort _

namespace Page
variable {H : Sorts} {name : String} {cs : Schemes H Constructor} {decl tests : Schemes H Relation}
  (L : Page cs decl tests) (fresh : H name = none) [∀ s, DecidableEq (L.Parameters s)]
  [∀ s, DecidableEq (L.frame s).Names] (rest : ∀ s, Known (L.Parameters s) (L.frame s).Names) (N : L.Spelling)
  {V : Type} (a : Ty H V) {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}

/-- **What a term of the checker becomes on the page**, as a tree. The sort of proofs becomes `a -> a`, every operation
for proofs becomes `^x. x` with all its arguments, and everything else stays. -/
def takenBack : Trees (ParameterTerms (CollectionSplices.extend (L.vocabulary fresh rest N))
    (movedFrame (L.included fresh rest N) B)) → Trees (ParameterTerms (CollectionSplices.extend cs) B) :=
  treeBack (new := L.operations fresh rest N) (.replacing fresh (a.arrow a)) (CommonABT.lower (identity B a))

theorem tree_standing (t : Trees (ParameterTerms (CollectionSplices.extend (L.vocabulary fresh rest N))
    (movedFrame (L.included fresh rest N) B))) :
    (termsBack (L.included fresh rest N) _ (L.standing fresh rest N a B)).tree t = L.takenBack fresh rest N a t :=
  termsBack_eq_treeBack _ _ (L.standing fresh rest N a B) (lower_identities fresh a (fun _ => rfl) B) t
end Page

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
