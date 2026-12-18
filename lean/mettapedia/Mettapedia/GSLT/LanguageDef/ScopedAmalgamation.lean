module

public import Mettapedia.GraphTheory.Representation.SourceComparison
public import Mettapedia.OSLF.Syntax.BindingOperationPresheaf
public import Mettapedia.GSLT.LanguageDef.ModuleAlgebra.SemanticGluing

/-!
# Amalgamating open program readings

Each source can have its own equations and therefore its own category
of substitutions. A binding-clone homomorphism supplies the schema map.
The source record consists of a typed open term; a reference may supply
a further environment in the receiving theory. Interpretation after
amalgamation respects that environment and arbitrary binder lists.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ScopedAmalgamation

open _root_.CategoryTheory Mettapedia.OSLF.Binding
open IntrinsicScopedConditionalPresheaf BindingOperationPresheaf
open Mettapedia.GraphTheory.Representation.SourceAmalgamation

variable {S : Signature} {I : Type} {A : I → BindingCloneAlgebra.Algebra.{0} S}
  {B : BindingCloneAlgebra.Algebra.{0} S}
  (h : ∀ i, FreeBindingClone.Hom (A i) B) (s : S.Srt)

abbrev vocab (i : I) := (h i).toCloneTranslation.contextFunctor.op

abbrev terms (A : I → BindingCloneAlgebra.Algebra.{0} S) (s : S.Srt) (i : I) :=
  semanticPrograms (A i) s

def readings (i : I) : terms A s i ⟶ vocab h i ⋙ semanticPrograms B s :=
  mapPrograms (h i) s

abbrev same := kernel (readings h s)

theorem lossless_iff :
    Separated (same h s) ↔ ∀ i (Γ : Base (A i)),
      Function.Injective (fun t : (semanticPrograms (A i) s).obj Γ => (h i).raw.map t) :=
  kernel_separated_iff (readings h s)

variable {s} (L : Links (vocab h) (terms A s))

def interpretation (ok : Compatible L (readings h s)) : amalgam L ⟶ semanticPrograms B s :=
  extend _ _ ok

def put (i : I) (Γ : Base (A i)) (t : (terms A s i).obj Γ) :=
  (includeSource L i).app Γ t

theorem interpret_put (ok : Compatible L (readings h s)) (i : I) (Γ : Base (A i))
    (t : (terms A s i).obj Γ) :
    (interpretation h L ok).app _ (put h L i Γ t) = (h i).raw.map t := by
  change (semanticPrograms B s).map (𝟙 ((vocab h i).obj Γ))
    ((h i).raw.map t) = (h i).raw.map t
  exact ConcreteCategory.congr_hom ((semanticPrograms B s).map_id ((vocab h i).obj Γ))
    ((h i).raw.map t)

/-- Receiving substitutions need not be translations of any substitution
in the source. In particular a later consumer can supply a new argument. -/
theorem interpret_operator (ok : Compatible L (readings h s)) (i : I)
    (Γ : Base (A i)) (op : S.Op s)
    (args : (arguments (A i) (S.arity op)).obj Γ)
    {Δ : Base B} (σ : (vocab h i).obj Γ ⟶ Δ) :
    (interpretation h L ok).app Δ ((amalgam L).map σ
      (put h L i Γ (((operation (A i) op).app Γ) args))) =
      (operation B op).app Δ
        ((arguments B (S.arity op)).map σ
          ((mapArguments (h i) (S.arity op)).app Γ args)) := by
  let t := (operation (A i) op).app Γ args
  have move : (interpretation h L ok).app Δ ((amalgam L).map σ (put h L i Γ t)) =
      (semanticPrograms B s).map σ ((interpretation h L ok).app _ (put h L i Γ t)) :=
    ConcreteCategory.congr_hom ((interpretation h L ok).naturality σ) (put h L i Γ t)
  rw [move, interpret_put]
  have e : (h i).raw.map t = (operation B op).app ((vocab h i).obj Γ)
      ((mapArguments (h i) (S.arity op)).app Γ args) :=
    operation_map (h i) op Γ args
  rw [e]
  exact (ConcreteCategory.congr_hom ((operation B op).naturality σ)
    ((mapArguments (h i) (S.arity op)).app Γ args)).symm

/-- One-source substitutions remain *the same record* in the combined
presentation; they are not extra evidence for the resulting term. -/
theorem substitute_put (i : I) {Γ Δ : Base (A i)} (σ : Γ ⟶ Δ)
    (t : (terms A s i).obj Γ) :
    put h L i Δ ((terms A s i).map σ t) =
      (amalgam L).map ((vocab h i).map σ) (put h L i Γ t) :=
  ConcreteCategory.congr_hom ((includeSource L i).naturality σ) t

section Equations

open ModuleAlgebra
open ModuleAlgebra.SemanticGluing

variable {M : List (MetaArity S)} {Origin Label Body : Type}
  [DecidableEq Origin] [DecidableEq Label] [DecidableEq Body]
  (schema : Body → EqAxiom S M)
  (p : I → Presentation Origin Label Body) {q : Presentation Origin Label Body}
  (contained : ∀ i, (p i).val ⊆ q.val)

noncomputable def migration (i : I) :=
  quotientInclusion schema (contained i)

/-- Merging by equality in the receiving theory preserves and reflects
all open-term distinctions precisely for conservative inclusions on that
sort. This does not demand conservativity in order to store the originals. -/
theorem reflection_iff (sort : S.Srt) :
    Separated (same (A := fun i =>
      (FreeBindingEquationModel.presented (equations schema (p i))).algebra)
      (migration schema p contained) sort) ↔
    ∀ i (Γ : Base (FreeBindingEquationModel.presented (equations schema (p i))).algebra)
      (x y : TermQ (equations schema (p i)) Γ.unop.context sort),
      (migration schema p contained i).raw.map x =
        (migration schema p contained i).raw.map y → x = y := by
  exact (lossless_iff _ _).trans ⟨fun inj i Γ _ _ e => inj i Γ e, fun f i Γ _ _ => f i Γ _ _⟩

end Equations

end Mettapedia.GSLT.LanguageDef.ScopedAmalgamation
