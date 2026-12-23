module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ExchangeCase

/-!
# A conservative extension without finite separation

The equation `a (b (f x)) = f x` has a two-element model in which `b (a c) ≠ c`. Add a function `g` with
`g (f x) = x`. Read from left to right the two equations terminate and have no overlaps, and no new equation
between terms without `g` follows (`conservative`). Nevertheless `b (a c) = c` now holds in every finite model.

So a finite model of the original equations need not extend to the symbols of a presentation derived from
them, even if the presentation proves nothing new about the original symbols; and finite separation of two terms
depends on the presentation (`separation_lost`). In the example `finite_P_model_cannot_extend_to_E` of
`FiniteImages/SourceTransfer.lean` the added rules also imply a new equation between original terms, `f a = f b`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ExchangeCase

/-- The original one-place symbols. -/
inductive Sym where
  | a | b | f
  deriving DecidableEq

/-- Ground terms without `g`: a word is applied to `c`, the first symbol outermost. -/
abbrev Word := List Sym

/-- A structure for the original symbols. -/
structure Reduct where
  D : Type
  op : Sym → D → D
  c : D

def Reduct.eval (M : Reduct) : Word → M.D
  | [] => M.c
  | s :: w => M.op s (M.eval w)

/-- The original equation. -/
def Reduct.Law (M : Reduct) : Prop := ∀ x, M.op .a (M.op .b (M.op .f x)) = M.op .f x

/-- Forget `g`. -/
def ExchangeModel.reduct (M : ExchangeModel) : Reduct where
  D := M.D
  op | .a => M.a | .b => M.b | .f => M.f
  c := M.c

/-- Put a symbol in front of an irreducible word. -/
def push : Sym → Word → Word
  | .a, .b :: .f :: w => .f :: w
  | s, w => s :: w

def nf : Word → Word
  | [] => []
  | s :: w => push s (nf w)

theorem push_law (w : Word) : push .a (push .b (push .f w)) = push .f w := rfl

theorem Reduct.eval_push {M : Reduct} (h : M.Law) (s : Sym) (w : Word) :
    M.eval (push s w) = M.op s (M.eval w) := by
  unfold push
  split
  · exact (h _).symm
  · rfl

theorem Reduct.eval_nf {M : Reduct} (h : M.Law) : ∀ w, M.eval (nf w) = M.eval w
  | [] => rfl
  | s :: w => by rw [nf, M.eval_push h, eval_nf h w]; rfl

/-- The algebra of words, with `g` removing a leading `f`. -/
def words : ExchangeModel where
  D := Word
  a := push .a
  b := push .b
  f := push .f
  g | .f :: w => w | w => w
  c := []

theorem words_rules : words.SatisfiesRules := ⟨fun _ => rfl, push_law⟩

theorem words_op (s : Sym) (w : Word) : words.reduct.op s w = push s w := by cases s <;> rfl

theorem words_eval : ∀ w, words.reduct.eval w = nf w
  | [] => rfl
  | s :: w => (words_op s _).trans (congrArg (push s) (words_eval w))

/-- **The extension is conservative.** Terms without `g` are equal in all models of both equations exactly if
they are equal in all models of the first one. -/
theorem conservative (v w : Word) :
    (∀ M : ExchangeModel, M.SatisfiesRules → M.reduct.eval v = M.reduct.eval w) ↔
      ∀ M : Reduct, M.Law → M.eval v = M.eval w := by
  refine ⟨fun h M hM => ?_, fun h M hM => h M.reduct hM.2⟩
  have e := h words words_rules
  rw [words_eval, words_eval] at e
  rw [← M.eval_nf hM, e, M.eval_nf hM]

/-- `b (a c)` and `c` -/
def bac : Word := [.b, .a]

/-- **Finite separation is lost.** The two terms differ in a two-element model of the original equation; in the
extension they still differ in some model, but in no finite one. -/
theorem separation_lost :
    (∃ M : Reduct, M.Law ∧ M.D = Fin 2 ∧ M.eval bac ≠ M.eval []) ∧
      (∃ M : ExchangeModel, M.SatisfiesRules ∧ M.reduct.eval bac ≠ M.reduct.eval []) ∧
      ∀ M : ExchangeModel, Finite M.D → M.SatisfiesRules → M.reduct.eval bac = M.reduct.eval [] :=
  ⟨⟨adjacentWeakModel.reduct, adjacentWeakModel_rule2, rfl, adjacentWeakModel_obsBAC⟩,
    ⟨words, words_rules, by
      rw [words_eval, words_eval]
      change (nf bac : Word) ≠ nf []
      decide⟩,
    fun M _ h => exchange_finite_implies_ba_eq_id M h M.c⟩

/-- The two-element model has no extension: no choice of `g` satisfies the new equation. -/
theorem no_extension (g : Fin 2 → Fin 2) : ¬ ∀ x, g (adjacentWeakModel.f x) = x := fun h =>
  absurd ((h (0 : Fin 2)).symm.trans (h (1 : Fin 2))) (by decide)

#print axioms conservative
#print axioms separation_lost
#print axioms no_extension

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ExchangeCase
