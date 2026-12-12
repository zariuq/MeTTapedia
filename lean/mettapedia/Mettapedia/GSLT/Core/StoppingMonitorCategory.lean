module

public import Mettapedia.GSLT.Core.StoppingMonitor
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.CategoryTheory.Types.Basic

/-! # Observation alphabets and change of alphabet

A morphism maps letters and observer states, commutes with transitions,
and preserves and reflects acceptance. Precomposing the reading of letters
gives a Cartesian lift along every alphabet function. The fibration here
is specifically for deterministic monitors of finite observed words.
-/


@[expose] public section

namespace Mettapedia.GSLT.StoppingMonitor

open CategoryTheory

universe u v

set_option linter.checkUnivs false in
structure Monitor where
  Letter : Type u
  State : Type v
  machine : DFA Letter State

namespace Monitor

@[ext] structure Hom (M N : Monitor.{u,v}) where
  letters : M.Letter → N.Letter
  states : M.State → N.State
  initial : states M.machine.start = N.machine.start
  step (s a) : states (M.machine.step s a) = N.machine.step (states s) (letters a)
  verdict (s) : s ∈ M.machine.accept ↔ states s ∈ N.machine.accept

def Hom.identity (M : Monitor) : Hom M M where
  letters := id
  states := id
  initial := rfl
  step _ _ := rfl
  verdict _ := Iff.rfl

def Hom.then {M N P : Monitor} (f : Hom M N) (g : Hom N P) : Hom M P where
  letters := g.letters ∘ f.letters
  states := g.states ∘ f.states
  initial := (congrArg g.states f.initial).trans g.initial
  step s a := (congrArg g.states (f.step s a)).trans (g.step _ _)
  verdict s := (f.verdict s).trans (g.verdict _)

instance : Category Monitor.{u,v} where
  Hom := Hom
  id := Hom.identity
  comp := Hom.then

def alphabet : Monitor.{u,v} ⥤ Type u where
  obj M := M.Letter
  map f := TypeCat.ofHom f.letters

def reindex (M : Monitor.{u,v}) (B : Type u) (f : B → M.Letter) : Monitor.{u,v} :=
  ⟨B, M.State, M.machine.comap f⟩

def cartesianMap (M : Monitor.{u,v}) {B : Type u} (f : B → M.Letter) : reindex M B f ⟶ M where
  letters := f
  states := id
  initial := rfl
  step _ _ := rfl
  verdict _ := Iff.rfl

theorem over_cartesian (M : Monitor.{u,v}) {B : Type u} (f : B ⟶ M.Letter) :
    alphabet.IsStronglyCartesian f (cartesianMap M f) where
  toIsHomLift := by exact IsHomLift.map (p := alphabet) (cartesianMap M f)
  universal_property' := by
    intro X g h lifted
    have lettersEq := @IsHomLift.eq_of_isHomLift _ _ _ _ alphabet X M (g ≫ f) h lifted
    have point (a : X.Letter) : f (g a) = h.letters a := types_congr_hom lettersEq a
    let k : X ⟶ reindex M B f :=
      { letters := g, states := h.states, initial := h.initial, verdict := h.verdict,
        step := fun s a => by
          change h.states (X.machine.step s a) = M.machine.step (h.states s) (f (g a))
          rw [point, h.step] }
    have over_g : alphabet.IsHomLift g k := IsHomLift.map (p := alphabet) k
    refine ⟨k, ⟨over_g, ?_⟩, ?_⟩
    · apply Hom.ext
      · exact funext point
      · rfl
    · intro k' conditions
      apply Hom.ext
      · have hg := @IsHomLift.eq_of_isHomLift _ _ _ _ alphabet X (reindex M B f) g k' conditions.1
        exact funext fun a => (types_congr_hom hg a).symm
      · exact congrArg (fun u : Hom X M => u.states) conditions.2

instance alphabet_isFibered : (alphabet.{u,v}).IsFibered :=
  Functor.IsFibered.of_exists_isStronglyCartesian fun M B f => ⟨reindex M B f, cartesianMap M f, over_cartesian M f⟩

theorem Hom.eval_natural {M N : Monitor} (f : Hom M N) (s : M.State) (word : List M.Letter) :
    f.states (M.machine.evalFrom s word) = N.machine.evalFrom (f.states s) (word.map f.letters) := by
  induction word generalizing s with
  | nil => rfl
  | cons a rest ih => simp only [DFA.evalFrom_cons, List.map_cons, ih, f.step]

theorem Hom.accepts_iff {M N : Monitor} (f : Hom M N) (word : List M.Letter) :
    word ∈ M.machine.accepts ↔ word.map f.letters ∈ N.machine.accepts := by
  change M.machine.evalFrom M.machine.start word ∈ M.machine.accept ↔ N.machine.evalFrom N.machine.start _ ∈ N.machine.accept
  rw [f.verdict, f.eval_natural, f.initial]

/-- If a goal is observed only through a coarser alphabet, its accepted
words cannot distinguish fine histories with the same observed word. -/
theorem reindex_cannot_distinguish (M : Monitor.{u,v}) {B : Type u} (f : B → M.Letter)
    {xs ys : List B} (same : xs.map f = ys.map f) :
    xs ∈ (reindex M B f).machine.accepts ↔ ys ∈ (reindex M B f).machine.accepts := by
  change xs ∈ (M.machine.comap f).accepts ↔ ys ∈ (M.machine.comap f).accepts
  simp only [DFA.accepts_comap]
  change xs.map f ∈ M.machine.accepts ↔ ys.map f ∈ M.machine.accepts
  rw [same]

end Monitor
end Mettapedia.GSLT.StoppingMonitor
