module

public import Mettapedia.Logic.Relation.DeclaredConversion
public import Mettapedia.GSLT.Control.EvaluationStrategyNeed
public import Mettapedia.GSLT.Compilation.EvaluationComparison
public import Mettapedia.GSLT.Dedukti.Rewriting

/-!
# Declared conversions already in the tree are instances of one notion

Three conversions that were defined separately are the conversion a program declares
(`Logic.Relation.DeclaredConversion.Conversion`), each for its own frames and laws:

* **A presentation's root contraction** (`Declaration.compatible_iff_contextual`): the unrestricted
  step `Declaration.Compatible` is the declared step for the constructor slots of a term structure.
* **An authored theory** (`EvaluationComparison.Theory.conv_iff_conversion`): the congruence of the
  reference steps of its rewrites, the instances of its equations and the rewrites that ask a table
  is the conversion of these three laws, for the frames of a constructor's argument and of a binder.
  A table is read from the atoms of the space, as the unfolding of a defined name reads its
  definition. Megalodon's conversion module is such a theory.
* **Dedukti's conversion** (`Dedukti.conv_iff_conversion`): the equivalence of its steps is the
  conversion of β, of the unfolding of definitions and of the installed rewrite rules, for the
  frames of a term context.
-/

set_option autoImplicit false

@[expose] public section

open Mettapedia.Logic.Relation.DeclaredConversion

/-! ## A presentation's root contraction -/

namespace Mettapedia.GSLT.Control.Declaration

variable {V : TermView}

/-- The constructor slots of a term structure, as frames. -/
abbrev slotFrames (V : TermView) : Frames V.Term :=
  ⟨Slot V, Slot.plug⟩

/-- **The unrestricted step is the declared step** of the constructor slots. -/
theorem compatible_iff_contextual {contract : V.Term → V.Term → Prop} {a b : V.Term} :
    Compatible contract a b ↔ Contextual (slotFrames V) contract a b := by
  constructor
  · intro moves
    induction moves with
    | root contracts => exact .law contracts
    | @argument c args q x y at' _ ih =>
        have bound := (List.getElem?_eq_some_iff.mp at').1
        have before : V.build c args = Slot.plug ⟨c, 0, args.take q, args.drop (q + 1)⟩ x := by
          unfold Slot.plug
          rw [take_get_drop_of at']
        have after : V.build c (args.set q y) = Slot.plug ⟨c, 0, args.take q, args.drop (q + 1)⟩ y := by
          unfold Slot.plug
          rw [set_take_drop bound]
        rw [before, after]
        exact .frame (F := slotFrames V) ⟨c, 0, args.take q, args.drop (q + 1)⟩ ih
  · intro moves
    induction moves with
    | law contracts => exact .root contracts
    | @frame f x y _ ih =>
        have moved := Compatible.argument (c := f.con) (hole_argument f x) ih
        have hole : (f.before ++ x :: f.after).set f.before.length y = f.before ++ y :: f.after := set_hole f x y
        rw [hole] at moved
        exact moved

/-- The conversion of a presentation's root contraction is the equivalence of its unrestricted step. -/
theorem conversion_iff_compatible {contract : V.Term → V.Term → Prop} {a b : V.Term} :
    Conversion (slotFrames V) contract a b ↔ Relation.EqvGen (Compatible contract) a b :=
  ⟨fun converts => Relation.EqvGen.mono (r := Contextual (slotFrames V) contract) (p := Compatible contract)
      (fun _ _ moves => compatible_iff_contextual.mpr moves) _ _ converts,
    fun converts => Relation.EqvGen.mono (r := Compatible contract) (p := Contextual (slotFrames V) contract)
      (fun _ _ moves => compatible_iff_contextual.mp moves) _ _ converts⟩

end Mettapedia.GSLT.Control.Declaration

/-! ## An authored theory -/

namespace Mettapedia.GSLT.Compilation.EvaluationComparison

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep

/-- The frames of an authored term: an argument of a constructor, or the body of a binder. -/
inductive PatternFrame where
  | argument (c : String) (before after : List Pattern)
  | body (x : Option String)

/-- Filling a frame of an authored term. -/
def PatternFrame.plug : PatternFrame → Pattern → Pattern
  | .argument c before after, t => .apply c (before ++ t :: after)
  | .body x, t => .lambda x t

/-- The frames of authored terms. -/
abbrev patternFrames : Frames Pattern :=
  ⟨PatternFrame, PatternFrame.plug⟩

namespace Theory

variable (S : Theory)

/-- **The laws an authored theory declares**: a reference step at supplied inputs of a rewrite of the
theory that computes, an instance of an equation, and a rewrite that asks a table of the space. -/
def Law (t u : Pattern) : Prop :=
  (∃ w, Fixed.StepValid Engine.RelationEnv.empty S.program.presentation t w u) ∨
  (∃ (e : Equation) (b : Bindings), e ∈ S.extension.equations ∧ independent e = true ∧
    t = instantiate b e.right ∧ u = instantiate b e.left) ∨
  (∃ (r : RewriteRule) (c relation : String) (i : ℕ) (key : List Pattern), r ∈ S.extension.rewrites ∧
    table? r = some (c, relation) ∧ (i, key ++ [u]) ∈ S.atoms relation ∧ t = .apply c key)

/-- **An authored theory's conversion is the conversion of its declared laws.** -/
theorem conv_iff_conversion {t u : Pattern} : S.Conv t u ↔ Conversion patternFrames S.Law t u := by
  constructor
  · rintro ⟨n, within⟩
    induction within with
    | refl t => exact .refl t
    | symm _ ih => exact .symm _ _ ih
    | trans _ _ first second => exact .trans _ _ _ first second
    | more _ _ ih => exact ih
    | rewrite step => exact .rel _ _ (.law (.inl ⟨_, step⟩))
    | equation b member free => exact .rel _ _ (.law (.inr (.inl ⟨_, b, member, free, rfl, rfl⟩)))
    | table member asks atom => exact .rel _ _ (.law (.inr (.inr ⟨_, _, _, _, _, member, asks, atom, rfl⟩)))
    | argument before after _ ih =>
        exact conversion_congruent S.Law (F := patternFrames) (.argument _ before after) ih
    | body x _ ih => exact conversion_congruent S.Law (F := patternFrames) (.body x) ih
  · refine conversion_least (R := S.Conv) ⟨fun t => ⟨0, .refl t⟩, fun ⟨n, h⟩ => ⟨n, .symm h⟩,
      fun ⟨m, h⟩ ⟨n, k⟩ => ⟨m + n, .trans h k⟩⟩ ?_ ?_
    · intro f a b ⟨n, within⟩
      cases f with
      | argument c before after => exact ⟨n, .argument before after within⟩
      | body x => exact ⟨n, .body x within⟩
    · rintro a b (⟨w, step⟩ | ⟨e, b, member, free, rfl, rfl⟩ | ⟨r, c, relation, i, key, member, asks, atom, rfl⟩)
      · exact ⟨1, .rewrite step⟩
      · exact ⟨1, .equation b member free⟩
      · exact ⟨1, .table member asks atom⟩

/-- **What the derived comparison accepts is in the declared conversion**, for every theory. -/
theorem accepted_conversion {a b : Pattern} (yes : S.language.Decides a b true) :
    Conversion patternFrames S.Law a b :=
  (S.conv_iff_conversion).mp (S.accepted yes)

end Theory

end Mettapedia.GSLT.Compilation.EvaluationComparison

/-! ## Dedukti -/

namespace Mettapedia.GSLT.Dedukti

open Mettapedia.GSLT.LanguageDef.LF (Term)
open Mettapedia.GSLT.LanguageDef.LFContextualBetaEta (Context)

/-- The frames of a λΠ term: its contexts. -/
abbrev contextFrames : Frames Term :=
  ⟨Context, Context.plug⟩

/-- **Dedukti's step is the declared step** of β, unfolding and installed rules. -/
theorem step_iff_contextual {theory : Theory} {a b : Term} :
    Step theory a b ↔ Contextual contextFrames (RootStep theory) a b := by
  constructor
  · intro moves
    cases moves with
    | inContext context root => exact .frame (F := contextFrames) context (.law root)
  · intro moves
    induction moves with
    | law root => exact Step.root root
    | frame context _ ih => exact Step.plug context ih

/-- **Dedukti's conversion is the declared conversion** of its root laws. -/
theorem conv_iff_conversion {theory : Theory} {a b : Term} :
    Conv theory a b ↔ Conversion contextFrames (RootStep theory) a b :=
  ⟨fun converts => Relation.EqvGen.mono (r := Step theory) (p := Contextual contextFrames (RootStep theory))
      (fun _ _ moves => step_iff_contextual.mp moves) _ _ converts,
    fun converts => Relation.EqvGen.mono (r := Contextual contextFrames (RootStep theory)) (p := Step theory)
      (fun _ _ moves => step_iff_contextual.mpr moves) _ _ converts⟩

end Mettapedia.GSLT.Dedukti

/-! ## Axiom audit -/

#print axioms Mettapedia.GSLT.Control.Declaration.compatible_iff_contextual
#print axioms Mettapedia.GSLT.Control.Declaration.conversion_iff_compatible
#print axioms Mettapedia.GSLT.Compilation.EvaluationComparison.Theory.conv_iff_conversion
#print axioms Mettapedia.GSLT.Compilation.EvaluationComparison.Theory.accepted_conversion
#print axioms Mettapedia.GSLT.Dedukti.step_iff_contextual
#print axioms Mettapedia.GSLT.Dedukti.conv_iff_conversion
