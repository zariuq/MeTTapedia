module

public import Mettapedia.GSLT.Termination.Controls

/-!
# Compiling and translating, at the termination observation

For a translation `F` of source languages, compilers `CA`, `CB` and a transport `G` of compiled
programs, the two routes from a source state are "compile, then transport" (`CA` then `G`) and
"translate, then compile" (`F` then `CB`).

* **Termination exactness composes** (`TerminationExact.comp`) and holds for equality
  (`terminationExact_eq`). The verdicts (may terminate, must terminate, diverges) are therefore
  invariants of every diagram of exact correspondences: any two routes agree
  (`routes_agree_weak`, `routes_agree_strong`).
* **With exact compilers and an exact transport, the square agrees at a pair exactly when the
  translation does** (`square_weak_iff`, `square_strong_iff`): agreement of the two routes is
  equivalent to the translation preserving and reflecting the verdict at that pair. A square that
  meets in a common compiled state forces this (`commuting_square_forces_exact`).
* **A growth map need not be exact**: the stage map of `Controls.Extension` loses normality
  (`extension_not_exact`). With exact compilers and an exact transport the two routes then
  disagree (`disagreeing_square`). Exactness of growth is a property of the realization
  (`Filtered`), not of its stage maps.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Termination.Coherence

open Mettapedia.GSLT
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)

universe uA uB uC uD

variable {A : GSLT.{uA}} {B : GSLT.{uB}} {T : GSLT.{uC}} {U : GSLT.{uD}}

theorem terminationExact_eq : TerminationExact (A := A) (B := A) Eq where
  weak := fun same => same ▸ Iff.rfl
  strong := fun same => same ▸ Iff.rfl

/-- **Exactness composes**, along the relational composition `Relation.Comp`. -/
theorem TerminationExact.comp {first : A.Term → B.Term → Prop} {second : B.Term → T.Term → Prop}
    (firstExact : TerminationExact first) (secondExact : TerminationExact second) :
    TerminationExact (Relation.Comp first second) where
  weak := fun ⟨_, here, there⟩ => (firstExact.weak here).trans (secondExact.weak there)
  strong := fun ⟨_, here, there⟩ => (firstExact.strong here).trans (secondExact.strong there)

/-- **Any two exact routes agree**, at may-termination. -/
theorem routes_agree_weak {route route' : A.Term → T.Term → Prop}
    (exact : TerminationExact route) (exact' : TerminationExact route') {a : A.Term} {t t' : T.Term}
    (here : route a t) (there : route' a t') :
    WeaklyNormalizing T t ↔ WeaklyNormalizing T t' :=
  (exact.weak here).symm.trans (exact'.weak there)

/-- **Any two exact routes agree**, at must-termination. -/
theorem routes_agree_strong {route route' : A.Term → T.Term → Prop}
    (exact : TerminationExact route) (exact' : TerminationExact route') {a : A.Term} {t t' : T.Term}
    (here : route a t) (there : route' a t') :
    StronglyNormalizing T t ↔ StronglyNormalizing T t' :=
  (exact.strong here).symm.trans (exact'.strong there)

section Square

/-! The state `b` below is the translation of `a`. The conclusions hold for any such `b`; the
translation enters only through the choice of the pair. -/

variable {compileA : A.Term → T.Term → Prop} {compileB : B.Term → U.Term → Prop}
  {transport : T.Term → U.Term → Prop}

/-- **The square agrees at may-termination exactly when the translation does**, given exact
compilers and an exact transport: `u` is reached by translating `a` to `b` and compiling, `u'` by
compiling `a` and transporting. -/
theorem square_weak_iff (exactA : TerminationExact compileA) (exactB : TerminationExact compileB)
    (exactTransport : TerminationExact transport) {a : A.Term} {b : B.Term} {t : T.Term}
    {u u' : U.Term} (compiledB : compileB b u) (compiledA : compileA a t)
    (transported : transport t u') :
    (WeaklyNormalizing U u ↔ WeaklyNormalizing U u') ↔
      (WeaklyNormalizing A a ↔ WeaklyNormalizing B b) := by
  rw [← exactB.weak compiledB, ← exactTransport.weak transported, ← exactA.weak compiledA]
  exact ⟨Iff.symm, Iff.symm⟩

/-- **The square agrees at must-termination exactly when the translation does.** -/
theorem square_strong_iff (exactA : TerminationExact compileA) (exactB : TerminationExact compileB)
    (exactTransport : TerminationExact transport) {a : A.Term} {b : B.Term} {t : T.Term}
    {u u' : U.Term} (compiledB : compileB b u) (compiledA : compileA a t)
    (transported : transport t u') :
    (StronglyNormalizing U u ↔ StronglyNormalizing U u') ↔
      (StronglyNormalizing A a ↔ StronglyNormalizing B b) := by
  rw [← exactB.strong compiledB, ← exactTransport.strong transported, ← exactA.strong compiledA]
  exact ⟨Iff.symm, Iff.symm⟩

/-- **A square that meets in a common compiled state forces the translation to be exact there.** -/
theorem commuting_square_forces_exact (exactA : TerminationExact compileA)
    (exactB : TerminationExact compileB) (exactTransport : TerminationExact transport)
    {a : A.Term} {b : B.Term} {t : T.Term} {u : U.Term}
    (compiledB : compileB b u) (compiledA : compileA a t) (transported : transport t u) :
    (WeaklyNormalizing A a ↔ WeaklyNormalizing B b) ∧
      (StronglyNormalizing A a ↔ StronglyNormalizing B b) :=
  ⟨(square_weak_iff exactA exactB exactTransport compiledB compiledA transported).mp Iff.rfl,
    (square_strong_iff exactA exactB exactTransport compiledB compiledA transported).mp Iff.rfl⟩

end Square

/-! ## A growth map breaks the square -/

section Growth

open Controls

/-- Stage zero and stage one of `Controls.Extension`. -/
abbrev before : GSLT := (Extension.growing.diagram.obj 0).theory

abbrev after : GSLT := (Extension.growing.diagram.obj 1).theory

theorem after_loops : after.Step () () := Nat.one_pos

/-- **The stage map of a growing language is not termination exact.** -/
theorem extension_not_exact : ¬ TerminationExact (A := before) (B := after) (fun a b => a = b) := by
  intro exact
  have weakBefore : WeaklyNormalizing before () :=
    weaklyNormalizing_of_isNormalForm Extension.stage_zero_normal
  obtain ⟨n, _, normal⟩ := (exact.weak (a := ()) (t := ()) rfl).mp weakBefore
  exact normal ⟨(), after_loops⟩

/-- A compiled target with a normal state and a looping one. -/
abbrev compiledTarget : GSLT := equalityGSLT Bool (fun b c => b = true ∧ c = true)

theorem compiledTarget_false_normal : compiledTarget.IsNormalForm false :=
  fun ⟨_, impossible, _⟩ => Bool.noConfusion impossible

theorem compiledTarget_true_not_weak : ¬ WeaklyNormalizing compiledTarget true := by
  rintro ⟨n, path, normal⟩
  have steps : Relation.ReflTransGen (fun b c : Bool => b = true ∧ c = true) true n :=
    reflTransGen_of_multiStep path
  have same : n = true := by
    clear path normal
    induction steps with
    | refl => rfl
    | tail _ step _ => exact step.2
  subst same
  exact normal ⟨true, rfl, rfl⟩

/-- Exact compilation of stage zero: its normal state to the normal compiled state. -/
theorem compileBefore_exact :
    TerminationExact (A := before) (B := compiledTarget) (fun _ c => c = false) where
  weak := by
    rintro a c rfl
    exact ⟨fun _ => weaklyNormalizing_of_isNormalForm compiledTarget_false_normal,
      fun _ => weaklyNormalizing_of_isNormalForm Extension.stage_zero_normal⟩
  strong := by
    rintro a c rfl
    exact ⟨fun _ => stronglyNormalizing_of_isNormalForm compiledTarget_false_normal,
      fun _ => stronglyNormalizing_of_isNormalForm Extension.stage_zero_normal⟩

/-- Exact compilation of stage one: its loop to the looping compiled state. -/
theorem compileAfter_exact :
    TerminationExact (A := after) (B := compiledTarget) (fun _ c => c = true) where
  weak := by
    rintro a c rfl
    constructor
    · rintro ⟨n, _, normal⟩
      exact absurd ⟨(), after_loops⟩ normal
    · intro weak
      exact absurd weak compiledTarget_true_not_weak
  strong := by
    rintro ⟨⟩ c rfl
    have afterDiverges : Diverges after () := ⟨fun _ => (), rfl, fun _ => after_loops⟩
    have targetDiverges : Diverges compiledTarget true := ⟨fun _ => true, rfl, fun _ => ⟨rfl, rfl⟩⟩
    constructor
    · intro normalizing
      exact absurd afterDiverges ((stronglyNormalizing_iff_not_diverges (S := after) ()).mp normalizing)
    · intro normalizing
      exact absurd targetDiverges
        ((stronglyNormalizing_iff_not_diverges (S := compiledTarget) true).mp normalizing)

/-- **Compile-then-transport and translate-then-compile disagree across a growth map**, although
both compilers and the transport (here equality) are termination exact. -/
theorem disagreeing_square :
    WeaklyNormalizing compiledTarget false ∧ ¬ WeaklyNormalizing compiledTarget true ∧
      TerminationExact (A := before) (B := compiledTarget) (fun _ c => c = false) ∧
      TerminationExact (A := after) (B := compiledTarget) (fun _ c => c = true) ∧
      TerminationExact (A := compiledTarget) (B := compiledTarget) Eq ∧
      ¬ TerminationExact (A := before) (B := after) (fun a b => a = b) :=
  ⟨weaklyNormalizing_of_isNormalForm compiledTarget_false_normal, compiledTarget_true_not_weak,
    compileBefore_exact, compileAfter_exact, terminationExact_eq, extension_not_exact⟩

end Growth

#print axioms TerminationExact.comp
#print axioms routes_agree_weak
#print axioms routes_agree_strong
#print axioms square_weak_iff
#print axioms square_strong_iff
#print axioms commuting_square_forces_exact
#print axioms extension_not_exact
#print axioms disagreeing_square

end Mettapedia.GSLT.Termination.Coherence
