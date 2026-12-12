module

public import Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts.ScopedFramesControls
public import Mettapedia.GSLT.Control.FramedCoherence

/-!
# The addressed step is coherent with permutations: controls

On scoped values, the addressed step under a frame set commutes with permutations as the framed
step does (`scopedFramed_permSame`): its address moves along the permutation, and its result is a
permutation.

* **A linear rule is coherent as written.** `Beta` repeats no metavariable, so a permuted redex
  contracts to a permutation of the contractum (`beta_coherent`), and FullLambda's step commutes
  with permutations (`fullLambda_permSame`).
* **A rule that repeats a metavariable is coherent modulo permutation.** `Comm` reads one channel
  twice; read up to permutation (`commModulo`, a `RootModulo` rule), it fires on a permuted bag
  (`rho_comm_permuted`), and on a cut whose part is listed in another order (`rho_cut_permuted`).
  The coherence theorem carries a cut from one order of a bag to another (`rho_cut_carried`).
* **A set repeating a member** commutes with permutations like any other set
  (`set_repeat_permuted`), and a step that consumes one of two copies is matched, at the
  deduplicated set, by keeping the member (`repeat_simulated_by_keep`).

Negative controls: a vector is never reordered (`vec_not_permuted`); `Comm` as written reads the
input first, so it is not coherent (`comm_not_coherent`); and a set's repetitions are no axiom of
the step: `{A, C}` and `{A, A, C}` present one set, `{A, C}` consumes `A`, and no step of
`{A, A, C}` reaches that set (`repeat_not_coherent`). Repetitions are therefore removed by the
canonical form, as a runtime that deduplicates its sets removes them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts.ScopedCoherence

open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (openBVar lc_at lc_at_list)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (Same canon)
open Mettapedia.GSLT.LanguageDef.Pattern (renameFVars)
open Mettapedia.GSLT.Control
open Mettapedia.GSLT.Corpus (fullLambda)
open Mettapedia.GSLT.Control.DeclaredFramesControls (beta comm chan redex comm_redex rho_cuts)
open Mettapedia.GSLT.Compilation.EvaluationScopedValues (scope)
open Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts.ScopedFramesControls (beta_equivariant setFrames turn)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Address Take)

/-! ## The addressed step -/

/-- **The addressed step commutes with permutations**: on the encoding of a presentation, a step at
an address is matched, on the encoding of any permutation of it, by a step to the encoding of a
permutation of its result. -/
theorem scopedFramed_permSame {F : FrameSet} {root : Pattern → Pattern → Prop}
    (shape : F.ShapeOnly) (frames : F.Equivariant) (generic : Equivariant root)
    (coherent : RootCoherent root) (keeps : KeepsClosed root)
    {p p' : Pattern} (same : PermSame p p') (closed : lc_at 0 p = true) {a : Address} {z : Tree}
    (step : ScopedFramed F root (scope p) a z) :
    ∃ q a' q', z = scope q ∧ ScopedFramed F root (scope p') a' (scope q') ∧ PermSame q q' := by
  obtain ⟨v, at', rfl⟩ := (scoped_framedAt_iff F root p a z).mp step
  obtain ⟨a', q', at'', sameQ⟩ := framedAt_permSame shape frames generic coherent keeps same closed at'
  exact ⟨v, a', q', rfl, scoped_of_framedAt F root at'', sameQ⟩

/-! ## A linear rule: `Beta` -/

/-- **`Beta` is coherent with permutations**: it repeats no metavariable. -/
theorem beta_coherent : RootCoherent beta := by
  rintro r r' u step ⟨b, a, rfl, rfl⟩
  cases step with
  | @apply _ _ i x y at' inner =>
      match i, at' with
      | 0, at' =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at at'
          subst at'
          cases inner with
          | @apply _ _ j x₁ y₁ at₁ inner₁ =>
              match j, at₁ with
              | 0, at₁ =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at at₁
                  subst at₁
                  cases inner₁ with
                  | @lambda _ _ b₂ inner₂ =>
                      exact ⟨openBVar 0 a b₂, ⟨b₂, a, by simp, rfl⟩, PermSame.of_step (inner₂.opening 0 a)⟩
              | j + 1, at₁ => simp at at₁
      | 1, at' =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at at'
          subst at'
          exact ⟨openBVar 0 y b, ⟨b, y, by simp, rfl⟩, permSame_openBVar_replacement (PermSame.of_step inner) b 0⟩
      | i + 2, at' => simp at at'

theorem beta_keepsClosed : KeepsClosed beta := by
  rintro r u closed ⟨b, a, rfl, rfl⟩
  simp only [lc_at, lc_at_list, Bool.and_true, Bool.and_eq_true] at closed
  exact Mettapedia.OSLF.MeTTaIL.Substitution.lc_at_openBVar_result closed.1 closed.2

/-- **FullLambda's step commutes with permutations.** -/
theorem fullLambda_permSame {p p' q : Pattern} (same : PermSame p p') (closed : lc_at 0 p = true) {a : Address}
    (step : FramedAt (FrameSet.declared fullLambda) beta p a q) :
    ∃ a' q', FramedAt (FrameSet.declared fullLambda) beta p' a' q' ∧ PermSame q q' :=
  framedAt_permSame (declared_shapeOnly _) (declared_equivariant _) beta_equivariant beta_coherent
    beta_keepsClosed same closed step

/-! ## A rule that repeats a metavariable: `Comm` modulo permutation -/

/-- `{ n?(x). p | n!(q) }`. -/
def commLhs (w : Pattern × Pattern × Pattern) : Pattern :=
  .collection .hashBag [.apply "PInput" [w.1, .lambda none w.2.1], .apply "POutput" [w.1, w.2.2]] none

/-- `{ p[@q/x] }`. -/
def commRhs (w : Pattern × Pattern × Pattern) : Pattern :=
  .collection .hashBag [openBVar 0 (.apply "NQuote" [w.2.2]) w.2.1] none

/-- **`Comm` modulo permutation**: the channel is read twice, and the two readings are compared up
to permutation, as a matcher that compares repeated metavariables by their canonical forms does. -/
abbrev commModulo : Pattern → Pattern → Prop := RootModulo commLhs commRhs

theorem commModulo_keepsClosed : KeepsClosed commModulo :=
  rootModulo_keepsClosed fun w closed => by
    simp only [commLhs, commRhs, lc_at, lc_at_list, Bool.and_true, Bool.and_eq_true] at closed ⊢
    exact Mettapedia.OSLF.MeTTaIL.Substitution.lc_at_openBVar_result closed.1.2 (by simpa [lc_at, lc_at_list] using closed.2.2)

theorem commModulo_equivariant : Equivariant commModulo :=
  rootModulo_equivariant fun a b w =>
    ⟨(renameFVars (swapName a b) w.1, renameFVars (swapName a b) w.2.1, renameFVars (swapName a b) w.2.2),
      by simp [commLhs, renameFVars],
      by simp [commRhs, renameFVars, renameFVars_openBVar]⟩

/-- The output on `@0`. -/
def output : Pattern := .apply "POutput" [chan, .apply "PZero" []]

/-- The input on `@0`. -/
def input : Pattern := .apply "PInput" [chan, .lambda none (.apply "PDrop" [.bvar 0])]

/-- The witness of `Comm` on `@0`. -/
def witness : Pattern × Pattern × Pattern := (chan, .apply "PDrop" [.bvar 0], .apply "PZero" [])

theorem commRhs_witness : commRhs witness = .collection .hashBag [.apply "PDrop" [chan]] none := by
  simp [commRhs, witness, chan, openBVar]

/-- **Positive control: `Comm` fires on a permuted bag**, the output listed first. -/
theorem rho_comm_permuted :
    Framed (FrameSet.declared rhoCalc) commModulo (.collection .hashBag [output, input] none)
      (.collection .hashBag [.apply "PDrop" [chan]] none) :=
  .root ⟨witness, PermSame.of_step (.permute rfl (List.Perm.swap _ _ _)), commRhs_witness.symm⟩

/-- **Positive control: a cut whose part is listed in another order.** The output and the input of
`{ q | @0!(0) | @0?(y). *y }` are the cut's part, in the order opposite to `Comm`'s. -/
theorem rho_cut_permuted (q : Pattern) :
    Framed (FrameSet.declared rhoCalc) commModulo (.collection .hashBag [q, output, input] none)
      (.collection .hashBag [.apply "PDrop" [chan], q] none) :=
  SortedFramed.group (codes := [.stay, .consume, .consume]) (y := .collection .hashBag [.apply "PDrop" [chan]] none)
    (rho_cuts _ _) (by decide) ⟨rfl, by decide, by decide, by decide⟩
    ⟨witness, PermSame.of_step (.permute rfl (List.Perm.swap _ _ _)), commRhs_witness.symm⟩

/-- **The coherence theorem carries a cut to another order of the bag**: from
`{ @0?(y). *y | @0!(0) | q }`, the cut consuming the first two steps to `{ *@0 | q }`; from the
bag listed as `{ q | @0!(0) | @0?(y). *y }`, some address steps to a permutation of it. -/
theorem rho_cut_carried (q : Pattern) (closed : lc_at 0 q = true) :
    ∃ a' q', FramedAt (FrameSet.declared rhoCalc) commModulo (.collection .hashBag [q, output, input] none) a' q' ∧
      PermSame (.collection .hashBag [.apply "PDrop" [chan], q] none) q' := by
  have step : FramedAt (FrameSet.declared rhoCalc) commModulo (.collection .hashBag [input, output, q] none)
      [.group [.consume, .consume, .stay]] (.collection .hashBag [.apply "PDrop" [chan], q] none) :=
    FramedAt.group (ct := .hashBag) (elems := [input, output, q]) (rest := none) (unit := some "PZero")
      (codes := [.consume, .consume, .stay]) (y := .collection .hashBag [.apply "PDrop" [chan]] none)
      (rho_cuts _ _) (by decide) ⟨rfl, by decide, by decide, by decide⟩ ⟨witness, .refl _, commRhs_witness.symm⟩
  have reordered : List.Perm [input, output, q] [q, output, input] :=
    (List.perm_append_comm (l₁ := [input, output]) (l₂ := [q])).trans (List.Perm.cons q (List.Perm.swap _ _ _))
  exact framedAt_permSame (declared_shapeOnly _) (declared_equivariant _) commModulo_equivariant
    (rootModulo_coherent _ _) commModulo_keepsClosed (PermSame.of_step (.permute rfl reordered))
    (by simp [lc_at, lc_at_list, input, output, chan, closed]) step

/-! ## Sets that repeat a member -/

/-- A constant. -/
def atom (label : String) : Pattern := .apply label []

theorem setFrames_shapeOnly : setFrames.ShapeOnly :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

theorem setFrames_equivariant : setFrames.Equivariant :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

theorem turn_coherent : RootCoherent turn := by
  rintro r r' u step ⟨rfl, rfl⟩
  cases step with
  | apply at' => simp at at'

theorem turn_keepsClosed : KeepsClosed turn := by
  rintro r u - ⟨-, rfl⟩
  rfl

theorem turn_equivariant : Equivariant turn := by
  rintro a b r r' ⟨rfl, rfl⟩
  exact ⟨by simp [renameFVars], by simp [renameFVars]⟩

/-- **Positive control: a set that repeats a member, permuted.** `{A, C, A}` turns its second `A`;
`{A, A, C}`, the same list of members in another order, matches the step. -/
theorem set_repeat_permuted :
    ∃ a' q', FramedAt setFrames turn (.collection .hashSet [atom "A", atom "A", atom "C"] none) a' q' ∧
      PermSame (.collection .hashSet [atom "A", atom "C", atom "B"] none) q' := by
  have step : FramedAt setFrames turn (.collection .hashSet [atom "A", atom "C", atom "A"] none) [.consume 2]
      (.collection .hashSet [atom "A", atom "C", atom "B"] none) :=
    FramedAt.consume (i := 2) rfl rfl (.root ⟨rfl, rfl⟩)
  exact framedAt_permSame setFrames_shapeOnly setFrames_equivariant turn_equivariant turn_coherent
    turn_keepsClosed (PermSame.of_step (.permute rfl (List.Perm.cons _ (List.Perm.swap _ _ _))))
    (by simp [lc_at, lc_at_list, atom]) step

/-- **Positive control: consuming one of two copies is keeping the member.** `{A, A, C}` turns one
`A` and keeps the other; at the deduplicated `{A, C}` the same set is reached by keeping `A`. -/
theorem repeat_simulated_by_keep :
    Framed setFrames turn (.collection .hashSet [atom "A", atom "A", atom "C"] none)
        (.collection .hashSet [atom "B", atom "A", atom "C"] none) ∧
      Framed setFrames turn (.collection .hashSet [atom "A", atom "C"] none)
        (.collection .hashSet [atom "B", atom "A", atom "C"] none) :=
  ⟨SortedFramed.element (i := 0) rfl rfl (.root ⟨rfl, rfl⟩), SortedFramed.keep (i := 0) rfl rfl (.root ⟨rfl, rfl⟩)⟩

/-! ## Negative controls -/

/-- **Negative control: a vector is never reordered.** -/
theorem vec_not_permuted :
    ¬ PermSame (.collection .vec [atom "A", atom "B"] none) (.collection .vec [atom "B", atom "A"] none) :=
  fun same => by
    have := same.toSame
    simp [Same, canon, atom, Mettapedia.OSLF.MeTTaIL.CanonicalBags.arrange] at this

/-- **Negative control: a selection that reads the order is not coherent.** `Comm` as written reads
the input first: the bag listed with the output first does not contract. -/
theorem comm_not_coherent : ¬ RootCoherent comm := by
  intro coherent
  obtain ⟨u', ⟨n, p, q, same, -⟩, -⟩ := coherent (PermStep.permute rfl (List.Perm.swap _ _ [])) comm_redex
  simp at same

theorem not_same_of_mem {elems : List Pattern} (member : atom "A" ∈ elems) :
    ¬ Same (.collection .hashSet elems none) (.collection .hashSet [atom "B", atom "C"] none) := fun same => by
  obtain ⟨others, equal, arranged⟩ := Mettapedia.OSLF.MeTTaIL.CanonicalBags.same_collection same
  simp only [Pattern.collection.injEq, true_and, and_true] at equal
  subst equal
  have inside : atom "A" ∈ Mettapedia.OSLF.MeTTaIL.CanonicalBags.arrange .hashSet (elems.map canon) := by
    rw [Mettapedia.OSLF.MeTTaIL.CanonicalBags.arrange_mem]
    exact List.mem_map.mpr ⟨atom "A", member, by simp [atom, canon]⟩
  rw [arranged, Mettapedia.OSLF.MeTTaIL.CanonicalBags.arrange_mem] at inside
  simp [atom, canon] at inside

/-- **Negative control: a set's repetitions are no axiom of the step.** `{A, C}` and `{A, A, C}`
present one set; `{A, C}` turns `A` to reach `{B, C}`; every step of `{A, A, C}` keeps an `A`, so
none reaches that set. -/
theorem repeat_not_coherent :
    Same (.collection .hashSet [atom "A", atom "C"] none) (.collection .hashSet [atom "A", atom "A", atom "C"] none) ∧
      Framed setFrames turn (.collection .hashSet [atom "A", atom "C"] none)
        (.collection .hashSet [atom "B", atom "C"] none) ∧
      ∀ q, Framed setFrames turn (.collection .hashSet [atom "A", atom "A", atom "C"] none) q →
        ¬ Same q (.collection .hashSet [atom "B", atom "C"] none) := by
  refine ⟨Mettapedia.OSLF.MeTTaIL.CanonicalBags.same_of_bagStep (.members (by simp)),
    SortedFramed.element (i := 0) rfl rfl (.root ⟨rfl, rfl⟩), fun q step => ?_⟩
  have turned : ∀ {x y : Pattern}, x ∈ [atom "A", atom "A", atom "C"] → Framed setFrames turn x y → y = atom "B" ∧ x = atom "A" := by
    intro x y member inner
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    all_goals
      obtain ⟨same, rfl⟩ := (framed_constant (F := setFrames) (root := turn)).mp inner
      first | exact ⟨rfl, rfl⟩ | simp at same
  cases step with
  | root rooted => obtain ⟨same, -⟩ := rooted; cases same
  | @element _ _ _ _ _ i x y frame at' inner =>
      obtain ⟨rfl, rfl⟩ := turned (List.mem_of_getElem? at') inner
      apply not_same_of_mem
      match i, at' with
      | 0, _ => simp
      | 1, _ => simp
      | 2, at' => simp [atom] at at'
      | i + 3, at' => simp at at'
  | @keep _ _ _ _ i x y frame at' inner =>
      exact not_same_of_mem (by simp)
  | group frame => cases frame

/-! ## Axiom audit -/

#print axioms scopedFramed_permSame
#print axioms beta_coherent
#print axioms fullLambda_permSame
#print axioms rho_comm_permuted
#print axioms rho_cut_permuted
#print axioms rho_cut_carried
#print axioms set_repeat_permuted
#print axioms repeat_simulated_by_keep
#print axioms vec_not_permuted
#print axioms comm_not_coherent
#print axioms repeat_not_coherent

end Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts.ScopedCoherence
