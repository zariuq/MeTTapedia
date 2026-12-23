module

public import Mettapedia.Languages.Lean.Spec.Versions.MajorFamily
public import Mettapedia.Languages.Lean.Spec.Versions.RevisionConversion

/-!
# Looking at a recursor's major premise

The declaration language, the available equations and the strategy for
looking at a proof are separate choices. In particular two releases
with identical old recursor signatures can ask for different head
reductions. This module describes those requests. A request still needs
the typed conversion steps and an admitted equation to yield evidence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean Recursors Revision
open _root_.Lean (Name)

inductive Release where
  | v436 | v437 | v438
  deriving DecidableEq, Repr

namespace Release

def revision : Release → Revision
  | .v436 | .v437 => .v436
  | .v438 => .v438

/-- Can the evaluator ask for the weak head of an ordinary recursor's
major premise? A visible constructor needs no such request. -/
def demand : Release → VLevel → Bool
  | .v436, _ => true
  | .v437, l | .v438, l => !decide (l ≈ .zero)

/-- Computation of a ground number or Boolean can forget level
arguments. Its demand must then be valid at every instantiation. -/
def erasedDemand : Release → VLevel → Bool
  | .v436, _ => true
  | .v437, l | .v438, l => levelNeverZero l

theorem concrete_demand {v : Release} (later : v ≠ .v436) (l : VLevel) :
    v.demand l = true ↔ ¬ l ≈ .zero := by
  cases v <;> simp_all [demand]

theorem erased_sound (v : Release) {l : VLevel} (accepted : v.erasedDemand l = true)
    (levels : List VLevel) : v.demand (l.inst levels) = true := by
  by_cases old : v = .v436
  · subst v; rfl
  have data : l.IsNeverZero := by
    apply (levelNeverZero_iff l).mp
    cases v <;> simp_all [erasedDemand]
  apply (concrete_demand old _).mpr
  intro zero
  have wrong := VLevel.equiv_def.mp zero []
  rw [VLevel.eval_inst] at wrong
  exact data _ wrong

private theorem zero_assignment (l : VLevel) (size : Nat) :
    l.eval (List.replicate size 0) = l.eval [] := by
  induction l with
  | zero => rfl
  | param i =>
    simp only [VLevel.eval,List.getD_eq_getElem?_getD,List.getElem?_replicate,List.getElem?_nil]
    split <;> rfl
  | succ x ih => simp only [VLevel.eval,ih]
  | max _ _ left right | imax _ _ left right => simp only [VLevel.eval,left,right]

/-- The permission for a machine with erased levels is the most
permissive uniform one. If it is false, there is a blocking instance
of every arity, obtained by substituting zero for each parameter. -/
theorem erased_exact (v : Release) (l : VLevel) (arity : Nat) :
    v.erasedDemand l = true ↔
      ∀ us : List VLevel, us.length = arity → v.demand (l.inst us) = true := by
  refine ⟨fun h us _ => erased_sound v h us,fun all => ?_⟩
  by_cases old : v = .v436
  · subst v; rfl
  have demanded := all (List.replicate arity .zero) (List.length_replicate ..)
  have no := (concrete_demand old _).mp demanded
  have positive : levelNeverZero l = true := by
    cases checked : levelNeverZero l with
    | true => rfl
    | false =>
      apply (no _).elim
      apply VLevel.equiv_def.mpr
      intro ρ
      rw [VLevel.eval_inst,List.map_replicate]
      change l.eval (List.replicate arity 0) = 0
      rw [zero_assignment,eval_nil_of_levelNeverZero_false checked]
  cases v <;> simp_all [erasedDemand]

/-- Comparing the *uninstantiated* level with zero is insufficient.
An open sort can become a proposition when the definition is used. -/
theorem parameter_changes (v : Release) (later : v ≠ .v436) :
    v.demand (.param 0) = true ∧ v.erasedDemand (.param 0) = false ∧
    v.demand ((VLevel.param 0).inst [.zero]) = false := by
  have data : ¬ (VLevel.param 0) ≈ .zero := fun e => by
    have := VLevel.equiv_def.mp e [1]
    cases this
  refine ⟨(concrete_demand later _).mpr data,?_,?_⟩
  · cases v <;> first | rfl | contradiction
  · apply Bool.eq_false_iff.mpr
    intro yes
    exact (concrete_demand later _).mp yes (by rfl)

/-- Once a block is checked, an extra universe slot is exactly the
permission to eliminate into any sort. The comparison uses the block,
even when the major belongs to an older container. -/
theorem motive_arity (d : InductDecl) (p : Policy) :
    decide (d.uvars < p.arity d) = p.large := by
  unfold Policy.arity
  cases p.large <;> simp

/-- Permission to try constructor reconstruction during elimination.
The ordinary structure and projection checks remain separate. -/
def record (v : Release) (d : InductDecl) (p : Policy) (l : VLevel) (major : Features) : Bool :=
  major.eta && match v with
    | .v436 => !decide (l ≈ .zero)
    | .v437 => decide (d.uvars < p.arity d)
    | .v438 => major.large

theorem record_middle (d : InductDecl) (p : Policy) (l : VLevel) (f : Features) :
    record .v437 d p l f = true ↔ f.eta = true ∧ p.large = true := by
  rw [record,motive_arity,Bool.and_eq_true]

theorem record_proposition (d : InductDecl) (p : Policy) (l : VLevel)
    (prop : l ≈ .zero) (f : Features) :
    record .v436 d p l f = false := by simp [record,prop]

/-- These two rules apply outside ordinary inductive elimination. -/
def partialConstructor : Release → Bool
  | .v436 => false
  | .v437 | .v438 => true

def uniqueFunction : Release → Bool
  | .v436 | .v437 => false
  | .v438 => true

theorem three_observations (r s : Release) :
    r = s ↔ r.partialConstructor = s.partialConstructor ∧
      r.uniqueFunction = s.uniqueFunction := by
  cases r <;> cases s <;> decide

/-- A quotient eliminator can demand its class even when the class
itself is a proof. In 4.38 a class always lives in a nonzero sort. -/
theorem quotient_proof_changes :
    (Release.v436.revision.quotSort .zero ≈ .zero) ∧
    (Release.v437.revision.quotSort .zero ≈ .zero) ∧
    ¬ Release.v438.revision.quotSort .zero ≈ .zero := by
  exact ⟨by rfl,by rfl,fun h => Revision.quotSort_never_prop _ [] (VLevel.equiv_def.mp h [])⟩

/-- The permission used by a particular equation is that of the head
read off the generated major domain. The index of the motive alone
does not identify the responsible declaration. -/
def usable (t : Theory) (d : InductDecl) (p : Policy) (j : Nat) : Bool :=
  p.computes &&
    (inspectMajor ((p.prefixTel d).length + (d.indicesOf j).length)
      (p.signature d j)).any (t.allow Features.large)

theorem usable_iff (t : Theory) (d : InductDecl) (p : Policy) (j : Nat) :
    usable t d p j = true ↔ p.computes = true ∧ t.allow Features.large (majorName d j) = true := by
  rw [usable,selected_major,Bool.and_eq_true]
  rfl

theorem equation_of_usable {t : Theory} {d : InductDecl} {p : Policy} {j : Nat}
    (modern : t.revision = .v438) (active : usable t d p j = true)
    {df : Equation} (entry : t.registered (.recursor (majorName d j)) df) :
    t.equations df :=
  ⟨_,entry,modern,((usable_iff ..).mp active).2⟩

/-- No numeric observation of a newer proof major can force a
constructor which a typed request would have to leave alone. -/
theorem no_erased_proof {v : Release} (later : v ≠ .v436)
    {d : InductDecl} {levels : List VLevel} (prop : d.resultLevel.inst levels ≈ .zero) :
    v.erasedDemand d.resultLevel = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  exact (concrete_demand later _).mp (erased_sound v yes levels) prop

end Release
end Mettapedia.Languages.Lean.Spec
