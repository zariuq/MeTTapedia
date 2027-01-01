module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingExamples
public import Mettapedia.Languages.Lean.Spec.NestedSpellingProjection
import all Init.Meta.Defs
import all Init.Data.Repr

/-!
# Controls at the discovery and publication boundaries

The typed controls start at the empty environment. Their List and Nat
declarations supply the rules used to check the generated auxiliary
block and its restored interface. No equations are supplied as axioms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling.Examples

open Block

def earlier : Profile := ⟨.v436,.object⟩
def current : Profile := ⟨.v438,.object⟩
def archive : Profile := ⟨.v438,.archive⟩

def dimensions (p : Profile) :=
  variants.mapM (fun (l,r) => counts p l r)

def expected (copies : List Nat) : List (Nat × Nat × Nat) :=
  copies.map fun n => (n,1 + n,1 + 2 * n)

set_option maxHeartbeats 6000000

theorem earlier_dimensions :
    dimensions earlier = some (expected [1,1,1,1,2,1,1,2,2,2,2,2]) := by decide +kernel

theorem both_earlier :
    dimensions ⟨Release.v436.revision,.object⟩ = dimensions earlier ∧
    dimensions ⟨Release.v437.revision,.object⟩ = some (expected [1,1,1,1,2,1,1,2,2,2,2,2]) :=
  ⟨rfl,earlier_dimensions⟩

theorem current_dimensions :
    dimensions ⟨Release.v438.revision,.object⟩ =
      some (expected [1,2,2,2,2,2,2,2,2,4,2,2]) := by decide +kernel

theorem archive_dimensions :
    dimensions archive = some (expected [1,2,2,2,2,2,2,1,2,4,2,2]) := by decide +kernel

theorem archived_annotations (v : Revision) :
    counts ⟨v,.archive⟩ (.tagged `x) (.tagged `y) = some (1,2,3) ∧
    counts ⟨v,.archive⟩ (.tagged `x) .bare = some (2,3,5) := by
  cases v <;> decide +kernel

/-- Neither edition has a total answer depending on the unlabelled
declaration alone. The let flag alone already separates two sources. -/
theorem erasure_insufficient (v : Revision) (m : Medium) :
    ¬ ∃ count : InductDecl → Option (Nat × Nat × Nat), ∀ a b,
      count (source a b) = counts ⟨v,m⟩ a b := by
  rintro ⟨count,all⟩
  have first := all (.letE `x false) (.letE `x false)
  have different := all (.letE `x false) (.letE `x true)
  have same := first.symm.trans different
  have ne : counts ⟨v,m⟩ (.letE `x false) (.letE `x false) ≠
      counts ⟨v,m⟩ (.letE `x false) (.letE `x true) := by
    cases v <;> cases m <;> decide +kernel
  exact ne same

private def failed {α : Type} (x : Except Error α) (why : Error) : Bool :=
  match x with
  | .error e => decide (e = why)
  | .ok _ => false

private theorem failure {α : Type} {x : Except Error α} {why : Error}
    (h : failed x why = true) : x = .error why := by
  cases x <;> simp [failed] at h ⊢
  exact h

theorem missing_source :
    Spelling.expand {inputs current x y with declared := fun _ => none}
      env 16 (source x y) true .safe laws = .error .inference := by
  apply failure
  decide +kernel

theorem missing_installed :
    Spelling.expand {inputs current x y with installed := fun _ => none}
      env 16 (source x y) true .safe laws = .error .inference := by
  apply failure
  decide +kernel

theorem wrong_source :
    Spelling.expand (inputs current x .bare) env 16 (source x y) true .safe laws =
      .error .source := by
  apply failure
  decide +kernel

theorem bounded :
    discover (inputs current (.list x) (.list y)) env (source (.list x) (.list y)) 3 =
      .error .exhausted := by
  apply failure
  decide +kernel

def registered (e : Equation) : Prop := natEqs e ∨ e ∈ blockEqns listFamily false

theorem licensed (e : Equation) (member : e ∈ laws) : registered e :=
  (List.mem_append.mp member).elim (fun old => .inl (.inr old)) Or.inr

theorem base :
    TypedEnvExt true .strictNeverZero .standard (Env.empty,fun _ => False) (env,registered) := by
  have list : Check.checkDecl true .strictNeverZero .standard
      ((blockInfos natDecl false).foldl Check.extendN Env.empty)
      [] [] 24 (.inductDecl false listFamily) = true := by decide +kernel
  rw [Check.extendN_eq] at list
  have step := Check.checkDecl_sound (eqs := natEqs) (eqL := []) (arithL := []) (fun _ m => nomatch m)
    (fun _ _ _ m => nomatch m) list (by decide +kernel)
  rw [env,List.foldl_append,Check.extendN_eq]
  exact .step (.step (.refl _) (admit_nat ..)) step

theorem acceptance {p : Profile} {l r : Argument} (ok : accepted p l r = true) :
    ∃ expansion, result p l r = .ok expansion ∧
      Certified env registered true .strictNeverZero (source l r) expansion ∧
      TypedEnvExt true .strictNeverZero .standard (Env.empty,fun _ => False)
        (published env expansion.auxiliary,equations registered expansion.auxiliary) := by
  unfold accepted at ok
  split at ok
  · contradiction
  · rename_i d good
    split at ok
    · rename_i checked
      have actual := (Spelling.sound licensed
        (Spelling.check_iff.mpr ⟨good,checked⟩)).1
      exact ⟨d,good,actual,.step base (actual.step _)⟩
    · contradiction

theorem first_accepted : accepted earlier x y = true := by decide +kernel

theorem second_accepted : accepted current x y = true := by decide +kernel

theorem nested_accepted : accepted current (.list x) (.list y) = true := by decide +kernel

theorem four_copies :
    ∃ p, p.copies.length = 4 ∧
      Certified env registered true .strictNeverZero (source (.list x) (.list y)) p ∧
      TypedEnvExt true .strictNeverZero .standard (Env.empty,fun _ => False)
        (published env p.auxiliary,equations registered p.auxiliary) := by
  have measured : counts current (.list x) (.list y) = some (4,5,9) := by decide +kernel
  obtain ⟨p,answer,typed,history⟩ := acceptance nested_accepted
  rw [counts,answer] at measured
  exact ⟨p,(Prod.mk.inj (Option.some.inj measured)).1,typed,history⟩

def duplicate (d : Expansion) : Bool :=
  match d.copies with
  | [a,b] => sameKey a.container b.container
  | _ => false

/-- The two restored copies have equal semantic containers. A direct
layout claiming uniqueness of those erased containers would rule out
the checked source, even though its public projection is typed. -/
theorem split_projection :
    ∃ p, Certified env registered true .strictNeverZero (source x y) p ∧
      ∀ old : InductDecl → Prop, ¬ LaidOut old (restore p) := by
  have collided : (result current x y).toOption.any duplicate = true := by decide +kernel
  obtain ⟨p,answer,typed,_⟩ := acceptance second_accepted
  rw [answer] at collided
  change duplicate p = true at collided
  refine ⟨p,typed,fun old proposed => ?_⟩
  have distinct := proposed.once
  rw [restored_containers _ (Nat.le_of_lt typed.shape.positive)] at distinct
  unfold duplicate at collided
  split at collided
  · rename_i a b pair
    rw [pair] at distinct
    simp [sameKey_iff.mp collided] at distinct
  · contradiction

end Mettapedia.Languages.Lean.Spec.Nested.Spelling.Examples
