module

public import Mettapedia.GSLT.Compilation.Correctness.NamedCongruence

/-!
# Firing with the conversion induced on displayed terms

The caller supplies terms with binder names. Each internal conversion
is a question about their α-classes. The executable reading can choose
one finite stage for the entire tree of calls, including replies that
use different conversion proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.BinderProjection

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep RuleBinding
open Pattern (eraseBinderMetadata)
open Mettapedia.Order.SetoidFixedPoints
open Engine (RelationEnv)
open PathsModulo (Library)
open EquationClosure (Theory)
open Mettapedia.GSLT.LanguageDef (NamedPresentation)
open ScopedContexts (Reading Focused converted modulo compile)

variable (env : RelationEnv) (l : LanguageDef.Source) (m : Reading) (select : Nat → Bool)
  {n : Nat}

/-- A rule may request the declared equations, or compare the terms
it received directly. The available rules are the same in both cases. -/
def policy : InternalBoundaryPolicy :=
  match m with
  | .presentation => .presentation
  | .equational => .equational (congruence env l)

def fires (lib : Library n) (x : Pattern) (w : Witness) (y : Pattern) : Prop :=
  match m with
  | .presentation => ScopedContexts.fires .presentation select lib x w y
  | .equational => ∃ k,
      let T := layers eraseBinderMetadata lib k
      Focused select (converted T lib.image) (modulo T lib.image) x w y

theorem finite_reads (pairs : List (Pattern × Pattern))
    (seen : ∀ p ∈ pairs, (congruence env l).r p.1 p.2) :
    ∃ k, ∀ p ∈ pairs, (layers eraseBinderMetadata (compile env l) k).r p.1 p.2 := by
  rw [stages]
  exact bounded eraseBinderMetadata (equations env l) pairs fun p h =>
    (finite_stage eraseBinderMetadata _ (finite_equations env l) _ _).mp (seen p h)

theorem fires_iff (s : Pattern) (w : Witness) (t : Pattern) :
    fires m select (compile env l) s w t ↔ StepValid env l s w t (policy env l m) := by
  cases m with
  | presentation => exact ScopedContexts.fires_iff env l .presentation select _ _ _
  | equational =>
    let lib := compile env l
    have single (k : Nat) :
        let T := layers eraseBinderMetadata lib k
        Focused select (converted T lib.image) (modulo T lib.image) s w t ↔
          StepValid env l s w t (.equational T) :=
      ScopedContexts.modulo_iff_at env l select .schematic _ _ _ _
    constructor
    · rintro ⟨k,focused⟩
      exact (EquationClosure.step_reads w ((single k).mp focused)).weaken
        (U := congruence env l) fun x y h => (conversion_iff env l x y).mp ⟨k,h⟩
    · intro step
      obtain ⟨pairs,seen,use⟩ := EquationClosure.step_reads w
        (T := congruence env l) step
      obtain ⟨k,here⟩ := finite_reads env l pairs seen
      exact ⟨k,(single k).mpr (use _ here)⟩

theorem layers_checked {B : Type} (q : Pattern → B) :
    layers q (ResidualQueries.Scoped.program env l) = layers q (compile env l) := by
  unfold layers
  apply congrArg (stage q)
  funext T
  rw [ResidualQueries.Scoped.edge_eq]

theorem checked_equivalence (a : NamedPresentation) (x y : Pattern) :
    converts (a.compile env) x y ↔ (congruence env a.nameless).r x y := by
  rw [NamedPresentation.compile_eq,converts,layers_checked]
  exact conversion_iff env a.nameless x y

theorem checked_firing (a : NamedPresentation) (s : Pattern) (w : Witness) (t : Pattern) :
    fires m select (a.compile env) s w t ↔ StepValid env a.nameless s w t (policy env a.nameless m) := by
  rw [← fires_iff env a.nameless m select s w t,NamedPresentation.compile_eq]
  cases m with
  | presentation => simp only [fires,ResidualQueries.Scoped.fires_eq]
  | equational =>
    simp only [fires,layers_checked]
    exact exists_congr fun k => by
      change Focused _ (converted _ (ResidualQueries.Scoped.translate env a.nameless))
        (modulo _ (ResidualQueries.Scoped.translate env a.nameless)) _ _ _ ↔ _
      rw [ResidualQueries.Scoped.focused_eq]
      rfl

variable {env} (service : Independent env)
include service

theorem lift_firing {a b : LanguageDef.Source} (rules : a.rewrites.map rule = b.rewrites.map rule)
    {s u : Pattern} (same : s.AlphaEquiv u) {w : Witness} {t : Pattern}
    (valid : StepValid env a s w t (policy env l m)) :
    ∃ w' t', StepValid env b u w' t' (policy env l m) ∧ witness w = witness w' ∧ t.AlphaEquiv t' := by
  cases m with
  | presentation => exact literal service rules same valid
  | equational =>
    have act : Simulation env a b (congruence env l) (congruence env l) :=
      ⟨service,rules,lift_congruence env l⟩
    exact act.fires same w valid

/-- All choices survive. Each direction constructs a firing at the
requested input representative, including its whole premise tree. -/
theorem firings (a : NamedPresentation) {s u : Pattern} (same : s.AlphaEquiv u) :
    observations (fun w z => StepValid env a.language s w z (policy env a.nameless m)) =
      observations (fires m select (a.compile env) u) := by
  apply Set.ext
  intro z
  constructor
  · rintro ⟨w,t,ok,rfl⟩
    obtain ⟨w',t',yes,hw,ht⟩ :=
      lift_firing _ m service (declarations a) same ok
    exact ⟨w',t',(checked_firing ..).mpr yes,congrArg₂ Prod.mk hw.symm (Eq.symm ht)⟩
  · rintro ⟨w,t,ok,rfl⟩
    obtain ⟨w',t',yes,hw,ht⟩ := lift_firing _ m service (declarations a).symm
      (Eq.symm same) ((checked_firing ..).mp ok)
    exact ⟨w',t',yes,congrArg₂ Prod.mk hw.symm (Eq.symm ht)⟩

#print axioms fires_iff
#print axioms firings


end Mettapedia.GSLT.Compilation.Correctness.BinderProjection
