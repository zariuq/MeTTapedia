module

public import Mettapedia.Languages.Lean.Spec.Versions.RevisionGrowth

/-!
# Deferring bodies in an installed theory

A request can inspect a checked import before all of its definitions
have materialized. Keep the declaration's arity, type and permissions.
A statement in the view has no computation rule. This is a read of an
existing signature, never an admission rule for new axioms.

The theorem concerns a fixed revision, provider and caller view. A
typed derivation in the smaller view remains valid after loading.
A refusal or a request for a specific normal form needs a different
argument because a newly available equation may change its answer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Deferred

open _root_.Lean (Name DefinitionSafety)
open Lean4Lean

/-- The permission carried by a partial definition has no equivalent
statement form. Such a definition stays in full. -/
def statement : ConstInfo → ConstInfo
  | .defnInfo n u ty _ .safe => .axiomInfo n u ty false
  | .defnInfo n u ty _ .unsafe => .axiomInfo n u ty true
  | .thmInfo n u ty _ => .axiomInfo n u ty false
  | other => other

def expose (ready : Bool) (ci : ConstInfo) : ConstInfo :=
  if ready then ci else statement ci

def restrict (ready : Name → Bool) (e : Env) : Env :=
  { e with lookup := fun n => (e.lookup n).map (expose (ready n)) }

def stage (ready : Name → Bool) (t : Theory) : Theory :=
  { t with env := restrict ready t.env }

variable {ready : Name → Bool} {e : Env} {t : Theory} {n : Name} {ci : ConstInfo}
  {v : Revision} {s : DefinitionSafety} {U : Nat}
  {Γ : List LocalDecl} {x y T : Expr} {df : Equation}

theorem header (b : Bool) (ci : ConstInfo) (s : DefinitionSafety) :
    (expose b ci).uvars = ci.uvars ∧ (expose b ci).type = ci.type ∧
    (constAllowed s (expose b ci) ↔ constAllowed s ci) := by
  cases b
  · cases ci <;> try exact ⟨rfl, rfl, Iff.rfl⟩
    rename_i mode
    cases mode <;> exact ⟨rfl, rfl, Iff.rfl⟩
  · exact ⟨rfl, rfl, Iff.rfl⟩

theorem shown (b : Bool) (ci : ConstInfo) : (expose b ci).ShownOf ci := by
  cases b
  · cases ci <;> try exact .all _
    · rename_i n u ty v mode
      cases mode with
      | safe => exact .statement (ci := .defnInfo n u ty v .safe) n false fun _ h => h
      | «unsafe» => exact .statement (ci := .defnInfo n u ty v .unsafe) n true fun _ h => h
      | «partial» => exact .all _
    · rename_i n u ty v
      exact .statement (ci := .thmInfo n u ty v) n false fun _ h => h
  · exact .all _

theorem view (ready : Name → Bool) (e : Env) : (restrict ready e).View e := by
  intro n c h
  obtain ⟨entry, found, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨entry, found, shown _ _⟩

theorem visible (ready : Name → Bool) (t : Theory) :
    (stage ready t).visible = restrict ready t.visible := by
  unfold Theory.visible stage
  cases h : t.revision with
  | v436 => rfl
  | v438 =>
    suffices lookup :
        (fun n => ((t.env.lookup n).map (expose (ready n))).map ConstInfo.hideProof) =
        (fun n => ((t.env.lookup n).map ConstInfo.hideProof).map (expose (ready n))) by
      change Env.mk _ _ = Env.mk _ _
      exact congrArg (fun f => Env.mk f t.env.quotInit) lookup
    funext n
    cases t.env.lookup n with
    | none => rfl
    | some c =>
      cases ready n
      · cases c <;> try rfl
        rename_i mode
        cases mode <;> rfl
      · rfl

theorem type_unchanged (ready : Name → Bool) (t : Theory) (U : Nat) (s : DefinitionSafety)
    (n : Name) (levels other : List VLevel) :
    Check.constJ (stage ready t).visible U s n levels other =
      Check.constJ t.visible U s n levels other := by
  rw [visible]
  unfold Check.constJ
  simp only [restrict]
  cases t.visible.lookup n with
  | none => rfl
  | some c =>
    obtain ⟨ar, ty, same⟩ := header (ready n) c s
    simp only [Option.map_some, ar, ty, same]

private theorem read (h : (restrict ready e).lookup n = some ci) :
    ∃ c, e.lookup n = some c ∧ (expose (ready n) c) = ci :=
  Option.map_eq_some_iff.mp h

/-- Quotient installation consults the full inductive and quotient records,
but only the type and arity of the equality constructor. -/
theorem installed (ok : v.Installed (restrict ready e)) : v.Installed e := by
  obtain ⟨init, ⟨a, b, d, names, ctor, recFlag, reflFlag, safety, eq,
    c, found, ar, ty⟩, qs⟩ := ok
  have reported : (restrict ready e).View e := view ready e
  have family := Env.View.lookup_full reported eq (by intro _ _ _ _; nofun)
  obtain ⟨full, h, rfl⟩ := read found
  obtain ⟨ua, tp, _⟩ := header (ready ctor) full .safe
  refine ⟨init, ⟨a, b, d, names, ctor, recFlag, reflFlag, safety, family,
    full, h, by rwa [ua] at ar, by rwa [tp] at ty⟩, ?_⟩
  intro item belongs
  apply Env.View.lookup_full reported (qs item belongs)
  simp only [quotientConstants, quotInfos, List.tail_cons, List.mem_cons,
    List.not_mem_nil, or_false] at belongs
  rcases belongs with rfl | rfl | rfl | rfl <;> nofun

theorem computation (law : (stage ready t).equations df) : t.equations df := by
  obtain ⟨origin, seen, allowed⟩ := law
  refine ⟨origin, seen, ?_⟩
  cases origin with
  | legacy | recursor => exact allowed
  | quotient => exact ⟨allowed.1, installed allowed.2.1, allowed.2.2⟩

theorem provides (ready : Name → Bool) (t : Theory) : Provides (stage ready t) t where
  revision := rfl
  guard := rfl
  visible := by rw [visible]; exact view ready _
  project := fun _ h => h
  eta := fun _ h => h
  laws := fun _ h => computation h

theorem accept (typed : Derives (stage ready t) U s Γ x y T) : Derives t U s Γ x y T :=
  typed.ofView (provides ready t)

end Mettapedia.Languages.Lean.Spec.Revision.Deferred
