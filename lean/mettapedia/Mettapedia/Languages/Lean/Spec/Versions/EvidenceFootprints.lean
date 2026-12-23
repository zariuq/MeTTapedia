module

public import Mettapedia.Languages.Lean.Spec.Versions.RevisionReplay

/-!
# Finite read dependencies of typed evidence

A typed constant reads its arity, signature and permission at the
current safety. Unfolding reads the definition. Projections and eta
read the individual permissions they use. A computation reads a
registered equation, independently of the position at which search
found it. These are dependencies of a successful derivation. They do
not determine a search path or its cost.

Universe parameters, local context, safety and the judgment itself
stay fixed. An edit need not preserve other constants, proof bodies,
unused permissions, unrelated laws or their order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Evidence

open _root_.Lean (Name DefinitionSafety)
open Lean4Lean

inductive Need
  | signature (name : Name) (arity : Nat) (type : Expr)
  | declaration (name : Name) (record : ConstInfo)
  | project (name : Name)
  | eta (name : Name)
  | equation (rule : Equation)

def Holds (t : Theory) (s : DefinitionSafety) : Need → Prop
  | .signature n u T => ∃ ci, t.visible.lookup n = some ci ∧ constAllowed s ci ∧
      ci.uvars = u ∧ ci.type = T
  | .declaration n recd => t.visible.lookup n = some recd
  | .project n => t.allow Features.projections n
  | .eta n => t.allow Features.eta n
  | .equation rule => t.equations rule

def Matches (t : Theory) (s : DefinitionSafety) (facts : List Need) : Prop :=
  ∀ item ∈ facts, Holds t s item

def sameLaw (a b : Equation) := Block.Equation.sameB a b && a.isUnsafe == b.isUnsafe

def inspect (t : Theory) (eqL : List Equation) (s : DefinitionSafety) : Need → Bool
  | .signature n u T => (t.visible.lookup n).any fun ci =>
      decide (constAllowed s ci) && ci.uvars == u && ci.type.eqB T
  | .declaration n recd => Check.foundB (t.visible.lookup n) recd
  | .project n => t.allow Features.projections n
  | .eta n => t.allow Features.eta n
  | .equation rule => eqL.any (sameLaw rule)

def validate (t : Theory) (eqL : List Equation) (s : DefinitionSafety) (facts : List Need) :=
  facts.all (inspect t eqL s)

variable {t u : Theory} {s : DefinitionSafety} {U : Nat}
    {eqL : List Equation} {d : Need} {facts : List Need} {a b : Equation}

theorem sameLaw_iff : sameLaw a b = true ↔ a = b := by
  cases a
  cases b
  simp [sameLaw,Block.Equation.sameB,Expr.eqB_iff,and_assoc]

theorem inspect_iff (table : Core.Complete t eqL) : inspect t eqL s d = true ↔ Holds t s d := by
  cases d with
  | signature =>
    simp [inspect,Holds,Option.any_eq_true,Expr.eqB_iff,and_assoc]
  | declaration => exact Check.foundB_iff
  | project | eta => rfl
  | equation => simp [inspect,Holds,List.any_eq_true,sameLaw_iff,table _]

theorem validate_iff (table : Core.Complete t eqL) :
    validate t eqL s facts = true ↔ Matches t s facts := by
  simp only [validate,List.all_eq_true,inspect_iff table,Matches]

structure SameProfile (t u : Theory) : Prop where
  revision : t.revision = u.revision
  projection : t.guard = u.guard

theorem SameProfile.field {a b : VLevel} (p : SameProfile t u) :
    t.fieldGuard a b ↔ u.fieldGuard a b := by
  have guard := p.projection
  unfold Theory.guard at guard
  unfold Theory.fieldGuard
  rw [p.revision] at guard ⊢
  generalize u.revision = v at guard ⊢
  cases v with
  | v438 => rfl
  | v436 =>
    change t.earlierGuard = u.earlierGuard at guard
    rw [guard]

theorem preserved (more : Grows t u) (yes : Matches t s facts) : Matches u s facts := by
  intro item mem
  have found := yes item mem
  cases item with
  | signature =>
    obtain ⟨ci,read,rest⟩ := found
    exact ⟨ci,more.visible.lookup read,rest⟩
  | declaration => exact more.visible.lookup found
  | project => exact more.keep (f := Features.projections) found
  | eta => exact more.keep (f := Features.eta) found
  | equation => exact more.laws found

/-- A finite collection of successful observations suffices to
transport the proposition into any other theory of the same profile. -/
def Supports (t : Theory) (s : DefinitionSafety) (P : Theory → Prop) : Prop :=
  ∃ facts, Matches t s facts ∧ ∀ u, SameProfile t u → Matches u s facts → P u

namespace Supports

variable {P Q : Theory → Prop}

theorem pure (proof : ∀ u, SameProfile t u → P u) : Supports t s P :=
  ⟨[],(by intro _ h; cases h),fun u p _ => proof u p⟩

theorem single (yes : Holds t s d) : Supports t s (fun u => Holds u s d) :=
  ⟨[d],fun _ h => List.mem_singleton.mp h ▸ yes,fun _ _ m => m _ List.mem_cons_self⟩

theorem map (h : Supports t s P) (f : ∀ u, SameProfile t u → P u → Q u) : Supports t s Q := by
  obtain ⟨xs,seen,proof⟩ := h
  exact ⟨xs,seen,fun u p reads => f u p (proof u p reads)⟩

theorem both (p : Supports t s P) (q : Supports t s Q) :
    Supports t s (fun u => P u ∧ Q u) := by
  obtain ⟨xs,hx,px⟩ := p
  obtain ⟨ys,hy,py⟩ := q
  refine ⟨xs ++ ys,?_,fun u same all =>
    ⟨px u same fun i h => all i (List.mem_append_left _ h),
      py u same fun i h => all i (List.mem_append_right _ h)⟩⟩
  intro i h
  exact (List.mem_append.mp h).elim (hx i) (hy i)

theorem when (A : Prop) (h : A → Supports t s P) : Supports t s (fun u => A → P u) := by
  by_cases a : A
  · exact (h a).map fun _ _ p _ => p
  · exact pure fun _ _ yes => (a yes).elim

theorem finite {n : Nat} {R : Fin n → Theory → Prop}
    (h : ∀ i, Supports t s (R i)) : Supports t s (fun u => ∀ i, R i u) := by
  induction n with
  | zero => exact pure fun _ _ i => i.elim0
  | succ n ih =>
    have rest := ih (R := fun i => R i.succ) (fun i => h i.succ)
    exact ((h 0).both rest).map fun _ _ all i => Fin.cases all.1 all.2 i

end Supports

end Mettapedia.Languages.Lean.Spec.Revision.Evidence
