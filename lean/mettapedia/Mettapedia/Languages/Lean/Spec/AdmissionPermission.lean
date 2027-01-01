module

public import Mettapedia.Languages.Lean.Spec.SourcePermission
public import Mettapedia.Languages.Lean.Spec.SourceAdmission
public import Mettapedia.Languages.Lean.Spec.JudgmentSupport

/-!
# Refusing an inaccessible source occurrence before conversion

A constant occurring in a term of a typed conversion is accessible
provided the signatures, equations and local context use accessible
names. A missing constant or an excessive mark at that occurrence rules
out the judgment at every type. The check is valid also inside binder
annotations, applications, and discarded let values.

For a new declaration, the mode used to check a field can be stricter
than the mark on the resulting constant. In particular a single partial
definition and an unsafe opaque declaration have ordinary checking
obligations. A simultaneous block has a different rule.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Source.Permission

open _root_.Lean (Name DefinitionSafety Declaration)
open Lean4Lean Check

variable {E : Env} {s : DefinitionSafety} {ext : Bool} {pg : ProjGuardPolicy}
    {eqs : Equation → Prop} {U : Nat} {Γ : List LocalDecl} {x y T : Expr}
    {us : List Name} {e : _root_.Lean.Expr} {k : Nat}

theorem enough (ok : x.NamesIn (NameAvailable E s)) :
    bound E (names x) ≤ rank s := by
  induction x with
  | const => simpa [names, bound] using (lookup_iff.mpr ok)
  | app _ _ l r | lam _ _ l r | forallE _ _ l r =>
    rw [names, bound_append, Nat.max_le]
    exact ⟨l ok.1,r ok.2⟩
  | letE _ _ _ l m r =>
    simp only [names, bound_append, Nat.max_le]
    exact ⟨⟨l ok.1,m ok.2.1⟩,r ok.2.2⟩
  | proj _ _ _ ih => exact ih ok.2
  | _ => exact Nat.zero_le _

theorem accessible (src : NameSources (NameAvailable E s) E eqs s)
    (ctx : ContextNamesIn (NameAvailable E s) Γ)
    (readable : read us k e = some x) (h : TypedDefEq ext pg E eqs U s Γ x y T) :
    raw E e ≤ rank s := by
  rw [read_bound readable]
  exact enough (h.namesIn src ctx).1

theorem forbidden (src : NameSources (NameAvailable E s) E eqs s)
    (ctx : ContextNamesIn (NameAvailable E s) Γ) (readable : read us k e = some x)
    {c : Name} (hit : c ∈ names x) (denial : rank s < lookup E c) :
    ¬ TypedDefEq ext pg E eqs U s Γ x y T := by
  intro h
  have within := accessible src ctx readable h
  rw [read_bound readable] at within
  exact Nat.not_le.mpr denial (bound_iff.mp within c hit)

/-- The fields checked at ordinary permission in the old environment.
Other checking modes and the separate family rules give no result here. -/
def ordinary (E : Env) : Declaration → Option Nat
  | .axiomDecl d => if d.isUnsafe then none else some (raw E d.type)
  | .defnDecl d => if d.safety = .unsafe then none else some (max (raw E d.type) (raw E d.value))
  | .thmDecl d => some (max (raw E d.type) (raw E d.value))
  | .opaqueDecl d => some (max (raw E d.type) (raw E d.value))
  | .mutualDefnDecl _ | .quotDecl | .inductDecl .. => none

variable {p : AxiomPolicy} {eqL : List Equation} {ops : List NatLitArith.NatOp}
    {fuel : Nat} {d : Declaration} {D : Decl} {n : Nat}

private theorem zero (src : NameSources (NameAvailable E .safe) E eqs .safe)
    (decoded : read us 0 e = some x) (typed : TypedHasType ext pg E eqs U .safe [] x T) :
    raw E e = 0 :=
  Nat.eq_zero_of_le_zero (accessible src (Γ := []) trivial decoded typed)

/-- Every ordinary field of a successful admission passed this check.
The premises about equations and arithmetic are the soundness conditions
of the conversion procedures. -/
theorem submitted (src : NameSources (NameAvailable E .safe) E eqs .safe)
    (rules : ∀ df ∈ eqL, eqs df)
    (ops_ok : ∀ u, ∀ op ∈ ops, op.Family ext pg E eqs u .safe)
    (fields : ordinary E d = some n)
    (yes : submit ext pg p E eqL ops fuel d = .admitted D) : n = 0 := by
  obtain ⟨reading,test⟩ := admitted_iff.mp yes
  cases reading with
  | @assumption a A _ ra =>
    simp only [ordinary] at fields
    split at fields
    · contradiction
    next safe =>
      cases fields
      simp only [checkDecl, safe, Bool.and_eq_true, Option.isSome_iff_exists] at test
      obtain ⟨_,u,found⟩ := test
      exact zero src ra (sortChecked_sound rules (ops_ok _) found)
  | @definition d A v _ ra rv =>
    simp only [ordinary] at fields
    split at fields
    · contradiction
    next safe =>
      cases fields
      simp only [checkDecl, Bool.and_eq_true] at test
      obtain ⟨_,pair⟩ := test
      rw [ite_eq_right safe] at pair
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at pair
      obtain ⟨⟨_,domain⟩,body⟩ := pair
      rw [zero src ra (sortChecked_sound rules (ops_ok _) domain),
          zero src rv (check_sound rules (ops_ok _) body)]
      rfl
  | proof _ ra rv =>
    cases fields
    simp only [checkDecl, Bool.and_eq_true] at test
    obtain ⟨⟨_,domain⟩,body⟩ := test
    split at domain
    · next u found =>
      rw [zero src ra (sortChecked_sound rules (ops_ok _) found),
          zero src rv (check_sound rules (ops_ok _) body)]
      rfl
    · contradiction
  | opaqueValue _ ra rv =>
    cases fields
    simp only [checkDecl, Bool.and_eq_true, Option.isSome_iff_exists] at test
    obtain ⟨⟨_,_,domain⟩,body⟩ := test
    rw [zero src ra (sortChecked_sound rules (ops_ok _) domain),
        zero src rv (check_sound rules (ops_ok _) body)]
    rfl
  | simultaneous => contradiction

theorem not_admitted (src : NameSources (NameAvailable E .safe) E eqs .safe)
    (rules : ∀ df ∈ eqL, eqs df)
    (ops_ok : ∀ u, ∀ op ∈ ops, op.Family ext pg E eqs u .safe)
    (fields : ordinary E d = some n) (blocked : 0 < n) :
    submit ext pg p E eqL ops fuel d ≠ .admitted D :=
  fun yes => (Nat.ne_of_gt blocked) (submitted src rules ops_ok fields yes)

end Mettapedia.Languages.Lean.Spec.Source.Permission
