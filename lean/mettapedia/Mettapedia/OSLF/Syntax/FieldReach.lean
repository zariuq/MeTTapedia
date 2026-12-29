module

public import Mettapedia.OSLF.Syntax.FieldRevision
public import Mettapedia.OSLF.Syntax.RelatedFields

/-!
# Which operations does a reading of one root sort need?

A field opening a variable of sort A and containing a body of sort B
requires a carrier for A and recursive methods for B. There need not
be a single A-constructor in any term at the root. The least family
closed under field results admits a local induction principle and a
local comparison of interpretations.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.FieldScopes

open TypeModel

universe u v w

variable {S : Signature} {P : Policy S} {Γ : Ctx S} {r s t : S.Srt}

/-- Reach by choosing successive body positions, not their local domains. -/
inductive Reach (S : Signature) : S.Srt → S.Srt → Prop where
  | here {s : S.Srt} : Reach S s s
  | field {s t : S.Srt} (op : S.Op s) (a : MetaArity S) (i : Var (S.arity op) a) :
      Reach S a.2 t → Reach S s t

theorem Reach.trans (h : Reach S r s) (k : Reach S s t) : Reach S r t := by
  induction h with
  | here => exact k
  | field op a i _ ih => exact .field op a i (ih k)

theorem Reach.child (h : Reach S r s) (op : S.Op s) (a : MetaArity S)
    (i : Var (S.arity op) a) : Reach S r a.2 :=
  h.trans (.field op a i .here)

/-- A finite worklist may stop as soon as these two conditions hold. -/
theorem reach_least (F : S.Srt → Prop) (start : F r)
    (closed : ∀ {s}, F s → ∀ (op : S.Op s) a, Var (S.arity op) a → F a.2)
    (h : Reach S r s) : F s := by
  induction h with
  | here => exact start
  | field op a i _ ih => exact ih (closed start op a i)

variable {M : TypeModel.{u} S} {N : TypeModel.{v} S}

/-- A method table only for recursive sorts. -/
abbrev LocalMethods (D : Displayed.Motive.{u,w} M) (root : S.Srt) :=
  ∀ {s : S.Srt}, Reach S root s → ∀ (op : S.Op s)
    (xs : ArgumentValues M.value (S.arity op)),
    Displayed.Hypotheses D xs → D s (M.operation op xs)

def guardMethods {D : Displayed.Motive M} (methods : LocalMethods D r) :
    Displayed.Methods (M := M) (fun s x => Reach S r s → D s x) :=
  fun op xs ih path =>
    methods path op xs fun a i β inputs =>
      ih a i β (fun _ x _ => inputs _ x) (path.child op a i)

def localLift {D : Displayed.Motive M} (methods : LocalMethods D r)
    (term : Scoped P Γ r) : Displayed.Lifts D term :=
  fun ρ env =>
    Displayed.lift (M := M) (fun s x => Reach S r s → D s x)
      (guardMethods methods) term ρ (fun _ x _ => env _ x) .here

/-- A change to operations outside the family need not be justified by
a comparison of those operations. The bound variables still require
related inputs, exactly as they do for a full model comparison. -/
abbrev LocalComparison (R : Related.Relation.{u,v,w} M N) (root : S.Srt) :=
  ∀ {s : S.Srt}, Reach S root s → ∀ (op : S.Op s)
    (xs : ArgumentValues M.value (S.arity op)) (ys : ArgumentValues N.value (S.arity op)),
    Related.Synchronized R xs ys → R s (M.operation op xs) (N.operation op ys)

def localCompare {R : Related.Relation M N} (methods : LocalComparison R r)
    (term : Scoped P Γ r) : Related.Compare R term :=
  fun ρ σ env =>
    Related.compare (M := M) (N := N) (fun s x y => Reach S r s → R s x y)
      (fun op xs ys ih path =>
        methods path op xs ys fun a i β γ inputs =>
          ih a i β γ (fun _ x _ => inputs _ x) (path.child op a i))
      term ρ σ (fun _ x _ => env _ x) .here

/-- An operation actually used at a position in an admitted term. -/
inductive Occurs (P : Policy S) (target : S.Op t) :
    {Γ : Ctx S} → {s : S.Srt} → Scoped P Γ s → Prop where
  | root {Γ : Ctx S} (xs : Fields P Γ target) : Occurs (@P) target (node target xs)
  | descend {Γ : Ctx S} {s : S.Srt} (op : S.Op s) (xs : Fields P Γ op)
      (a : MetaArity S) (i : Var (S.arity op) a) :
      Occurs (@P) target (xs a i) → Occurs (@P) target (node op xs)

theorem Occurs.reachable {target : S.Op t} {x : Scoped P Γ s}
    (used : Occurs (@P) target x) : Reach S s t := by
  induction used with
  | root => exact .here
  | descend op _ a i _ ih => exact .field op a i ih

/-- Constructor-only bodies need only be supplied for sorts reached
through results. An empty sort used solely as a binder poses no problem. -/
abbrev GroundedAt (S : Signature) (root : S.Srt) :=
  ∀ s, Reach S root s → Ground S s

def fill (seed : GroundedAt S r) (P : Policy S) (Γ : Ctx S) (op : S.Op r) :
    Fields P Γ op :=
  fun a i => (seed a.2 (.field op a i .here)).realize P _

/-- Replacing one dependent slot needs no equality test on sorts. -/
def replaceSlot {K : Type} : ∀ {xs : List K} {a} (i : Var xs a)
    (F : ∀ b, Var xs b → Type) (_ : ∀ b j, F b j) (_ : F a i),
    ∀ b j, F b j
  | _, _, .zero, _, _, val, _, .zero => val
  | _, _, .zero, _, old, _, _, .succ j => old _ (.succ j)
  | _, _, .succ _, _, old, _, _, .zero => old _ .zero
  | _, _, .succ i, F, old, val, _, .succ j =>
    replaceSlot i (fun b v => F b (.succ v)) (fun b v => old b (.succ v)) val _ j

theorem replaced {K : Type} : ∀ {xs : List K} {a} (i : Var xs a)
    (F : ∀ b, Var xs b → Type) (old : ∀ b j, F b j) (val : F a i),
    replaceSlot i F old val a i = val
  | _, _, .zero, _, _, _ => rfl
  | _, _, .succ i, F, old, val =>
    replaced i (fun b v => F b (.succ v)) (fun b v => old b (.succ v)) val

/-- Place an occurrence at any chosen child position. The child
is supplied in every context, including a reset field's local one. -/
theorem Reach.realize (path : Reach S r t)
    (seed : GroundedAt S r) (P : Policy S) (target : S.Op t) (Γ : Ctx S) :
    ∃ x : Scoped P Γ r, Occurs (@P) target x := by
  induction path generalizing Γ with
  | here =>
    exact ⟨_, .root (fill seed P Γ target)⟩
  | @field s t op a i h ih =>
    let sub : GroundedAt S a.2 := fun _ p => seed _ (.field op a i p)
    let base := a.1 ++ Base Γ (P op (ordinal i))
    obtain ⟨child, present⟩ := ih sub target base
    let F := fun (b : MetaArity S) (j : Var (S.arity op) b) =>
      Scoped P (b.1 ++ Base Γ (P op (ordinal j))) b.2
    let fields : Fields P Γ op := replaceSlot i F (fill seed P Γ op) child
    refine ⟨node op fields, .descend op fields a i ?_⟩
    unfold fields
    rw [replaced]
    exact present

theorem reach_iff (seed : GroundedAt S r)
    (P : Policy S) (target : S.Op t) (Γ : Ctx S) :
    Reach S r t ↔ ∃ x : Scoped P Γ r, Occurs (@P) target x :=
  ⟨fun path => path.realize seed P target Γ, fun ⟨_, h⟩ => h.reachable⟩

theorem Occurs.live {target : S.Op t} {x : Scoped P Γ s}
    (used : Occurs (@P) target x) : Live P target := by
  induction used with
  | root xs => exact live_of_fields xs
  | descend _ _ _ _ _ ih => exact ih

/-- Syntactic reach alone can overestimate the methods actually used:
this operator always requires an impossible closed key. -/
theorem Vault.unusable :
    Reach Vault.sig Vault.K.term Vault.K.term ∧
    ¬ ∃ x : Scoped (Vault.policy true false) [] Vault.K.term,
        Occurs (Vault.policy true false) (t := Vault.K.term) Vault.Op.lock x :=
  ⟨.here, fun ⟨_, h⟩ => Vault.locked _ h.live⟩

namespace LocalBinders

inductive K where | key | expr
inductive Op : K → Type where
  | badge : Op .key
  | literal : Op .expr
  | lock : Op .expr

abbrev sig : Signature where
  Srt := K
  Op := Op
  arity op := match op with
    | .badge => []
    | .literal => []
    | .lock => [([.key], .expr)]

theorem no_key : ¬ Reach sig K.expr K.key := by
  suffices ∀ {s}, Reach sig K.expr s → s = K.expr by
    intro h
    cases this h
  intro s h
  apply reach_least (S := sig) (fun u => u = K.expr) rfl _ h
  rintro _ rfl op a i
  cases op with
  | literal => exact nomatch i
  | lock =>
    cases i with
    | zero => rfl
    | succ j => exact nomatch j

theorem no_badge {P : Policy sig} {Γ : Ctx sig} (x : Scoped P Γ K.expr) :
    ¬ Occurs (@P) (t := K.key) Op.badge x :=
  fun h => no_key h.reachable

end LocalBinders

end Mettapedia.OSLF.Binding.FieldScopes
