module

public import Mettapedia.GSLT.LanguageDef.BindingSignature
public import Mettapedia.GSLT.LanguageDef.ExtendedLanguageDef
public import Mettapedia.OSLF.Syntax.NominalTerms
public import Mettapedia.OSLF.Syntax.BoundPrefixProjection

/-!
# Binding positions shared between argument scopes

An ordinary binding signature specifies the local context of each argument.
An operator may also have an ordered telescope of bound names. An argument
can use some of those positions, in its own order. Different arguments can
refer to the same position, and a position can have no uses.

A layout specifies these references by sorted variables. A spelling belongs
to an occurrence of the operator. Renaming commutes with projecting the
spelling into each scope. Projection recovers all names exactly when every
position has a use. A client observing an unused position needs the original
telescope even if the native term has no arguments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef

open Mettapedia.OSLF.Binding (Signature Ctx Var MetaArity injPrefix weakenVar splitVar
  splitVar_recombine)
open Mettapedia.OSLF.Binding.Nominal (Names Perm)
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef)
open ExtensionComposition (FreeDocumentLayer)

/-- The telescope belongs to one operator. Each binder in each argument
selects a slot of the same sort. -/
structure BindingLayout (S : Signature) (ar : List (MetaArity S)) where
  slots : Ctx S
  route : ∀ i : Fin ar.length, ∀ {s}, Var (ar.get i).1 s → Var slots s

namespace BindingLayout

variable {S : Signature} {ar : List (MetaArity S)}

abbrev Slot (p : BindingLayout S ar) := Σ s : S.Srt, Var p.slots s
abbrev Use (S : Signature) (ar : List (MetaArity S)) :=
  Σ i : Fin ar.length, Σ s : S.Srt, Var (ar.get i).1 s

def select (p : BindingLayout S ar) (u : Use S ar) : p.Slot :=
  ⟨u.2.1, p.route u.1 u.2.2⟩

/-- This criterion also applies to languages whose positions are indices
in a mixed telescope of bound and regular arguments. -/
theorem recoverable_iff {U P : Type} (f : U → P) :
    Function.Injective (fun names : P → Nat => names ∘ f) ↔ Function.Surjective f := by
  classical
  constructor
  · intro inj x
    by_contra miss
    let label : P → Nat := fun y => if y = x then 1 else 0
    have same : label ∘ f = (fun _ => 0) ∘ f := by
      funext y
      simp [label, show f y ≠ x from fun h => miss ⟨y,h⟩]
    have h := congrFun (inj same) x
    simp [label] at h
  · intro onto a b h
    funext x
    obtain ⟨u, rfl⟩ := onto x
    exact congrFun h u

/-- A missing position can be detected using globally distinct names.
Swap its index with a fresh one. This form applies to mixed telescopes
where bound slots keep their original, possibly nonconsecutive indices. -/
theorem recoverable_on_permutations {U P : Type} (f : U → P)
    (index : P → Nat) (inj : Function.Injective index)
    (fresh : Nat) (outside : ∀ p, index p ≠ fresh) :
    Function.Surjective f ↔ ∀ π ρ : Equiv.Perm Nat,
      (∀ u, π (index (f u)) = ρ (index (f u))) → ∀ p, π (index p) = ρ (index p) := by
  constructor
  · intro onto π ρ h p
    obtain ⟨u, rfl⟩ := onto p
    exact h u
  · intro accepted p
    by_contra miss
    have invisible (u : U) : Equiv.swap (index p) fresh (index (f u)) =
        Equiv.refl Nat (index (f u)) :=
      Equiv.swap_apply_of_ne_of_ne (fun he => miss ⟨u, inj he⟩) (outside _)
    have eq := accepted _ _ invisible p
    exact outside p (by simpa using eq.symm)

section Naming

variable {σ : Type}

def tabulate : (Γ : List σ) → ((s : σ) → Var Γ s → Nat) → Names Γ
  | [], _ => .nil
  | s :: Γ, f => .cons (f s .zero) (tabulate Γ (fun t v => f t (.succ v)))

theorem nameAt_tabulate {Γ : List σ} (f : ∀ s, Var Γ s → Nat) {s} (v : Var Γ s) :
    (tabulate Γ f).nameAt v = f s v := by
  induction v with
  | zero => rfl
  | succ v ih => exact ih _

theorem tabulate_nameAt {Γ : List σ} (ν : Names Γ) :
    tabulate Γ (fun _ v => ν.nameAt v) = ν := by
  induction ν with
  | nil => rfl
  | cons n rest ih => exact congrArg (Names.cons n) ih

theorem names_ext {Γ : List σ} {ν μ : Names Γ}
    (h : ∀ s (v : Var Γ s), ν.nameAt v = μ.nameAt v) : ν = μ := by
  exact (tabulate_nameAt ν).symm.trans
    ((congrArg (tabulate Γ) (funext fun s => funext (h s))).trans (tabulate_nameAt μ))

end Naming

/-- Project the actual names supplied at one operator occurrence. -/
def scopes (p : BindingLayout S ar) (ν : Names p.slots) (i : Fin ar.length) :
    Names (ar.get i).1 :=
  tabulate _ (fun _ v => ν.nameAt (p.route i v))

@[simp] theorem nameAt_scopes (p : BindingLayout S ar) (ν : Names p.slots)
    (i : Fin ar.length) {s} (v : Var (ar.get i).1 s) :
    (p.scopes ν i).nameAt v = ν.nameAt (p.route i v) :=
  nameAt_tabulate _ _

theorem shared (p : BindingLayout S ar) (ν : Names p.slots) {i j : Fin ar.length}
    {s} {v : Var (ar.get i).1 s} {w : Var (ar.get j).1 s} (h : p.route i v = p.route j w) :
    (p.scopes ν i).nameAt v = (p.scopes ν j).nameAt w := by
  rw [nameAt_scopes, nameAt_scopes, h]

theorem scopes_smul (p : BindingLayout S ar) (π : Perm S.Srt) (ν : Names p.slots)
    (i : Fin ar.length) : p.scopes (π • ν) i = π • p.scopes ν i := by
  apply names_ext
  intro s v
  have move {Γ : Ctx S} (μ : Names Γ) (x : Var Γ s) :
      (π • μ).nameAt x = π s (μ.nameAt x) :=
    congrArg (fun a => a.name) (Names.atomAt_smul π μ x)
  rw [nameAt_scopes, move, move, nameAt_scopes]

theorem scopes_injective_iff (p : BindingLayout S ar) :
    Function.Injective p.scopes ↔ Function.Surjective p.select := by
  constructor
  · intro inj
    apply (recoverable_iff p.select).mp
    intro f g h
    have eq := inj (a₁ := tabulate p.slots (fun s v => f ⟨s,v⟩))
      (a₂ := tabulate p.slots (fun s v => g ⟨s,v⟩)) (by
        funext i
        apply names_ext
        intro s v
        rw [nameAt_scopes, nameAt_scopes, nameAt_tabulate, nameAt_tabulate]
        exact congrFun h ⟨i,s,v⟩)
    funext ⟨s,v⟩
    exact (nameAt_tabulate _ v).symm.trans
      ((congrArg (fun ν => Names.nameAt ν v) eq).trans (nameAt_tabulate _ v))
  · intro onto ν μ h
    apply names_ext
    intro s v
    obtain ⟨⟨i,t,w⟩, eq⟩ := onto ⟨s,v⟩
    change (⟨t,p.route i w⟩ : p.Slot) = ⟨s,v⟩ at eq
    cases eq
    exact (p.nameAt_scopes ν i w).symm.trans
      ((congrArg (fun xs => Names.nameAt xs w) (congrFun h i)).trans (p.nameAt_scopes μ i w))

/-- The ordinary layout gives each binding position its own slot,
in argument order and then in the declared order of its binders. -/
def ordinary (S : Signature) : (ar : List (MetaArity S)) → BindingLayout S ar
  | [] => ⟨[], fun i => Fin.elim0 i⟩
  | (bs, _) :: rest =>
    let tail := ordinary S rest
    { slots := bs ++ tail.slots
      route := fun i {_} => Fin.cases
        (fun v => injPrefix (S := S) bs v)
        (fun j v => weakenVar (S := S) bs (tail.route j v)) i }

theorem ordinary_onto (S : Signature) (ar : List (MetaArity S)) :
    Function.Surjective (ordinary S ar).select := by
  induction ar with
  | nil =>
      rintro ⟨_,v⟩
      change Var [] _ at v
      cases v
  | cons a rest ih =>
      obtain ⟨bs,t⟩ := a
      rintro ⟨s,v⟩
      change Var (bs ++ (ordinary S rest).slots) s at v
      have eq := splitVar_recombine (S := S) bs v
      cases hs : splitVar (S := S) bs v with
      | inl x =>
          rw [hs, Sum.elim_inl] at eq
          subst v
          exact ⟨⟨0,s,x⟩, rfl⟩
      | inr x =>
          rw [hs, Sum.elim_inr] at eq
          subst v
          obtain ⟨⟨j,r,w⟩, he⟩ := ih ⟨s,x⟩
          change (⟨r,(ordinary S rest).route j w⟩ : (ordinary S rest).Slot) = ⟨s,x⟩ at he
          cases he
          exact ⟨⟨j.succ,_,w⟩, rfl⟩

theorem ordinary_recovers (S : Signature) (ar : List (MetaArity S)) :
    Function.Injective (ordinary S ar).scopes :=
  (scopes_injective_iff _).mpr (ordinary_onto S ar)

/-- An operator is selected from the binding signature of this very
language. Its result and the sorts of all its arguments are fixed. -/
structure Declaration (L : LanguageDef) where
  result : (BindingSyntax.signatureOf L).Srt
  op : (BindingSyntax.signatureOf L).Op result
  layout : BindingLayout (BindingSyntax.signatureOf L) ((BindingSyntax.signatureOf L).arity op)

/-- The authoring document keeps declaration order and multiplicity.
No priority or overwrite rule is implicit in this presentation. -/
def declarations : FreeDocumentLayer LanguageDef where
  Fiber L := List (Declaration L)
  system L := GSLT.FreeDocumentElaboration.orderedList (Declaration L)

abbrev extension := declarations.toCompositionalLayer

theorem roundtrip (d : ExtendedLanguageDef extension) :
    extension.elaborate d.toLanguageDef d.authoredSource = some d.extension :=
  d.elaborate_authoredSource

theorem erase (L : LanguageDef) (spec : List (Declaration L)) :
    extension.toCoGSLTLayer.erase
      (ExtendedLanguageDef.attached (⟨L, spec⟩ : ExtendedLanguageDef extension)) = L :=
  ExtendedLanguageDef.erase_attached (⟨L, spec⟩ : ExtendedLanguageDef extension)

/-- Authored equations cannot identify the quotations of two distinct
declarations. Thus an equation forgetting an observable name is not sugar. -/
theorem separate {Base : Type} (E : Extension.CoGSLTLayer Base)
    (b : Base) {x y : E.Fiber b} (neq : x ≠ y) :
    ¬ (E.sourceGSLT b).Equiv (E.quote b x) (E.quote b y) := by
  intro eq
  have he := E.elaborate_equation b eq
  rw [E.elaborate_quote, E.elaborate_quote] at he
  exact neq (Option.some.inj he)

namespace Controls

open Mettapedia.OSLF.MeTTaIL.Syntax (GrammarRule TypeExpr)
open BindingSyntax (signatureOf)

def expr : TypeExpr := .base "Expr"

def pair : GrammarRule :=
  { label := "Pair", category := "Expr", syntaxPattern := [],
    params := [.abstractionNamed (some "x") "p" expr, .abstractionNamed (some "y") "q" expr] }

def vac : GrammarRule :=
  { label := "Vac", category := "Expr", syntaxPattern := [], params := [] }

def grammar : LanguageDef := { LanguageDef.empty "Scopes" with terms := [pair, vac] }

/-- In the extended presentation, the two argument scopes share a slot. -/
def joint : Declaration grammar where
  result := expr
  op := .constructor pair (by simp [grammar])
    (by intro h; obtain ⟨_,_,_,he⟩ := h; cases he)
    (.cons (.abstractionBase (some "x") "p" "Expr")
      (.cons (.abstractionBase (some "y") "q" "Expr") .nil))
  layout :=
    { slots := [expr]
      route := fun i => by
        match i with
        | ⟨0,_⟩ => exact fun {_} v => v
        | ⟨1,_⟩ => exact fun {_} v => v }

/-- The nullary operator has a name even though no body mentions it. -/
def unused : Declaration grammar where
  result := expr
  op := .constructor vac (by simp [grammar])
    (by intro h; obtain ⟨_,_,_,he⟩ := h; cases he) .nil
  layout := { slots := [expr], route := fun i => by change Fin 0 at i; exact Fin.elim0 i }

def installed : ExtendedLanguageDef extension := ⟨grammar, [joint, unused]⟩

theorem installed_source :
    extension.elaborate grammar installed.authoredSource = some [joint, unused] :=
  roundtrip installed

theorem shared_recovers : Function.Injective joint.layout.scopes := by
  apply (scopes_injective_iff _).mpr
  rintro ⟨s,v⟩
  exact ⟨⟨⟨0, by decide⟩,s,v⟩,rfl⟩

theorem unused_loses_information : ¬ Function.Injective unused.layout.scopes := by
  intro inj
  obtain ⟨⟨i, _⟩, _⟩ := (scopes_injective_iff _).mp inj ⟨expr,.zero⟩
  exact Fin.elim0 i

theorem joint_uses_same_name (ν : Names joint.layout.slots) :
    (joint.layout.scopes ν ⟨0, by decide⟩).nameAt (s := expr) .zero =
    (joint.layout.scopes ν ⟨1, by decide⟩).nameAt (s := expr) .zero :=
  joint.layout.shared ν rfl

theorem wrong_sort : ¬ ∃ p : BindingLayout (signatureOf grammar) [([expr],expr)],
    p.slots = [.base "Level"] := by
  rintro ⟨p,h⟩
  have v : Var p.slots expr := p.route ⟨0, by decide⟩ .zero
  rw [h] at v
  generalize he : expr = s at v
  cases v with
  | zero => exact (by decide : expr ≠ .base "Level") he
  | succ v => cases v

end Controls

end BindingLayout
end Mettapedia.GSLT.LanguageDef
