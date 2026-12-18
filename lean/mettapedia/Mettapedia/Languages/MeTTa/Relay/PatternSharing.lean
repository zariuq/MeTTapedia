module

public import Mettapedia.OSLF.Syntax.ScopedGeneralization
public import Mettapedia.OSLF.Syntax.DisagreementScope

/-!
# Repeated holes, quotation roles and unused nested binders
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.PatternSharing

open Mettapedia.OSLF.Binding Mettapedia.OSLF.Binding.Generalization

inductive Ty where
  | val | obj
  deriving DecidableEq

inductive Ctor : Ty → Type where
  | app : Ctor .val
  | dup : Ctor .val
  | lam : Ctor .val
  | f : Ctor .val
  | g : Ctor .val
  | h : Ctor .val
  | quote : Ctor .obj
  | mix : Ctor .val
  deriving DecidableEq

def arity : ∀ {s}, Ctor s → List (List Ty × Ty)
  | _, .app | _, .dup => [([], .val), ([], .val)]
  | _, .lam => [([.val], .val)]
  | _, .f | _, .g | _, .h | _, .quote => [([], .val)]
  | _, .mix => [([], .val), ([], .obj)]

def language : Signature := ⟨Ty, Ctor, arity⟩
instance : DecidableEq language.Srt := inferInstanceAs (DecidableEq Ty)
instance (s : language.Srt) : DecidableEq (language.Op s) :=
  by
    change Ty at s
    change DecidableEq (Ctor s)
    infer_instance

inductive Role where | run | data
  deriving DecidableEq

def roles : Roles language Role := fun r {_} op _ =>
  match op with
  | .quote => .data
  | _ => r

abbrev one : Ctx language := [Ty.val]
abbrev T := Term language one Ty.val
def x : T := .var .zero
def fx : T := .op Ctor.f (.cons (.var .zero) .nil)
def gx : T := .op Ctor.g (.cons (.var .zero) .nil)
def hx : T := .op Ctor.h (.cons (.var .zero) .nil)

def pair (a b : T) : Term language [] Ty.val :=
  .op Ctor.lam (.cons (.op Ctor.dup (.cons a (.cons b .nil))) .nil)

def sample := common roles .run (pair fx fx) (pair gx gx)

theorem duplicate (a : Values (PairKey language Role)) :
    plug a sample = pair (a .run one Ty.val (fx,gx)) (a .run one Ty.val (fx,gx)) := by
  rfl

theorem no_mixed (a : Values (PairKey language Role)) :
    plug a sample ≠ pair fx gx := by
  rw [duplicate]
  intro eq
  have projections {l r u v : T} (h : pair l r = pair u v) : l = u ∧ r = v := by
    unfold pair at h
    cases h
    exact ⟨rfl,rfl⟩
  have mismatch : fx = gx := (projections eq).1.symm.trans (projections eq).2
  cases mismatch

def mix (a b : T) : T :=
  .op Ctor.mix (.cons a (.cons (.op Ctor.quote (.cons b .nil)) .nil))

def byRole : Values (PairKey language Role) := fun r _ _ xy =>
  match r with
  | .run => xy.1
  | .data => xy.2

theorem distinct_roles :
    plug byRole (common roles .run (mix fx fx) (mix gx gx)) = mix fx gx := by
  rfl

abbrev nested : Ctx language := [Ty.val, Ty.val]
def outer : Term language nested Ty.val := .var (.succ .zero)
def inner : Term language nested Ty.val := .var .zero

theorem omitted_inner :
    (DisagreementScope.picked outer (weaken gx)).strengthener.un Ty.val .zero = none := by
  exact (DisagreementScope.omitted outer (weaken gx) Ty.val .zero).mpr ⟨rfl,rfl⟩

theorem cannot_hide_both :
    ¬ DisagreementScope.Stores outer inner (Strengthener.ofWeaken language Ty.val
        (Γ := one)) := by
  intro store
  have wrong := (DisagreementScope.stores_iff outer inner _).mp store Ty.val .zero rfl
  have missing := ((DisagreementScope.omitted _ _ _ _).mp wrong).2
  exact Nat.one_ne_zero missing

end Mettapedia.Languages.MeTTa.Relay.PatternSharing
