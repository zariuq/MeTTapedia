module

public import Mettapedia.OSLF.Syntax.PartialRenaming

/-!
# Shared generalization at fixed binding interfaces

A hole denotes a term open in the context of its occurrence. Demands
at distinct roles, contexts or result sorts have distinct families of
parameters. Within each family a disagreement pair is the memo key.
This is structural generalization, not generalization modulo conversion
or arbitrary higher-order substitution.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.Generalization

abbrev Roles (S : Signature) (R : Type) := R → {s : S.Srt} → S.Op s → ℕ → R

abbrev Keys (S : Signature) (R : Type) := R → Ctx S → S.Srt → Type

variable {S : Signature} {R : Type}

mutual
inductive Pattern {S : Signature} {R : Type} (roles : Roles S R) (K : Keys S R) : R → Ctx S → S.Srt → Type where
  | slot {r Γ s} : Var Γ s → Pattern roles K r Γ s
  | node {r Γ s} (o : S.Op s) :
      Fields roles K (roles r o) 0 (S.arity o) Γ → Pattern roles K r Γ s
  | hole {r Γ s} : K r Γ s → Pattern roles K r Γ s

inductive Fields {S : Signature} {R : Type} (roles : Roles S R) (K : Keys S R) :
    (ℕ → R) → ℕ → List (List S.Srt × S.Srt) → Ctx S → Type where
  | nil {f n Γ} : Fields roles K f n [] Γ
  | cons {f n bs s rest Γ} :
      Pattern roles K (f n) (bs ++ Γ) s → Fields roles K f (n+1) rest Γ →
      Fields roles K f n ((bs,s) :: rest) Γ
end

variable {roles : Roles S R} {K L : Keys S R}

abbrev Values (K : Keys S R) := ∀ r Γ s, K r Γ s → Term S Γ s

mutual
def plug (a : Values K) : ∀ {r Γ s}, Pattern roles K r Γ s → Term S Γ s
  | _,_,_, .slot v => .var v
  | _,_,_, .hole k => a _ _ _ k
  | _,_,_, .node o xs => .op o (plugFields a xs)

def plugFields (a : Values K) : ∀ {f n as Γ}, Fields roles K f n as Γ → Args S as Γ
  | _,_,_,_, .nil => .nil
  | _,_,_,_, .cons x xs => .cons (plug a x) (plugFields a xs)
end

abbrev Refinement (roles : Roles S R) (K L : Keys S R) :=
  ∀ r Γ s, K r Γ s → Pattern roles L r Γ s

mutual
def specialize (b : Refinement roles K L) :
    ∀ {r Γ s}, Pattern roles K r Γ s → Pattern roles L r Γ s
  | _,_,_, .slot v => .slot v
  | _,_,_, .hole k => b _ _ _ k
  | _,_,_, .node o xs => .node o (specializeFields b xs)

def specializeFields (b : Refinement roles K L) :
    ∀ {f n as Γ}, Fields roles K f n as Γ → Fields roles L f n as Γ
  | _,_,_,_, .nil => .nil
  | _,_,_,_, .cons x xs => .cons (specialize b x) (specializeFields b xs)
end

def PairKey (S : Signature) (R : Type) : Keys S R :=
  fun _ Γ s => Term S Γ s × Term S Γ s

def read (side : Bool) : Values (PairKey S R) :=
  fun _ _ _ xy => if side then xy.1 else xy.2

variable [∀ s, DecidableEq (S.Op s)]

mutual
def common (roles : Roles S R) : ∀ (r : R) {Γ s},
    Term S Γ s → Term S Γ s → Pattern roles (PairKey S R) r Γ s
  | _,_,_, .var v, .var w =>
    if v = w then .slot v else .hole (Term.var v, Term.var w)
  | r,_,_, .op o xs, .op p ys =>
    if eq : p = o then
      .node o (commonFields roles (roles r o) 0 xs (eq ▸ ys))
    else .hole (Term.op o xs, Term.op p ys)
  | _,_,_, .op o xs, .var v => .hole (Term.op o xs, Term.var v)
  | _,_,_, .var v, .op o xs => .hole (Term.var v, Term.op o xs)

def commonFields (roles : Roles S R) : ∀ (f : ℕ → R) (n : ℕ) {as Γ},
    Args S as Γ → Args S as Γ → Fields roles (PairKey S R) f n as Γ
  | _,_,_,_, .nil, .nil => .nil
  | f,n,_,_, .cons x xs, .cons y ys =>
    .cons (common roles (f n) x y) (commonFields roles f (n+1) xs ys)
end

mutual
theorem recover (side : Bool) : ∀ (r : R) {Γ s} (x y : Term S Γ s),
    plug (read side) (common roles r x y) = if side then x else y
  | _,_,_, .var v, .var w => by
    by_cases h : v = w
    · subst w
      simp [common, plug]
    · simp [common, h, plug, read]
  | _,_,_, .op o xs, .op p ys => by
    by_cases h : p = o
    · subst p
      simp only [common, ↓reduceDIte, plug, recoverFields side]
      cases side <;> rfl
    · simp [common, h, plug, read]
  | _,_,_, .op _ _, .var _ => by simp [common, plug, read]
  | _,_,_, .var _, .op _ _ => by simp [common, plug, read]

theorem recoverFields (side : Bool) : ∀ (f : ℕ → R) (n : ℕ) {as Γ} (xs ys : Args S as Γ),
    plugFields (read side) (commonFields roles f n xs ys) = if side then xs else ys
  | _,_,_,_, .nil, .nil => by simp [commonFields, plugFields]
  | _,_,_,_, .cons x xs, .cons y ys => by
    simp only [commonFields, plugFields, recover side, recoverFields side]
    cases side <;> rfl
end

def factor (roles : Roles S R) (a b : Values K) : Refinement roles K (PairKey S R) :=
  fun r Γ s k => common roles r (a r Γ s k) (b r Γ s k)

mutual
theorem refine_to_common (a b : Values K) :
    ∀ {r Γ s} (p : Pattern roles K r Γ s),
    specialize (factor roles a b) p = common roles r (plug a p) (plug b p)
  | _,_,_, .slot v => by simp [specialize, plug, common]
  | _,_,_, .hole _ => rfl
  | _,_,_, .node o xs => by
    simp only [specialize, plug, common, ↓reduceDIte, refine_fields a b]

theorem refine_fields (a b : Values K) :
    ∀ {f n as Γ} (xs : Fields roles K f n as Γ),
    specializeFields (factor roles a b) xs = commonFields roles f n (plugFields a xs) (plugFields b xs)
  | _,_,_,_, .nil => rfl
  | _,_,_,_, .cons x xs => by
    simp only [specializeFields, plugFields, commonFields, refine_to_common a b, refine_fields a b]
end

/-- Least common generalization among patterns whose parameters
respect the very same roles and binding interfaces. -/
theorem least {r Γ s} {x y : Term S Γ s} (p : Pattern roles K r Γ s)
    (a b : Values K) (left : plug a p = x) (right : plug b p = y) :
    ∃ k : Refinement roles K (PairKey S R), specialize k p = common roles r x y :=
  ⟨factor roles a b, by rw [refine_to_common, left, right]⟩

end Mettapedia.OSLF.Binding.Generalization
