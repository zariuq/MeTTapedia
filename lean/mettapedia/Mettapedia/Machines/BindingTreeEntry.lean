module

public import Mettapedia.Machines.BindingTreeDependencies

/-!
# Deferred abstraction followed by delayed application

A sequence of curried abstractions is built outermost key first.
The environment for the body is nearest key first. After gathering
and entering all arguments, the delayed machine reads back exactly
the simultaneous named replacement. If the original tree had no
ambient indices this is also a legal contextual graft.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees.Abstraction

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open ScopedApplication
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.GraftSemantics

variable {H K : Type} [DecidableEq K]

mutual
theorem scope (xs : List K) (d : Nat) : ∀ t : Syntax H K,
    Term.supportedAt (d+xs.length) (close xs d t) = Term.supportedAt d t
  | .idx i => by
    by_cases small : i < d
    · simp [Term.supportedAt,close,small,show i < d+xs.length by omega]
    · simp [Term.supportedAt,close,small]
  | .node (.inr key) .nil => by
    rw [close,resolve]
    cases hit : find key xs with
    | none => rfl
    | some i =>
      have within := (List.getElem?_eq_some_iff.mp (find_slot hit)).1
      simp [Term.supportedAt,Term.Fields.supportedAt,within]
  | .node (.inl op) fs => scopeFields xs d fs
  | .node (.inr key) (.cons n b rest) => by
    rw [close,Term.supportedAt,Term.Fields.supportedAt,scopeFields xs d rest,
      show d+xs.length+n=d+n+xs.length by omega,scope xs (d+n) b]
    rfl

theorem scopeFields (xs : List K) (d : Nat) : ∀ fs : Children H K,
    Term.Fields.supportedAt (d+xs.length) (closeFields xs d fs) = Term.Fields.supportedAt d fs
  | .nil => rfl
  | .cons n b rest => by
    rw [closeFields,Term.Fields.supportedAt,scopeFields xs d rest,
      show d+xs.length+n=d+n+xs.length by omega,scope xs (d+n) b]
    rfl
end

namespace Builder

def lam (h : H) (k : K) (p : Builder H K) : Builder H K :=
  node h (cons [k] p nil)

def app (h : H) (p q : Builder H K) : Builder H K :=
  node h (cons [] p (cons [] q nil))

theorem lam_ok (h : H) (k : K) {p : Builder H K} {e : Syntax H K} (body : Realizes p e) :
    Realizes (lam h k p) (.node (.inl h) (.cons 1 (close [k] 0 e) .nil)) :=
  node_ok h (cons_ok [k] body nil_ok)

theorem app_ok (h : H) {p q : Builder H K} {e a : Syntax H K}
    (f : Realizes p e) (x : Realizes q a) :
    Realizes (app h p q) (.node (.inl h) (.cons 0 e (.cons 0 a .nil))) := by
  simpa only [app,close_empty,List.length_nil] using node_ok h (cons_ok [] f (cons_ok [] x nil_ok))

def telescope (h : H) (keys : List K) (p : Builder H K) :=
  keys.foldr (lam h) p

theorem force (h : H) (keys : List K) (p : Builder H K) (F : Frame K) :
    telescope h keys p F =
      Signature.binders (.inl h) (p (F.enter keys.reverse)) keys.length := by
  induction keys generalizing F with
  | nil => rfl
  | cons key more ih =>
    rw [List.reverse_cons,List.length_cons,Signature.binders]
    simp only [telescope,List.foldr_cons,lam,node,cons,nil] at *
    rw [ih]
    simp [Frame.enter]

theorem render (h : H) (keys : List K) {p : Builder H K} {e : Syntax H K}
    (body : Realizes p e) :
    telescope h keys p .empty =
      Signature.binders (.inl h) (close keys.reverse 0 e) keys.length := by
  rw [force,body (Frame.from_names _)]

variable [SizeOf H] [SizeOf K] {p : Builder H K} {e : Syntax H K}
  {h : H} {keys : List K} {args : List (Syntax H K)}

theorem enter (S : Signature (Sum H K)) (tag : S.role (.inl h) = .abstraction)
    (arity : args.length = keys.length) (body : Realizes p e) :
    ∃ t, advance S.inspect (args.length + args.length)
        (load (S.language.spine (telescope h keys p .empty) args)) = some t ∧
      S.language.readback t = replaceNames (lookup keys.reverse args.reverse) 0 e := by
  rw [render h keys body,← arity]
  exact ⟨_,S.language.telescope args (S.opens tag _ _),
    read_after_entry S (by simpa using arity) e⟩

omit [SizeOf H] [SizeOf K] in
theorem graft_result (arity : args.length = keys.length) (body : Realizes p e)
    (closed : Term.supportedAt 0 e) :
    graft args.length args.reverse (p (Frame.empty.enter keys.reverse)) =
      some (replaceNames (lookup keys.reverse args.reverse) 0 e) := by
  have bound : Term.supportedAt args.reverse.length (close keys.reverse 0 e) := by
    simpa [arity,closed] using scope keys.reverse 0 e
  have answer := fill_graft _ _ bound
  rw [List.length_reverse,open_close (by simpa using arity : args.reverse.length = keys.reverse.length)]
    at answer
  rw [body (Frame.from_names _)]
  exact answer

end Builder

end Mettapedia.Machines.Delayed.BindingTrees.Abstraction

