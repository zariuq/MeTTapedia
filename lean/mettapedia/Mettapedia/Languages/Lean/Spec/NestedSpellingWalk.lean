module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingAgreement
public import Mettapedia.Languages.Lean.Spec.NestedScan

/-!
# Paired discovery and replacement

Both uses of a nested parameter pass through the same traversal.
A successful replacement consults a key with its complete argument
spelling. Where the prefix is recoverable, both discovery in the
stateful queue and replacement in a fixed table commute with erasure.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling

open _root_.Lean (Name)

def visit {m : Type → Type} [Monad m] [MonadExceptOf Error m]
    (E : Env) (src : InductDecl) (issue : Key → m Name) : Nat → Term → m Expr
  | k,.app f a =>
    match query E src k (.app f a) with
    | .error err => throwThe Error err
    | .ok (some h) => do return h.erase.image src k (← issue h.key)
    | .ok none => do return .app (← visit E src issue k f) (← visit E src issue k a)
  | k,.lam _ A b => do return .lam (← visit E src issue k A) (← visit E src issue (k+1) b)
  | k,.forallE _ A b => do return .forallE (← visit E src issue k A) (← visit E src issue (k+1) b)
  | k,.letE _ _ A v b => do
    return .letE (← visit E src issue k A) (← visit E src issue k v) (← visit E src issue (k+1) b)
  | k,.proj n i t => do return .proj n i (← visit E src issue k t)
  | k,.mdata _ t => visit E src issue k t
  | _,.bvar i => pure (.bvar i)
  | _,.const n ls => pure (.const n ls)
  | _,.sort u => pure (.sort u)
  | _,.lit v => pure (.lit v)

/-- Sites under an already selected parameter are left for the
constructors specialized by that parameter. -/
def sites (E : Env) (src : InductDecl) : Nat → Term → List Key
  | k,.app f a =>
    match query E src k (.app f a) with
    | .ok (some h) => [h.key]
    | .ok none => sites E src k f ++ sites E src k a
    | .error _ => []
  | k,.lam _ A b | k,.forallE _ A b => sites E src k A ++ sites E src (k+1) b
  | k,.letE _ _ A v b => sites E src k A ++ sites E src k v ++ sites E src (k+1) b
  | k,.proj _ _ t | k,.mdata _ t => sites E src k t
  | _,_ => []

/-- A sufficient syntactic domain for the ordinary spine reader. -/
def Term.visible : Term → Bool
  | .app f a => f.direct && f.visible && a.visible
  | .lam _ A b | .forallE _ A b => A.visible && b.visible
  | .letE _ _ A v b => A.visible && v.visible && b.visible
  | .proj _ _ t | .mdata _ t => t.visible
  | _ => true

variable {E : Env} {src : InductDecl} {k fuel : Nat} {t : Term} {q : Book} {χ : Decoder}

theorem visit_hit {f a : Term} {h : Hit} {out : Expr}
    (hit : query E src k (.app f a) = .ok (some h))
    (ok : visit E src (lookupKey E q) k (.app f a) = .ok out) :
    Term.app f a = h.original k ∧
      ∃ n, (⟨⟨h.key.erase,n⟩,h.key.args⟩ : Entry) ∈ q.entries ∧
        out = h.erase.image src k n := by
  rw [visit,hit] at ok
  obtain ⟨n,selected,result⟩ := bind_ok.mp ok
  exact ⟨(query_sound hit).1,n,lookupKey_sound selected,(pure_ok.mp result).symm⟩

/-- Behaviours of the two readers can be compared one effect at
a time. Discovery changes two queues. Resolution returns plain terms. -/
structure Link (m n : Type → Type) [Monad m] [Monad n]
    [MonadExceptOf Error m] [MonadExceptOf Error n] where
  relates : {α : Type} → m α → n α → Prop
  done : ∀ {α : Type} (a : α), relates (pure a) (pure a)
  fail : ∀ {α : Type} (e : Error),
    relates (throwThe Error e : m α) (throwThe Error e : n α)
  bind : ∀ {α β : Type} {x : m α} {y : n α} {f : α → m β} {g : α → n β},
    relates x y → (∀ a, relates (f a) (g a)) → relates (x >>= f) (y >>= g)

theorem visit_link {m n : Type → Type} [Monad m] [Monad n]
    [MonadExceptOf Error m] [MonadExceptOf Error n]
    (link : Link m n) {issue : Key → m Name} {ask : Container → n Name}
    (heads : t.visible)
    (step : ∀ key ∈ sites E src k t, link.relates (issue key) (ask key.erase)) :
    link.relates (visit E src issue k t) (walk E src ask k t.erase) := by
  induction t generalizing k with
  | app f a l r =>
    simp only [Term.visible,Bool.and_eq_true] at heads
    have read : occurrence E src k (.app f.erase a.erase) =
        (query E src k (.app f a)).map (Option.map Hit.erase) :=
      (query_erase E src k (t := .app f a) heads.1.1).symm
    rw [visit,Term.erase,walk,read]
    cases hit : query E src k (.app f a) with
    | error err => exact link.fail err
    | ok found =>
      cases found with
      | some o =>
        apply link.bind (step o.key (by simp [sites,hit]))
        intro name
        exact link.done _
      | none =>
        simp only [sites,hit,List.forall_mem_append] at step
        exact link.bind (l heads.1.2 step.1) fun _ =>
          link.bind (r heads.2 step.2) fun _ => link.done _
  | lam _ A b l r | forallE _ A b l r =>
    rw [visit,Term.erase,walk]
    simp only [Term.visible,Bool.and_eq_true] at heads
    simp only [sites,List.forall_mem_append] at step
    exact link.bind (l heads.1 step.1) fun _ =>
      link.bind (r heads.2 step.2) fun _ => link.done _
  | letE _ _ A v b l mid r =>
    rw [visit,Term.erase,walk]
    simp only [Term.visible,Bool.and_eq_true] at heads
    simp only [sites,List.forall_mem_append] at step
    exact link.bind (l heads.1.1 step.1.1) fun _ =>
      link.bind (mid heads.1.2 step.1.2) fun _ =>
        link.bind (r heads.2 step.2) fun _ => link.done _
  | proj n i t ih =>
    rw [visit,Term.erase,walk]
    exact link.bind (ih heads step) fun _ => link.done _
  | mdata _ t ih => exact ih heads step
  | bvar | const | sort | lit => rw [visit,Term.erase,walk]; exact link.done _

def collecting (χ : Decoder) : Link (Process Book) (Process Queue) :=
  ⟨Commutes χ,Commutes.done,Commutes.fail,Commutes.bind⟩

def resolving : Link (Except Error) (Except Error) where
  relates := Eq
  done _ := rfl
  fail _ := rfl
  bind := by
    intro α β x y f g before next
    rw [before,funext next]

theorem visit_assign (heads : t.visible)
    (covered : ∀ key ∈ sites E src k t, key.supported E χ) :
    Commutes χ (visit E src (assign E fuel) k t) (walk E src (register E fuel) k t.erase) :=
  visit_link (collecting χ) heads fun key h => Commutes.entry (covered key h) _

theorem visit_resolve (heads : t.visible) (book : q.supported χ)
    (covered : ∀ key ∈ sites E src k t, key.supported E χ) :
    visit E src (lookupKey E q) k t = walk E src (resolve q.erase.requests) k t.erase := by
  apply visit_link resolving heads
  intro key h
  change resolve (q.view E key).requests key.erase = resolve q.erase.requests key.erase
  rw [visible book (covered key h)]

/-- A full single-telescope criterion. The input compares keys and
their siblings, without inspecting the result of either search. -/
theorem discovery (heads : t.visible)
    (clear : Unambiguous (together E q (sites E src k t))) :
    ((visit E src (assign E fuel) k t).run q).map (fun p => (p.1,p.2.erase)) =
      (walk E src (register E fuel) k t.erase).run q.erase ∧
    visit E src (lookupKey E q) k t = walk E src (resolve q.erase.requests) k t.erase := by
  obtain ⟨read,prior,each⟩ := (together_iff ..).mp clear
  exact ⟨(visit_assign heads each q prior).1, visit_resolve heads prior each⟩

end Mettapedia.Languages.Lean.Spec.Nested.Spelling
