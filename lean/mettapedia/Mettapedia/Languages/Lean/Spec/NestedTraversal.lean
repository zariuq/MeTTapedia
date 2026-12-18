module

public import Mettapedia.Languages.Lean.Spec.NestedDiscovery

/-!
# The binder-sensitive traversal for discovery and replacement
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean Expr

/-- One outermost-first traversal serves both discovery of specializations
and the final replacement using their assigned names. The local depth
does not count the common parameter prefix. -/
def walk {m : Type → Type} [Monad m] [MonadExceptOf Error m]
    (E : Env) (src : InductDecl) (assign : Container → m Name) : Nat → Expr → m Expr
  | k, .app f a =>
    match occurrence E src k (.app f a) with
    | .error err => throwThe Error err
    | .ok (some o) => do return o.image src k (← assign o.container)
    | .ok none => do return .app (← walk E src assign k f) (← walk E src assign k a)
  | k, .lam A b => do return .lam (← walk E src assign k A) (← walk E src assign (k+1) b)
  | k, .forallE A b => do
    return .forallE (← walk E src assign k A) (← walk E src assign (k+1) b)
  | k, .letE A v b => do
    return .letE (← walk E src assign k A) (← walk E src assign k v)
      (← walk E src assign (k+1) b)
  | k, .proj n i s => do return .proj n i (← walk E src assign k s)
  | _, .bvar i => pure (.bvar i)
  | _, .const n us => pure (.const n us)
  | _, .sort u => pure (.sort u)
  | _, .lit l => pure (.lit l)

variable {E : Env} {src : InductDecl} {k : Nat} {f a e : Expr} {rs : List Request}

/-- Every replaced application was resolved at its exact lowered key. -/
theorem walk_hit {o : Occurrence}
    (hit : occurrence E src k (.app f a) = .ok (some o))
    (ok : walk E src (resolve rs) k (.app f a) = .ok e) :
    .app f a = o.original k ∧ ∃ n, (⟨o.container,n⟩ : Request) ∈ rs ∧
        e = o.image src k n := by
  rw [walk, hit] at ok
  obtain ⟨n, hn, he⟩ := bind_ok.mp ok
  exact ⟨(occurrence_sound hit).1, n, resolve_sound hn, (pure_ok.mp he).symm⟩

theorem mentions_appN (names : List Name) (head : Expr) (xs : List Expr) :
    (head.appN xs).mentions names = false ↔
      head.mentions names = false ∧ ∀ x ∈ xs, x.mentions names = false := by
  induction xs generalizing head with
  | nil => simp
  | cons x xs ih => simp [ih, mentions, and_assoc]

theorem mentions_mono {ns ms : List Name} (sub : ∀ n ∈ ns, n ∈ ms) {e : Expr}
    (h : e.mentions ms = false) : e.mentions ns = false := by
  induction e with
  | const n us =>
    rw [mentions, List.any_eq_false] at h ⊢
    exact fun m hm => h m (sub _ hm)
  | app _ _ ih₁ ih₂ | lam _ _ ih₁ ih₂ | forallE _ _ ih₁ ih₂ =>
    rw [mentions, Bool.or_eq_false_iff] at h ⊢
    exact ⟨ih₁ h.1, ih₂ h.2⟩
  | letE _ _ _ ih₁ ih₂ ih₃ =>
    simp only [mentions, Bool.or_eq_false_iff] at h ⊢
    exact ⟨⟨ih₁ h.1.1, ih₂ h.1.2⟩, ih₃ h.2⟩
  | proj _ _ _ ih => exact ih h
  | _ => rfl

/-- If the output contains none of the assigned heads, no assignment
was requested. This works also for the stateful discovery traversal. -/
theorem walk_inert {m : Type → Type} [Monad m] [LawfulMonad m] [MonadExceptOf Error m]
    (assign : Container → m Name) {e' : Expr}
    (ok : walk E src (resolve rs) k e = .ok e')
    (free : e'.mentions (rs.map Request.temporary) = false) :
    walk E src assign k e = pure e' := by
  induction e generalizing k e' with
  | app f a ihf iha =>
    cases occ : occurrence E src k (.app f a) with
    | error err => rw [walk, occ] at ok; cases ok
    | ok found =>
      cases found with
      | some o =>
        obtain ⟨_, n, req, rfl⟩ := walk_hit occ ok
        have no := (mentions_appN _ _ _).mp free |>.1
        rw [mentions, List.any_eq_false] at no
        exact False.elim (no n (List.mem_map.mpr ⟨_,req,rfl⟩) (nameEqB_iff.mpr rfl))
      | none =>
        rw [walk, occ] at ok ⊢
        simp only [bind_ok, pure_ok] at ok
        obtain ⟨x, hx, y, hy, rfl⟩ := ok
        rw [mentions, Bool.or_eq_false_iff] at free
        simp [ihf hx free.1, iha hy free.2]
  | lam _ _ ihA ihb | forallE _ _ ihA ihb =>
    rw [walk] at ok ⊢
    simp only [bind_ok, pure_ok] at ok
    obtain ⟨x, hx, y, hy, rfl⟩ := ok
    rw [mentions, Bool.or_eq_false_iff] at free
    simp [ihA hx free.1, ihb hy free.2]
  | letE _ _ _ ihA ihv ihb =>
    rw [walk] at ok ⊢
    simp only [bind_ok, pure_ok] at ok
    obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := ok
    simp only [mentions, Bool.or_eq_false_iff] at free
    simp [ihA hx free.1.1, ihv hy free.1.2, ihb hz free.2]
  | proj _ _ _ ih =>
    rw [walk] at ok ⊢
    simp only [bind_ok, pure_ok] at ok
    obtain ⟨x, hx, rfl⟩ := ok
    simp [ih hx free]
  | bvar | const | sort | lit =>
    rw [walk] at ok ⊢
    cases pure_ok.mp ok
    rfl

end Mettapedia.Languages.Lean.Spec.Nested
