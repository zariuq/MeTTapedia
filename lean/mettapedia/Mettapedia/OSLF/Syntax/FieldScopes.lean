module

public import Mettapedia.OSLF.Syntax.PartialRenaming

/-!
# Argument scopes for binding signatures

A field can close its surrounding scope and still introduce its own
binders. The scope test below works on the existing sorted terms. Each
position keeps its own sort and each occurrence is visited once.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.FieldScopes

variable {S : Signature} {Γ Δ Θ : Ctx S} {s : S.Srt}

/-- Which fields start with a fresh ambient context? -/
abbrev Policy (S : Signature) := {s : S.Srt} → (op : S.Op s) → Fin (S.arity op).length → Bool

abbrev Access {K : Type} (Γ : List K) := (s : K) → Var Γ s → Bool
def full {K : Type} {Γ : List K} : Access Γ := fun _ _ => true
def shut {K : Type} {Γ : List K} : Access Γ := fun _ _ => false

def under {K : Type} {Γ : List K} (p : Access Γ) : (bs : List K) → Access (bs ++ Γ)
  | [], s, v => p s v
  | _ :: _, _, .zero => true
  | _ :: bs, s, .succ v => under p bs s v

variable (P : Policy S)

mutual
def check : {Γ : Ctx S} → {s : S.Srt} → Access Γ → Term S Γ s → Bool
  | _, _, p, .var v => p _ v
  | _, _, p, .op o args => checkArgs p (P o) args

def checkArgs : {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} →
    Access Γ → (Fin as.length → Bool) → Args S as Γ → Bool
  | _, _, _, _, .nil => true
  | (bs, _) :: _, _, p, cut, .cons head tail =>
    check (under (if cut 0 then shut else p) bs) head &&
      checkArgs p (fun i => cut i.succ) tail
end

abbrev Scoped (Γ : Ctx S) (s : S.Srt) := { t : Term S Γ s // check P full t = true }

variable {P}

/-- Pull an access test back along the partial inverse of an inclusion.
A missing position is forbidden even when all source positions are allowed. -/
def restrict {ρ : Ren S Γ Δ} (st : Strengthener ρ) (p : Access Γ) : Access Δ :=
  fun a x => (st.un a x).any (p a)

theorem restrict_lift {ρ : Ren S Γ Δ} (st : Strengthener ρ) (p : Access Γ) (bs : Ctx S) :
    restrict (st.liftS bs) (under p bs) = under (restrict st p) bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    funext a x
    cases x with
    | zero => rfl
    | succ y =>
      rw [under, ← ih]
      simp only [restrict, Strengthener.liftS, Strengthener.liftUnStep]
      cases (st.liftS bs).un a y <;> rfl

theorem restrict_cut {ρ : Ren S Γ Δ} (st : Strengthener ρ) (p : Access Γ) (c : Bool) :
    restrict st (if c then shut else p) = (if c then shut else restrict st p) := by
  cases c
  · rfl
  · funext a v
    simp only [restrict, shut, ↓reduceIte]
    cases st.un a v <;> rfl

variable (P)

mutual
/-- Checking in the ambient context is exactly checking the body
returned by strengthening. In particular no default value is needed for
an inaccessible variable. -/
theorem check_restrict : ∀ {Γ Δ : Ctx S} {ρ : Ren S Γ Δ} (st : Strengthener ρ)
    (p : Access Γ) {s} (t : Term S Δ s),
    check P (restrict st p) t = (strengthenT st t).any (check P p)
  | _, _, _, _, _, _, .var _ => by simp [check, strengthenT, restrict, Option.any_map]
  | _, _, _, st, p, _, .op o args => by
    rw [check, checkArgs_restrict st p (P o) args, strengthenT]
    cases strengthenA st args <;> rfl

theorem checkArgs_restrict : ∀ {Γ Δ : Ctx S} {ρ : Ren S Γ Δ} (st : Strengthener ρ)
    (p : Access Γ) {as} (cut : Fin (List.length as) → Bool) (ts : Args S as Δ),
    checkArgs P (restrict st p) cut ts = (strengthenA st ts).any (checkArgs P p cut)
  | _, _, _, _, _, _, _, .nil => rfl
  | _, _, _, st, p, (bs, _) :: _, cut, .cons head tail => by
    rw [checkArgs, ← restrict_cut, ← restrict_lift, check_restrict _ _ head,
      checkArgs_restrict st p _ tail, strengthenA]
    cases strengthenT (st.liftS bs) head <;> cases strengthenA st tail <;> simp [checkArgs]
end

theorem factor {ρ : Ren S Γ Δ} (st : Strengthener ρ) (p : Access Γ) (t : Term S Δ s) :
    check P (restrict st p) t = true ↔
      ∃! u, rename ρ u = t ∧ check P p u = true := by
  rw [check_restrict]
  simp only [← strengthenT_eq_some_iff st]
  cases strengthenT st t <;> simp [ExistsUnique]

variable {P}

/-- A renaming need preserve only positions the input was allowed to read. -/
def Maps (p : Access Γ) (q : Access Δ) (ρ : Ren S Γ Δ) : Prop :=
  ∀ a x, p a x = true → q a (ρ a x) = true

theorem Maps.underScope {p : Access Γ} {q : Access Δ} {ρ : Ren S Γ Δ}
    (h : Maps p q ρ) (c : Bool) (bs : Ctx S) :
    Maps (under (if c then shut else p) bs) (under (if c then shut else q) bs)
      (liftRen ρ bs) := by
  induction bs with
  | nil =>
    cases c
    · exact h
    · intro a x allow; cases allow
  | cons b bs ih =>
    intro a x allow
    cases x with
    | zero => rfl
    | succ y => exact ih a y allow

mutual
theorem map_ok : ∀ {Γ Δ : Ctx S} {p : Access Γ} {q : Access Δ} {ρ : Ren S Γ Δ},
    Maps p q ρ → ∀ {s} (t : Term S Γ s),
    check P p t = true → check P q (rename ρ t) = true
  | _, _, _, _, _, h, _, .var x, ok => h _ x ok
  | _, _, _, _, _, h, _, .op o args, ok => mapArgs_ok h (P o) args ok

theorem mapArgs_ok : ∀ {Γ Δ : Ctx S} {p : Access Γ} {q : Access Δ} {ρ : Ren S Γ Δ},
    Maps p q ρ → ∀ {as} (cut : Fin (List.length as) → Bool) (ts : Args S as Γ),
    checkArgs P p cut ts = true → checkArgs P q cut (renameArgs ρ ts) = true
  | _, _, _, _, _, _, _, _, .nil, _ => rfl
  | _, _, _, _, _, h, (bs, _) :: _, cut, .cons head tail, ok => by
    simp only [renameArgs, checkArgs, Bool.and_eq_true] at ok ⊢
    exact ⟨map_ok (h.underScope (cut 0) bs) head ok.1, mapArgs_ok h _ tail ok.2⟩
end

def Sends (P : Policy S) (p : Access Γ) (q : Access Δ) (σ : Sub S Γ Δ) : Prop :=
  ∀ a x, p a x = true → check P q (σ a x) = true

theorem Sends.underScope {p : Access Γ} {q : Access Δ} {σ : Sub S Γ Δ}
    (h : Sends P p q σ) (c : Bool) (bs : Ctx S) :
    Sends P (under (if c then shut else p) bs) (under (if c then shut else q) bs)
      (liftSub σ bs) := by
  induction bs with
  | nil =>
    cases c
    · exact h
    · intro a x allow; cases allow
  | cons b bs ih =>
    intro a x allow
    cases x with
    | zero => rfl
    | succ y =>
      rw [liftSub, weaken]
      exact map_ok (ρ := fun _ v => .succ (t := b) v)
        (q := under (if c then shut else q) (b :: bs))
        (fun _ _ yes => yes) _ (ih _ y allow)

mutual
theorem bind_ok : ∀ {Γ Δ : Ctx S} {p : Access Γ} {q : Access Δ} {σ : Sub S Γ Δ},
    Sends P p q σ → ∀ {s} (t : Term S Γ s),
    check P p t = true → check P q (bind σ t) = true
  | _, _, _, _, _, h, _, .var x, ok => h _ x ok
  | _, _, _, _, _, h, _, .op o args, ok => bindArgs_ok h (P o) args ok

theorem bindArgs_ok : ∀ {Γ Δ : Ctx S} {p : Access Γ} {q : Access Δ} {σ : Sub S Γ Δ},
    Sends P p q σ → ∀ {as} (cut : Fin (List.length as) → Bool) (ts : Args S as Γ),
    checkArgs P p cut ts = true → checkArgs P q cut (bindArgs σ ts) = true
  | _, _, _, _, _, _, _, _, .nil, _ => rfl
  | _, _, _, _, _, h, (bs, _) :: _, cut, .cons head tail, ok => by
    simp only [bindArgs, checkArgs, Bool.and_eq_true] at ok ⊢
    exact ⟨bind_ok (h.underScope (cut 0) bs) head ok.1, bindArgs_ok h _ tail ok.2⟩
end

def emptyRen (S : Signature) (Γ : Ctx S) : Ren S [] Γ := fun _ v => nomatch v

def emptyCut (S : Signature) (Γ : Ctx S) : Strengthener (emptyRen S Γ) where
  un _ _ := none
  un_rho _ w := nomatch w
  rho_un _ _ _ h := by cases h

theorem under_full {K : Type} {Γ : List K} (bs : List K) :
    under (full (Γ := Γ)) bs = full := by
  induction bs with
  | nil => rfl
  | cons _ _ ih =>
    funext a v
    cases v with
    | zero => rfl
    | succ y => rw [under, ih]; rfl

/-- A field which hides its surroundings can contain exactly a body
over its own binders. This also checks nested scope boundaries. -/
theorem sealed_iff (P : Policy S) (bs : Ctx S) (t : Term S (bs ++ Γ) s) :
    check P (under shut bs) t = true ↔
      ∃! u, rename (liftRen (emptyRen S Γ) bs) u = t ∧ check P full u = true := by
  have law := factor P ((emptyCut S Γ).liftS bs) full t
  have h : restrict (emptyCut S Γ) full = shut := by funext a v; rfl
  have e := restrict_lift (emptyCut S Γ) full bs
  rw [h, under_full] at e
  rw [e] at law
  exact law

theorem sealed_fixed (bs : Ctx S) (t : Term S (bs ++ Γ) s)
    (ok : check P (under shut bs) t = true) (σ τ : Sub S Γ Δ) :
    bind (liftSub σ bs) t = bind (liftSub τ bs) t := by
  obtain ⟨body, ⟨rfl, _⟩, _⟩ := (sealed_iff P bs t).mp ok
  rw [bind_rename, bind_rename, liftSub_liftRen, liftSub_liftRen]
  congr 2
  funext a v
  exact nomatch v

namespace Scoped

def var (v : Var Γ s) : Scoped P Γ s := ⟨.var v, rfl⟩

def reindex (ρ : Ren S Γ Δ) (t : Scoped P Γ s) : Scoped P Δ s :=
  ⟨rename ρ t.val, map_ok (fun _ _ _ => rfl) _ t.property⟩

def replace (σ : ∀ a, Var Γ a → Scoped P Δ a) (t : Scoped P Γ s) : Scoped P Δ s :=
  ⟨bind (fun a v => (σ a v).val) t.val, bind_ok (fun a v _ => (σ a v).property) _ t.property⟩

theorem reindex_comp (ρ : Ren S Γ Δ) (τ : Ren S Δ Θ) (t : Scoped P Γ s) :
    reindex τ (reindex ρ t) = reindex (fun a x => τ a (ρ a x)) t :=
  Subtype.ext (rename_comp ρ τ t.val)

theorem replace_id (t : Scoped P Γ s) : replace (fun _ v => var v) t = t :=
  Subtype.ext (bind_id t.val)

theorem replace_comp (σ : ∀ a, Var Γ a → Scoped P Δ a)
    (τ : ∀ a, Var Δ a → Scoped P Θ a) (t : Scoped P Γ s) :
    replace τ (replace σ t) = replace (fun a x => replace τ (σ a x)) t :=
  Subtype.ext (bind_comp (fun a x => (σ a x).val) (fun a x => (τ a x).val) t.val)

end Scoped

end Mettapedia.OSLF.Binding.FieldScopes
