module

public import Mettapedia.Languages.Lean.Spec.Versions.ContextAction

/-!
# Moving a typing across two placements of the same dependent context

Gaps are insertions at arbitrary depths, starting from the end of the list.
The insertion lifts the domains and values of newer declarations in their own
scopes. Two placements may have different depths, entries, and lengths.

The source premise is a derivation after the omitted rows have been replaced
by inhabited assumptions. Its construction requires a separate argument about
the reads of a derivation. The result here removes these rows by substitution
and inserts the destination rows by weakening. This works also for a judgment
whose permissions depend on a particular revision.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.ContextPlacement

open Mettapedia.Languages.Lean.Spec Lean4Lean
open _root_.Lean (DefinitionSafety)

structure Gap where
  cut : Nat
  entry : LocalDecl

def insertRow (d : LocalDecl) : Nat → List LocalDecl → Option (List LocalDecl)
  | 0, Γ => some (d :: Γ)
  | _+1, [] => none
  | k+1, e :: Γ => (insertRow d k Γ).map (fun Δ => e.liftN 1 k :: Δ)

def place : List Gap → List LocalDecl → Option (List LocalDecl)
  | [], Γ => some Γ
  | g :: gs, Γ => (place gs Γ).bind (insertRow g.entry g.cut)

def embed : List Gap → Expr → Expr
  | [], e => e
  | g :: gs, e => (embed gs e).liftN 1 g.cut

def slot : List Gap → Nat → Nat
  | [], i => i
  | g :: gs, i => liftVar 1 (slot gs i) g.cut

def padding : LocalDecl := .cdecl (.sort (.succ .zero))

def mask (p : List Gap) : List Gap := p.map fun g => { g with entry := padding }

/-- A candidate inverse on terms. Checking the forward image is essential
when the input might mention a gap. -/
def project : List Gap → Expr → Expr
  | [], e => e
  | g :: gs, e => project gs (e.inst (.sort .zero) g.cut)

theorem project_embed (p : List Gap) (e : Expr) : project p (embed p e) = e := by
  induction p with
  | nil => rfl
  | cons g gs ih => rw [project, embed, Expr.inst_lift_self, ih]

theorem embed_injective (p : List Gap) {s t : Expr} (eq : embed p s = embed p t) : s = t := by
  simpa only [project_embed] using congrArg (project p) eq

theorem in_image (p : List Gap) (e : Expr) :
    embed p (project p e) = e ↔ ∃ x, embed p x = e := by
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨x, rfl⟩
    rw [project_embed]

theorem embed_bvar (p : List Gap) (i : Nat) :
    embed p (.bvar i) = .bvar (slot p i) := by
  induction p with
  | nil => rfl
  | cons g gs ih => rw [embed, ih]; rfl

theorem slot_strict (p : List Gap) {i j : Nat} (lt : i < j) : slot p i < slot p j := by
  induction p with
  | nil => exact lt
  | cons g gs ih =>
    simp only [slot, liftVar]
    split <;> split <;> omega

theorem embed_mask (p : List Gap) (e : Expr) : embed (mask p) e = embed p e := by
  induction p with
  | nil => rfl
  | cons g gs ih =>
    change (embed (mask gs) e).liftN 1 g.cut = _
    rw [ih, embed]

variable {Γ Δ Ω : List LocalDecl} {d : LocalDecl} {k : Nat} {p q : List Gap}
    {x y A : Expr} {i : Nat}

theorem insert_lifts (atCut : insertRow d k Γ = some Δ) : LiftCtx 1 k Γ Δ := by
  induction k generalizing Γ Δ with
  | zero => simp [insertRow] at atCut; subst Δ; exact .one
  | succ k ih =>
    cases Γ with
    | nil => simp [insertRow] at atCut
    | cons e Γ =>
      rw [insertRow, Option.map_eq_some_iff] at atCut
      obtain ⟨_,h,rfl⟩ := atCut
      exact .succ (ih h)

private theorem restores (d : LocalDecl) (v : Expr) (k : Nat) :
    (d.liftN 1 k).inst v k = d := by
  cases d <;> simp only [LocalDecl.inst, LocalDecl.liftN, Expr.inst_lift_self]

theorem insert_removable (atCut : insertRow d k Γ = some Δ) (v : Expr) :
    ∃ tail, InstCtx tail d v k Δ Γ := by
  induction k generalizing Γ Δ with
  | zero => simp [insertRow] at atCut; subst Δ; exact ⟨_, .zero⟩
  | succ k ih =>
    cases Γ with
    | nil => simp [insertRow] at atCut
    | cons e Γ =>
      rw [insertRow, Option.map_eq_some_iff] at atCut
      obtain ⟨_,h,rfl⟩ := atCut
      obtain ⟨tail,below⟩ := ih h
      exact ⟨tail, by simpa only [restores] using (below.succ (d := e.liftN 1 k))⟩

theorem types (fits : place p Γ = some Δ) (read : LocalTyLookup Γ i A) :
    LocalTyLookup Δ (slot p i) (embed p A) := by
  induction p generalizing Δ with
  | nil => simp [place] at fits; subst Δ; exact read
  | cons g gs ih =>
    rw [place, Option.bind_eq_some_iff] at fits
    obtain ⟨_,smaller,h⟩ := fits
    exact LocalTyLookup.weakN (insert_lifts h) (ih smaller)

theorem values (fits : place p Γ = some Δ) (read : LocalValLookup Γ i x A) :
    LocalValLookup Δ (slot p i) (embed p x) (embed p A) := by
  induction p generalizing Δ with
  | nil => simp [place] at fits; subst Δ; exact read
  | cons g gs ih =>
    rw [place, Option.bind_eq_some_iff] at fits
    obtain ⟨_,smaller,h⟩ := fits
    exact LocalValLookup.weakN (insert_lifts h) (ih smaller)

/-- The only substitution needed is a proof that the padding type has
an inhabitant in every context. -/
structure Laws (J : List LocalDecl → Expr → Expr → Expr → Prop) : Prop where
  weaken : ∀ {Γ Δ k x y A}, LiftCtx 1 k Γ Δ → J Γ x y A →
    J Δ (x.liftN 1 k) (y.liftN 1 k) (A.liftN 1 k)
  remove : ∀ {tail Γ Δ k x y A}, InstCtx tail padding (.sort .zero) k Δ Γ →
    J Δ x y A → J Γ (x.inst (.sort .zero) k) (y.inst (.sort .zero) k) (A.inst (.sort .zero) k)

variable {J : List LocalDecl → Expr → Expr → Expr → Prop}

theorem Laws.increase (laws : Laws J) (fits : place p Γ = some Δ) (h : J Γ x y A) :
    J Δ (embed p x) (embed p y) (embed p A) := by
  induction p generalizing Δ with
  | nil => simp [place] at fits; subst Δ; exact h
  | cons g gs ih =>
    rw [place, Option.bind_eq_some_iff] at fits
    obtain ⟨_,smaller,cut⟩ := fits
    exact laws.weaken (insert_lifts cut) (ih smaller)

theorem Laws.masked_iff (laws : Laws J) (fits : place (mask p) Γ = some Δ) :
    J Δ (embed p x) (embed p y) (embed p A) ↔ J Γ x y A := by
  constructor
  · induction p generalizing Δ with
    | nil => simp [place, mask] at fits; subst Δ; exact id
    | cons g gs ih =>
      change (place (mask gs) Γ).bind (insertRow padding g.cut) = some Δ at fits
      rw [Option.bind_eq_some_iff] at fits
      obtain ⟨_,smaller,cut⟩ := fits
      obtain ⟨_,erase⟩ := insert_removable cut (.sort .zero)
      intro h
      apply (ih smaller)
      simpa only [embed, Expr.inst_lift_self] using laws.remove erase h
  · intro h
    simpa only [embed_mask] using laws.increase fits h

theorem Laws.reuse (laws : Laws J)
    (source : place (mask p) Γ = some Δ) (target : place q Γ = some Ω)
    (checked : J Δ (embed p x) (embed p y) (embed p A)) :
    J Ω (embed q x) (embed q y) (embed q A) :=
  laws.increase target ((laws.masked_iff source).mp checked)

theorem typed {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {s : DefinitionSafety} (closed : EnvClosed E eqs) :
    Laws (TypedDefEq ext pg E eqs U s) where
  weaken cut h := h.weakN closed cut
  remove erase h := h.instN closed (d₀ := padding) (TypedDefEq.sortDF trivial trivial rfl) erase

theorem revision {t : Revision.Theory} {U : Nat} {s : DefinitionSafety}
    (closed : EnvClosed t.visible t.equations) : Laws (Revision.Derives t U s) where
  weaken cut h := h.weakN closed cut
  remove erase h := h.supply closed (d := padding) (Revision.Derives.sortDF trivial trivial rfl) erase

/-! ## Controls -/

/-- The new definition points across an inserted row at the original local.
Its own value stays one binder closer to that local than the lookup result. -/
theorem crossing_definition :
    let S := Expr.sort .zero
    let Δ := [LocalDecl.ldecl S (.bvar 1), padding, .cdecl S]
    LocalValLookup Δ 0 (.bvar 2) S ∧ ¬ LocalValLookup Δ 0 (.bvar 1) S := by
  intro S Δ
  let p : List Gap := [⟨1,padding⟩]
  let Γ := [LocalDecl.ldecl S (.bvar 0), .cdecl S]
  have atZero : LocalValLookup Γ 0 (.bvar 1) S := .zero
  have fits : place p Γ = some Δ := rfl
  refine ⟨values fits atZero, ?_⟩
  intro wrong
  unfold Δ S at wrong
  cases wrong

theorem gap_not_representable (d : LocalDecl) (k : Nat) :
    ¬ ∃ x, embed [⟨k,d⟩] x = .bvar k := by
  rw [← in_image]
  simp only [embed, project, Expr.inst_bvar_self]
  intro bad
  cases bad

theorem past_end (d : LocalDecl) : place [⟨1,d⟩] [] = none := rfl

end Mettapedia.Machines.Places.ContextPlacement
