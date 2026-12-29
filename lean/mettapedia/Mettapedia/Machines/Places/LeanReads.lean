module

public import Mettapedia.Machines.Places.ContextReads
public import Mettapedia.Machines.Places.ContextPlacement

/-!
# Local questions in Lean's typed conversion rules

Typing a variable reads the domain. Reducing a local definition also
reads its value. Every revision-sensitive derivation is obtainable
with a finite list of such questions. A derivation accompanied by that
information can be moved without looking through the syntax of its
conclusion for hidden proof dependencies.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.LeanReads

open Mettapedia.Languages.Lean.Spec Lean4Lean ContextReads ContextPlacement
open _root_.Lean (DefinitionSafety)
open Revision (Derives Theory)

inductive Aspect
  | domain
  | definition
  deriving DecidableEq

def view : Aspect → LocalDecl → LocalDecl
  | .domain, d => .cdecl d.type
  | .definition, d => d

variable {Γ Δ Ω : List LocalDecl} {i : Nat} {x y v A : Expr}
    {U : Nat} {s : DefinitionSafety} {t : Theory}

private theorem type_move (h : LocalTyLookup Γ i A) :
    reply view Δ (i,.domain) = reply view Γ (i,.domain) → LocalTyLookup Δ i A := by
  induction h generalizing Δ with
  | zeroC | zeroL =>
    cases Δ with
    | nil => intro e; cases e
    | cons d Δ =>
      cases d <;> simp only [reply, List.getElem?_cons_zero, Option.map_some, view, LocalDecl.type,
        Option.some.injEq, LocalDecl.cdecl.injEq] <;> rintro rfl
      · exact .zeroC
      · exact .zeroL
  | succ _ ih =>
    cases Δ with
    | nil => intro e; cases ih (Δ := []) e
    | cons d Δ => exact fun e => .succ (ih (Δ := Δ) e)

private theorem value_move (h : LocalValLookup Γ i v A) :
    reply view Δ (i,.definition) = reply view Γ (i,.definition) → LocalValLookup Δ i v A := by
  induction h generalizing Δ with
  | zero =>
    cases Δ with
    | nil => intro e; cases e
    | cons d Δ =>
      intro e
      have eq := Option.some.inj e
      change d = LocalDecl.ldecl _ _ at eq
      subst d
      exact .zero
  | succ _ ih =>
    cases Δ with
    | nil => intro e; cases ih (Δ := []) e
    | cons d Δ => exact fun e => .succ (ih (Δ := Δ) e)

theorem type_at (h : LocalTyLookup Γ i A) :
    Uses view Γ [(i,.domain)] (fun Δ => Derives t U s Δ (.bvar i) (.bvar i) A) :=
  .map (P := fun Δ => reply view Δ (i,.domain) = reply view Γ (i,.domain))
    (fun _ eq => .bvar (type_move h eq)) (.ask _)

theorem value_at (h : LocalValLookup Γ i v A) :
    Uses view Γ [(i,.definition)] (fun Δ => Derives t U s Δ (.bvar i) v A) :=
  .map (P := fun Δ => reply view Δ (i,.definition) = reply view Γ (i,.definition))
    (fun _ eq => .bvarZeta (value_move h eq)) (.ask _)

private theorem finite_guards {n : Nat} {p q r : Fin n → Prop}
    {P : Fin n → List LocalDecl → Prop}
    (h : ∀ i, p i → q i → r i → Tracked view Γ (P i)) :
    Tracked view Γ (fun Δ => ∀ i, p i → q i → r i → P i Δ) :=
  .family fun i => .onlyIf fun a => .onlyIf fun b => .onlyIf (h i a b)

/-- Projecting a field can involve proofs for each earlier field.
Only those whose side conditions hold contribute questions. The
uniqueness rule introduces two binders and discharges both. -/
theorem tracked (h : Derives t U s Γ x y A) :
    Tracked view Γ (fun Δ => Derives t U s Δ x y A) := by
  induction h with
  | bvar h => exact ⟨_,type_at h⟩
  | symm _ ih => exact ih.map fun _ => .symm
  | trans _ _ left right => exact left.join right fun _ => .trans
  | sortDF a b e => exact .pure fun _ => .sortDF a b e
  | constDF a b c d e f g => exact .pure fun _ => .constDF a b c d e f g
  | appDF _ _ fn arg => exact fn.join arg fun _ => .appDF
  | lamDF _ _ A b => exact A.join b.under fun _ => .lamDF
  | forallEDF _ _ A b => exact A.join b.under fun _ => .forallEDF
  | defeqDF _ _ cast value => exact cast.join value fun _ => .defeqDF
  | beta _ _ fn arg => exact fn.under.join arg fun _ => .beta
  | eta _ fn => exact fn.map fun _ => .eta
  | proofIrrel _ _ _ prop left right =>
    exact prop.join (left.pair right) fun _ p e => .proofIrrel p e.1 e.2
  | delta a b c d e f g => exact .pure fun _ => .delta a b c d e f g
  | extra a b c d e f g => exact .pure fun _ => .extra a b c d e f g
  | bvarZeta h => exact ⟨_,value_at h⟩
  | letDF _ _ _ ty val body =>
    exact (ty.pair val).join body.under fun _ p b => .letDF p.1 p.2 b
  | zeta _ _ val body => exact val.join body.under fun _ => .zeta
  | natLitDF installed _ ih => exact ih.map fun _ => .natLitDF installed
  | strLitDF rev installed _ ih => exact ih.map fun _ => .strLitDF rev installed
  | projDF enabled found ctor ty _ arity lt params indices width levels within scopeCtor _ _
      n d b start parts next _ last _ allowed header sorts obj deps field =>
    have first := (Tracked.onlyIf header).pair (sorts.pair obj)
    exact first.join ((finite_guards deps).pair field) fun _ a z =>
      .projDF enabled found ctor ty a.1 arity lt params indices width levels within scopeCtor
        a.2.1 a.2.2 n d b start parts next z.1 last z.2 allowed
  | projBeta enabled found ctor arity levels lt count val n d b start parts next
      _ _ _ args proj term =>
    exact (Tracked.family args).join (proj.pair term) fun _ as p =>
      .projBeta enabled found ctor arity levels lt count val n d b start parts next as p.1 p.2
  | structEta enabled found ctor arity levels params _ _ obj fields =>
    exact obj.join fields fun _ => .structEta enabled found ctor arity levels params
  | unique rev _ _ _ left right pair =>
    unfold GenericPair.context at pair
    exact (left.pair right).join pair.under.under fun _ p e => .unique rev p.1 p.2 e

theorem typed_earlier {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    (h : TypedDefEq true pg E eqs U s Γ x y A) :
    Tracked view Γ (fun Δ => TypedDefEq true pg E eqs U s Δ x y A) := by
  apply (tracked (Derives.ofEarlier h)).map
  intro Δ earlier
  have fact := earlier.forget (by simp [Revision.Theory.legacy])
  rw [Revision.Theory.legacy_equations] at fact
  exact fact

namespace Mask

/-- Two lists of the same length permit insertion at the same depths.
At every position where the old rows agreed, the lifted rows agree.
Inserted declarations themselves are arbitrary. -/
theorem insert {Γ' : List LocalDecl} {d d' : LocalDecl} {k : Nat}
    (cut : insertRow d k Γ = some Δ) (len : Γ'.length = Γ.length) :
    ∃ Δ', insertRow d' k Γ' = some Δ' ∧ Δ'.length = Δ.length ∧
      ∀ i, Γ'[i]? = Γ[i]? → Δ'[liftVar 1 i k]? = Δ[liftVar 1 i k]? := by
  induction k generalizing Γ Γ' Δ with
  | zero =>
    simp only [insertRow,Option.some.injEq] at cut
    subst Δ
    exact ⟨d' :: Γ',rfl,by simp [len],fun i h => by rw [liftVar_base']; exact h⟩
  | succ k ih =>
    cases Γ with
    | nil => simp [insertRow] at cut
    | cons e Γ =>
      cases Γ' with
      | nil => simp at len
      | cons e' Γ' =>
        rw [insertRow, Option.map_eq_some_iff] at cut
        obtain ⟨tail,below,rfl⟩ := cut
        obtain ⟨tail',lifted,same,agree⟩ := ih below (Γ' := Γ') (by simpa using len)
        refine ⟨e'.liftN 1 k :: tail', by rw [insertRow,lifted]; rfl, by simp [same], ?_⟩
        intro i old
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at old
          subst e'
          rw [liftVar_zero]
          rfl
        | succ i =>
          rw [liftVar_succ]
          exact agree i old

theorem construct {p : List Gap} (fits : place p Γ = some Δ) :
    ∃ Ω, place (mask p) Γ = some Ω ∧ Ω.length = Δ.length ∧
      ∀ i, Ω[slot p i]? = Δ[slot p i]? := by
  induction p generalizing Δ with
  | nil =>
    simp only [place, Option.some.injEq] at fits
    subst Δ
    exact ⟨_,rfl,rfl,fun _ => rfl⟩
  | cons g gs ih =>
    rw [place, Option.bind_eq_some_iff] at fits
    obtain ⟨_,smaller,cut⟩ := fits
    obtain ⟨Ω,build,len,prior⟩ := ih smaller
    obtain ⟨Ω',padded,len',agree⟩ := insert (d' := padding) cut len
    refine ⟨Ω', ?_, len', fun i => agree _ (prior i)⟩
    change (place (mask gs) Γ).bind (insertRow padding g.cut) = some Ω'
    rw [build]
    exact padded

end Mask

def Covered (p : List Gap) (r : List (Nat × Aspect)) :=
  ∀ q ∈ r, ∃ i, slot p i = q.1

/-- The original footprint is retained at the source. Neither the old
context nor the destination is padded by the caller. The two placements
independently account for the full dependent slice, including let values. -/
theorem place_checked {p q : List Gap} {r : List (Nat × Aspect)}
    {J : List LocalDecl → Expr → Expr → Expr → Prop}
    (rules : Laws J) (source : place p Γ = some Δ) (target : place q Γ = some Ω)
    (evidence : Uses view Δ r (fun ctx => J ctx (embed p x) (embed p y) (embed p A)))
    (keep : Covered p r) : J Ω (embed q x) (embed q y) (embed q A) := by
  obtain ⟨padded,fits,_,read⟩ := Mask.construct source
  apply rules.reuse fits target
  apply evidence.move
  intro item mem
  obtain ⟨i,atIndex⟩ := keep item mem
  simp only [reply, ← atIndex, read]

/-- Every context of a cached result can be chosen independently, as
long as the account of the original proof is covered. -/
theorem revision_reuse {p q : List Gap} {r : List (Nat × Aspect)}
    (closed : EnvClosed t.visible t.equations)
    (source : place p Γ = some Δ) (target : place q Γ = some Ω)
    (evidence : Uses view Δ r
      (fun ctx => Derives t U s ctx (embed p x) (embed p y) (embed p A)))
    (keep : Covered p r) :
    Derives t U s Ω (embed q x) (embed q y) (embed q A) :=
  place_checked (revision closed) source target evidence keep

/-- A type-only read survives a changed implementation. Forcing the
same definition would notice that edit. -/
theorem domain_only (T a b : Expr) (different : a ≠ b) :
    let src := [LocalDecl.ldecl T a]
    let dst := [LocalDecl.ldecl T b]
    Agrees view src dst [(0,.domain)] ∧ ¬ Agrees view src dst [(0,.definition)] := by
  intro src dst
  constructor
  · intro j h
    obtain rfl := List.mem_singleton.mp h
    rfl
  · intro eq
    have same := eq (0,.definition) (by simp)
    exact different ((LocalDecl.ldecl.inj (Option.some.inj same)).2.symm)

/-- Inserting a gap after a kept let cannot produce a local definition
whose body depends on the new row. The placement check prevents the loss
of that dependency even when the proof only asked for the type. -/
theorem omitted_dependency (T : Expr) (gap : LocalDecl) :
    ¬ ∃ Γ, place [⟨1,gap⟩] Γ = some [.ldecl T (.bvar 0),gap] := by
  rintro ⟨Γ,h⟩
  cases Γ with
  | nil => cases h
  | cons d Γ =>
    cases d with
    | cdecl => cases h
    | ldecl ty v =>
      have eq : v.liftN 1 0 = .bvar 0 := by
        simp [place, insertRow, LocalDecl.liftN] at h
        exact h.1.2
      exact gap_not_representable gap 0 ⟨v,eq⟩

end Mettapedia.Machines.Places.LeanReads
