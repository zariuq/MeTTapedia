module

public import Mathlib.Logic.Relation
public import Mettapedia.Languages.Lean.Spec.Versions.RevisionFamily
public import Mettapedia.Languages.Lean.Spec.Versions.MarkedTyping

/-!
# Histories with explicit permissions

Check each declaration against the history strictly before insertion.
Mutual unsafe or partial definitions see their whole block while
checking the bodies. A quotient or inductive block checks both endpoints
of each generated equation before permitting any of the new equations.

These are typed admission rules on reconstructed declarations. The
soundness of a concrete export decoder and a set interpretation of
these histories are separate questions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision

open Theory Layout Lean4Lean
open _root_.Lean (Name DefinitionSafety)

variable {policy : AxiomPolicy} {t u w : Theory} {ci : ConstInfo} {U : Nat}
    {s : DefinitionSafety} {defs : List MutualDef} {n : Name} {df : Equation}
    {x y T : Expr} {Γ : List LocalDecl}

def canonical (v : Revision) (E : Env) (n : Name) (U : Nat) (type : Expr) :=
  if n = quotSoundName then v.SoundStatement E U type else StdAxiomCanonical E n U type

theorem canonical_earlier (E : Env) (n : Name) (U : Nat) (type : Expr) :
    canonical .v436 E n U type ↔ StdAxiomCanonical E n U type := by
  unfold canonical
  split
  · subst n
    exact legacy_sound_iff _ _ _
  · rfl

inductive Single (policy : AxiomPolicy) (t : Theory) : ConstInfo → Prop
  | assumption {n U A isUnsafe u} :
      axiomAllowed policy n isUnsafe →
      (policy.allowedAxioms.isSome = true → canonical t.revision t.env n U A) →
      A.LevelWF U →
      Derives t U (if isUnsafe then .unsafe else .safe) [] A A (.sort u) →
      Single policy t (.axiomInfo n U A isUnsafe)
  | definition {n U A v s u} :
      s ≠ .unsafe → (s = .partial → policy.allowPartial = true) →
      A.LevelWF U → v.LevelWF U →
      Derives t U .safe [] A A (.sort u) → Derives t U .safe [] v v A →
      Single policy t (.defnInfo n U A v s)
  | proof {n U A v u} :
      A.LevelWF U → v.LevelWF U →
      Derives t U .safe [] A A (.sort u) → u ≈ .zero → Derives t U .safe [] v v A →
      Single policy t (.thmInfo n U A v)
  | opaqueValue {n U A v isUnsafe u} :
      (isUnsafe = true → policy.allowUnsafe = true) →
      A.LevelWF U → v.LevelWF U →
      Derives t U .safe [] A A (.sort u) → Derives t U .safe [] v v A →
      Single policy t (.opaqueInfo n U A v isUnsafe)

theorem Single.stored (ok : Valid t) (h : Single policy t ci) : Stored t ci := by
  cases h with
  | assumption _ _ _ a | opaqueValue _ _ _ a _ =>
    exact ⟨(ok.stored a).1,fun _ val => by cases val⟩
  | definition _ _ _ _ a v | proof _ _ a _ v =>
    exact ⟨(ok.stored a).1,fun _ val => by cases val; exact ok.stored v⟩

/-- A single unsafe definition uses the mutual rule with one member. -/
structure Mutual (p : AxiomPolicy) (t : Theory) (U : Nat) (s : DefinitionSafety)
    (defs : List MutualDef) : Prop where
  nonempty : defs ≠ []
  safety : s ≠ .safe
  allowUnsafe : s = .unsafe → p.allowUnsafe = true
  allowPartial : s = .partial → p.allowPartial = true
  reserved : ∀ ci ∈ mutualInfos U s defs, isQuotFamily ci.name = false
  fresh : ∀ ci ∈ mutualInfos U s defs, t.env.lookup ci.name = none
  distinct : ((mutualInfos U s defs).map ConstInfo.name).Nodup
  scope : ∀ d ∈ defs, d.type.LevelWF U ∧ d.value.LevelWF U ∧
    d.value.ClosedN 0 ∧ t.permitted d.value
  domains : ∀ d ∈ defs, Derives t U s [] d.type d.type (.sort d.level)
  /-- Peers may unfold while comparing types. Each submitted value
  still requires introduction by its own syntax. -/
  bodies : ∀ d ∈ defs, Marked.Body (t.append (mutualInfos U s defs)) U s [] d.value d.type

theorem Mutual.valid (ok : Valid t) (block : Mutual policy t U s defs) :
    Valid (t.append (mutualInfos U s defs)) := by
  apply ok.append block.fresh block.distinct
  intro ci member
  obtain ⟨d,m,rfl⟩ := List.mem_map.mp member
  exact ⟨(ok.stored (block.domains d m)).1,
    fun _ val => by cases val; exact (block.scope d m).2.2⟩

def quotientSignature (t : Theory) : Theory :=
  { t with env := t.revision.install t.env }

theorem quotientGrows (ready : t.revision.Ready t.env) : Grows t (quotientSignature t) :=
  ⟨rfl,rfl,ready.grows,fun _ _ h => h,fun _ _ h => h⟩

theorem quotientValid (ok : Valid t) (ready : t.revision.Ready t.env) :
    Valid (quotientSignature t) := by
  have grown := quotientGrows ready
  have closed := installed_closed t.revision _ ok.closed
  apply ok.records grown (ok.index.grow grown.names) _ (fun _ _ h => h)
  intro n ci read
  have domain := closed.type_closed read
  rcases Env.lookup_foldl_extend (E := t.env) (added := t.revision.quotientConstants) read
    with ⟨m,_⟩ | prior
  · refine .inr ⟨domain,?_⟩
    simp only [quotientConstants,quotInfos,List.tail_cons,List.mem_cons,List.mem_nil_iff,or_false] at m
    rcases m with rfl | rfl | rfl | rfl <;> intro _ val <;> cases val
  · exact .inl prior

def addQuotient (t : Theory) := (quotientSignature t).register .quotient [quotEqn]

inductive Step (p : AxiomPolicy) (t : Theory) : Theory → Prop
  | single {ci : ConstInfo} : t.env.lookup ci.name = none → isQuotFamily ci.name = false →
      Single p t ci → Step p t (t.append [ci])
  | mutualDefs {U : Nat} {s : DefinitionSafety} {defs : List MutualDef} : Mutual p t U s defs → Step p t (t.append (mutualInfos U s defs))
  | quotient : t.revision.Ready t.env → LawChecked (quotientSignature t) .quotient quotEqn →
      Step p t (addQuotient t)
  | inductiveBlock {r : Request} : Family p t r →
      (∀ df ∈ r.computations, RuleTyped (signature t r) df) →
      Step p t (addFamily t r)

theorem Step.preserves (ok : Valid t) (step : Step policy t u) : Grows t u ∧ Valid u := by
  cases step with
  | @single ci fresh _ h =>
    have noDup : ([ci].map ConstInfo.name).Nodup := by simp
    have free : ∀ d ∈ [ci], t.env.lookup d.name = none := by simpa
    exact ⟨grows_append free noDup,ok.append free noDup (by simpa using h.stored ok)⟩
  | mutualDefs h =>
    exact ⟨grows_append h.fresh h.distinct,h.valid ok⟩
  | quotient ready checked =>
    exact ⟨(quotientGrows ready).trans (grows_register ..),
      (quotientValid ok ready).register (by simpa using checked)⟩
  | inductiveBlock family laws => exact family.publish ok laws

/-- Histories start from the empty revised signature. In particular
a bare signature carrying an equation cannot justify a derivation. -/
inductive History (policy : AxiomPolicy) : Theory → Prop
  | empty : History policy Theory.empty
  | step {t u : Theory} : History policy t → Step policy t u → History policy u

theorem History.valid (h : History policy t) : Valid t := by
  induction h with
  | empty => exact Theory.init
  | step _ move ih => exact (move.preserves ih).2

theorem History.transport (h : History policy t) (later : Relation.ReflTransGen (Step policy) t u) :
    History policy u ∧ Grows t u := by
  induction later with
  | refl => exact ⟨h,.refl _⟩
  | tail _ step ih => exact ⟨.step ih.1 step,ih.2.trans (step.preserves ih.1.valid).1⟩

theorem History.reuse (h : History policy t) (later : Relation.ReflTransGen (Step policy) t u)
    (typed : Derives t U s Γ x y T) : Derives u U s Γ x y T :=
  typed.weakenTheory (h.transport later).2

theorem History.typed (h : History policy t) (proof : Derives t U s Γ x y T) :
    TypedDefEq true t.guard t.visible t.equations U s Γ x y T :=
  proof.forget (fun _ => h.valid.hidden)

theorem History.no_projection (h : History policy t) (disabled : t.allow Features.projections n = false)
    (i : Nat) : ¬ Derives t U s [] (.proj n i x) y T :=
  unavailable_projection h.valid.scoped (by intro A v m; cases m) disabled

/-- No spurious law is enabled by adding a family. A small recursor
in particular preserves the entire set of computation rules. -/
theorem family_equations (ok : Valid t) {r : Request} (h : Family policy t r)
    (registered : Valid (addFamily t r)) :
    (addFamily t r).equations df ↔ t.equations df ∨ df ∈ r.published (r.extend t.index) := by
  constructor
  · rintro ⟨o,(prior | ⟨n,_,active⟩),_⟩
    · exact .inl ⟨o,prior,ok.active prior⟩
    · exact .inr (List.mem_map.mpr ⟨(n,df),active,rfl⟩)
  · rintro (prior | m)
    · exact ((h.grows ok).trans (grows_contribute ..)).laws prior
    · obtain ⟨⟨n,rule⟩,active,rfl⟩ := List.mem_map.mp m
      have law : (addFamily t r).registered (.recursor n) rule := .inr ⟨n,rfl,active⟩
      exact ⟨_,law,registered.active law⟩

end Mettapedia.Languages.Lean.Spec.Revision
