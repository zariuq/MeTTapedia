module

public import Mettapedia.Logic.TierZero.QDag
public import Mettapedia.GSLT.LanguageDef.BindingLayout
public import Mettapedia.OSLF.MeTTaIL.CoreLanguageDef
public import Mettapedia.OSLF.Syntax.NominalQuotient

/-!
# Q-DAG presentations of higher-order binding syntax

This module instantiates `Mettapedia.Logic.TierZero.QDag` over any many-sorted
binding signature `S : Binding.Signature` equipped with a signature-level
`LayoutTable S`, and specializes it to `LanguageDef.Source`s paired with authored
`BindingLayout.Declaration`s (`LanguageDef BindingLayout.extension`).

Each stack and bank cell is indexed by a **scoped sort** `Ctx S × S.Srt`.
Every operator's `BindingLayout` is fixed at the signature level by `T : LayoutTable S`,
so `LayoutTerm T Γ s` and wire `StepWitness T` carry only discrete binder spellings
`Names (T.layout op).slots` (no routing functions on the wire).

The wire format carries **no proof authority**: `termRule` and `termWitness`
check only well-sorted, well-scoped structural term formation. Both witness-only
trees (`decodeTree` gated by `wellTaggedTree`) and shared DAG rows (`runChecked`
gated by `wellTaggedRows`, preserving `StoreWellScoped`) enforce exact sort and
scope tags on every cell, refusing sort, arity, scope, claim, empty-bank,
forward-reference, and read-after-`TAKE` violations immediately (`none`).

* **Postorder round-trip** (`decodeTree_encodeTree`, `evaluate_encodeProof`):
  trees reconstruct the exact `LayoutTerm` via `Tree.postorder` while leaving any
  surrounding `Store` untouched.
* **Shared DAG packets & `CoGSLTLayer`** (`decodePacket`, `encodePacket`,
  `checked_slice_packet`, `dagLayer`): self-contained shared Q-DAG term programs
  over `LanguageDef BindingLayout.extension`, complementary to
  `NamedPresentation.authoring` (which authors language definitions over a
  `CoreLanguageDef`; `ofCore` lifts a `CoreLanguageDef` with explicit
  `BindingLayout.Declaration`s into `LayoutBase`).
* **Capture-free naming & erasure** (`LayoutTerm.ofTerm`, `read_toRaw_ofTerm`,
  `decodeRaw_alphaEq`): fresh-counter naming guarantees `DistinctScopes` on every
  scope-injective layout table, while `eraseLayout` identifies encodings whose
  `DistinctScopes` nominal projections are alpha-equivalent and `dagLayer`
  separates distinct binder spellings.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.QDagPresentation

open Mettapedia.Logic
open Mettapedia.Logic.TierZero.QDag
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.Nominal (Atom Names Raw RawArgs AlphaEq)
open Mettapedia.OSLF.MeTTaIL (CoreLanguageDef)
open Mettapedia.OSLF.MeTTaIL.CoreReduction (isCore)
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef GrammarRule TypeExpr TypeDecl Pattern)
open Mettapedia.GSLT.LanguageDef.Extension (CoGSLTLayer DeclarationDocument ExactDeclarationCodec)

/-! ## Scoped sorts, `Names` equality, and signature-level `LayoutTable` -/

/-- Storage sort of a Q-DAG cell: local binder prefix paired with term sort. -/
abbrev ScopedSort (S : Signature) : Type := Ctx S × S.Srt

def decEqNames {σ : Type} : {bs : List σ} → (xs ys : Names bs) → Decidable (xs = ys)
  | [], .nil, .nil => isTrue rfl
  | _ :: _, .cons n xs, .cons m ys =>
      if hn : n = m then
        match decEqNames xs ys with
        | isTrue hxs => isTrue (by rw [hn, hxs])
        | isFalse hxs => isFalse (fun h => by cases h; exact hxs rfl)
      else isFalse (fun h => by cases h; exact hn rfl)

instance {σ : Type} {bs : List σ} : DecidableEq (Names bs) := decEqNames

/-- Signature-level binding-layout assignment: fixes one `BindingLayout` for
every operator in `S`, eliminating per-occurrence layout ambiguity on the wire. -/
structure LayoutTable (S : Signature) : Type where
  layout : ∀ {s : S.Srt} (op : S.Op s), BindingLayout S (S.arity op)

def LayoutTable.ordinary (S : Signature) : LayoutTable S :=
  ⟨fun op => BindingLayout.ordinary S (S.arity op)⟩

/-- No single argument scope aliases two of its own binder positions onto one
slot; sibling arguments may still share slots (as in `BindingLayout.Controls.joint`). -/
def ScopeInjective {S : Signature} {ar : List (MetaArity S)} (p : BindingLayout S ar) : Prop :=
  ∀ (i : Fin ar.length) {s : S.Srt} {v w : Var (ar.get i).1 s}, p.route i v = p.route i w → v = w

private theorem injPrefix_inj {S : Signature} :
    ∀ {bs Γ : Ctx S} {s : S.Srt} {v w : Var bs s},
      injPrefix (S := S) (Γ := Γ) bs v = injPrefix bs w → v = w
  | [], _, _, v, _, _ => nomatch v
  | _ :: _, _, _, .zero, .zero, _ => rfl
  | _ :: _, _, _, .zero, .succ _, h | _ :: _, _, _, .succ _, .zero, h => by cases h
  | _ :: _, _, _, .succ _, .succ _, h => by injection h with _ _ _ h'; exact congrArg Var.succ (injPrefix_inj h')

private theorem weakenVar_inj {S : Signature} :
    ∀ {bs Γ : Ctx S} {s : S.Srt} {v w : Var Γ s},
      weakenVar (S := S) bs v = weakenVar bs w → v = w
  | [], _, _, _, _, h => h
  | _ :: _, _, _, _, _, h => by injection h with _ _ _ h'; exact weakenVar_inj h'

theorem ordinary_scopeInjective (S : Signature) :
    ∀ (ar : List (MetaArity S)), ScopeInjective (BindingLayout.ordinary S ar)
  | [] => fun i => Fin.elim0 i
  | (_, _) :: rest => fun i {_} _ _ h => by
      cases i using Fin.cases with
      | zero => exact injPrefix_inj h
      | succ j => exact ordinary_scopeInjective S rest j (weakenVar_inj h)

/-- Look up the first `BindingLayout.Declaration` matching an operator of `L`. -/
def lookupDeclaration {L : LanguageDef.Source} :
    List (BindingLayout.Declaration L) →
    ∀ {s : TypeExpr} (op : BindingSyntax.Operator L s),
      Option (BindingLayout (BindingSyntax.signatureOf L) ((BindingSyntax.signatureOf L).arity op))
  | [], _, _ => none
  | d :: rest, s, op =>
      if hs : d.result = s then
        match s, op, hs with
        | _, op, rfl =>
            if hop : d.op = op then match op, hop with | _, rfl => some d.layout
            else lookupDeclaration rest op
      else lookupDeclaration rest op

/-- Build a signature-level `LayoutTable` from `BindingLayout.Declaration`s,
defaulting undeclared operators to `BindingLayout.ordinary`. When duplicate
declarations target the same operator, the first matching declaration takes
precedence; see `layoutTableOf_of_unique` for duplicate-free lists. -/
def layoutTableOf {L : LanguageDef.Source} (decls : List (BindingLayout.Declaration L)) :
    LayoutTable (BindingSyntax.signatureOf L) :=
  ⟨fun op => (lookupDeclaration decls op).getD (BindingLayout.ordinary _ _)⟩

theorem layoutTableOf_cons_self {L : LanguageDef.Source} (d : BindingLayout.Declaration L)
    (rest : List (BindingLayout.Declaration L)) :
    (layoutTableOf (d :: rest)).layout d.op = d.layout := by
  simp [layoutTableOf, lookupDeclaration]

theorem layoutTableOf_cons_of_ne {L : LanguageDef.Source} (d : BindingLayout.Declaration L)
    (rest : List (BindingLayout.Declaration L)) {s : TypeExpr}
    (op : BindingSyntax.Operator L s) (hne : ¬ (d.result = s ∧ HEq d.op op)) :
    (layoutTableOf (d :: rest)).layout op = (layoutTableOf rest).layout op := by
  simp only [layoutTableOf, lookupDeclaration]
  by_cases hs : d.result = s
  · subst hs; have hop : d.op ≠ op := fun h => hne ⟨rfl, by rw [h]⟩; simp [hop]
  · simp [hs]

theorem layoutTableOf_of_unique {L : LanguageDef.Source}
    {decls : List (BindingLayout.Declaration L)} {d : BindingLayout.Declaration L}
    (hmem : d ∈ decls)
    (huniq : ∀ d' ∈ decls, d'.result = d.result → HEq d'.op d.op → d' = d) :
    (layoutTableOf decls).layout d.op = d.layout := by
  induction decls with
  | nil => cases hmem
  | cons a rest ih =>
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact layoutTableOf_cons_self d rest
      · by_cases hsame : a.result = d.result ∧ HEq a.op d.op
        · have heq := huniq a List.mem_cons_self hsame.1 hsame.2
          subst a; exact layoutTableOf_cons_self d rest
        · rw [layoutTableOf_cons_of_ne a rest d.op hsame]
          exact ih hrest (fun d' hd' => huniq d' (List.mem_cons_of_mem _ hd'))

/-- Base object pairing a `LanguageDef.Source` with its `BindingLayout.Declaration` list. -/
abbrev LayoutBase := LanguageDef BindingLayout.extension

def ofCore (c : CoreLanguageDef) (layouts : List (BindingLayout.Declaration c.language)) :
    LayoutBase := ⟨c.language, layouts⟩

abbrev layoutTableOfExtended (base : LayoutBase) :
    LayoutTable (BindingSyntax.signatureOf base.base) :=
  layoutTableOf base.extension

/-! ## Native higher-order terms over a fixed `LayoutTable` -/

section LayoutTerms

mutual
/-- Intrinsically sorted, intrinsically scoped higher-order terms over a fixed
signature-level `LayoutTable T`. Operator nodes carry only discrete binder
spellings `Names (T.layout op).slots`. -/
inductive LayoutTerm {S : Signature} (T : LayoutTable S) : Ctx S → S.Srt → Type where
  | var {Γ : Ctx S} {s : S.Srt} (v : Var Γ s) : LayoutTerm T Γ s
  | app {Γ : Ctx S} {s : S.Srt} (op : S.Op s)
      (names : Names (T.layout op).slots)
      (args : LayoutArgs T (S.arity op) Γ) : LayoutTerm T Γ s

inductive LayoutArgs {S : Signature} (T : LayoutTable S) :
    List (MetaArity S) → Ctx S → Type where
  | nil {Γ : Ctx S} : LayoutArgs T [] Γ
  | cons {bs : List S.Srt} {s : S.Srt} {as : List (MetaArity S)} {Γ : Ctx S}
      (head : LayoutTerm T (bs ++ Γ) s)
      (tail : LayoutArgs T as Γ) : LayoutArgs T ((bs, s) :: as) Γ
end

variable {S : Signature} {T : LayoutTable S}

mutual
def LayoutTerm.size : {Γ : Ctx S} → {s : S.Srt} → LayoutTerm T Γ s → Nat
  | _, _, .var _ => 1
  | _, _, .app _ _ args => args.size + 1

def LayoutArgs.size : {as : List (MetaArity S)} → {Γ : Ctx S} → LayoutArgs T as Γ → Nat
  | _, _, .nil => 0
  | _, _, .cons hd tl => hd.size + tl.size + 1
end

section DecEqLayoutTerm
variable [∀ s, DecidableEq (S.Op s)]

mutual
def decEqLayoutTerm : {Γ : Ctx S} → {s : S.Srt} → (t u : LayoutTerm T Γ s) → Decidable (t = u)
  | _, _, .var x, .var y =>
      match decEqVar x y with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse (fun hh => by cases hh; exact h rfl)
  | _, _, .var _, .app _ _ _ | _, _, .app _ _ _, .var _ => isFalse (fun h => by cases h)
  | _, _, .app o ν args, .app o' ν' args' =>
      if ho : o = o' then
        match o', ν', args', ho with
        | _, ν', args', rfl =>
            if hν : ν = ν' then
              match ν', hν with
              | _, rfl =>
                  match decEqLayoutArgs args args' with
                  | isTrue ha => isTrue (by rw [ha])
                  | isFalse ha => isFalse (fun h => by cases h; exact ha rfl)
            else isFalse (fun h => by cases h; exact hν rfl)
      else isFalse (fun h => by cases h; exact ho rfl)
termination_by _ _ t _ => t.size
decreasing_by simp [LayoutTerm.size]

def decEqLayoutArgs : {as : List (MetaArity S)} → {Γ : Ctx S} →
    (a b : LayoutArgs T as Γ) → Decidable (a = b)
  | _, _, .nil, .nil => isTrue rfl
  | _, _, .cons hd tl, .cons hd' tl' =>
      match decEqLayoutTerm hd hd', decEqLayoutArgs tl tl' with
      | isTrue hh, isTrue ht => isTrue (by rw [hh, ht])
      | isFalse hh, _ => isFalse (fun h => by cases h; exact hh rfl)
      | _, isFalse ht => isFalse (fun h => by cases h; exact ht rfl)
termination_by _ _ a _ => a.size
decreasing_by all_goals (simp [LayoutArgs.size]; omega)
end

instance {Γ : Ctx S} {s : S.Srt} : DecidableEq (LayoutTerm T Γ s) := decEqLayoutTerm
instance {as : List (MetaArity S)} {Γ : Ctx S} : DecidableEq (LayoutArgs T as Γ) := decEqLayoutArgs
end DecEqLayoutTerm

/-! ### Core erasure and capture-free `ofTerm` -/

mutual
def LayoutTerm.eraseLayout : {Γ : Ctx S} → {s : S.Srt} → LayoutTerm T Γ s → Term S Γ s
  | _, _, .var v => .var v
  | _, _, .app op _ args => .op op args.eraseLayout

def LayoutArgs.eraseLayout : {as : List (MetaArity S)} → {Γ : Ctx S} →
    LayoutArgs T as Γ → Args S as Γ
  | _, _, .nil => .nil
  | _, _, .cons hd tl => .cons hd.eraseLayout tl.eraseLayout
end

theorem LayoutTerm.app_ne_of_names_ne {Γ : Ctx S} {s : S.Srt} (op : S.Op s)
    {ν₁ ν₂ : Names (T.layout op).slots} (h : ν₁ ≠ ν₂) (args : LayoutArgs T (S.arity op) Γ) :
    LayoutTerm.app (T := T) op ν₁ args ≠ .app op ν₂ args :=
  fun eq => by cases eq; exact h rfl

mutual
/-- Thread a strictly increasing fresh-name counter through a nameless term so
every nested and sibling binder slot receives a distinct name `≥ k`. -/
def LayoutTerm.ofTermAux (T : LayoutTable S) :
    Nat → {Γ : Ctx S} → {s : S.Srt} → Term S Γ s → LayoutTerm T Γ s × Nat
  | k, _, _, .var v => (.var v, k)
  | k, _, _, .op op args =>
      let slots := (T.layout op).slots
      let (largs, k') := LayoutArgs.ofArgsAux T (k + slots.length) args
      (.app op (Names.above slots k) largs, k')

def LayoutArgs.ofArgsAux (T : LayoutTable S) :
    Nat → {as : List (MetaArity S)} → {Γ : Ctx S} → Args S as Γ → LayoutArgs T as Γ × Nat
  | k, _, _, .nil => (.nil, k)
  | k, _, _, .cons hd tl =>
      let (lhd, k1) := LayoutTerm.ofTermAux T k hd
      let (ltl, k2) := LayoutArgs.ofArgsAux T k1 tl
      (.cons lhd ltl, k2)
end

def LayoutTerm.ofTerm (T : LayoutTable S) (k : Nat) {Γ : Ctx S} {s : S.Srt}
    (t : Term S Γ s) : LayoutTerm T Γ s := (LayoutTerm.ofTermAux T k t).1

mutual
theorem LayoutTerm.eraseLayout_ofTermAux (T : LayoutTable S) :
    ∀ (k : Nat) {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s), (LayoutTerm.ofTermAux T k t).1.eraseLayout = t
  | _, _, _, .var _ => rfl
  | k, _, _, .op op args => by
      simp only [LayoutTerm.ofTermAux, LayoutTerm.eraseLayout,
        LayoutArgs.eraseLayout_ofArgsAux T (k + (T.layout op).slots.length) args]

theorem LayoutArgs.eraseLayout_ofArgsAux (T : LayoutTable S) :
    ∀ (k : Nat) {as : List (MetaArity S)} {Γ : Ctx S} (args : Args S as Γ),
      (LayoutArgs.ofArgsAux T k args).1.eraseLayout = args
  | _, _, _, .nil => rfl
  | k, _, _, .cons hd tl => by
      simp only [LayoutArgs.ofArgsAux, LayoutArgs.eraseLayout, LayoutTerm.eraseLayout_ofTermAux T k hd,
        LayoutArgs.eraseLayout_ofArgsAux T (LayoutTerm.ofTermAux T k hd).2 tl]
end

theorem LayoutTerm.eraseLayout_ofTerm (T : LayoutTable S) (k : Nat)
    {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s) : (LayoutTerm.ofTerm T k t).eraseLayout = t :=
  LayoutTerm.eraseLayout_ofTermAux T k t

mutual
theorem LayoutTerm.ofTermAux_le (T : LayoutTable S) :
    ∀ (k : Nat) {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s), k ≤ (LayoutTerm.ofTermAux T k t).2
  | _, _, _, .var _ => Nat.le_refl _
  | k, _, _, .op op args =>
      Nat.le_trans (Nat.le_add_right k _) (LayoutArgs.ofArgsAux_le T (k + (T.layout op).slots.length) args)

theorem LayoutArgs.ofArgsAux_le (T : LayoutTable S) :
    ∀ (k : Nat) {as : List (MetaArity S)} {Γ : Ctx S} (args : Args S as Γ), k ≤ (LayoutArgs.ofArgsAux T k args).2
  | _, _, _, .nil => Nat.le_refl _
  | k, _, _, .cons hd tl =>
      Nat.le_trans (LayoutTerm.ofTermAux_le T k hd) (LayoutArgs.ofArgsAux_le T (LayoutTerm.ofTermAux T k hd).2 tl)
end

/-! ### Projection to raw nominal terms and capture-avoidance -/

mutual
def LayoutTerm.toRaw : {Γ : Ctx S} → Names Γ → {s : S.Srt} → LayoutTerm T Γ s → Raw S s
  | _, ν, _, .var v => .atom (ν.nameAt v)
  | _, ν, _, .app op names args => .op op (LayoutArgs.toRaw ν ((T.layout op).scopes names) args)

def LayoutArgs.toRaw : {as : List (MetaArity S)} → {Γ : Ctx S} → Names Γ →
    ((i : Fin as.length) → Names (as.get i).1) → LayoutArgs T as Γ → RawArgs S as
  | [], _, _, _, .nil => .nil
  | _ :: _, _, ν, sc, .cons hd tl =>
      .cons (sc 0) (LayoutTerm.toRaw ((sc 0).append ν) hd) (LayoutArgs.toRaw ν (fun j => sc j.succ) tl)
end

theorem LayoutTerm.toRaw_app_eq_of_scopes_eq {Γ : Ctx S} (ν : Names Γ) {s : S.Srt}
    (op : S.Op s) {xs ys : Names (T.layout op).slots}
    (h : (T.layout op).scopes xs = (T.layout op).scopes ys) (args : LayoutArgs T (S.arity op) Γ) :
    (LayoutTerm.app (T := T) op xs args).toRaw ν = (LayoutTerm.app op ys args).toRaw ν := by
  simp only [LayoutTerm.toRaw, h]

mutual
/-- Capture-avoidance precondition of `toRaw`: every named context reached during
projection has pairwise distinct atoms, so nominal lookup recovers exact de Bruijn
positions without shadowing or capture. -/
def LayoutTerm.DistinctScopes : {Γ : Ctx S} → Names Γ → {s : S.Srt} → LayoutTerm T Γ s → Prop
  | _, ν, _, .var _ => ν.atoms.Nodup
  | _, ν, _, .app op names args =>
      ν.atoms.Nodup ∧ LayoutArgs.DistinctScopes ν ((T.layout op).scopes names) args

def LayoutArgs.DistinctScopes : {as : List (MetaArity S)} → {Γ : Ctx S} → Names Γ →
    ((i : Fin as.length) → Names (as.get i).1) → LayoutArgs T as Γ → Prop
  | [], _, _, _, .nil => True
  | _ :: _, _, ν, sc, .cons hd tl =>
      LayoutTerm.DistinctScopes ((sc 0).append ν) hd ∧ LayoutArgs.DistinctScopes ν (fun j => sc j.succ) tl
end

mutual
theorem LayoutTerm.read_toRaw [DecidableEq S.Srt] :
    ∀ {Γ : Ctx S} (ν : Names Γ) {s : S.Srt} (t : LayoutTerm T Γ s),
      t.DistinctScopes ν → (t.toRaw ν).read ν = some t.eraseLayout
  | _, ν, _, .var v, hnd => by
      simp only [LayoutTerm.toRaw, Raw.read_atom, LayoutTerm.eraseLayout]
      change (ν.find (ν.atomAt v)).map Term.var = some (Term.var v)
      rw [Names.find_atomAt ν hnd v]; rfl
  | _, ν, _, .app op names args, h => by
      simp only [LayoutTerm.DistinctScopes] at h
      simp only [LayoutTerm.toRaw, Raw.read_op, LayoutTerm.eraseLayout]
      rw [LayoutArgs.read_toRaw ν ((T.layout op).scopes names) args h.2]; rfl

theorem LayoutArgs.read_toRaw [DecidableEq S.Srt] :
    ∀ {as : List (MetaArity S)} {Γ : Ctx S} (ν : Names Γ)
      (sc : (i : Fin as.length) → Names (as.get i).1) (args : LayoutArgs T as Γ),
      LayoutArgs.DistinctScopes ν sc args → (LayoutArgs.toRaw ν sc args).read ν = some args.eraseLayout
  | [], _, _, _, .nil, _ => rfl
  | (bs, _) :: _, _, ν, sc, .cons hd tl, h => by
      simp only [LayoutArgs.DistinctScopes] at h
      let xs : Names bs := sc 0
      have hhd := LayoutTerm.read_toRaw (xs.append ν) hd h.1
      have htl := LayoutArgs.read_toRaw ν (fun j => sc j.succ) tl h.2
      change Option.map₂ Args.cons (Raw.read (xs.append ν) (LayoutTerm.toRaw (xs.append ν) hd))
          (RawArgs.read ν (LayoutArgs.toRaw ν (fun j => sc j.succ) tl)) =
        some (Args.cons hd.eraseLayout tl.eraseLayout)
      rw [hhd, htl]; rfl
end

theorem LayoutTerm.alphaEq_of_eraseLayout_eq [DecidableEq S.Srt] {Γ : Ctx S} (ν : Names Γ)
    {s : S.Srt} {t₁ t₂ : LayoutTerm T Γ s}
    (hd₁ : t₁.DistinctScopes ν) (hd₂ : t₂.DistinctScopes ν) (he : t₁.eraseLayout = t₂.eraseLayout) :
    AlphaEq (t₁.toRaw ν) (t₂.toRaw ν) := by
  have r₁ := LayoutTerm.read_toRaw ν t₁ hd₁
  rw [Raw.alphaEq_iff_read_eq ν (by rw [r₁]; rfl), r₁, LayoutTerm.read_toRaw ν t₂ hd₂, he]

private theorem mem_atoms_tabulate {σ : Type} :
    ∀ (bs : List σ) (f : ∀ s, Var bs s → Nat) {a : Atom σ},
      a ∈ (BindingLayout.tabulate bs f).atoms ↔ ∃ v : Var bs a.sort, a.name = f a.sort v
  | [], _, _ => ⟨fun h => (by cases h), fun ⟨v, _⟩ => nomatch v⟩
  | s :: rest, f, ⟨t, n⟩ => by
      simp only [BindingLayout.tabulate, Names.atoms_cons, List.mem_cons, Atom.mk.injEq, mem_atoms_tabulate rest]
      refine ⟨?_, ?_⟩
      · rintro (⟨rfl, rfl⟩ | ⟨w, hw⟩); exacts [⟨.zero, rfl⟩, ⟨.succ w, hw⟩]
      · rintro ⟨v, hv⟩; cases v with | zero => exact Or.inl ⟨rfl, hv⟩ | succ w => exact Or.inr ⟨w, hv⟩

private theorem nodup_atoms_tabulate {σ : Type} :
    ∀ (bs : List σ) (f : ∀ s, Var bs s → Nat),
      (∀ {s} {v w : Var bs s}, f s v = f s w → v = w) → (BindingLayout.tabulate bs f).atoms.Nodup
  | [], _, _ => List.nodup_nil
  | _ :: rest, f, hinj => by
      simp only [BindingLayout.tabulate, Names.atoms_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, nodup_atoms_tabulate rest _ (fun h => by cases hinj h; rfl)⟩
      obtain ⟨w, hw⟩ := (mem_atoms_tabulate rest _).mp hmem; cases hinj hw

private theorem nameAt_inj_of_nodup {σ : Type} :
    ∀ {Γ : List σ} {xs : Names Γ}, xs.atoms.Nodup →
      ∀ {s : σ} {v w : Var Γ s}, xs.nameAt v = xs.nameAt w → v = w
  | [], .nil, _, _, v, _, _ => nomatch v
  | _ :: _, .cons _ _, _, _, .zero, .zero, _ => rfl
  | s :: _, .cons m rest, hnd, _, .zero, .succ w, h => by
      rw [Names.atoms_cons, List.nodup_cons] at hnd; simp only [Names.nameAt] at h
      exact False.elim (hnd.1 ((show (⟨s, m⟩ : Atom σ) = rest.atomAt w by simp [Names.atomAt, h]) ▸
        Names.atomAt_mem_atoms rest w))
  | s :: _, .cons m rest, hnd, _, .succ v, .zero, h => by
      rw [Names.atoms_cons, List.nodup_cons] at hnd; simp only [Names.nameAt] at h
      exact False.elim (hnd.1 ((show (⟨s, m⟩ : Atom σ) = rest.atomAt v by simp [Names.atomAt, h.symm]) ▸
        Names.atomAt_mem_atoms rest v))
  | _ :: _, .cons _ rest, hnd, _, .succ _, .succ _, h => by
      rw [Names.atoms_cons, List.nodup_cons] at hnd; exact congrArg Var.succ (nameAt_inj_of_nodup hnd.2 h)

private theorem scopes_above_props {ar : List (MetaArity S)}
    (p : BindingLayout S ar) (hinj : ScopeInjective p) (k : Nat) (i : Fin ar.length) :
    (p.scopes (Names.above p.slots k) i).atoms.Nodup ∧
      ∀ a ∈ (p.scopes (Names.above p.slots k) i).atoms, k ≤ a.name ∧ a.name < k + p.slots.length := by
  refine ⟨nodup_atoms_tabulate _ _ (fun h => hinj i (nameAt_inj_of_nodup (Names.nodup_atoms_above p.slots k) h)),
    fun a ha => ?_⟩
  obtain ⟨v, hv⟩ := (mem_atoms_tabulate _ _).mp ha
  have hmem : a ∈ (Names.above p.slots k).atoms := by
    have : a = (Names.above p.slots k).atomAt (p.route i v) := by
      cases a with | mk s' _ => exact congrArg (Atom.mk s') hv
    rw [this]; exact Names.atomAt_mem_atoms _ _
  exact Names.name_mem_atoms_above p.slots k hmem

mutual
theorem LayoutTerm.ofTermAux_distinctScopes (T : LayoutTable S)
    (hinj : ∀ {s : S.Srt} (op : S.Op s), ScopeInjective (T.layout op)) :
    ∀ (k : Nat) {Γ : Ctx S} (ν : Names Γ) {s : S.Srt} (t : Term S Γ s),
      ν.atoms.Nodup → (∀ a ∈ ν.atoms, a.name < k) → (LayoutTerm.ofTermAux T k t).1.DistinctScopes ν
  | _, _, _, _, .var _, hnd, _ => hnd
  | k, _, ν, _, .op op args, hnd, hlt => by
      simp only [LayoutTerm.ofTermAux, LayoutTerm.DistinctScopes]
      refine ⟨hnd, LayoutArgs.ofArgsAux_distinctScopes T hinj (k + (T.layout op).slots.length)
        ν ((T.layout op).scopes (Names.above (T.layout op).slots k)) args hnd
        (fun a ha => Nat.lt_of_lt_of_le (hlt a ha) (Nat.le_add_right _ _)) (fun i => ?_)⟩
      have ⟨hnd_sc, hbnd_sc⟩ := scopes_above_props (T.layout op) (hinj op) k i
      refine ⟨?_, fun a ha => ?_⟩
      · rw [Names.atoms_append, List.nodup_append]
        refine ⟨hnd_sc, hnd, fun a ha b hb heq => ?_⟩
        subst heq; exact absurd (hlt a hb) (Nat.not_lt.mpr (hbnd_sc a ha).1)
      · rw [Names.atoms_append, List.mem_append] at ha
        exact ha.elim (fun h => (hbnd_sc a h).2) (fun h => Nat.lt_of_lt_of_le (hlt a h) (Nat.le_add_right _ _))

theorem LayoutArgs.ofArgsAux_distinctScopes (T : LayoutTable S)
    (hinj : ∀ {s : S.Srt} (op : S.Op s), ScopeInjective (T.layout op)) :
    ∀ (k : Nat) {as : List (MetaArity S)} {Γ : Ctx S} (ν : Names Γ)
      (sc : (i : Fin as.length) → Names (as.get i).1) (args : Args S as Γ),
      ν.atoms.Nodup → (∀ a ∈ ν.atoms, a.name < k) →
      (∀ i, ((sc i).append ν).atoms.Nodup ∧ ∀ a ∈ ((sc i).append ν).atoms, a.name < k) →
      LayoutArgs.DistinctScopes ν sc (LayoutArgs.ofArgsAux T k args).1
  | _, [], _, _, _, .nil, _, _, _ => trivial
  | k, _ :: _, _, ν, sc, .cons hd tl, hnd, hlt, hsc => by
      simp only [LayoutArgs.ofArgsAux, LayoutArgs.DistinctScopes]
      have hle := LayoutTerm.ofTermAux_le T k hd
      exact ⟨LayoutTerm.ofTermAux_distinctScopes T hinj k ((sc 0).append ν) hd (hsc 0).1 (hsc 0).2,
        LayoutArgs.ofArgsAux_distinctScopes T hinj (LayoutTerm.ofTermAux T k hd).2
          ν (fun j => sc j.succ) tl hnd (fun a ha => Nat.lt_of_lt_of_le (hlt a ha) hle)
          (fun j => ⟨(hsc j.succ).1, fun a ha => Nat.lt_of_lt_of_le ((hsc j.succ).2 a ha) hle⟩)⟩
end

theorem LayoutTerm.read_toRaw_ofTerm [DecidableEq S.Srt] (T : LayoutTable S)
    (hinj : ∀ {s : S.Srt} (op : S.Op s), ScopeInjective (T.layout op))
    (k : Nat) {Γ : Ctx S} (ν : Names Γ) {s : S.Srt} (t : Term S Γ s)
    (hnd : ν.atoms.Nodup) (hlt : ∀ a ∈ ν.atoms, a.name < k) :
    ((LayoutTerm.ofTerm T k t).toRaw ν).read ν = some t := by
  rw [LayoutTerm.ofTerm, LayoutTerm.read_toRaw ν _ (LayoutTerm.ofTermAux_distinctScopes T hinj k ν t hnd hlt),
    LayoutTerm.eraseLayout_ofTermAux]

end LayoutTerms

/-! ## Direct instantiation of `TierZero.QDag` with strict cell tag checking -/

section StoreTagging

variable {S : Signature}

/-- Every item in stack `p` or bank `p` carries scoped sort `p` under `sortOf`. -/
def StoreTagged {α : Type} (sortOf : α → ScopedSort S) (m : Store (ScopedSort S) α) : Prop :=
  (∀ p a, a ∈ m.stack p → sortOf a = p) ∧ (∀ p i a, Bank.lookup (m.bank p) i = some a → sortOf a = p)

theorem empty_storeTagged {α : Type} (sortOf : α → ScopedSort S) :
    StoreTagged sortOf (Store.empty : Store (ScopedSort S) α) :=
  ⟨fun _ _ h => (by cases h), fun _ _ _ h => by simp [Store.empty, Bank.lookup] at h⟩

section DecTag
variable [DecidableEq S.Srt]

private theorem read_preserves_tagged {α : Type} {sortOf : α → ScopedSort S}
    {m u : Store (ScopedSort S) α} {p : Port (ScopedSort S)} {a : α}
    (ht : StoreTagged sortOf m) (hr : m.read p = some (a, u)) :
    sortOf a = p.1 ∧ StoreTagged sortOf u := by
  rcases p with ⟨s, act⟩
  cases act with
  | pop =>
      simp only [Store.read] at hr
      cases hst : m.stack s with
      | nil => simp [hst] at hr
      | cons x xs =>
          simp only [hst, Option.some.injEq, Prod.mk.injEq] at hr; obtain ⟨rfl, rfl⟩ := hr
          refine ⟨ht.1 s x (by simp [hst]), fun q y hy => ?_, ht.2⟩
          by_cases hq : q = s
          · subst hq; simp only [Store.setStack, ↓reduceIte] at hy; exact ht.1 q y (by simp [hst, hy])
          · simp only [Store.setStack, hq, ↓reduceIte] at hy; exact ht.1 q y hy
  | borrow =>
      obtain ⟨x, hx, heq⟩ := Option.map_eq_some_iff.mp hr; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨ht.1 s x (List.mem_of_head? hx), ht⟩
  | keep i =>
      obtain ⟨x, hx, heq⟩ := Option.map_eq_some_iff.mp hr; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨ht.2 s i x hx, ht⟩
  | take i =>
      obtain ⟨x, hx, heq⟩ := Option.map_eq_some_iff.mp hr; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      refine ⟨ht.2 s i x hx, ht.1, fun q k y hy => ?_⟩
      by_cases hq : q = s
      · subst hq; simp only [Store.setBank, ↓reduceIte] at hy
        by_cases hk : i = k
        · subst hk; rw [Bank.released] at hy; cases hy
        · rw [Bank.release_other _ hk] at hy; exact ht.2 q k y hy
      · simp only [Store.setBank, hq, ↓reduceIte] at hy; exact ht.2 q k y hy

private theorem fetch_preserves_tagged {α : Type} {sortOf : α → ScopedSort S}
    {m u : Store (ScopedSort S) α} {ps : List (Port (ScopedSort S))} {xs : List α}
    (ht : StoreTagged sortOf m) (hf : m.fetch ps = some (xs, u)) :
    ps.map Prod.fst = xs.map sortOf ∧ StoreTagged sortOf u := by
  induction ps generalizing m xs with
  | nil =>
      simp only [Store.fetch, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf; exact ⟨rfl, ht⟩
  | cons p ps ih =>
      simp only [Store.fetch] at hf
      cases hr : m.read p with
      | none => simp [hr] at hf
      | some pair =>
          rcases pair with ⟨x, n⟩; simp only [hr, Bind.bind, Option.bind] at hf
          cases hf' : n.fetch ps with
          | none => simp [hf'] at hf
          | some pair' =>
              rcases pair' with ⟨ys, z⟩
              simp only [hf', Pure.pure, Option.some.injEq, Prod.mk.injEq] at hf
              obtain ⟨rfl, rfl⟩ := hf
              have ⟨hp, ht'⟩ := read_preserves_tagged ht hr
              have ⟨hps, hu⟩ := ih ht' hf'
              exact ⟨by simp only [List.map_cons, hp, hps], hu⟩

private theorem write_preserves_tagged {α : Type} {sortOf : α → ScopedSort S}
    {m : Store (ScopedSort S) α} {out : Target (ScopedSort S)} {a : α}
    (ht : StoreTagged sortOf m) (htag : out.1 = sortOf a) :
    StoreTagged sortOf (m.write out a) := by
  rcases out with ⟨s, place⟩; dsimp only at htag; subst htag
  cases place with
  | push =>
      refine ⟨fun q y hy => ?_, ht.2⟩
      by_cases hq : q = sortOf a
      · subst hq; simp only [Store.write, Store.setStack, ↓reduceIte, List.mem_cons] at hy
        exact hy.elim (· ▸ rfl) (ht.1 (sortOf a) y)
      · simp only [Store.write, Store.setStack, hq, ↓reduceIte] at hy; exact ht.1 q y hy
  | save =>
      refine ⟨ht.1, fun q k y hy => ?_⟩
      by_cases hq : q = sortOf a
      · subst hq; simp only [Store.write, Store.setBank, ↓reduceIte] at hy
        by_cases hfree : Bank.firstFree (m.bank (sortOf a)) = k
        · subst hfree; rw [Bank.saved] at hy; cases hy; rfl
        · rw [Bank.untouched _ _ _ hfree] at hy; exact ht.2 (sortOf a) k y hy
      · simp only [Store.write, Store.setBank, hq, ↓reduceIte] at hy; exact ht.2 q k y hy
  | discard => exact ht

end DecTag
end StoreTagging

section QDagInstantiation

variable {S : Signature} {T : LayoutTable S}

abbrev Judgment (T : LayoutTable S) : Type := Σ p : ScopedSort S, LayoutTerm T p.1 p.2
abbrev TermStore (T : LayoutTable S) : Type := Store (ScopedSort S) (Judgment T)
abbrev StoreWellScoped (m : TermStore T) : Prop := StoreTagged Sigma.fst m

def LayoutArgs.premises : {as : List (MetaArity S)} → {Γ : Ctx S} → LayoutArgs T as Γ → List (Judgment T)
  | _, _, .nil => []
  | _, _, .cons (bs := bs) (s := s) hd tl => ⟨(bs ++ _, s), hd⟩ :: tl.premises

theorem premises_sorts_of_args :
    ∀ {as : List (MetaArity S)} {Γ : Ctx S} (args : LayoutArgs T as Γ),
      args.premises.map Sigma.fst = as.map fun a => (a.1 ++ Γ, a.2)
  | _, _, .nil => rfl
  | _, _, .cons _ tl => congrArg _ (premises_sorts_of_args tl)

/-- Structural term-formation rules over `Judgment T` (zero proof authority). -/
inductive termRule (T : LayoutTable S) : List (Judgment T) → Judgment T → Prop where
  | var {Γ : Ctx S} {s : S.Srt} (v : Var Γ s) : termRule T [] ⟨(Γ, s), .var v⟩
  | app {Γ : Ctx S} {s : S.Srt} (op : S.Op s) (names : Names (T.layout op).slots)
      (args : LayoutArgs T (S.arity op) Γ) : termRule T args.premises ⟨(Γ, s), .app op names args⟩

/-- Wire step witness carrying only discrete head, scope, sort, and binder spelling. -/
inductive StepWitness (T : LayoutTable S) : Type where
  | var (Γ : Ctx S) (s : S.Srt) (v : Var Γ s)
  | app (Γ : Ctx S) (s : S.Srt) (op : S.Op s) (names : Names (T.layout op).slots)

def StepWitness.scopedSort : StepWitness T → ScopedSort S
  | .var Γ s _ | .app Γ s _ _ => (Γ, s)

def StepWitness.argSorts : StepWitness T → List (ScopedSort S)
  | .var _ _ _ => []
  | .app Γ _ op _ => (S.arity op).map fun a => (a.1 ++ Γ, a.2)

def treeSort {σ Op : Type} : Tree σ Op → σ
  | .ref p _ | .node p _ _ => p

abbrev TermNode (T : LayoutTable S) (O : Type) := DerivationGraph.Node (Judgment T) (StepWitness T) O
abbrev TermRow (T : LayoutTable S) := Layout.Row (ScopedSort S) (Judgment T) (StepWitness T)

/-- Derive each node's scoped sort directly from its own conclusion. -/
def nodeKind {W O : Type} (default : ScopedSort S)
    (nodes : List (DerivationGraph.Node (Judgment T) W O)) (i : Nat) : ScopedSort S :=
  match nodes[i]? with | some n => n.conclusion.1 | none => default

mutual
def encodeTree : {Γ : Ctx S} → {s : S.Srt} → LayoutTerm T Γ s → Tree (ScopedSort S) (StepWitness T)
  | Γ, s, .var v => .node (Γ, s) (.var Γ s v) []
  | Γ, s, .app op names args => .node (Γ, s) (.app Γ s op names) (encodeArgsTree args)

def encodeArgsTree : {as : List (MetaArity S)} → {Γ : Ctx S} →
    LayoutArgs T as Γ → List (Tree (ScopedSort S) (StepWitness T))
  | _, _, .nil => []
  | _, _, .cons hd tl => encodeTree hd :: encodeArgsTree tl
end

theorem treeSort_encodeTree {Γ : Ctx S} {s : S.Srt} (t : LayoutTerm T Γ s) :
    treeSort (encodeTree t) = (Γ, s) := by cases t <;> rfl

theorem map_treeSort_encodeArgsTree :
    ∀ {as : List (MetaArity S)} {Γ : Ctx S} (args : LayoutArgs T as Γ),
      (encodeArgsTree args).map treeSort = as.map fun a => (a.1 ++ Γ, a.2)
  | _, _, .nil => rfl
  | _, _, .cons hd tl => by simp only [encodeArgsTree, List.map_cons, treeSort_encodeTree hd, map_treeSort_encodeArgsTree tl]

mutual
def encodeRows : {Γ : Ctx S} → {s : S.Srt} → LayoutTerm T Γ s → List (TermRow T)
  | Γ, s, .var v => [⟨[], ((Γ, s), .push), .var Γ s v, ⟨(Γ, s), .var v⟩⟩]
  | Γ, s, .app op names args =>
      encodeArgsRows args ++
        [⟨(S.arity op).map fun a => ((a.1 ++ Γ, a.2), .pop),
          ((Γ, s), .push), .app Γ s op names, ⟨(Γ, s), .app op names args⟩⟩]

def encodeArgsRows : {as : List (MetaArity S)} → {Γ : Ctx S} → LayoutArgs T as Γ → List (TermRow T)
  | _, _, .nil => []
  | _, _, .cons hd tl => encodeArgsRows tl ++ encodeRows hd
end

/-- Self-contained shared Q-DAG term program: physical stack/bank rows plus
the output port from which the root judgment is read. -/
structure QDagPacket (T : LayoutTable S) : Type where
  rows : List (TermRow T)
  root : Port (ScopedSort S)

def encodePacket {Γ : Ctx S} {s : S.Srt} (t : LayoutTerm T Γ s) : QDagPacket T :=
  ⟨encodeRows t, ((Γ, s), .pop)⟩

def rowActions (r : TermRow T) : List (Action (ScopedSort S) (Judgment T)) :=
  r.args.map Action.input ++ [.output r.out r.claim]

def rowsActions (rows : List (TermRow T)) : List (Action (ScopedSort S) (Judgment T)) :=
  rows.flatMap rowActions

private theorem lookupPremises_sorts {cache : Array (Judgment T)} {kind : Nat → ScopedSort S}
    (hkind : ∀ i (hi : i < cache.size), kind i = (cache[i]'hi).1)
    {parents : List Nat} {premises : List (Judgment T)}
    (hlookup : DerivationGraph.lookupPremises cache parents = some premises) :
    parents.map kind = premises.map Sigma.fst := by
  induction parents generalizing premises with
  | nil => simp only [DerivationGraph.lookupPremises, Option.some.injEq] at hlookup; exact hlookup ▸ rfl
  | cons idx rest ih =>
      simp only [DerivationGraph.lookupPremises] at hlookup
      cases hget : cache[idx]? with
      | none => simp [hget] at hlookup
      | some j =>
          simp only [hget, Bind.bind, Option.bind] at hlookup
          cases hrest : DerivationGraph.lookupPremises cache rest with
          | none => simp [hrest] at hlookup
          | some js =>
              simp only [hrest, Pure.pure, Option.some.injEq] at hlookup; subst hlookup
              obtain ⟨hi, hj⟩ := Array.getElem?_eq_some_iff.mp hget
              simp only [List.map_cons, hkind idx hi, hj, ih hrest]

section DecSrt

variable [DecidableEq S.Srt]

def readArgs? : (as : List (MetaArity S)) → (Γ : Ctx S) → List (Judgment T) → Option (LayoutArgs T as Γ)
  | [], _, [] => some .nil
  | (bs, s) :: as, Γ, ⟨(Δ, t), hd⟩ :: rest =>
      if h : Δ = bs ++ Γ ∧ t = s then
        match Δ, t, hd, h with | _, _, hd, ⟨rfl, rfl⟩ => (readArgs? as Γ rest).map (LayoutArgs.cons hd)
      else none
  | _, _, _ => none

theorem readArgs?_premises :
    ∀ {as : List (MetaArity S)} {Γ : Ctx S} (args : LayoutArgs T as Γ), readArgs? as Γ args.premises = some args
  | _, _, .nil => rfl
  | _, _, .cons _ tl => by simp only [LayoutArgs.premises, readArgs?, and_self, ↓reduceDIte, readArgs?_premises tl, Option.map_some]

theorem premises_of_readArgs?_eq_some :
    ∀ {as : List (MetaArity S)} {Γ : Ctx S} {ps : List (Judgment T)} {args : LayoutArgs T as Γ},
      readArgs? as Γ ps = some args → ps = args.premises
  | [], _, [], .nil, _ => rfl
  | [], _, _ :: _, _, h | _ :: _, _, [], _, h => by simp [readArgs?] at h
  | (bs, s) :: as, Γ, ⟨(Δ, t), hd⟩ :: rest, args, h => by
      simp only [readArgs?] at h; split at h
      · rename_i heq; rcases heq with ⟨rfl, rfl⟩
        obtain ⟨tl, htl, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [LayoutArgs.premises, premises_of_readArgs?_eq_some htl]
      · cases h

theorem readArgs?_eq_none_of_length_ne :
    ∀ {as : List (MetaArity S)} {Γ : Ctx S} {ps : List (Judgment T)},
      ps.length ≠ as.length → readArgs? as Γ ps = none
  | [], _, [], h => absurd rfl h
  | [], _, _ :: _, _ | _ :: _, _, [], _ => rfl
  | (bs, s) :: as, Γ, ⟨(Δ, t), hd⟩ :: rest, h => by
      simp only [readArgs?]; split
      · rename_i heq; rcases heq with ⟨rfl, rfl⟩
        rw [readArgs?_eq_none_of_length_ne (fun eq => h (by simp [eq]))]; rfl
      · rfl

theorem readArgs?_cons_eq_none_of_mismatch {bs : List S.Srt} {s : S.Srt}
    {as : List (MetaArity S)} {Γ Δ : Ctx S} {t : S.Srt}
    (hd : LayoutTerm T Δ t) (rest : List (Judgment T)) (h : Δ ≠ bs ++ Γ ∨ t ≠ s) :
    readArgs? ((bs, s) :: as) Γ (⟨(Δ, t), hd⟩ :: rest) = none := by
  have hneg : ¬ (Δ = bs ++ Γ ∧ t = s) := fun ⟨h1, h2⟩ => h.elim (· h1) (· h2)
  simp [readArgs?, hneg]

def applyWitness (w : StepWitness T) (premises : List (Judgment T)) : Option (Judgment T) :=
  match w with
  | .var Γ s v => if premises.isEmpty then some ⟨(Γ, s), .var v⟩ else none
  | .app Γ s op names => (readArgs? (S.arity op) Γ premises).map fun args => ⟨(Γ, s), .app op names args⟩

theorem applyWitness_sorts {w : StepWitness T} {premises : List (Judgment T)} {j : Judgment T}
    (h : applyWitness w premises = some j) :
    j.1 = w.scopedSort ∧ premises.map Sigma.fst = w.argSorts := by
  cases w with
  | var Γ s v =>
      simp only [applyWitness] at h
      cases premises with
      | nil => simp only [List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
      | cons _ _ => simp at h
  | app Γ s op names =>
      simp only [applyWitness, Option.map_eq_some_iff] at h
      obtain ⟨args, hargs, rfl⟩ := h
      rw [premises_of_readArgs?_eq_some hargs]; exact ⟨rfl, premises_sorts_of_args args⟩

/-! ### Well-tagged wire trees and postorder round-trip -/

mutual
def wellTaggedTree : Tree (ScopedSort S) (StepWitness T) → Bool
  | .ref _ _ => true
  | .node p w cs => (p == w.scopedSort) && (cs.map treeSort == w.argSorts) && wellTaggedForest cs

def wellTaggedForest : List (Tree (ScopedSort S) (StepWitness T)) → Bool
  | [] => true
  | c :: cs => wellTaggedTree c && wellTaggedForest cs
end

mutual
theorem wellTaggedTree_encodeTree :
    ∀ {Γ : Ctx S} {s : S.Srt} (t : LayoutTerm T Γ s), wellTaggedTree (encodeTree t) = true
  | _, _, .var _ => by simp [encodeTree, wellTaggedTree, wellTaggedForest, StepWitness.scopedSort, StepWitness.argSorts]
  | _, _, .app _ _ args => by
      simp [encodeTree, wellTaggedTree, StepWitness.scopedSort, StepWitness.argSorts,
        map_treeSort_encodeArgsTree args, wellTaggedForest_encodeArgsTree args]

theorem wellTaggedForest_encodeArgsTree :
    ∀ {as : List (MetaArity S)} {Γ : Ctx S} (args : LayoutArgs T as Γ),
      wellTaggedForest (encodeArgsTree args) = true
  | _, _, .nil => rfl
  | _, _, .cons hd tl => by simp [encodeArgsTree, wellTaggedForest, wellTaggedTree_encodeTree hd, wellTaggedForest_encodeArgsTree tl]
end

mutual
theorem meaning_encodeTree (b : ScopedSort S → Bank (Judgment T)) :
    ∀ {Γ : Ctx S} {s : S.Srt} (t : LayoutTerm T Γ s),
      Tree.meaning applyWitness b (encodeTree t) = some ⟨(Γ, s), t⟩
  | _, _, .var _ => rfl
  | _, _, .app _ _ args => by
      simp only [encodeTree, Tree.meaning, arguments_encodeArgsTree b args, Option.bind_some,
        applyWitness, readArgs?_premises, Option.map_some]

theorem arguments_encodeArgsTree (b : ScopedSort S → Bank (Judgment T)) :
    ∀ {as : List (MetaArity S)} {Γ : Ctx S} (args : LayoutArgs T as Γ),
      Tree.arguments applyWitness b (encodeArgsTree args) = some args.premises
  | _, _, .nil => rfl
  | _, _, .cons hd tl => by
      simp only [encodeArgsTree, Tree.arguments, meaning_encodeTree b hd,
        arguments_encodeArgsTree b tl, LayoutArgs.premises]; rfl
end

/-- Decode a witness-only Q-DAG tree under strict cell-tag validation
(`wellTaggedTree`) and left-to-right stack postorder (`Tree.postorder`). -/
def decodeTree (m : TermStore T) (tree : Tree (ScopedSort S) (StepWitness T)) :
    Option (Judgment T × TermStore T) :=
  if wellTaggedTree tree then Tree.readOne (Tree.reverseArgs applyWitness) m tree.mirror else none

theorem decodeTree_encodeTree (m : TermStore T) {Γ : Ctx S} {s : S.Srt} (t : LayoutTerm T Γ s) :
    decodeTree m (encodeTree t) = some (⟨(Γ, s), t⟩, m) := by
  simp only [decodeTree, wellTaggedTree_encodeTree t, ↓reduceIte, Tree.postorder, meaning_encodeTree]; rfl

theorem decodeTree_sort_sound {m m' : TermStore T} (hw : StoreWellScoped m)
    {tree : Tree (ScopedSort S) (StepWitness T)} {j : Judgment T}
    (ok : decodeTree m tree = some (j, m')) : j.1 = treeSort tree ∧ m' = m := by
  unfold decodeTree at ok; split at ok
  · rename_i hwt; rw [Tree.postorder] at ok
    obtain ⟨a, ha, hpair⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    refine ⟨?_, rfl⟩
    cases tree with
    | ref p slot => exact hw.2 p slot a ha
    | node p w cs =>
        simp only [wellTaggedTree, Bool.and_eq_true, beq_iff_eq] at hwt
        obtain ⟨xs, _, happ⟩ := Option.bind_eq_some_iff.mp ha
        exact (applyWitness_sorts happ).1.trans hwt.1.1.symm
  · cases ok

theorem decodeTree_ref_empty (p : ScopedSort S) (slot : Nat) :
    decodeTree (Store.empty : TermStore T) (.ref p slot) = none := by
  simp [decodeTree, wellTaggedTree, Tree.postorder, Tree.meaning, Store.empty, Bank.lookup]

/-- Strict tag discipline for a physical DAG row: output cell sort, witness sort,
and every fetched operand port sort must match the judgment and operator arity. -/
def wellTaggedRow (r : TermRow T) : Bool :=
  (r.out.1 == r.claim.1) && (r.op.scopedSort == r.claim.1) && (r.args.map Prod.fst == r.op.argSorts)

def wellTaggedRows (rows : List (TermRow T)) : Bool := rows.all wellTaggedRow

mutual
theorem wellTaggedRows_encodeRows :
    ∀ {Γ : Ctx S} {s : S.Srt} (t : LayoutTerm T Γ s), wellTaggedRows (encodeRows t) = true
  | _, _, .var _ => by simp [encodeRows, wellTaggedRows, wellTaggedRow, StepWitness.scopedSort, StepWitness.argSorts]
  | _, _, .app _ _ args => by
      have hargs : (encodeArgsRows args).all wellTaggedRow = true := wellTaggedRows_encodeArgsRows args
      simp only [encodeRows, wellTaggedRows, List.all_append, List.all_cons, List.all_nil, hargs,
        wellTaggedRow, StepWitness.scopedSort, StepWitness.argSorts, List.map_map, Function.comp_def,
        beq_self_eq_true, Bool.and_self]

theorem wellTaggedRows_encodeArgsRows :
    ∀ {as : List (MetaArity S)} {Γ : Ctx S} (args : LayoutArgs T as Γ),
      wellTaggedRows (encodeArgsRows args) = true
  | _, _, .nil => rfl
  | _, _, .cons hd tl => by
      have htl : (encodeArgsRows tl).all wellTaggedRow = true := wellTaggedRows_encodeArgsRows tl
      have hhd : (encodeRows hd).all wellTaggedRow = true := wellTaggedRows_encodeRows hd
      simp only [encodeArgsRows, wellTaggedRows, List.all_append, htl, hhd, Bool.and_self]
end

/-! ### `termWitness`, checked replay, shared `QDagPacket`s, and slicing -/

section CheckedRows

variable [∀ s, DecidableEq (S.Op s)]

/-- Exact `RuleWitness` connecting `StepWitness T` to `termRule T`. -/
def termWitness (T : LayoutTable S) : RuleWitness.{0, 0} (termRule T) where
  W := StepWitness T
  isInstance w premises concl := decide (applyWitness w premises = some concl)
  sound w premises concl ok := by
    have h := of_decide_eq_true ok
    cases w with
    | var Γ s v =>
        simp only [applyWitness] at h
        cases premises with
        | nil => simp only [List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at h; subst h; exact .var v
        | cons _ _ => simp at h
    | app Γ s op names =>
        simp only [applyWitness, Option.map_eq_some_iff] at h
        obtain ⟨args, hargs, rfl⟩ := h
        rw [premises_of_readArgs?_eq_some hargs]; exact .app op names args
  complete premises concl law := by
    cases law with
    | @var Γ s v => exact ⟨.var Γ s v, decide_eq_true (by simp [applyWitness])⟩
    | @app Γ s op names args =>
        exact ⟨.app Γ s op names, decide_eq_true (by simp [applyWitness, readArgs?_premises])⟩

mutual
def encodeProof : {Γ : Ctx S} → {s : S.Srt} → LayoutTerm T Γ s →
    Authority.Proof (termWitness T) (ScopedSort S)
  | Γ, s, .var v => .node (Γ, s) (.var Γ s v, ⟨(Γ, s), .var v⟩) []
  | Γ, s, .app op names args =>
      .node (Γ, s) (.app Γ s op names, ⟨(Γ, s), .app op names args⟩) (encodeArgsProof args)

def encodeArgsProof : {as : List (MetaArity S)} → {Γ : Ctx S} →
    LayoutArgs T as Γ → List (Authority.Proof (termWitness T) (ScopedSort S))
  | _, _, .nil => []
  | _, _, .cons hd tl => encodeProof hd :: encodeArgsProof tl
end

mutual
theorem meaning_encodeProof (b : ScopedSort S → Bank (Judgment T)) :
    ∀ {Γ : Ctx S} {s : S.Srt} (t : LayoutTerm T Γ s),
      Tree.meaning (Authority.interpret (termWitness T)) b (encodeProof t) = some ⟨(Γ, s), t⟩
  | _, _, .var _ => by simp [encodeProof, Tree.meaning, Tree.arguments, Authority.interpret, termWitness, applyWitness]
  | _, _, .app _ _ args => by
      rw [encodeProof, Tree.meaning, arguments_encodeArgsProof b args]
      simp [Authority.interpret, termWitness, applyWitness, readArgs?_premises]

theorem arguments_encodeArgsProof (b : ScopedSort S → Bank (Judgment T)) :
    ∀ {as : List (MetaArity S)} {Γ : Ctx S} (args : LayoutArgs T as Γ),
      Tree.arguments (Authority.interpret (termWitness T)) b (encodeArgsProof args) = some args.premises
  | _, _, .nil => rfl
  | _, _, .cons hd tl => by
      simp only [encodeArgsProof, Tree.arguments, meaning_encodeProof b hd,
        arguments_encodeArgsProof b tl, LayoutArgs.premises]; rfl
end

theorem evaluate_encodeProof (m : TermStore T) {Γ : Ctx S} {s : S.Srt} (t : LayoutTerm T Γ s) :
    Authority.evaluate (termWitness T) m (encodeProof t) = some (⟨(Γ, s), t⟩, m) := by
  rw [Authority.evaluate, Tree.postorder, meaning_encodeProof]; rfl

/-- Replay physical DAG rows only after verifying every row's cell/port tags. -/
def runChecked (m : TermStore T) (rows : List (TermRow T)) : Option (TermStore T) :=
  if wellTaggedRows rows then Layout.run (termWitness T) m rows else none

theorem runChecked_preserves_wellScoped {m m' : TermStore T} {rows : List (TermRow T)}
    (hw : StoreWellScoped m) (ok : runChecked m rows = some m') : StoreWellScoped m' := by
  unfold runChecked at ok; split at ok
  · rename_i hwt
    induction rows generalizing m with
    | nil => simp only [Layout.run, Option.some.injEq] at ok; exact ok ▸ hw
    | cons r rs ih =>
        simp only [wellTaggedRows, List.all_cons, Bool.and_eq_true] at hwt
        have hout : r.out.1 = r.claim.1 := by
          simp only [wellTaggedRow, Bool.and_eq_true, beq_iff_eq] at hwt; exact hwt.1.1.1
        simp only [Layout.run] at ok
        cases hf : m.fetch r.args with
        | none => simp [hf] at ok
        | some pair =>
            rcases pair with ⟨xs, u⟩; simp only [hf, Bind.bind, Option.bind] at ok
            split at ok
            · exact ih (write_preserves_tagged (fetch_preserves_tagged hw hf).2 hout) hwt.2 ok
            · cases ok
  · cases ok

/-- Decode a shared Q-DAG packet under strict tag checking (`runChecked`).
Untouched store cells are not required to be drained by `decodePacket`; last-use
packets produced by `checked_slice_packet` drain the frontier on `TAKE`. -/
def decodePacket (pkt : QDagPacket T) : Option (Judgment T) := do
  let final ← runChecked Store.empty pkt.rows
  let (j, _) ← final.read pkt.root
  return j

theorem decodePacket_root_sort {pkt : QDagPacket T} {j : Judgment T}
    (ok : decodePacket pkt = some j) : j.1 = pkt.root.1 := by
  simp only [decodePacket] at ok
  cases hrun : runChecked Store.empty pkt.rows with
  | none => simp [hrun] at ok
  | some final =>
      simp only [hrun, Bind.bind, Option.bind] at ok
      cases hread : final.read pkt.root with
      | none => simp [hread] at ok
      | some pair =>
          rcases pair with ⟨a, u⟩
          simp only [hread, Pure.pure, Option.some.injEq] at ok; subst ok
          exact (read_preserves_tagged (runChecked_preserves_wellScoped (empty_storeTagged _) hrun) hread).1

/-- Decode a `QDagPacket` at an expected scoped sort `(Γ, s)` and project it to
a raw nominal term in ambient named context `ν`. -/
def decodeRaw {Γ : Ctx S} (ν : Names Γ) (s : S.Srt) (pkt : QDagPacket T) : Option (Raw S s) :=
  match decodePacket pkt with
  | some ⟨(Δ, t), u⟩ =>
      if h : Δ = Γ ∧ t = s then
        match Δ, t, u, h with | _, _, u, ⟨rfl, rfl⟩ => some (u.toRaw ν)
      else none
  | none => none

/-- Two decoded Q-DAG packets satisfying the capture-avoidance precondition
`DistinctScopes ν` with equal core erasures decode to alpha-equivalent raw
nominal terms. -/
theorem decodeRaw_alphaEq {pkt₁ pkt₂ : QDagPacket T} {Γ : Ctx S} {s : S.Srt}
    (ν : Names Γ) {t₁ t₂ : LayoutTerm T Γ s}
    (h₁ : decodePacket pkt₁ = some ⟨(Γ, s), t₁⟩) (h₂ : decodePacket pkt₂ = some ⟨(Γ, s), t₂⟩)
    (hd₁ : t₁.DistinctScopes ν) (hd₂ : t₂.DistinctScopes ν) (he : t₁.eraseLayout = t₂.eraseLayout) :
    ∃ r₁ r₂, decodeRaw ν s pkt₁ = some r₁ ∧ decodeRaw ν s pkt₂ = some r₂ ∧ AlphaEq r₁ r₂ :=
  ⟨t₁.toRaw ν, t₂.toRaw ν, by simp [decodeRaw, h₁], by simp [decodeRaw, h₂],
    LayoutTerm.alphaEq_of_eraseLayout_eq ν hd₁ hd₂ he⟩

private theorem layout_run_append (m : TermStore T) (r₁ r₂ : List (TermRow T)) :
    Layout.run (termWitness T) m (r₁ ++ r₂) =
      (Layout.run (termWitness T) m r₁).bind fun n => Layout.run (termWitness T) n r₂ := by
  induction r₁ generalizing m with
  | nil => rfl
  | cons r rs ih =>
      simp only [List.cons_append, Layout.run]
      cases m.fetch r.args with
      | none => rfl
      | some pair => rcases pair with ⟨xs, u⟩; simp only [Bind.bind, Option.bind]; split <;> [exact ih _; rfl]

mutual
theorem run_encodeRows (m : TermStore T) :
    ∀ {Γ : Ctx S} {s : S.Srt} (t : LayoutTerm T Γ s),
      Layout.run (termWitness T) m (encodeRows t) = some (m.write ((Γ, s), .push) ⟨(Γ, s), t⟩)
  | Γ, s, .var v => by
      have hw : (termWitness T).isInstance (.var Γ s v) [] ⟨(Γ, s), .var v⟩ = true := decide_eq_true rfl
      simp [encodeRows, Layout.run, Store.fetch, hw]
  | Γ, s, .app op names args => by
      have hw : (termWitness T).isInstance (.app Γ s op names) args.premises
          ⟨(Γ, s), .app op names args⟩ = true :=
        decide_eq_true (by simp [applyWitness, readArgs?_premises])
      rw [encodeRows, layout_run_append]
      have hargs := run_encodeArgsRows m args
      cases hrun : Layout.run (termWitness T) m (encodeArgsRows args) with
      | none => simp [hrun] at hargs
      | some n =>
          rw [hrun] at hargs; simp only [Option.bind_some] at hargs
          simp only [Layout.run, hargs, Bind.bind, Option.bind, hw, ↓reduceIte]

theorem run_encodeArgsRows (m : TermStore T) :
    ∀ {as : List (MetaArity S)} {Γ : Ctx S} (args : LayoutArgs T as Γ),
      (Layout.run (termWitness T) m (encodeArgsRows args)).bind
        (fun n => n.fetch (as.map fun a => ((a.1 ++ Γ, a.2), .pop))) = some (args.premises, m)
  | _, _, .nil => rfl
  | _, _, .cons hd tl => by
      rw [encodeArgsRows, layout_run_append]
      have htl := run_encodeArgsRows m tl
      cases hrun : Layout.run (termWitness T) m (encodeArgsRows tl) with
      | none => simp [hrun] at htl
      | some n =>
          rw [hrun] at htl; simp only [Option.bind_some] at htl ⊢
          rw [run_encodeRows n hd]
          simp only [List.map_cons, Store.fetch, Store.pop_push, Bind.bind, Option.bind, htl,
            Pure.pure, LayoutArgs.premises]
end

theorem decodePacket_encodePacket {Γ : Ctx S} {s : S.Srt} (t : LayoutTerm T Γ s) :
    decodePacket (encodePacket t) = some ⟨(Γ, s), t⟩ := by
  simp only [decodePacket, encodePacket, runChecked, wellTaggedRows_encodeRows t, ↓reduceIte,
    run_encodeRows, Store.pop_push, Bind.bind, Option.bind, Pure.pure]

private theorem place_wellTagged {O : Type} {kind : Nat → ScopedSort S}
    {n : Nat} {cache final : Array (Judgment T)} (hsz : cache.size = n)
    {ns : List (TermNode T O)} {m : Store (ScopedSort S) (Fin n)} {roots : List Nat}
    (hreplay : DerivationGraph.replayFrom (termWitness T) cache ns = some final)
    (hkindCache : ∀ i (hi : i < cache.size), kind i = (cache[i]'hi).1)
    (hkindNs : ∀ j (hj : j < ns.length), kind (n + j) = (ns[j]'hj).conclusion.1)
    (hfront : Layout.Frontier kind m (Layout.demand ns roots)) :
    ∃ (rows : List (TermRow T)) (z : Store (ScopedSort S) (Fin (n + ns.length))),
      Layout.Routes m ns rows z ∧ Layout.Frontier kind z roots ∧ wellTaggedRows rows = true := by
  induction ns generalizing n cache m with
  | nil => exact ⟨[], m, .nil m, hfront, rfl⟩
  | cons node rest ih =>
      rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
      simp only [DerivationGraph.replayFrom] at hreplay
      cases hstep : node.replay (termWitness T) cache with
      | none => simp [hstep] at hreplay
      | some nextCache =>
          simp only [hstep, Bind.bind, Option.bind] at hreplay
          obtain ⟨premises, hlookup, hvalid, rfl⟩ :=
            (DerivationGraph.Node.replay_eq_some_iff (termWitness T) _ _ _).mp hstep
          have hearlier : ∀ i ∈ node.parents, i < n :=
            fun i hi => hsz ▸ DerivationGraph.lookupPremises_indices_lt hlookup i hi
          have hfront' : Layout.Frontier kind m (node.parents ++ Layout.demand rest roots) := by
            simpa [Layout.demand, List.append_assoc] using hfront
          obtain ⟨ps, ys, u, hfetch, hkeys, hfrontMid⟩ := Layout.Frontier.fetch node.parents hfront' hearlier
          have hkindNext : ∀ i (hi : i < (cache.push node.conclusion).size),
              kind i = ((cache.push node.conclusion)[i]'hi).1 := by
            intro i hi
            by_cases hlt : i < cache.size
            · rw [Array.getElem_push_lt hlt]; exact hkindCache i hlt
            · have heq : i = cache.size := by simp at hi; omega
              subst heq; rw [Array.getElem_push_eq, hsz]; simpa using hkindNs 0 (Nat.zero_lt_succ _)
          have hkindRest : ∀ j (hj : j < rest.length), kind ((n + 1) + j) = (rest[j]'hj).conclusion.1 :=
            fun j hj => by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hkindNs (j + 1) (Nat.succ_lt_succ hj)
          obtain ⟨rows, z, hroutes, hfrontEnd, hwtRest⟩ :=
            ih (by simp [hsz]) (m := Layout.next u (Layout.destination kind n (Layout.demand rest roots)))
              hreplay hkindNext hkindRest hfrontMid.put
          have ⟨hsort, hargs⟩ := applyWitness_sorts (of_decide_eq_true hvalid)
          have hout : (Layout.destination kind n (Layout.demand rest roots)).1 = node.conclusion.1 := by
            simpa [Layout.destination] using hkindNs 0 (Nat.zero_lt_succ _)
          have htag : StoreTagged (fun y : Fin n => kind y.val) m :=
            ⟨fun s _ h => by simp [hfront'.stackEmpty s] at h,
             fun p i x h => (hfront'.sorted (p := (p, i)) h).symm⟩
          have hpsSorts : ps.map Prod.fst = node.witness.argSorts := by
            calc
              ps.map Prod.fst = ys.map (fun y => kind y.val) := (fetch_preserves_tagged htag hfetch).1
              _ = (ys.map Fin.val).map kind := by simp [List.map_map, Function.comp_def]
              _ = node.parents.map kind := by rw [hkeys]
              _ = premises.map Sigma.fst := lookupPremises_sorts hkindCache hlookup
              _ = node.witness.argSorts := hargs
          have hwtRow : wellTaggedRow ⟨ps, Layout.destination kind n (Layout.demand rest roots),
              node.witness, node.conclusion⟩ = true := by simp [wellTaggedRow, hout, hsort, hpsSorts]
          refine ⟨⟨ps, Layout.destination kind n (Layout.demand rest roots),
              node.witness, node.conclusion⟩ :: rows, z, ?_, hfrontEnd,
            by simp only [wellTaggedRows, List.all_cons, hwtRow, Bool.true_and]; exact hwtRest⟩
          cases node; simp only at hkeys; subst hkeys; exact .cons hfetch hroutes

theorem routes_length {S J W O : Type} [DecidableEq S]
    {n k : Nat} {m : Store S (Fin n)} {nodes : List (DerivationGraph.Node J W O)}
    {rows : List (Layout.Row S J W)} {z : Store S (Fin k)}
    (h : Layout.Routes m nodes rows z) : rows.length = nodes.length := by
  induction h with
  | nil _ => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

/-- Any replayable chronological term DAG exports its least dependency-closed
slice via `CheckedProofSlice.exportRoot` and compiles it using derived `nodeKind`
sorts into a routed, frontier-tracked, well-tagged last-use `QDagPacket`
decoding to the exact root term. -/
theorem checked_slice_packet {O : Type} {src : List (TermNode T O)} {root : Nat}
    {cache : Array (Judgment T)} {claim : Judgment T}
    (hreplay : DerivationGraph.replay (termWitness T) src = some cache)
    (hroot : cache[root]? = some claim) :
    ∃ (dst : List (TermNode T O)) (k slot : Nat)
      (z : Store (ScopedSort S) (Fin dst.length)) (pkt : QDagPacket T),
      TierZero.CheckedProofSlice.exportRoot (termWitness T) src root = some (dst, k) ∧
      Layout.Routes (Store.empty : Store (ScopedSort S) (Fin 0)) dst pkt.rows z ∧
      Layout.Frontier (nodeKind claim.1 dst) z [k] ∧
      pkt.root = (nodeKind claim.1 dst k, .take slot) ∧
      wellTaggedRows pkt.rows = true ∧ decodePacket pkt = some claim := by
  obtain ⟨⟨dst, k⟩, hexp⟩ := Option.isSome_iff_exists.mp
    ((TierZero.CheckedProofSlice.export_iff (termWitness T) src root).mpr ⟨cache, claim, hreplay, hroot⟩)
  obtain ⟨big, small, j, hbig, hsmall, hbigRoot, hsmallRoot⟩ :=
    TierZero.CheckedProofSlice.checked (termWitness T) _ _ _ dst k hexp
  have hce := Option.some.inj (hreplay.symm.trans hbig); subst hce
  have hj := Option.some.inj (hroot.symm.trans hbigRoot); subst hj
  let kind := nodeKind claim.1 dst
  have hkindDst : ∀ i (hi : i < dst.length), kind (0 + i) = (dst[i]'hi).conclusion.1 := by
    intro i hi; simp only [kind, nodeKind, Nat.zero_add]; rw [List.getElem?_eq_getElem hi]
  obtain ⟨rows, z, hroutes, hfront, hwt⟩ :=
    place_wellTagged (kind := kind) (n := 0) (cache := #[]) rfl (ns := dst)
      (roots := [k]) hsmall (fun _ hi => by simp at hi) hkindDst (Layout.Frontier.start kind _)
  revert z hroutes hfront; rw [Nat.zero_add]; intro z hroutes hfront
  have hlen : small.size = dst.length := by simpa using DerivationGraph.replayFrom_size (termWitness T) hsmall
  have hklt : k < dst.length := by have := (Array.getElem?_eq_some_iff.mp hsmallRoot).1; omega
  let idx : Fin dst.length := ⟨k, hklt⟩
  obtain ⟨⟨s, slot⟩, hslot⟩ := (hfront.live idx).mp (List.mem_singleton.mpr rfl)
  have hs : s = kind k := hfront.sorted hslot; subst hs
  have hreadZ : z.read (kind k, .take slot) = some (idx, Layout.clearAt z (kind k, slot)) := by
    have hslot' : Bank.lookup (z.bank (kind k)) slot = some idx := hslot
    simp only [Store.read, Layout.clearAt, hslot']; rfl
  obtain ⟨m, u, hrun, hreadM⟩ :=
    (Layout.root_iff (termWitness T) hroutes hreadZ claim).mpr ⟨small, hsmall, hsmallRoot⟩
  exact ⟨dst, k, slot, z, ⟨rows, (kind k, .take slot)⟩, hexp, hroutes, hfront, rfl, hwt,
    by simp [decodePacket, runChecked, hwt, hrun, hreadM]⟩

theorem exportRoot_length {O : Type} {src dst : List (TermNode T O)} {root k : Nat}
    (hexp : TierZero.CheckedProofSlice.exportRoot (termWitness T) src root = some (dst, k)) :
    dst.length = (TierZero.CheckedProofSlice.retained
      (fun i => decide (i ∈ TierZero.CheckedProofSlice.live {root} 0 src)) 0 src).length := by
  let src' : List (DerivationGraph.Node (Judgment T) (termWitness T).W O) := src
  have hexp' : TierZero.CheckedProofSlice.exportRoot (termWitness T) src' root = some (dst, k) := hexp
  unfold TierZero.CheckedProofSlice.exportRoot TierZero.CheckedProofSlice.slice at hexp'
  obtain ⟨_, _, h1⟩ := Option.bind_eq_some_iff.mp hexp'
  obtain ⟨_, _, h2⟩ := Option.bind_eq_some_iff.mp h1
  obtain ⟨⟨rows, _⟩, hemit, h3⟩ := Option.bind_eq_some_iff.mp h2
  obtain ⟨_, _, hpair⟩ := Option.bind_eq_some_iff.mp h3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpair)
  have hl := congrArg List.length (TierZero.CheckedProofSlice.emitted_rows _ _ _ _ _ _ hemit)
  simp only [List.length_map] at hl; exact hl

end CheckedRows
end DecSrt
end QDagInstantiation

/-! ## Shared-DAG `CoGSLTLayer` over `LanguageDef BindingLayout.extension` -/

section SharedDagLayer

def erasePattern {L : LanguageDef.Source} {T : LayoutTable (BindingSyntax.signatureOf L)}
    {Γ : List TypeExpr} {s : TypeExpr} (t : LayoutTerm T Γ s) : Pattern :=
  BindingSyntax.erase t.eraseLayout

theorem erasePattern_typed {L : LanguageDef.Source} {T : LayoutTable (BindingSyntax.signatureOf L)}
    {Γ : List TypeExpr} {s : TypeExpr} (t : LayoutTerm T Γ s) :
    WellSorted.HasType L WellSorted.FreeTypeContext.empty Γ (erasePattern t) s :=
  BindingSyntax.erase_typed t.eraseLayout

def decodePackets {S : Signature} (T : LayoutTable S) [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] :
    List (QDagPacket T) → Option (List (Judgment T))
  | [] => some []
  | pkt :: rest => do let j ← decodePacket pkt; let js ← decodePackets T rest; return j :: js

theorem decodePackets_encode {S : Signature} (T : LayoutTable S) [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)]
    (js : List (Judgment T)) : decodePackets T (js.map fun j => encodePacket j.2) = some js := by
  induction js with
  | nil => rfl
  | cons j rest ih => simp only [List.map_cons, decodePackets, decodePacket_encodePacket, ih]; rfl

/-- Shared-DAG term presentation `CoGSLTLayer` over a `LanguageDef.Source` equipped
with its `BindingLayout` declarations (`LayoutBase`). Each declaration is a
self-contained shared `QDagPacket` over `layoutTableOfExtended base`. -/
def dagLayer : CoGSLTLayer LayoutBase where
  Fiber base := List (Judgment (layoutTableOfExtended base))
  sourceGSLT base := ExactDeclarationCodec.documentGSLT (QDagPacket (layoutTableOfExtended base))
  elaborate base doc := decodePackets (layoutTableOfExtended base) doc.values
  quote _ js := .bundle (js.map fun j => .declaration (encodePacket j.2))
  elaborate_quote := by
    intro base js
    have hmap : js.map (fun j => DeclarationDocument.declaration (encodePacket j.2)) =
        (js.map fun j => encodePacket j.2).map DeclarationDocument.declaration := by
      simp [List.map_map, Function.comp_def]
    rw [hmap, DeclarationDocument.values_bundle_map, decodePackets_encode (layoutTableOfExtended base)]
  elaborate_equation := fun base _ _ same => congrArg (decodePackets (layoutTableOfExtended base)) same
  elaborate_rewrite := fun _ _ _ step => False.elim step

theorem distinguish (base : LayoutBase) {x y : dagLayer.Fiber base} (h : x ≠ y) :
    ¬ (dagLayer.sourceGSLT base).Equiv (dagLayer.quote base x) (dagLayer.quote base y) :=
  BindingLayout.separate dagLayer base h

end SharedDagLayer

/-! ## Positive and negative separating controls -/

namespace Controls

open BindingLayout.Controls (expr pair vac grammar joint unused installed)
open BindingSyntax (signatureOf)

private theorem judgment_ne_of_term_ne {S : Signature} {T : LayoutTable S}
    {Γ : Ctx S} {s : S.Srt} {t₁ t₂ : LayoutTerm T Γ s} (h : t₁ ≠ t₂) :
    (⟨(Γ, s), t₁⟩ : Judgment T) ≠ ⟨(Γ, s), t₂⟩ :=
  fun eq => h (eq_of_heq (Sigma.mk.inj_iff.mp eq).2)

abbrev S := signatureOf grammar
abbrev T := layoutTableOfExtended installed

def level : TypeExpr := .base "Level"

def bothRule : GrammarRule :=
  { label := "Both", category := "Expr", syntaxPattern := [],
    params := [.simple "a" expr, .simple "b" expr] }

def lvlRule : GrammarRule :=
  { label := "Lvl", category := "Level", syntaxPattern := [], params := [] }

def multiRule : GrammarRule :=
  { label := "Multi", category := "Expr", syntaxPattern := [],
    params := [.multiAbstractionNamed ["x", "y"] "body" expr] }

def richGrammar : LanguageDef.Source :=
  { LanguageDef.Source.empty "QDagControls" with
    types := [TypeDecl.plain "Expr", TypeDecl.plain "Level"]
    terms := [vac, bothRule, lvlRule, multiRule] }

theorem richGrammar_isCore : isCore richGrammar = true := by decide

def richCore : CoreLanguageDef := CoreLanguageDef.ofResolved richGrammar
  (Mettapedia.OSLF.MeTTaIL.CoreReduction.resolved_of_core richGrammar_isCore)
def richBase : LayoutBase := ofCore richCore []
abbrev RS := signatureOf richGrammar
abbrev RT := layoutTableOfExtended richBase

def richVacOp : RS.Op expr :=
  .constructor vac (by simp [richGrammar]) (by rintro ⟨_, _, _, he⟩; cases he) .nil

def richBothOp : RS.Op expr :=
  .constructor bothRule (by simp [richGrammar]) (by rintro ⟨_, _, _, he⟩; cases he)
    (.cons (.simple "a" expr) (.cons (.simple "b" expr) .nil))

def richLvlOp : RS.Op level :=
  .constructor lvlRule (by simp [richGrammar]) (by rintro ⟨_, _, _, he⟩; cases he) .nil

def richMultiOp : RS.Op expr :=
  .constructor multiRule (by simp [richGrammar]) (by rintro ⟨_, _, _, he⟩; cases he)
    (.cons (.multiAbstractionBase ["x", "y"] "body" "Expr" 2) .nil)

private theorem decl_ne_of_key {L : LanguageDef.Source} (d : BindingLayout.Declaration L)
    {s : TypeExpr} (op : BindingSyntax.Operator L s)
    (h : BindingSyntax.operatorKey d.op ≠ BindingSyntax.operatorKey op) :
    ¬ (d.result = s ∧ HEq d.op op) := by
  rintro ⟨rfl, he⟩; exact h (congrArg BindingSyntax.operatorKey (eq_of_heq he))

theorem T_joint : T.layout joint.op = joint.layout := layoutTableOf_cons_self joint [unused]

theorem T_unused : T.layout unused.op = unused.layout := by
  rw [show T.layout unused.op = (layoutTableOf [joint, unused]).layout unused.op from rfl,
    layoutTableOf_cons_of_ne joint [unused] unused.op
      (decl_ne_of_key _ _ (by simp [BindingSyntax.operatorKey, joint, unused, pair, vac])),
    layoutTableOf_cons_self unused []]

def mkNames {S : Signature} {ar : List (MetaArity S)} {p q : BindingLayout S ar}
    (h : p = q) (xs : Names q.slots) : Names p.slots := h ▸ xs

private theorem scopes_mkNames {S : Signature} {ar : List (MetaArity S)}
    {p q : BindingLayout S ar} (h : p = q) (xs : Names q.slots) (i : Fin ar.length) :
    p.scopes (mkNames h xs) i = q.scopes xs i := by subst h; rfl

private theorem level_ne_expr : level ≠ expr := by decide
private theorem closedSort_ne {σ : Signature} {a b : σ.Srt} (h : a ≠ b) :
    (([], a) : ScopedSort σ) ≠ ([], b) := fun eq => h (Prod.mk.inj eq).2

def bodyVar : LayoutTerm T [expr] expr := .var .zero
def bodyVac : LayoutTerm T [expr] expr := .app unused.op (mkNames T_unused (.cons 7 .nil)) .nil
def unusedTerm (n : Nat) : LayoutTerm T [] expr := .app unused.op (mkNames T_unused (.cons n .nil)) .nil
def jointTerm (n : Nat) : LayoutTerm T [] expr :=
  .app joint.op (mkNames T_joint (.cons n .nil)) (.cons bodyVar (.cons bodyVac .nil))
def jointTermSwapped (n : Nat) : LayoutTerm T [] expr :=
  .app joint.op (mkNames T_joint (.cons n .nil)) (.cons bodyVac (.cons bodyVar .nil))
def closedLvlTerm : LayoutTerm RT [] level := .app richLvlOp .nil .nil
def richVacTerm : LayoutTerm RT [] expr := .app richVacOp .nil .nil

/-! ### Positive controls: `joint`, `unused`, `multiAbstraction`, shared DAG, slicing, and alpha/capture -/

theorem joint_roundtrip :
    decodeTree (Store.empty : TermStore T) (encodeTree (jointTerm 42)) =
      some (⟨([], expr), jointTerm 42⟩, Store.empty) ∧
    Authority.evaluate (termWitness T) (Store.empty : TermStore T) (encodeProof (jointTerm 42)) =
      some (⟨([], expr), jointTerm 42⟩, Store.empty) ∧
    decodePacket (encodePacket (jointTerm 42)) = some ⟨([], expr), jointTerm 42⟩ ∧
    ((T.layout joint.op).scopes (mkNames T_joint (.cons 42 .nil)) ⟨0, by decide⟩).nameAt (s := expr) .zero = 42 ∧
    ((T.layout joint.op).scopes (mkNames T_joint (.cons 42 .nil)) ⟨1, by decide⟩).nameAt (s := expr) .zero = 42 :=
  ⟨decodeTree_encodeTree Store.empty _, evaluate_encodeProof Store.empty _, decodePacket_encodePacket _,
    congrArg (fun xs => xs.nameAt (s := expr) .zero) (scopes_mkNames T_joint (.cons 42 .nil) ⟨0, by decide⟩),
    congrArg (fun xs => xs.nameAt (s := expr) .zero) (scopes_mkNames T_joint (.cons 42 .nil) ⟨1, by decide⟩)⟩

theorem unused_roundtrip :
    decodeTree (Store.empty : TermStore T) (encodeTree (unusedTerm 99)) =
      some (⟨([], expr), unusedTerm 99⟩, Store.empty) ∧
    decodePacket (encodePacket (unusedTerm 99)) = some ⟨([], expr), unusedTerm 99⟩ :=
  ⟨decodeTree_encodeTree Store.empty _, decodePacket_encodePacket _⟩

def multiBody : LayoutTerm RT (List.replicate 2 expr) expr :=
  .app richBothOp .nil (.cons (.var .zero) (.cons (.var (.succ .zero)) .nil))
def multiTerm : LayoutTerm RT [] expr :=
  .app richMultiOp (.cons 10 (.cons 20 .nil)) (.cons multiBody .nil)

theorem multi_binder_roundtrip :
    decodeTree (Store.empty : TermStore RT) (encodeTree multiTerm) =
      some (⟨([], expr), multiTerm⟩, Store.empty) ∧
    decodePacket (encodePacket multiTerm) = some ⟨([], expr), multiTerm⟩ :=
  ⟨decodeTree_encodeTree Store.empty _, decodePacket_encodePacket _⟩

def pInner : ScopedSort RS := ([expr], expr)
def innerVar : LayoutTerm RT [expr] expr := .var .zero
def outerShared : LayoutTerm RT [expr] expr := .app richBothOp .nil (.cons innerVar (.cons innerVar .nil))
def innerJudgment : Judgment RT := ⟨pInner, innerVar⟩
def outerJudgment : Judgment RT := ⟨pInner, outerShared⟩

def sharedNode0 : TermNode RT Unit := ⟨innerJudgment, .var [expr] expr .zero, [], ()⟩
def sharedNode1 : TermNode RT Unit := ⟨outerJudgment, .app [expr] expr richBothOp .nil, [0, 0], ()⟩
def sharedRow0 : TermRow RT := ⟨[], (pInner, .save), .var [expr] expr .zero, innerJudgment⟩
def sharedRow1 : TermRow RT :=
  ⟨[(pInner, .keep 0), (pInner, .take 0)], (pInner, .save), .app [expr] expr richBothOp .nil, outerJudgment⟩
def sharedPacket : QDagPacket RT := ⟨[sharedRow0, sharedRow1], (pInner, .take 0)⟩

def symAfter0 : Store (ScopedSort RS) (Fin 1) :=
  Layout.next (Store.empty : Store (ScopedSort RS) (Fin 0)) (pInner, .save)
def symAfter1 : Store (ScopedSort RS) (Fin 2) :=
  Layout.next (symAfter0.setBank pInner (Bank.release (symAfter0.bank pInner) 0)) (pInner, .save)

theorem shared_dag_routes :
    Layout.Routes (Store.empty : Store (ScopedSort RS) (Fin 0))
      [sharedNode0, sharedNode1] [sharedRow0, sharedRow1] symAfter1 := by
  refine .cons (xs := []) (u := Store.empty) rfl ?_
  have hf : symAfter0.fetch [(pInner, .keep 0), (pInner, .take 0)] =
      some ([⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩],
        symAfter0.setBank pInner (Bank.release (symAfter0.bank pInner) 0)) := by
    simp [symAfter0, Layout.next, Store.fetch, Store.read, Store.write, Store.setBank, Store.map,
      Store.empty, Bank.save, Bank.lookup, Bank.map]
  exact .cons hf (.nil _)

theorem shared_dag_under_binder :
    wellTaggedRows [sharedRow0, sharedRow1] = true ∧
    dagLayer.elaborate richBase (.declaration sharedPacket) = some [outerJudgment] ∧
    ∃ z, summarize (Store.empty : TermStore RT)
        (rowsActions [sharedRow0, sharedRow1] ++ [.input (pInner, .take 0)]) = some z ∧
      z.livePeak pInner = 1 ∧ z.final.width pInner = 1 ∧ Bank.live (z.final.bank pInner) = 0 ∧ z.final.clear := by
  have hwt : wellTaggedRows [sharedRow0, sharedRow1] = true := by
    simp [wellTaggedRows, wellTaggedRow, sharedRow0, sharedRow1, innerJudgment, outerJudgment,
      pInner, StepWitness.scopedSort, StepWitness.argSorts, richBothOp]
  have hw0 : (termWitness RT).isInstance (.var [expr] expr .zero) [] innerJudgment = true := decide_eq_true rfl
  have hw1 : (termWitness RT).isInstance (.app [expr] expr richBothOp .nil)
      [innerJudgment, innerJudgment] outerJudgment = true :=
    decide_eq_true (by simp [applyWitness, innerJudgment, outerJudgment, outerShared, innerVar, pInner, richBothOp, readArgs?])
  have hrep : DerivationGraph.replay (termWitness RT) [sharedNode0, sharedNode1] =
      some #[innerJudgment, outerJudgment] := by
    simp [DerivationGraph.replay, DerivationGraph.replayFrom, DerivationGraph.Node.replay,
      DerivationGraph.lookupPremises, sharedNode0, sharedNode1, hw0, hw1]
  have hreadZ : symAfter1.read (pInner, .take 0) =
      some (⟨1, by decide⟩, Layout.clearAt symAfter1 (pInner, 0)) := by
    simp [symAfter1, symAfter0, Layout.next, Store.read, Store.write, Store.setBank,
      Store.map, Store.empty, Bank.save, Bank.lookup, Bank.release, Bank.map, Layout.clearAt]
  obtain ⟨m, u, hrun, hreadM⟩ :=
    (Layout.root_iff (termWitness RT) shared_dag_routes hreadZ outerJudgment).mpr
      ⟨#[innerJudgment, outerJudgment], hrep, rfl⟩
  let u0 : Store (ScopedSort RS) Unit := (Store.empty : Store (ScopedSort RS) Unit).write (pInner, .save) ()
  let sf : Store (ScopedSort RS) Unit := (Store.empty : Store (ScopedSort RS) Unit).setBank pInner [none]
  let ss : Summary (ScopedSort RS) Unit := ⟨sf, fun _ => 0, fun s => if s = pInner then 1 else 0⟩
  have hshape : summarize (Store.empty : TermStore RT).shape
      ((rowsActions [sharedRow0, sharedRow1] ++ [Action.input (pInner, .take 0)]).map (Action.map fun _ => ())) = some ss := by
    change summarize (Store.empty : Store (ScopedSort RS) Unit)
      [.output (pInner, .save) (), .input (pInner, .keep 0), .input (pInner, .take 0),
       .output (pInner, .save) (), .input (pInner, .take 0)] = some ss
    have hr1 : Action.step u0 (.input (pInner, .keep 0)) = some u0 := by
      simp [Action.step, u0, Store.read, Store.write, Store.setBank, Store.empty, Bank.save, Bank.lookup]
    have hr2 : Action.step u0 (.input (pInner, .take 0)) = some sf := by
      simp [Action.step, u0, sf, Store.read, Store.write, Store.setBank, Store.empty, Bank.save, Bank.lookup, Bank.release]
      funext t; by_cases ht : t = pInner <;> simp [ht]
    have hr3 : Action.step sf (.output (pInner, .save) ()) = some u0 := by
      simp only [Action.step, u0, sf, Store.write, Store.setBank, Store.empty, Bank.save, Option.some.injEq]
      congr 1; funext t; by_cases ht : t = pInner <;> simp [ht, Bank.save]
    simp only [summarize, show Action.step (Store.empty : Store (ScopedSort RS) Unit) (.output (pInner, .save) ()) = some u0 from rfl,
      hr1, hr2, hr3, Bind.bind, Option.bind, Pure.pure, Summary.prepend]
    apply congrArg some; refine congrArg₂ (Summary.mk sf) ?_ ?_
    · funext t; simp [Store.depth, Store.empty, u0, sf, Store.write, Store.setBank]
    · funext t; by_cases ht : t = pInner
      · subst ht; simp [Bank.live, Store.empty, u0, sf, Store.write, Store.setBank, Bank.save]
      · simp [Bank.live, Store.empty, u0, sf, Store.write, Store.setBank, ht]
  obtain ⟨z, hz, hfin, _, hpeak⟩ := (static_exact _ _ ss).mp hshape
  have hfinMap : z.final.map (fun _ => ()) = sf := hfin
  have hclr : sf.clear := fun s => by by_cases hs : s = pInner <;> simp [sf, Store.depth, Store.setBank, Store.empty, Bank.live, hs]
  refine ⟨hwt, by simp [dagLayer, DeclarationDocument.values, decodePackets, decodePacket, sharedPacket, runChecked, hwt, hrun, hreadM],
    z, hz, by simp [hpeak, ss], by rw [empty_high_water hz, hpeak]; simp [ss],
    by have := (Store.live_map (fun _ : Judgment RT => ()) z.final pInner).symm; rw [hfinMap] at this; simpa [sf, Store.setBank, Bank.live] using this,
    (Store.clear_map (fun _ : Judgment RT => ()) z.final).mp (by rw [hfinMap]; exact hclr)⟩

def deadJudgment : Judgment RT := ⟨([], level), closedLvlTerm⟩
def deadNode : TermNode RT Unit := ⟨deadJudgment, .app [] level richLvlOp .nil, [], ()⟩
def sharedNode1Shifted : TermNode RT Unit := ⟨outerJudgment, .app [expr] expr richBothOp .nil, [1, 1], ()⟩

theorem checked_slice_3node_control :
    ∃ (dst : List (TermNode RT Unit)) (k slot : Nat)
      (z : Store (ScopedSort RS) (Fin dst.length)) (pkt : QDagPacket RT),
      TierZero.CheckedProofSlice.exportRoot (termWitness RT)
        [deadNode, sharedNode0, sharedNode1Shifted] 2 = some (dst, k) ∧
      Layout.Routes (Store.empty : Store (ScopedSort RS) (Fin 0)) dst pkt.rows z ∧
      Layout.Frontier (nodeKind outerJudgment.1 dst) z [k] ∧
      pkt.root = (nodeKind outerJudgment.1 dst k, .take slot) ∧
      dst.length = 2 ∧ pkt.rows.length = 2 ∧
      wellTaggedRows pkt.rows = true ∧ decodePacket pkt = some outerJudgment := by
  have hdead : (termWitness RT).isInstance (.app [] level richLvlOp .nil) [] deadJudgment = true :=
    decide_eq_true (by simp [applyWitness, deadJudgment, closedLvlTerm, richLvlOp, readArgs?])
  have hw0 : (termWitness RT).isInstance (.var [expr] expr .zero) [] innerJudgment = true := decide_eq_true rfl
  have hw1 : (termWitness RT).isInstance (.app [expr] expr richBothOp .nil)
      [innerJudgment, innerJudgment] outerJudgment = true :=
    decide_eq_true (by simp [applyWitness, innerJudgment, outerJudgment, outerShared, innerVar, pInner, richBothOp, readArgs?])
  have hrep : DerivationGraph.replay (termWitness RT) [deadNode, sharedNode0, sharedNode1Shifted] =
      some #[deadJudgment, innerJudgment, outerJudgment] := by
    simp [DerivationGraph.replay, DerivationGraph.replayFrom, DerivationGraph.Node.replay,
      DerivationGraph.lookupPremises, deadNode, sharedNode0, sharedNode1Shifted, hdead, hw0, hw1]
  obtain ⟨dst, k, slot, z, pkt, hexp, hroutes, hfront, hroot, hwt, hdec⟩ :=
    checked_slice_packet hrep (root := 2) rfl
  let src3 : List (TermNode RT Unit) := [deadNode, sharedNode0, sharedNode1Shifted]
  have hlive : TierZero.CheckedProofSlice.live {2} 0 src3 = {1, 2} := by decide
  have hlen : dst.length = 2 := (exportRoot_length (src := src3) hexp).trans (by rw [hlive]; rfl)
  have hrows : pkt.rows.length = 2 := (routes_length hroutes).trans hlen
  exact ⟨dst, k, slot, z, pkt, hexp, hroutes, hfront, hroot, hlen, hrows, hwt, hdec⟩

theorem alpha_renamed_same_core :
    jointTerm 42 ≠ jointTerm 108 ∧
    (jointTerm 42).eraseLayout = (jointTerm 108).eraseLayout ∧
    erasePattern (jointTerm 42) = erasePattern (jointTerm 108) ∧
    ∃ r₁ r₂, decodeRaw .nil expr (encodePacket (jointTerm 42)) = some r₁ ∧
      decodeRaw .nil expr (encodePacket (jointTerm 108)) = some r₂ ∧ AlphaEq r₁ r₂ := by
  have hd : ∀ n, (jointTerm n).DistinctScopes .nil := fun n =>
    ⟨List.nodup_nil, List.nodup_singleton _, ⟨List.nodup_singleton _, trivial⟩, trivial⟩
  exact ⟨LayoutTerm.app_ne_of_names_ne joint.op (fun h => by cases h) _, rfl, rfl,
    decodeRaw_alphaEq .nil (decodePacket_encodePacket (jointTerm 42))
      (decodePacket_encodePacket (jointTerm 108)) (hd 42) (hd 108) rfl⟩

/-- Nested-binder capture check: `ofTerm` assigns distinct names across depths,
so `λx.λy.x` and `λx.λy.y` remain distinct under `toRaw .nil`. -/
theorem ofTerm_depth2_no_capture :
    let outer : Term RS [] (.arrow expr (.arrow expr expr)) :=
      .op (.lambda expr (.arrow expr expr)) (.cons (.op (.lambda expr expr) (.cons (.var (.succ .zero)) .nil)) .nil)
    let inner : Term RS [] (.arrow expr (.arrow expr expr)) :=
      .op (.lambda expr (.arrow expr expr)) (.cons (.op (.lambda expr expr) (.cons (.var .zero) .nil)) .nil)
    (LayoutTerm.ofTerm (LayoutTable.ordinary RS) 0 outer).toRaw .nil ≠
      (LayoutTerm.ofTerm (LayoutTable.ordinary RS) 0 inner).toRaw .nil := by
  intro outer inner heq
  have h1 := LayoutTerm.read_toRaw_ofTerm (LayoutTable.ordinary RS)
    (fun op => ordinary_scopeInjective RS (RS.arity op)) 0 .nil outer List.nodup_nil (fun _ h => by cases h)
  have h2 := LayoutTerm.read_toRaw_ofTerm (LayoutTable.ordinary RS)
    (fun op => ordinary_scopeInjective RS (RS.arity op)) 0 .nil inner List.nodup_nil (fun _ h => by cases h)
  rw [heq, h2] at h1
  have hteq : outer = inner := Option.some.inj h1.symm
  simp only [outer, inner] at hteq; cases hteq

/-! ### Negative controls -/

/-- A node tagged `([], level)` with an `expr` witness is refused by `decodeTree`. -/
theorem mismatched_node_tag_refused :
    decodeTree (Store.empty : TermStore RT) (.node ([], level) (.app [] expr richVacOp .nil) []) = none := by
  simp [decodeTree, wellTaggedTree, StepWitness.scopedSort, closedSort_ne (σ := RS) level_ne_expr]

/-- A nested `expr` child tagged `([], level)` is refused by `decodeTree`. -/
theorem nested_mismatched_child_tag_refused :
    decodeTree (Store.empty : TermStore RT)
      (.node ([], expr) (.app [] expr richBothOp .nil)
        [.node ([], level) (.app [] expr richVacOp .nil) [], encodeTree richVacTerm]) = none := by
  simp [decodeTree, wellTaggedTree, StepWitness.scopedSort, StepWitness.argSorts,
    treeSort, richBothOp, closedSort_ne (σ := RS) level_ne_expr]

/-- A physical row saving an `expr` claim into a `([], level)` bank is refused. -/
theorem mismatched_row_bank_tag_refused :
    let badRow : TermRow RT := ⟨[], (([], level), .save), .app [] expr richVacOp .nil, ⟨([], expr), richVacTerm⟩⟩
    runChecked (Store.empty : TermStore RT) [badRow] = none ∧
    decodePacket ⟨[badRow], (([], level), .take 0)⟩ = none := by
  intro badRow
  have hrun : runChecked (Store.empty : TermStore RT) [badRow] = none := by
    simp [runChecked, wellTaggedRows, wellTaggedRow, badRow, closedSort_ne (σ := RS) level_ne_expr]
  exact ⟨hrun, by simp [decodePacket, hrun]⟩

/-- A tampered conclusion claim with valid witness and premises is refused everywhere. -/
theorem tampered_claim_refused :
    let w : StepWitness T := .app [] expr unused.op (mkNames T_unused (.cons 1 .nil))
    let actual : Judgment T := ⟨([], expr), unusedTerm 1⟩
    let tampered : Judgment T := ⟨([], expr), unusedTerm 2⟩
    applyWitness w [] = some actual ∧ actual ≠ tampered ∧
    (termWitness T).isInstance w [] tampered = false ∧
    Authority.evaluate (termWitness T) (Store.empty : TermStore T) (.node ([], expr) (w, tampered) []) = none ∧
    runChecked (Store.empty : TermStore T) [⟨[], (([], expr), .push), w, tampered⟩] = none := by
  intro w actual tampered
  have happ : applyWitness w [] = some actual := by simp [w, actual, unusedTerm, applyWitness, readArgs?, unused, vac]
  have hne : actual ≠ tampered := judgment_ne_of_term_ne (LayoutTerm.app_ne_of_names_ne unused.op (fun h => by cases h) .nil)
  have hinst : (termWitness T).isInstance w [] tampered = false := by simp [termWitness, happ, hne]
  have hwt : wellTaggedRows [⟨[], (([], expr), .push), w, tampered⟩] = true := by
    simp [wellTaggedRows, wellTaggedRow, w, tampered, StepWitness.scopedSort, StepWitness.argSorts, unused, vac]
  refine ⟨happ, hne, hinst, ?_, ?_⟩
  · rw [Authority.evaluate, Tree.postorder]; simp [Tree.meaning, Tree.arguments, Authority.interpret, hinst]
  · simp only [runChecked, hwt, ↓reduceIte, Layout.run, Store.fetch, Bind.bind, Option.bind, hinst, Bool.false_eq_true, ↓reduceIte]

/-- Wrong sort refused (same context `[]`, different sort `level ≠ expr`). -/
theorem wrong_sort_refused :
    ((Store.empty : TermStore T).write (([], expr), .save) ⟨([], expr), unusedTerm 1⟩).read (([], level), .keep 0) = none ∧
    applyWitness (T := RT) (.app [] expr richBothOp .nil) [⟨([], level), closedLvlTerm⟩, ⟨([], expr), richVacTerm⟩] = none ∧
    (termWitness RT).isInstance (.app [] expr richBothOp .nil)
      [⟨([], level), closedLvlTerm⟩, ⟨([], expr), richVacTerm⟩] ⟨([], expr), richVacTerm⟩ = false := by
  have happ : applyWitness (T := RT) (.app [] expr richBothOp .nil)
      [⟨([], level), closedLvlTerm⟩, ⟨([], expr), richVacTerm⟩] = none := by
    simp only [applyWitness, richBothOp]; rw [readArgs?_cons_eq_none_of_mismatch (T := RT) _ _ (Or.inr level_ne_expr)]; rfl
  exact ⟨by simp [Store.write, Store.read, Store.setBank, Store.empty, Bank.lookup, closedSort_ne (σ := S) level_ne_expr],
    happ, by simp [termWitness, happ]⟩

/-- Wrong arity / operand count mismatch refused. -/
theorem wrong_arity_refused :
    applyWitness (T := T) (.app [] expr joint.op (mkNames T_joint (.cons 42 .nil))) [⟨([expr], expr), bodyVar⟩] = none ∧
    (termWitness T).isInstance (.app [] expr joint.op (mkNames T_joint (.cons 42 .nil)))
      [⟨([expr], expr), bodyVar⟩] ⟨([], expr), jointTerm 42⟩ = false ∧
    decodeTree (Store.empty : TermStore T)
      (.node ([], expr) (.app [] expr joint.op (mkNames T_joint (.cons 42 .nil))) [encodeTree bodyVar]) = none := by
  have happ : applyWitness (T := T) (.app [] expr joint.op (mkNames T_joint (.cons 42 .nil)))
      [⟨([expr], expr), bodyVar⟩] = none := by
    simp only [applyWitness]; rw [readArgs?_eq_none_of_length_ne (T := T) (by decide)]; rfl
  exact ⟨happ, by simp [termWitness, happ], by
    simp [decodeTree, wellTaggedTree, StepWitness.scopedSort, StepWitness.argSorts, treeSort_encodeTree, joint, pair]⟩

/-- Binder / scope escape refused (same sort `expr`, different context `[expr] ≠ []`). -/
theorem scope_escape_refused :
    ((Store.empty : TermStore T).write (([expr], expr), .save) ⟨([expr], expr), bodyVar⟩).read (([], expr), .keep 0) = none ∧
    applyWitness (T := RT) (.app [] expr richBothOp .nil) [innerJudgment, ⟨([], expr), richVacTerm⟩] = none ∧
    (termWitness RT).isInstance (.app [] expr richBothOp .nil)
      [innerJudgment, ⟨([], expr), richVacTerm⟩] ⟨([], expr), richVacTerm⟩ = false := by
  have hctx : ([expr] : Ctx RS) ≠ [] := by decide
  have hne : (([], expr) : ScopedSort S) ≠ ([expr], expr) := fun h => hctx (Prod.mk.inj h).1.symm
  have happ : applyWitness (T := RT) (.app [] expr richBothOp .nil) [innerJudgment, ⟨([], expr), richVacTerm⟩] = none := by
    simp only [applyWitness, richBothOp, innerJudgment, pInner]
    rw [readArgs?_cons_eq_none_of_mismatch (T := RT) _ _ (Or.inl hctx)]; rfl
  exact ⟨by simp [Store.write, Store.read, Store.setBank, Store.empty, Bank.lookup, hne],
    happ, by simp [termWitness, happ]⟩

/-- Forward reference in a chronological DAG and empty-bank reads are refused. -/
theorem forward_ref_and_empty_bank_refused :
    let fwd : TermNode RT Unit := ⟨outerJudgment, .app [expr] expr richBothOp .nil, [1, 0], ()⟩
    DerivationGraph.replay (termWitness RT) [fwd, sharedNode0] = none ∧
    decodeTree (Store.empty : TermStore T) (.ref ([], expr) 0) = none ∧
    dagLayer.elaborate installed (.declaration ⟨[], (([], expr), .keep 0)⟩) = none := by
  intro fwd
  have hfirst : fwd.replay (termWitness RT) #[] = none :=
    DerivationGraph.Node.future_reference_refused (termWitness RT) #[] fwd (index := 1) (by simp [fwd]) (by simp)
  exact ⟨by simp only [DerivationGraph.replay, DerivationGraph.replayFrom]; rw [hfirst]; rfl,
    decodeTree_ref_empty ([], expr) 0,
    by simp [dagLayer, DeclarationDocument.values, decodePackets, decodePacket, runChecked, wellTaggedRows,
        Layout.run, Store.read, Store.empty, Bank.lookup]⟩

/-- Swapping `TAKE 0` before `KEEP 0` on the shared under-binder DAG is refused. -/
theorem take_before_keep_refused :
    let badRow : TermRow RT := ⟨[(pInner, .take 0), (pInner, .keep 0)], (pInner, .save), .app [expr] expr richBothOp .nil, outerJudgment⟩
    runChecked (Store.empty : TermStore RT) [sharedRow0, badRow] = none ∧
    dagLayer.elaborate richBase (.declaration ⟨[sharedRow0, badRow], (pInner, .take 0)⟩) = none := by
  intro badRow
  have hrun : runChecked (Store.empty : TermStore RT) [sharedRow0, badRow] = none := by
    simp [runChecked, wellTaggedRows, wellTaggedRow, sharedRow0, badRow, innerJudgment, outerJudgment, pInner,
      StepWitness.scopedSort, StepWitness.argSorts, richBothOp, Layout.run, Store.fetch, Store.read, Store.write,
      Store.setBank, Store.empty, Bank.save, Bank.lookup, Bank.release]
  exact ⟨hrun, by simp [dagLayer, DeclarationDocument.values, decodePackets, decodePacket, hrun]⟩

/-- Unused-slot spellings are separated by `dagLayer` despite identical core erasure
and `toRaw`; distinct `BindingLayout` tables (`joint` vs `ordinary`) separate slot
telescopes on `Pair`. -/
theorem unused_slot_and_layout_separation :
    decodePacket (encodePacket (unusedTerm 1)) ≠ decodePacket (encodePacket (unusedTerm 2)) ∧
    ¬ (dagLayer.sourceGSLT installed).Equiv
        (dagLayer.quote installed [⟨([], expr), unusedTerm 1⟩])
        (dagLayer.quote installed [⟨([], expr), unusedTerm 2⟩]) ∧
    (unusedTerm 1).eraseLayout = (unusedTerm 2).eraseLayout ∧
    (unusedTerm 1).toRaw .nil = (unusedTerm 2).toRaw .nil ∧
    ((layoutTableOf [joint]).layout joint.op).slots ≠ ((LayoutTable.ordinary S).layout joint.op).slots := by
  have hne : unusedTerm 1 ≠ unusedTerm 2 := LayoutTerm.app_ne_of_names_ne unused.op (fun h => by cases h) .nil
  exact ⟨by rw [decodePacket_encodePacket (T := T), decodePacket_encodePacket (T := T)]
            exact fun eq => judgment_ne_of_term_ne hne (Option.some.inj eq),
    distinguish installed (fun eq => judgment_ne_of_term_ne hne (List.cons.inj eq).1), rfl,
    LayoutTerm.toRaw_app_eq_of_scopes_eq .nil unused.op (by funext i; exact Fin.elim0 i) .nil,
    by rw [layoutTableOf_cons_self]; decide⟩

/-- Swapping operands on a noncommutative operator changes the decoded term. -/
theorem noncommutative_order_preserved :
    jointTerm 42 ≠ jointTermSwapped 42 ∧
    decodeTree (Store.empty : TermStore T) (encodeTree (jointTerm 42)) ≠
      decodeTree (Store.empty : TermStore T) (encodeTree (jointTermSwapped 42)) ∧
    decodePacket (encodePacket (jointTerm 42)) ≠ decodePacket (encodePacket (jointTermSwapped 42)) ∧
    decodeTree (Store.empty : TermStore T)
      (.node ([], expr) (.app [] expr joint.op (mkNames T_joint (.cons 42 .nil)))
        [encodeTree bodyVac, encodeTree bodyVar]) = some (⟨([], expr), jointTermSwapped 42⟩, Store.empty) := by
  have hne : jointTerm 42 ≠ jointTermSwapped 42 := fun eq => by cases eq
  exact ⟨hne,
    by rw [decodeTree_encodeTree (T := T), decodeTree_encodeTree (T := T)]
       exact fun eq => judgment_ne_of_term_ne hne (Prod.mk.inj (Option.some.inj eq)).1,
    by rw [decodePacket_encodePacket (T := T), decodePacket_encodePacket (T := T)]
       exact fun eq => judgment_ne_of_term_ne hne (Option.some.inj eq),
    decodeTree_encodeTree Store.empty (jointTermSwapped 42)⟩

end Controls

end Mettapedia.GSLT.LanguageDef.QDagPresentation
