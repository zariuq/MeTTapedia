module

public import Mettapedia.Languages.MeTTa.Relay.InterfaceRelocation
public import Mettapedia.Languages.MeTTa.Relay.ConstructorSupport

/-!
# Reordered family and method signatures

A family supplies its type and constructor types. A local induction
principle supplies its generated type. Computation at a constructor
requires a further judgment about the operation selected in that
reading. These are separate obligations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.InterfaceRelocation

open SignatureFormation TransparentComparison DependentInterface
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality TypedEquality.Normalization
open InductionArticle (Article Valid)
open InductionClient (Request Scope)
open InductionPrinciple (principle)

variable {n m : Nat} {s t v : Frame} {Q : Rules Tower.Head}
    {p : Reading s} {r : Reading t} {out : Reading v}

theorem annotate_term {env : Names n} (ι : Ren m n)
    (x : Tm Nat m) {z : Tm Tower.Head n} (got : bindNames env ι x = some z) :
    annotateNames env ι (.ofTm x) = some (.ofTm z) := by
  induction x generalizing n with
  | var | head => cases got; rfl
  | const =>
    rw [bindNames] at got
    simp [ATm.ofTm, annotateNames, got]
  | pi _ _ l h | sigma _ _ l h | app _ _ l h | pair _ _ l h =>
    simp [bindNames, Option.bind_eq_some_iff] at got
    obtain ⟨_,ha,_,hb,rfl⟩ := got
    simp [ATm.ofTm, annotateNames, l _ ha, h _ hb]
  | id _ _ _ a b c =>
    simp [bindNames, Option.bind_eq_some_iff] at got
    obtain ⟨_,ha,_,hb,_,hc,rfl⟩ := got
    simp [ATm.ofTm, annotateNames, a _ ha, b _ hb, c _ hc]
  | lam _ ih | fst _ ih | snd _ ih | refl _ ih =>
    simp [bindNames, Option.bind_eq_some_iff] at got
    obtain ⟨_,hx,rfl⟩ := got
    simp [ATm.ofTm, annotateNames, ih _ hx]

theorem supplies_parameter {key : DeclName} {A : Tm Nat 0}
    (known : Declared s key A) (env : p.Valid Q) :
    Supplies Q p ⟨key,.ofTm A,none⟩ := by
  obtain ⟨i,name,readAt⟩ := known
  refine ⟨i,_,name,annotate_term Fin.elim0 A readAt,?_,?_,fun _ impossible => nomatch impossible⟩
  · rw [ATm.erase_ofTm]
  · rw [ATm.erase_ofTm]
    exact env.2 i

/-- These rows are relative to the recipient's admitted declarations
and requested induction operations. A name match alone is insufficient. -/
inductive Provided (ds : List Item) (qs : List Request) : Entry → Prop where
  | family {d : Article} : Item.family d ∈ ds → Provided ds qs ⟨d.name,.ofTm d.kind,none⟩
  | constructorAt {d : Article} {c : InductionArticle.Entry} :
      Item.family d ∈ ds → c ∈ d.constructors → Provided ds qs ⟨c.label,.ofTm c.body,none⟩
  | inductionAt {q : Request} {A : Tm Nat 0} :
      q ∈ qs → principle q.family q.level = some A → Provided ds qs ⟨q.key,.ofTm A,none⟩

variable {ds : List Item} {qs : List Request}

theorem Provided.supplies {e : Entry} (row : Provided ds qs e)
    (library : Library Q Frame.empty ds s) (scope : Scope Q ds s qs t)
    (env : r.Valid Q) : Supplies Q r e := by
  cases row with
  | family here =>
    obtain ⟨_,_,ok,more⟩ := library.atEntry here
    exact supplies_parameter ((Family.declared ok).kept (more.trans scope.extension)) env
  | constructorAt here inside =>
    obtain ⟨_,_,ok,more⟩ := library.atEntry here
    change Family Q _ _ _ at ok
    cases ok with
    | intro _ _ _ _ _ _ rows =>
      exact supplies_parameter ((rows.entry inside).1.kept (more.trans scope.extension)) env
  | inductionAt here generated =>
    obtain ⟨_,_,written,known⟩ := scope.lookup here
    cases Option.some.inj (generated.symm.trans written)
    exact supplies_parameter known env

def start : Link Q (Reading.initial Frame.empty) out where
  pos := Fin.elim0
  domains i := i.elim0
  names := by
    intro x z got
    change resolve Frame.empty.names x = some z at got
    unfold resolve at got ⊢
    split at got
    · cases got
      rfl
    contradiction
  values := Fin.elim0
  typed i := i.elim0
  agrees i := i.elim0

/-- The selected entries can interleave parameters for inductive
families and their methods with unfolding slots. Each original entry
is accounted for in the admitted receiver, including any earlier
name used only in its declared type. -/
theorem interleave (use : DeclName → Bool)
    {u : Frame} {client : Reading u} {bs : List Binding} {entries : List Entry}
    (library : Library Q Frame.empty ds s) (scope : Scope Q ds s qs t)
    (env : r.Valid Q) (block : Admits Q t r bs v out)
    (read : scan ⟨Frame.empty, Reading.initial Frame.empty⟩ entries = some ⟨u,client⟩)
    (available : ∀ e ∈ entries, Provided ds qs e ∨ e ∈ bs.map (present use)) :
    Nonempty (Link Q client out) := by
  obtain ⟨⟨more⟩, offered⟩ := supplied use block
  refine scan_link start ?_ read
  intro e h
  rcases available e h with earlier | later
  · exact (earlier.supplies library scope env).keep more
  exact offered e later

open ProductRecursion (send)
open ConstructorLayer (meaning)
open ConstantExpansion (constantNames)
open ConstantSubstitution (interpret_eq_of_agreement)

def Knows (s : Frame) (term : Tm Nat n) :=
  ∀ c ∈ constantNames (term.mapHead sortAt), ∃ x, resolve s.names c = some x

/-- Look up a name before or after linking. In particular no default
interpretation of an unknown name is transported across the edit. -/
theorem Link.lookup (h : Link Q p r) (θ : Sub Tower.Head r.size m)
    {c : DeclName} {x} (known : resolve s.names c = some x) :
    meaning p (subComp θ h.values) c = meaning r θ c := by
  simp only [meaning, ConstructorTyping.lookup, known, h.names _ _ known, Option.getD_some]
  rw [← subst_subComp, ← subst_subComp, ← subst_subComp, h.term]

theorem Link.open_term (h : Link Q p r) (θ : Sub Tower.Head r.size m)
    (ρ : Sub Tower.Head n m) {term : Tm Nat n} (known : Knows s term) :
    send sortAt (meaning p (subComp θ h.values)) ρ term = send sortAt (meaning r θ) ρ term := by
  apply interpret_eq_of_agreement
  intro c hc
  obtain ⟨_, found⟩ := known c hc
  exact h.lookup θ found

open Declaration.IndexedFamily (FreeOf)
open Declaration.IndexedFamily.Paths (absent absent_iff)
open EquationTemplate (pack pair ignoreSlots)

variable {c : DeclName}

private theorem free_iff (x : Tm Nat n) :
    FreeOf c x ↔ c ∉ constantNames (x.mapHead sortAt) := by
  rw [← absent_iff]
  induction x <;> simp [absent, Tm.mapHead, constantNames, and_assoc, *]
  exact not_congr eq_comm

private theorem read_free {env : Names m} {ι : Ren n m} {x : Tm Nat n}
    {z : Tm Tower.Head m} (got : bindNames env ι x = some z)
    (missing : resolve env c = none) : FreeOf c x := by
  have up_missing {m : Nat} {left : Names m} (h : resolve left c = none) :
      resolve (up left) c = none := by rw [IndexExpansion.up_name, h]; rfl
  induction x generalizing m with
  | var | head => constructor
  | const =>
    constructor
    intro same
    subst c
    rw [bindNames, missing] at got
    contradiction
  | pi _ _ l h | sigma _ _ l h | app _ _ l h | pair _ _ l h =>
    simp [SignatureFormation.bindNames, Option.bind_eq_some_iff] at got
    obtain ⟨_,ha,_,hb,rfl⟩ := got
    constructor
    · exact l ha missing
    · exact h hb (by first | exact missing | exact up_missing missing)
  | id _ _ _ a b d =>
    simp [bindNames, Option.bind_eq_some_iff] at got
    obtain ⟨_,ha,_,hb,_,hc,rfl⟩ := got
    exact .id (a ha missing) (b hb missing) (d hc missing)
  | lam _ ih | fst _ ih | snd _ ih | refl _ ih =>
    simp [bindNames, Option.bind_eq_some_iff] at got
    obtain ⟨_,hx,rfl⟩ := got
    constructor
    exact ih hx (by first | exact missing | exact up_missing missing)

private theorem pair_free {k : Nat} {e : InductionEquations.Equation n} {term : Tm Nat n}
    (made : pair k e = some term) (l : FreeOf c e.left) (r : FreeOf c e.right) :
    FreeOf c term := by
  induction k generalizing n with
  | zero => cases made; exact .pair l r
  | succ k ih =>
    obtain ⟨T, a, b⟩ := e
    cases T <;> try contradiction
    cases a <;> try contradiction
    cases b <;> try contradiction
    rw [pair] at made
    obtain ⟨u, packed, rfl⟩ := Option.map_eq_some_iff.mp made
    cases l with | lam ha =>
      cases r with | lam hb => exact .lam (ih packed ha hb)

private theorem pack_free {k w j : Nat} {e : InductionEquations.Equation n} {term : Tm Nat n}
    (made : pack w k j e = some term) (l : FreeOf c e.left) (r : FreeOf c e.right) :
    FreeOf c term := by
  induction j generalizing n with
  | zero =>
    rw [pack] at made
    obtain ⟨u, packed, rfl⟩ := Option.map_eq_some_iff.mp made
    clear made
    induction w with
    | zero => exact pair_free packed l r
    | succ w ih => exact .lam (ih.rename wk)
  | succ k ih =>
    obtain ⟨T, a, b⟩ := e
    cases T <;> try contradiction
    cases a <;> try contradiction
    cases b <;> try contradiction
    rw [pack] at made
    obtain ⟨u, packed, rfl⟩ := Option.map_eq_some_iff.mp made
    cases l with | lam ha =>
      cases r with | lam hb => exact .lam (ih packed ha hb)

open InductionEquations (law Arguments)
open Declaration.IndexedFamily (applyArgs)
open ConstructorFiring (Fires at_checked_row)

variable {S : Setting Tower.Head Nat} {Γ : Ctx Tower.Head m}
    {q : Request} {i : Fin q.family.constructors.length} {J : Tm Nat n → Tm Nat n → Prop}
    {x y : Tm Nat n} {θ : Sub Tower.Head r.size m}

/-- No residual names are assumed. All of them are accounted for
by the incoming call and the two resolved sides of its equation. -/
theorem knows_residual (step : Fires J q i x y) (before : Knows s x)
    {eq : InductionEquations.Equation 0} (selected : law q i.val = some eq)
    (ok : Agrees Q s p eq.compare) : Knows s y := by
  obtain ⟨_,_,_,_,_,readL,readR,_,_⟩ := ok
  simp only [InductionEquations.Equation.compare, ATm.erase_ofTm] at readL readR
  intro c hc
  cases known : resolve s.names c with
  | some z => exact ⟨z,rfl⟩
  | none =>
    have initial : FreeOf c x := by
      apply (free_iff _).mpr
      intro hx
      obtain ⟨_, here⟩ := before c hx
      rw [known] at here
      contradiction
    exfalso
    refine (free_iff y).mp (ConstructorFiring.avoids step initial ?_) hc
    intro w e code _ built made
    cases Option.some.inj (built.symm.trans selected)
    exact pack_free made (read_free readL known) (read_free readR known)

/-- The selected computation is valid in a subsequent interpretation
of the *receiving* module. Index joins still need typed witnesses,
and the law must hold in the selected reading. The conclusions use
the recipient's actual names for both redex and residual. -/
theorem relocated_step (h : Link S.R p r) (env : SubstMor S.R r.target Γ θ)
    (locals : Sub Tower.Head n m) (formed : CtxFormed S.R Γ)
    (facts : FormFacts S.R S.roles) (valid : Valid q.family)
    (step : Fires J q i x y) (before : Knows s x) :
    let read := send sortAt (meaning p (subComp θ h.values)) locals
    let dest := send sortAt (meaning r θ) locals
    ∃ eq header fields indices supplied subject,
      law q i.val = some eq ∧
      List.Forall₂ J supplied indices ∧
      x = .app (applyArgs (applyArgs (.const q.key) header) supplied) subject ∧
      ∀ A D (B : Tm Tower.Head (m+1)),
        let args := (header ++ fields).map read
        Agrees S.R s p eq.compare →
        Typed S.R Γ (read (applyArgs (.const q.key) header)) A →
        Arguments S.R Γ A (indices.map read) (supplied.map read) (.pi D B) →
        Typed S.R Γ (read subject) D →
        Arguments S.R Γ (read (eq.change Fin.elim0).type) args args (inst0 (read subject) B) →
        Equal S.R Γ (dest x) (dest y) (inst0 (read subject) B) := by
  obtain ⟨eq,header,fields,indices,supplied,subject,used,joins,shape,proof⟩ :=
    at_checked_row (S := S) (r := p) valid step facts formed (env.compose h.typed) locals
  refine ⟨eq,header,fields,indices,supplied,subject,used,joins,shape,?_⟩
  intro A D B args lawOk op changes major suppliedArgs
  have result := proof A D B lawOk op changes major suppliedArgs
  have after := knows_residual step before used lawOk
  rw [h.open_term θ locals before, h.open_term θ locals after] at result
  exact result

end Mettapedia.Languages.MeTTa.Relay.InterfaceRelocation
