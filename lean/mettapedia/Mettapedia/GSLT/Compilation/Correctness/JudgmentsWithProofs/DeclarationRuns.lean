module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Articles

/-!
# Recovering the same declarations from an article

A derivation of an article can be opened as a run using an infinite
supply of names. A file reader has a different problem. It has already
chosen finitely many names and needs a derivation for each entry with
those names in that order. Opening each binder with its original name
gives this stronger result. No proof of a later entry can be cited
while checking an earlier entry.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment (act)
open GuardedPremises (Local unit empty)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open FamilyFormation (DerivesWith)

variable {H : Sorts} {K : Type} {cs : Schemes H Constructor} {decl tests : Schemes H Relation}
  {L : Page cs decl tests} {E : CommonLaws cs decl tests}

section Names
variable [DecidableEq K] {k : K → ClosedSort H} {s : Ty H Empty}

/-- Abstracting one constant and then reopening with the same constant
is the identity, even below other binders. -/
theorem reopen (c : K)
    (t : Term (ParameterTerms (CollectionSplices.extend cs) (constants (CollectionSplices.extend cs) k Empty)) [] s) :
    Mettapedia.OSLF.Binding.bind (onlyName (constant (k := k) c)) (termIn (asVariable c) t) = t := by
  let B := constants (CollectionSplices.extend cs) k Empty
  let κ : Local B [(k c).at Empty] [] := onlyName (constant c)
  have same : (fun d => act asConstants (unit B (Δ := [])) κ (asVariable c d)) =
      (asConstants (cs := CollectionSplices.extend cs) (k := k) (V := Empty) (Ω := [])) := by
    funext d
    by_cases h : d = c
    · subst d
      rw [asVariable_self]
      rfl
    · rw [asVariable_other h]
      rfl
  refine (act_asConstants (unit B (Δ := [])) κ _).symm.trans
    ((act_termIn asConstants (asVariable c) (unit B (Δ := [])) κ t).trans ?_)
  rw [same]
  refine (act_asConstants (unit _) (empty _) t).trans ?_
  exact (congrArg (Mettapedia.OSLF.Binding.bind · t) (funext fun _ => funext fun v => nomatch v)).trans
    (bind_id t)
end Names

namespace Page.Publishing

variable (P : L.Publishing K)

/-- Different constructors for closing, publishing and checking without publication. -/
structure Separated : Prop extends P.Exact where
  publish_ne_stop : ∀ (S : P.Entry) rest, P.publish S rest ≠ P.stop
  require_ne_stop : ∀ (S : P.Entry) rest, P.require S rest ≠ P.stop
  publish_ne_require : ∀ (S T : P.Entry) r t, P.publish S r ≠ P.require T t

variable [DecidableEq K]

/-- Names are fresh, and entries can only mention the preceding names.
The list consists of the declarations themselves, with no auxiliary lemmas. -/
def Scoped : List K → List P.Step → Prop
  | _, [] => True
  | past, .publish c S :: rest => (c ∉ past ∧ P.Over past S) ∧ Scoped (c :: past) rest
  | past, .require S :: rest => P.Over past S ∧ Scoped past rest
  | _, .lemma _ :: _ => False

variable {P}

/-- The tail under an issued binder can be checked with the chosen constant. -/
theorem name_tail {S : P.Entry} {before : List (K × P.Entry)} {rest : TermOver cs K P.name [] P.article}
    {c : K} (right : L.Cites E ((P.facts before).map .closed)
      ⟨[P.name.at Empty], [P.issued (.var .zero) (weaken S)], P.checked (termIn (asVariable c) rest)⟩) :
    L.Cites E ((P.facts ((c, S) :: before)).map .closed) ⟨[], [], P.checked rest⟩ := by
  let κ : Local (constants (CollectionSplices.extend cs) (fun _ : K => P.name) Empty)
      [P.name.at Empty] [] := onlyName (constant c)
  have line : moved κ (P.issued (.var .zero) (weaken S)) = P.issued (constant c) S := by
    refine (supply_asConstants (unit _) κ _).symm.trans ((P.issued_read _ _ κ _ _).trans ?_)
    refine congrArg (P.issued _) ((act_asConstants _ κ _).trans ((bind_rename _ κ S).trans ?_))
    exact (congrArg (bind · S) (funext fun _ => funext fun v => nomatch v)).trans (bind_id S)
  have cut := L.derivesBy_cut (Page.cites_stable E) κ (hs' := [])
    (L.cites_mono E (A := (P.facts ((c, S) :: before)).map .closed) (fun _ => List.mem_cons_of_mem _) right)
    fun h mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact line ▸ L.cites_line E (a := .closed (P.issued (constant c) S)) List.mem_cons_self
  exact cast (congrArg (fun j => L.Cites E _ ⟨[], [], j⟩) ((supply_asConstants (unit _) κ _).symm.trans
    ((P.checked_read _ _ κ _).trans (congrArg P.checked ((act_asConstants _ κ _).trans (reopen c rest)))))) cut

/-- Each publication can be inverted before proceeding to its successor. -/
theorem Separated.read (sep : P.Separated) {past : List K} {before : List (K × P.Entry)} {steps : List P.Step}
    (names : P.Scoped past steps)
    (derived : L.Cites E ((P.facts before).map .closed) ⟨[], [], P.checked (P.articleOf steps)⟩) :
    P.Accepts E past ((P.facts before).map .closed) steps := by
  induction steps generalizing past before with
  | nil => trivial
  | cons step steps ih =>
    cases step with
    | «lemma» a => exact False.elim names
    | publish c S =>
      rcases sep.unfold derived with e | ⟨T, r, e, adm, tail⟩ | ⟨T, r, e, _, _⟩
      · exact (sep.publish_ne_stop S _ e).elim
      · obtain ⟨rfl, rfl⟩ := sep.publish_injective e
        exact ⟨names.1, adm, ih (before := (c, S) :: before) names.2 (name_tail tail)⟩
      · exact (sep.publish_ne_require S T _ r e).elim
    | require S =>
      rcases sep.unfold derived with e | ⟨T, r, e, _, _⟩ | ⟨T, r, e, adm, tail⟩
      · exact (sep.require_ne_stop S _ e).elim
      · exact (sep.publish_ne_require T S r _ e.symm).elim
      · obtain ⟨rfl, rfl⟩ := sep.require_injective e
        exact ⟨names.1, adm, ih names.2 tail⟩

/-- The order and all names are fixed in advance. Even a finite name
space suffices if the supplied declaration list is well scoped. -/
theorem Separated.run_iff (sep : P.Separated)
    (C : GuardedPremises.Interpretation (constants _ (fun _ : K => P.name) Empty))
    {steps : List P.Step} (names : P.Scoped [] steps) :
    DerivesWith L.logic _ C ((E.laws _).instances decl) ⟨[], [], P.checked (P.articleOf steps)⟩ ↔
      P.Accepts E [] [] steps :=
  ⟨fun h => sep.read (before := []) names ((Page.Session.start.derives_iff C _).mpr h),
    fun h => (run_derivable C h).2⟩

end Page.Publishing
end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
