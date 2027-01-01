module

public import Mettapedia.GSLT.Compilation.AnswerSearch.ProjectionFirst
public import Mettapedia.GSLT.Compilation.AnswerSearch.ScopedProjection

/-!
# Mutually recursive calls and observed output patterns

A rule can call an ordinary question or a view of one. A view checks
each reply and projects the local output variables. Both kinds of
requests are in the same inductive search, including recursive calls
through absence, collection and first success. No lower completed
table or separate stratification is an input to these rules.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.RecursiveObservations

universe u v
variable {Q : Type u} {V : Type v}

abbrev Query (Q : Type u) (V : Type v) := Q ⊕ Projection Q V
abbrev Rules (Q : Type u) (V : Type v) := Q → Clause (Query Q V) V

def close (D : Rules Q V) : Definition (Query Q V) V
  | .inl q => D q
  | .inr p => .use (.inl p.question) fun v =>
      match p.select v with
      | none => .fail
      | some a => .give a

def observe (p : Projection Q V) : Projection (Query Q V) V := ⟨.inl p.question,p.select⟩

variable (D : Rules Q V) (o : Order) (p : Projection Q V)

abbrev replies := Reported ((close D).step o)

/-- Installing a projected question as a recursive clause is exact.
The extension on the right is a one-way client of the whole graph. -/
theorem local_view :
    replies D o (.inr p) =
      (Projection.extend (compile (close D))).runs o (.inr (observe p)) := by
  rw [Projection.reports,compile_reports]
  unfold replies
  rw [Definition.unfold_at (close D) o (.inr p),close,Clause.read]
  congr 1
  funext x
  unfold observe
  cases h : p.select x <;> rfl

theorem completed (b : Multiset V) :
    (close D).Ends o (.inr p) b ↔
      ∃ raw, (close D).Ends o (.inl p.question) raw ∧ b = raw.filterMap p.select := by
  change Search.ends (replies D o (.inr p)) _ ↔ _
  rw [local_view,← Equations.Returns,Projection.returns]
  simp only [compile_iff,observe]

theorem first (x : V) :
    Search.once (replies D o (.inr p)) (.done [x]) ↔
      ∃ r, replies D o (.inl p.question) r ∧ (r.visible.filterMap p.select).head? = some x := by
  rw [local_view,Projection.first_prefix,compile_reports]
  rfl

theorem absent :
    (close D).Ends o (.inr p) 0 ↔
      ∃ xs, replies D o (.inl p.question) (.done xs) ∧ ∀ x ∈ xs, p.select x = none := by
  change Search.ends (replies D o (.inr p)) _ ↔ _
  rw [local_view]
  have e := Projection.first_empty (compile (close D)) o (observe p)
  rw [Search.once_empty,compile_reports] at e
  simpa only [Search.ends,Multiset.coe_eq_zero,exists_eq_right,replies,observe] using e

namespace Scoped

open Hosting.Premises.ModedInferences
open LanguageDef.SignatureIndexedABT (Term)
open LanguageDef.SignatureIndexedABT.Scheme (fill)

variable {K N : Type} [DecidableEq K] [DecidableEq N]
    (D : Rules (Question K) (Term K))
    (pat : AnswerSearch.Scoped.Pattern K N) (v : N → Term K) (parent : Question K)

/-- Readback of all and only the matching instances of a scoped
observation. The original bag still carries the multiplicities. -/
theorem collected (b : Multiset (Term K)) :
    (close D).Ends o (.inr (pat.view v parent)) b ↔
      ∃ raw, (close D).Ends o (.inl (pat.ask.question v parent)) raw ∧
        b = raw.filterMap (pat.view v parent).select ∧
        ∀ x, x ∈ b ↔ ∃ w, (∀ n ∈ pat.fixedNames, w n = v n) ∧
          pat.ask.answer w ∈ raw ∧ fill id w 0 pat.result = x := by
  rw [completed]
  constructor
  · rintro ⟨s,h,rfl⟩
    refine ⟨s,h,rfl,fun x => ?_⟩
    rw [Multiset.mem_filterMap]
    constructor
    · rintro ⟨a,m,g⟩
      obtain ⟨w,ok,rfl,e⟩ := (pat.select_iff v parent a x).mp g
      exact ⟨w,ok,m,e⟩
    · rintro ⟨w,ok,m,e⟩
      exact ⟨_,m,(pat.select_iff ..).mpr ⟨w,ok,rfl,e⟩⟩
  · rintro ⟨s,h,e,_⟩
    exact ⟨s,h,e⟩

theorem absent_iff :
    (close D).Ends o (.inr (pat.view v parent)) 0 ↔
      ∃ raw, (close D).Ends o (.inl (pat.ask.question v parent)) raw ∧
        ¬∃ w, (∀ n ∈ pat.fixedNames, w n = v n) ∧ pat.ask.answer w ∈ raw := by
  rw [completed]
  apply exists_congr
  intro raw
  apply and_congr_right
  intro _
  constructor
  · rintro eq ⟨w,same,h⟩
    have mem : fill id w 0 pat.result ∈ raw.filterMap (pat.view v parent).select :=
      (Multiset.mem_filterMap ..).mpr ⟨_,h,(pat.select_iff ..).mpr ⟨w,same,rfl,rfl⟩⟩
    rw [← eq] at mem
    cases mem
  · intro no
    symm
    by_contra ne
    obtain ⟨x,m⟩ := Multiset.ne_zero_iff_exists_mem.mp ne
    obtain ⟨a,h,selected⟩ := (Multiset.mem_filterMap ..).mp m
    obtain ⟨w,same,rfl,_⟩ := (pat.select_iff v parent _ x).mp selected
    exact no ⟨w,same,h⟩

theorem first_iff (x : Term K) :
    Search.once (replies D o (.inr (pat.view v parent))) (.done [x]) ↔
      ∃ r, replies D o (.inl (pat.ask.question v parent)) r ∧ ∃ before w after,
        r.visible = before ++ pat.ask.answer w :: after ∧
        (∀ a ∈ before, (pat.view v parent).select a = none) ∧
        (∀ n ∈ pat.fixedNames, w n = v n) ∧ fill id w 0 pat.result = x := by
  rw [local_view,Projection.first_match,compile_reports]
  apply exists_congr
  intro r
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨before,a,after,eq,miss,h⟩
    obtain ⟨w,same,rfl,e⟩ := (pat.select_iff v parent a x).mp h
    exact ⟨before,w,after,eq,miss,same,e⟩
  · rintro ⟨before,w,after,eq,miss,same,e⟩
    exact ⟨before,_,after,eq,miss,(pat.select_iff v parent _ x).mpr ⟨w,same,rfl,e⟩⟩

end Scoped

end Mettapedia.GSLT.Compilation.AnswerSearch.RecursiveObservations
