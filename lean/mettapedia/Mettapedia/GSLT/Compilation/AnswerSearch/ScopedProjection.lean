module

public import Mettapedia.GSLT.Compilation.AnswerSearch.ScopedCode
public import Mettapedia.GSLT.Compilation.AnswerSearch.Projection

/-!
# Patterned observation under fresh variables and assumptions

A `with` block changes the question. A binder changes both the question
and the depth at which its output is matched. The output template may
use the caller's known names and names determined by the output pattern.
This is the same restriction for an ordinary call and a local variable
witnessed inside a collection.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Scoped

open Hosting.Premises
open ModedInferences
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Term)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme

variable {K N : Type}

/-- The unknowns in `fixedNames` are rigid. Other output unknowns are
locally bound at the premise and do not inherit an outer value. -/
structure Pattern (K N : Type) where
  ask : Premise K N
  fixedNames : List N
  result : Term (K ⊕ N)
  determinedOutput : ∀ n ∈ mentioned ask.judgment.output, n ∈ fixedNames ++ ask.tells
  determinedResult : ∀ n ∈ mentioned result, n ∈ fixedNames ++ ask.tells

namespace Pattern

variable (p : Pattern K N) (v : N → Term K) (parent : Question K)

def saved : Found K N := p.fixedNames.map fun x => (x,v x)

variable [DecidableEq N]

theorem covers : (p.saved v).Covers p.fixedNames :=
  fun _ mem => ⟨_,List.lookup_graph v mem⟩

theorem agrees {w : N → Term K} (same : ∀ x ∈ p.fixedNames, w x = v x) :
    (p.saved v).Agrees w := by
  intro n t hit
  obtain ⟨_,_,split,_⟩ := List.lookup_eq_some_iff.mp hit
  have mem : (n,t) ∈ p.saved v := split ▸ List.mem_append_right _ (.head _)
  obtain ⟨x,inside,e⟩ := List.mem_map.mp mem
  cases e
  exact same _ inside

variable [DecidableEq K]

/-- Make the observation an ordinary callable equation. -/
def view : Projection (Question K) (Term K) where
  question := p.ask.question v parent
  select a := ((p.saved v).matched p.ask.binders.length p.ask.judgment.output a).map
    fun more => fill id more.value 0 p.result

/-- Both directions of output matching, including any repeated variables.
The right side is the declarative notion of a scoped instance. -/
theorem select_iff (a z : Term K) :
    (p.view v parent).select a = some z ↔
      ∃ w : N → Term K, (∀ n ∈ p.fixedNames, w n = v n) ∧ p.ask.answer w = a ∧
        fill id w 0 p.result = z := by
  simp only [view,Option.map_eq_some_iff]
  constructor
  · rintro ⟨more,hit,rfl⟩
    obtain ⟨rfl,filled⟩ := Found.matched_eq_some.mp hit
    refine ⟨_,?_,filled,rfl⟩
    intro n mem
    apply Found.value_eq
    simp only [List.lookup_append]
    rw [show (p.saved v).lookup n = some (v n) from List.lookup_graph v mem]
    rfl
  · rintro ⟨w,rigid,rfl,rfl⟩
    obtain ⟨more,hit,same⟩ :=
      Found.matched_instance (p.agrees v rigid) (p.covers v) p.determinedOutput
    refine ⟨more,hit,?_⟩
    have right := same.same (Found.covers_matched (p.covers v) hit)
    exact fill_same (fun n mem => right n (p.determinedResult n mem))

variable {F : Inferences K} [∀ s, DecidableEq (F.Names s)]
variable (page : Page F) (test : Tests F) (moded : ∀ s, (F.inference s).WellModed)

include moded in
theorem members {o : Order} {raw : Multiset (Term K)}
    (done : (page.equations test).Returns o (p.ask.question v parent) raw) (z : Term K) :
    z ∈ raw.filterMap (p.view v parent).select ↔
      ∃ w : N → Term K, (∀ n ∈ p.fixedNames, w n = v n) ∧
        ModedInferences.Derives F page.supplies (p.ask.question v parent) (p.ask.answer w) ∧
        fill id w 0 p.result = z := by
  rw [Multiset.mem_filterMap]
  constructor
  · rintro ⟨a,h,selected⟩
    obtain ⟨w,same,rfl,e⟩ := (p.select_iff v parent a z).mp selected
    exact ⟨w,same,(page.completed test moded done _).mp h,e⟩
  · rintro ⟨w,same,answer,e⟩
    exact ⟨_,(page.completed test moded done _).mpr answer,
      (p.select_iff v parent _ z).mpr ⟨w,same,rfl,e⟩⟩

include moded in
theorem absence {o : Order} {raw : Multiset (Term K)}
    (done : (page.equations test).Returns o (p.ask.question v parent) raw) :
    raw.filterMap (p.view v parent).select = 0 ↔
      (Condition.absent p.ask p.fixedNames (ModedInferences.Derives F page.supplies)).holds parent v := by
  constructor
  · rintro empty ⟨w,same,answer⟩
    have mem := (p.members v parent page test moded done _).mpr ⟨w,same,answer,rfl⟩
    simp [empty] at mem
  · intro no
    by_contra nonempty
    obtain ⟨z,mem⟩ := Multiset.ne_zero_iff_exists_mem.mp nonempty
    obtain ⟨w,same,answer,_⟩ := (p.members v parent page test moded done z).mp mem
    exact no ⟨w,same,answer⟩

include moded in
theorem observed {o : Order} {bag : Multiset (Term K)}
    (done : (Projection.extend (page.equations test)).Returns o (.inr (p.view v parent)) bag) :
    (bag = 0 ↔
      (Condition.absent p.ask p.fixedNames (ModedInferences.Derives F page.supplies)).holds parent v) ∧
    ∀ z, z ∈ bag ↔ ∃ w : N → Term K, (∀ n ∈ p.fixedNames, w n = v n) ∧
        ModedInferences.Derives F page.supplies (p.ask.question v parent) (p.ask.answer w) ∧
        fill id w 0 p.result = z := by
  obtain ⟨raw,h,rfl⟩ := (Projection.returns ..).mp done
  exact ⟨p.absence v parent page test moded h,p.members v parent page test moded h⟩

end Pattern

end Mettapedia.GSLT.Compilation.AnswerSearch.Scoped
