module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ConditionalTyping

/-!
# One observation of the source and the compiled conditional firing

A declaration may have several typed formations. Each call chooses
its own formation. The public label can ask for a path of rule indices,
the indices in proof order, and any joint observation of the typed
payloads and the result. The finer index of the comparison retains
the entire witness and the preorder of formations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Conditional

open Mettapedia.OSLF.MeTTaIL
open Syntax Match ReferenceStep
open Engine (RelationEnv)
open Mettapedia.GSLT.Compilation.Correctness
open TypedOccurrences (Formation Sites Typing Demand)
open AuthoredStages.RuleObservations (positions)

open TypedOccurrences.WithTyping (Trace)
open TypedFirings (visits compile Fires)
open TypedConversion (source machine)
open Mettapedia.GSLT.Compilation.ScopedPremiseCorrespondence
  (RequestInputs.translate RequestInputs.encode RequestInputs.rule_at)

variable {L : LanguageDef.Source} {S : Sites L} {env : RelationEnv} {J : Typing}
    {Γ : List TypeExpr} {a b : TypeExpr} {s t : Pattern}
    {w : Witness} {ids : List S.Site} {n : ℕ}

structure Observation where
  requested : StepLabel
  order : List ℕ
  payloads : List Payload

def names (q : Observation) (w : Witness) : Prop :=
  q.requested.admits w = true ∧ positions w = q.order

def Authored (env : RelationEnv) {L : LanguageDef.Source} (S : Sites L) (J : Typing)
    (Γ : List TypeExpr) (a b : TypeExpr) (s t : Pattern) (w : Witness) (ids : List S.Site)
    (q : Observation) : Prop :=
  ∃ tr : Trace env L S J Γ a b s w t, visits tr = ids ∧ names q w ∧
    fields (source env S) Γ (visits tr) w = q.payloads

def Emitted (P : TypedFirings.Program n) (J : Typing)
    (Γ : List TypeExpr) (a b : TypeExpr) (s t : Pattern) (w : Witness) (ids : List P.Site)
    (q : Observation) : Prop :=
  Fires P J Γ a b s w t ids ∧ names q w ∧ fields (machine P) Γ ids w = q.payloads

variable {q : Observation}

/-- Both directions hold separately at each witness and sequence of
formation choices, including arbitrary recursive and quantified calls. -/
theorem emitted_iff :
    Emitted (compile env S) J Γ a b s t w ids q ↔ Authored env S J Γ a b s t w ids q := by
  constructor
  · rintro ⟨event,selected,values⟩
    obtain ⟨tr,rfl⟩ := TypedFirings.recover event
    rw [TypedConversion.operations_exact] at values
    exact ⟨tr,rfl,selected,values⟩
  · rintro ⟨tr,rfl,selected,values⟩
    exact ⟨TypedFirings.issue tr,selected,by rwa [TypedConversion.operations_exact]⟩

theorem Emitted.formation (h : Emitted (compile env S) J Γ a b s t w ids q) :
    J Γ s a ∧ J Γ t b ∧ Sorted J q.payloads ∧
      ids.map (fun i => (S.index i).val) = q.order := by
  obtain ⟨tr,rfl,selected,values⟩ := emitted_iff.mp h
  obtain ⟨left,right⟩ := endpoints tr
  exact ⟨left,right,values ▸ fields_sorted tr,(AuthoredStages.RuleObservations.ordered tr).trans selected.2⟩

theorem Emitted.direct (h : Emitted (compile env S) J Γ a b s t w ids q)
    (direct : S.direct) :
    Emitted (TypedFirings.fromImage (RequestInputs.translate .schematic env L)
      S.Site S.index S.formation) J Γ a b s t w ids q := by
  have code : (fun i => (RequestInputs.translate .schematic env L).rules.get (S.index i)) =
      fun i => RequestInputs.encode .schematic (S.rule i) := by
    funext i
    rw [direct i,RequestInputs.rule_at]
  unfold TypedFirings.fromImage
  rw [code]
  exact h

abbrev Action := List TypeExpr → TypeExpr → TypeExpr → Pattern → Pattern → Observation → Prop

def atSource (env : RelationEnv) {L : LanguageDef.Source} (S : Sites L) (J : Typing) : Action :=
  fun Γ a b s t q => ∃ w ids, Authored env S J Γ a b s t w ids q

def inProgram (P : TypedFirings.Program n) (J : Typing) : Action :=
  fun Γ a b s t q => ∃ w ids, Emitted P J Γ a b s t w ids q

theorem action_exact (env : RelationEnv) (S : Sites L) (J : Typing) :
    inProgram (compile env S) J = atSource env S J := by
  funext Γ a b s t q
  exact propext (exists_congr fun _ => exists_congr fun _ => emitted_iff)

/-- A policy can inspect the observation of a firing and its result
together, whether or not either value alone identifies an occurrence. -/
theorem answer_iff {D : Type*} (see : Observation → Pattern → D) (answer : D) :
    (∃ t q, inProgram (compile env S) J Γ a b s t q ∧ see q t = answer) ↔
      ∃ t q, atSource env S J Γ a b s t q ∧ see q t = answer := by
  rw [action_exact]

theorem recorded {P : TypedFirings.Program n} {l : StepLabel} :
    (∃ q, inProgram P J Γ a b s t q ∧ q.requested = l) ↔
      ∃ w ids, Fires P J Γ a b s w t ids ∧ l.admits w = true := by
  constructor
  · rintro ⟨q,⟨w,ids,hit,⟨accepted,_⟩,_⟩,rfl⟩
    exact ⟨w,ids,hit,accepted⟩
  · rintro ⟨w,ids,hit,accepted⟩
    exact ⟨⟨l,positions w,fields (machine P) Γ ids w⟩,⟨w,ids,hit,⟨accepted,rfl⟩,rfl⟩,rfl⟩

/-- Forgetting the payload fields and formation indices retains exactly
the typed step with the requested label. -/
theorem typed_iff (free : Mettapedia.GSLT.LanguageDef.WellSorted.FreeTypeContext) (l : StepLabel) :
    (∃ q, inProgram (compile env S) (TypedFirings.typing L free) Γ a b s t q ∧ q.requested = l) ↔
      ∃ w, TypedOccurrences.Step env L S free Γ a b s w t ∧ l.admits w = true := by
  rw [recorded]
  constructor
  · rintro ⟨w,ids,event,h⟩
    exact ⟨w,TypedFirings.step_iff.mp ⟨ids,event⟩,h⟩
  · rintro ⟨w,step,h⟩
    obtain ⟨ids,event⟩ := TypedFirings.step_iff.mpr step
    exact ⟨w,ids,event,h⟩

theorem actual (direct : S.direct) {free : Mettapedia.GSLT.LanguageDef.WellSorted.FreeTypeContext}
    (event : Emitted (compile env S) (TypedFirings.typing L free) Γ a b s t w ids q) :
    StepValid env L s w t ∧ q.requested.admits w = true := by
  obtain ⟨tr,_,admitted,_⟩ := emitted_iff.mp event
  exact ⟨TypedOccurrences.Trace.valid tr direct,admitted.1⟩

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Conditional
