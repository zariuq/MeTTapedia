module

public import Mettapedia.GSLT.Logic.HigherOrderReplies
public import Mettapedia.OSLF.Syntax.RhoScopedFiniteSuccessors

/-!
# Higher-order questions about actual scoped rho reactions

A question fixes the least extra parallel process to supply. It can
inspect the sent process, the open continuation and the result of that
same firing. The channel is compared as a name in the source quotient.
The continuation's tests run at one additional name binder.

Erasing the additional fields leaves the original least-context
transitions. The finite bound concerns visible replies. The full
assignment fibre of an authored reaction may still be infinite.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Mettapedia.OSLF.Binding.RhoScopedPayloadObservations

open RhoSchema RhoQuotationClassFibres RhoScopedParallelInventory
open RhoScopedParallelEvents RhoScopedParallelReactiveSystem RhoScopedParallelContexts
open RhoScopedReactionReadout RhoScopedFiniteReactions RhoScopedFiniteSuccessors
open Mettapedia.GSLT.RedexRelativeCongruence
open Mettapedia.GSLT.HigherOrderBisimulation Mettapedia.GSLT.HigherOrderModal

variable {Γ Δ : Ctx sig}

inductive Shape : Ctx sig → Ctx sig → Type where
  | communication {Γ : Ctx sig} (extra : Process Γ) (channel : Name Γ) : Shape Γ Γ
  | reflection {Γ : Ctx sig} (extra : Process Γ) : Shape Γ Γ

def partner : {Γ Δ : Ctx sig} → Shape Γ Δ → Process Γ
  | _,_,.communication extra _ | _,_,.reflection extra => extra

def fields : {Γ Δ : Ctx sig} → Shape Γ Δ → Type
  | _,_,.communication .. => Bool
  | _,_,.reflection .. => Unit

def fieldType : {Γ Δ : Ctx sig} → (k : Shape Γ Δ) → fields k → Ctx sig
  | Γ,_,.communication .. => fun b => bif b then Srt.nm :: Γ else Γ
  | Γ,_,.reflection .. => fun _ => Γ

def vocabulary : Vocabulary (Ctx sig) where
  Skeleton := Shape
  Slot := fields
  interface k := fieldType k

abbrev message (extra : Process Γ) (channel : Name Γ) : vocabulary.Skeleton Γ Γ :=
  Shape.communication extra channel

abbrev reflectionAt (extra : Process Γ) : vocabulary.Skeleton Γ Γ :=
  Shape.reflection extra

def readingLabel (extra : Process Γ) : Reading Γ → Label vocabulary Process Γ Γ
  | .communication channel body continuation =>
    ⟨message extra channel,fun
      | false => body
      | true => continuation⟩
  | .reflection body => ⟨reflectionAt extra,fun _ => body⟩

theorem partner_reading (extra : Process Γ) (r : Reading Γ) :
    partner (readingLabel extra r).skeleton = extra := by cases r <;> rfl

structure Observations where
  Atom : Ctx sig → Type
  sees : {Γ : Ctx sig} → Atom Γ → Process Γ → Prop

inductive Act (admitted : SourceRule → Prop) :
    {Γ Δ : Ctx sig} → Label vocabulary Process Γ Δ → Process Γ → Process Δ → Prop where
  | fires {Γ : Ctx sig} (x : Process Γ) (root : Root sourceRules admitted Γ) :
      Act admitted (readingLabel (leastLabel x root) (rootReading root)) x
        (join root.target (reactionRemainder x root))

def system (admitted : SourceRule → Prop) (policy : Observations) :
    System vocabulary Process where
  act := Act admitted
  Atom := policy.Atom
  observes := policy.sees

variable (admitted : SourceRule → Prop)

def report (x : Process Γ) (r : Reading Γ) : Report vocabulary Process Γ :=
  ⟨Γ,readingLabel (missing x r) r,outcome x r⟩

theorem report_actual (x : Process Γ) (r : Reading Γ) (allowed : admitted r.rule) :
    Act admitted (report x r).2.1 x (report x r).2.2 := by
  have act := Act.fires x (realize admitted r allowed)
  rw [← root_missing,← root_outcome,rootReading_realize] at act
  exact act

local instance (Γ : Ctx sig) : DecidableEq (Process Γ) := Classical.decEq _

theorem report_iff (x : Process Γ) (p : Report vocabulary Process Γ) :
    Act admitted p.2.1 x p.2.2 ↔ ∃ r ∈ enabledReadings admitted x (partner p.2.1.skeleton),
      report x r = p := by
  constructor
  · rcases p with ⟨Δ,l,y⟩
    change Act admitted l x y → _
    intro fired
    cases fired with
    | fires _ root =>
      refine ⟨rootReading root,?_,?_⟩
      · change rootReading root ∈ enabledReadings admitted x
          (partner (readingLabel (leastLabel x root) (rootReading root)).skeleton)
        rw [partner_reading]
        exact Finset.mem_filter.mpr
          ⟨supplied_root_mem_catalogue _ root (root_included _ _ root rfl),root_missing _ _⟩
      · simp only [report,root_missing,root_outcome]
  · rintro ⟨r,member,rfl⟩
    exact report_actual admitted x r ((mem_catalogue _ _ r).mp (Finset.mem_filter.mp member).1).2

theorem replies_finite (policy : Observations) : FiniteReplies (system admitted policy) := by
  intro Γ Δ x k
  apply bounded x k ((enabledReadings admitted x (partner k)).finite_toSet.image
    (report x))
  intro a fires
  exact (report_iff admitted x (record k a)).mp fires

/-- Forgetting the payloads and rule kind projects to precisely the
original reaction at this least parallel context. -/
theorem forget_iff (x extra y : Process Γ) :
    (∃ l : Label vocabulary Process Γ Γ, partner l.skeleton = extra ∧ Act admitted l x y) ↔
      ActIPO (reactionRules sourceRules admitted) (arrow extra) (arrow x) (arrow y) := by
  rw [actIPO_iff_computed]
  constructor
  · rintro ⟨l,h,fire⟩
    cases fire with
    | fires _ root =>
      rw [partner_reading] at h
      exact ⟨root,h.symm,rfl⟩
  · rintro ⟨root,rfl,rfl⟩
    exact ⟨_,partner_reading _ _,.fires x root⟩

theorem finite_questions (policy : Observations) (x y : Process Γ) :
    Equivalent (system admitted policy) Γ x y ↔
      (system admitted policy).Bisimilar Γ x y :=
  adequate _ (FiniteReplies.cover _ (replies_finite admitted policy)) x y

end Mettapedia.OSLF.Binding.RhoScopedPayloadObservations
