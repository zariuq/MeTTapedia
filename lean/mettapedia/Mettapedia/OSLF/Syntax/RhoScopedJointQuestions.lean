module

public import Mettapedia.OSLF.Syntax.RhoScopedJointSearch

/-!
# Asking about three ports of the same communication

The payload and the residual live at the ambient scope. The body still
binds one more name. All three postconditions are themselves arbitrary
formulas of the combined structural and operational vocabulary.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.RhoScopedSearch

open RhoSchema RhoQuotationClassFibres RhoEquationConstructorControls
open RhoSchema.IntrinsicEncoding RhoIntrinsicReadback RhoCanonicalNamePairs
open RhoIntrinsicCanonicalBag RhoScopedConstructorInventory
open RhoScopedReactionReadout RhoScopedParallelEvents RhoScopedParallelInventory
open MeTTaIL.Syntax

variable {Γ Δ : Ctx sig}

open ScopedEncoding ScopedObservers
open Mettapedia.GSLT.HigherOrderBisimulation
open Mettapedia.GSLT.HigherOrderModal

namespace Joint

variable {i : Scope sig} {s : Srt}

open RhoScopedPayloadObservations (message reflectionAt)

abbrev hear (extra : Process Γ) (channel : Name Γ) :
    language.Skeleton (proc Γ) (proc Γ) :=
  Joined.inner _ proc (message extra channel)

def position (extra : Process Γ) (channel : Name Γ) :
    Fin 3 → Port (hear extra channel)
  | ⟨0, _⟩ => some false
  | ⟨1, _⟩ => some true
  | ⟨2, _⟩ => none

def triple (extra : Process Γ) (channel : Name Γ)
    (payload : FormulaAt (proc Γ)) (body : FormulaAt (proc (Srt.nm :: Γ)))
    (after : FormulaAt (proc Γ)) :
    (n : Fin 3) → FormulaAt (atPort (hear extra channel) (position extra channel n))
  | ⟨0, _⟩ => payload
  | ⟨1, _⟩ => body
  | ⟨2, _⟩ => after

def communication (extra : Process Γ) (channel : Name Γ)
    (payload : FormulaAt (proc Γ)) (body : FormulaAt (proc (Srt.nm :: Γ)))
    (after : FormulaAt (proc Γ)) : FormulaAt (proc Γ) :=
  .event (hear extra channel) (position extra channel)
    (triple extra channel payload body after)

variable (permit : SourceRule → Bool)

theorem message_iff (extra : Process Γ) (n : Name Γ) (x : Process Γ)
    (z : Reply Process (message extra n)) :
    z ∈ replies permit (message extra n) x ↔
      ∃ (p : Process Γ) (c : Process (Srt.nm :: Γ)),
        .communication n p c ∈ enabled permit x extra ∧
        messageReply x extra n p c = z := by
  constructor
  · intro hm
    obtain ⟨r, hr, h⟩ := List.mem_filterMap.mp hm
    cases r with
    | reflection p => cases h
    | communication m p c =>
      change answer (RhoScopedPayloadObservations.Shape.communication extra n) x
        (.communication m p c) = some z at h
      rw [answer] at h
      split at h
      · rename_i eq
        obtain rfl := (equationClassTest_true_iff _ _).mp eq
        exact ⟨p,c,hr,Option.some.inj h⟩
      · cases h
  · rintro ⟨p,c,hr,rfl⟩
    exact List.mem_filterMap.mpr ⟨.communication n p c, hr, by
      change answer (RhoScopedPayloadObservations.Shape.communication extra n) x _ = _
      rw [answer, ite_eq_left ((equationClassTest_true_iff n n).mpr rfl)]⟩

theorem communication_iff (x extra : Process Γ) (n : Name Γ)
    (payload : FormulaAt (proc Γ)) (body : FormulaAt (proc (Srt.nm :: Γ)))
    (after : FormulaAt (proc Γ)) :
    (machine permit).eval (communication extra n payload body after) x = true ↔
      ∃ (p : Process Γ) (c : Process (Srt.nm :: Γ)),
        allows permit .communication ∧ required x (.communication n p c) = extra ∧
        Holds (semantics permit) payload p ∧ Holds (semantics permit) body c ∧
        Holds (semantics permit) after (result x (.communication n p c)) := by
  rw [evaluates]
  constructor
  · rintro ⟨z, h, tests⟩
    obtain ⟨z,rfl⟩ := (Joined.innerReply (X := Value rhoSourceE)
      (vocabulary dynamics) proc (message extra n)).surjective z
    have mem := (replies_iff permit variablePolicy _ x z).mpr h
    obtain ⟨p,c,enabledNow,rfl⟩ := (message_iff permit extra n x z).mp mem
    obtain ⟨ok, least⟩ := (enabled_exact _ _ _ _).mp enabledNow
    exact ⟨p,c,ok,least,tests 0,tests 1,tests 2⟩
  · rintro ⟨p,c,ok,least,hp,hc,hu⟩
    let z := messageReply x extra n p c
    have mem := (message_iff permit extra n x z).mpr
      ⟨p,c,(enabled_exact _ _ _ _).mpr ⟨ok,least⟩,rfl⟩
    refine ⟨Joined.innerReply (X := Value rhoSourceE)
      (vocabulary dynamics) proc (message extra n) z,
      (replies_iff permit variablePolicy _ x z).mp mem, ?_⟩
    intro i
    fin_cases i
    · exact hp
    · exact hc
    · exact hu

theorem communication_exact (x extra : Process Γ) (n : Name Γ)
    (p : Process Γ) (c : Process (Srt.nm :: Γ)) (u : Process Γ) :
    (machine permit).eval (communication extra n (exactly (representative p))
      (exactly (representative c)) (exactly (representative u))) x = true ↔
      allows permit .communication ∧ required x (.communication n p c) = extra ∧
        u = result x (.communication n p c) := by
  have detects {Γ : Ctx sig} (x y : Process Γ) :
      Holds (semantics permit) (exactly (representative x)) y ↔ x = y := by
    rw [← evaluates, exactly_iff, project_representative]
  rw [communication_iff]
  constructor
  · rintro ⟨q,d,h,k,ps,cs,hout⟩
    obtain rfl := (detects p q).mp ps
    obtain rfl := (detects c d).mp cs
    exact ⟨h,k,(detects _ _).mp hout⟩
  · rintro ⟨h,k,eq⟩
    exact ⟨p,c,h,k,(detects _ _).mpr rfl,(detects _ _).mpr rfl,(detects _ _).mpr eq⟩

end Joint

end Mettapedia.OSLF.Binding.RhoScopedSearch

