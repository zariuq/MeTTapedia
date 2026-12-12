module

public import Mettapedia.Languages.MeTTa.PeTTa.PartialTypeResiduals

/-!
# Held type evidence and live arities

For the rigid type-checking fragment, a partial's already-taken
arguments give an ordered test of a signature prefix. PeTTa retains
the surviving type chains and reads the remaining arities at completion.
The live declarations do not replace the types within a retained chain.
An alternative policy that tests arbitrary replacement signatures has
a different sufficient statistic: the language of accepted prefixes.
Neither model here includes variable freshening, argument evaluation,
contracts, or untyped fallback.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.LivePartialTypeEvidence

open PartialTypeResiduals (Tests discharge residuals invocation)

variable {Ty : Type}

def accepts (held : Tests Ty) (takenTypes : List Ty) : Bool :=
  (discharge held takenTypes).elim false List.isEmpty

theorem discharge_uses_prefix (held : Tests Ty) (signature : List Ty) :
    discharge held signature =
      if accepts held (signature.take held.length)
      then some (signature.drop held.length) else none := by
  induction held generalizing signature with
  | nil => simp [accepts, discharge]
  | cons check rest ih =>
    cases signature with
    | nil => simp [accepts, discharge]
    | cons ty types =>
      have tail := ih types
      cases passes : check ty with
      | false => simp [accepts, discharge, passes]
      | true =>
        rw [List.length_cons, List.take_succ_cons, List.drop_succ_cons]
        have accepts_tail :
            accepts (check :: rest) (ty :: List.take rest.length types) =
              accepts rest (List.take rest.length types) := by
          simp [accepts, discharge, passes]
        rw [accepts_tail]
        simpa [discharge, passes] using tail

/-- If the call policy rechecks captured evidence against arbitrary
replacement signatures, the accepted prefix language is exactly what
determines its residual word. This is separate from PeTTa's live-arity
restriction of already captured chains. -/
theorem replacement_residuals_iff (left right : Tests Ty) (width : left.length = right.length) :
    (∀ signatures, residuals left signatures = residuals right signatures) ↔
      ∀ takenTypes, accepts left takenTypes = accepts right takenTypes := by
  constructor
  · intro agrees takenTypes
    have same := agrees [takenTypes]
    cases l : discharge left takenTypes <;> cases r : discharge right takenTypes <;>
      simp [residuals, l, r] at same <;> simp [accepts, l, r, same] at *
  · intro agrees signatures
    unfold residuals
    apply List.filterMap_congr
    intro sig _
    rw [discharge_uses_prefix left, discharge_uses_prefix right, width, agrees]

def atLiveArities (live : List Nat) (captured : List (List Ty)) : List (List Ty) :=
  captured.filter (fun chain => decide (chain.length ∈ live))

private theorem discharged_length (held : Tests Ty) {sig rest : List Ty}
    (h : discharge held sig = some rest) : rest.length = sig.length - held.length := by
  obtain ⟨earlier, rfl, checked⟩ := (PartialTypeResiduals.discharge_exact held sig rest).mp h
  have size := List.Forall₂.length_eq checked
  simp only [List.length_append, size]
  omega

theorem arity_restriction_after_capture (held : Tests Ty) (live : List Nat)
    (known : List (List Ty)) :
    atLiveArities live (residuals held known) =
      residuals held (known.filter (fun sig => decide (sig.length - held.length ∈ live))) := by
  induction known with
  | nil => rfl
  | cons sig remaining ih =>
    change (remaining.filterMap (discharge held)).filter (fun chain => decide (chain.length ∈ live)) =
      (remaining.filter (fun sig => decide (sig.length - held.length ∈ live))).filterMap
        (discharge held) at ih
    by_cases keep : sig.length - held.length ∈ live
    · cases r : discharge held sig with
      | none => simp [atLiveArities, residuals, keep, r, ih]
      | some rest =>
        simp [atLiveArities, residuals, keep, r, discharged_length held r, ih]
    · cases r : discharge held sig with
      | none => simp [atLiveArities, residuals, keep, r, ih]
      | some rest =>
        simp [atLiveArities, residuals, keep, r, discharged_length held r, ih]

/-- Continue the original chains that are still of an enabled arity.
The independent one-pass calculation selects those arities on the
original signature table and checks the whole argument vector. -/
theorem staged_at_live_arity (held fresh : Tests Ty) (live : List Nat)
    (known : List (List Ty)) :
    residuals fresh (atLiveArities live (residuals held known)) =
      residuals (held ++ fresh)
        (known.filter (fun sig => decide (sig.length - held.length ∈ live))) := by
  rw [arity_restriction_after_capture, PartialTypeResiduals.residuals_split]

section Controls

inductive ExampleType where
  | any | a | b | num
  deriving DecidableEq

def capturesA : Tests ExampleType := [fun t => decide (t = .any ∨ t = .a)]
def capturesB : Tests ExampleType := [fun t => decide (t = .any ∨ t = .b)]
def acceptsNumber : Tests ExampleType := [fun t => decide (t = .num)]

/-- Old residuals cannot be the whole saved state: both captures
produce the same duplicate residuals for the old table, but only one
can complete against the replacement. -/
theorem rechecking_a_replacement_can_distinguish_old_tests :
    let old := [[ExampleType.any, .num], [.any, .num]]
    let live := [[ExampleType.a, .num], [.a, .num]]
    let carrier : PartialApplicationExpansion.Partial String := ⟨"f", ["held"]⟩
    residuals capturesA old = residuals capturesB old ∧
      residuals acceptsNumber (residuals capturesA live) = [[], []] ∧
      invocation carrier ["new"] acceptsNumber (residuals capturesA live) =
        some ["f", "held", "new"] ∧
      invocation carrier ["new"] acceptsNumber (residuals capturesB live) = none := by
  decide_cbv

/-- A replacement with the same arity does not give the second capture
the first capture's type chain. An incompatible arity does not allow
either capture to finish at that stage. -/
theorem retained_chain_is_not_a_replacement_signature :
    let captured := [[ExampleType.a, .num], [.b, .any], [.a, .num]]
    let enabled := [1]
    residuals acceptsNumber (atLiveArities enabled (residuals capturesA captured)) = [[], []] ∧
      residuals acceptsNumber (atLiveArities enabled (residuals capturesB captured)) = [] ∧
      atLiveArities [2] (residuals capturesA captured) = [] := by
  decide_cbv

end Controls
end Mettapedia.Languages.MeTTa.PeTTa.LivePartialTypeEvidence
