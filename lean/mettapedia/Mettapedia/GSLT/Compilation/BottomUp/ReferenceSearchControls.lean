module

public import Mettapedia.GSLT.Compilation.BottomUp.ReferenceClasses

/-!
# An infinite presentation with two reachable classes

The second component is a spelling. Every live spelling can go to any
spelling, live or quiet. The live class can repeat forever, yet two
visits suffice to find exactly the quiet class. A further rule can
wake the quiet class. Only its earlier empty row has to be retried.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.ReferenceSearch.Controls

open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Ultrainfinite Search

def spellings : GSLT where
  Term := Bool × Nat
  equations := Setoid.ker Prod.fst
  rewrites x _ := x.1 = true
  rewrites_resp_left := by
    intro x y z eq enabled
    have same : x.1 = y.1 := eq
    exact ⟨z,same.symm.trans enabled,rfl⟩
  rewrites_resp_right := by
    intro _ _ _ enabled _
    exact enabled

abbrev live : GSLT := equalityGSLT Bool (fun x _ => x = true)

theorem forget_spelling : StepCover spellings live Prod.fst where
  mapStep := by
    intro _ _ enabled
    exact enabled
  liftStep := by
    intro _ y enabled
    exact ⟨(y,0),enabled,rfl⟩

theorem infinitely_many (i j : Nat) :
    spellings.Step (true,i) (false,j) ∧ spellings.Equiv (false,i) (false,j) := by
  exact ⟨rfl,rfl⟩

def both (x : Bool) : Row Bool := ⟨if x then [true,false,true] else [], true⟩

theorem reads_live (x : Bool) : (both x).Valid live.Step x := by
  change @Row.Valid Bool (fun a _ => a = true) x (both x)
  constructor
  · intro y h
    cases x <;> simp_all [both]
  · intro _ y h
    change x = true at h
    cases y <;> simp [both,h]

/-- Every representation of a quiet endpoint can be observed through
the same output. There is also an infinite live run. -/
theorem two_visits (i : Nat) :
    let s := run both 2 (beginAt true)
    s.finished = true ∧ s.forms = [false] ∧
      ∀ y, y ∈ s.forms ↔ ∃ z, spellings.MultiStep (true,i) z ∧
        spellings.IsNormalForm z ∧ z.1 = y := by
  have full : ∀ x, (both x).complete = true := fun _ => rfl
  have spans : ∀ t, spellings.MultiStep (true,i) t → t.1 ∈ [true,false] := by
    intro t _
    cases t.1 <;> simp
  let _ : DecidableEq live.Term := inferInstanceAs (DecidableEq Bool)
  have result := run_covered (start := (true,i)) forget_spelling both reads_live full
    [true,false] spans 2 (by decide)
  exact ⟨result.1,by decide,result.2⟩

def firstOnly (x : Bool) : Row Bool :=
  if x then ⟨[false],false⟩ else both false

theorem partial_valid (x : Bool) : (firstOnly x).Valid live.Step x := by
  cases x with
  | false => exact reads_live false
  | true =>
    constructor
    · exact fun _ _ => rfl
    · simp [firstOnly]

/-- A diamond has a witness even though a different diamond was missed. -/
theorem early :
    gsltDiamond live (fun x => (!x) = true) true ∧
    gsltDiamond live (fun x => x = true) true ∧
    (firstOnly true).targets.any id = false := by
  refine ⟨(partial_valid true).witness (fun x => !x) (by decide), ?_, by decide⟩
  exact (gsltDiamond_spec _ _ _).mpr ⟨true,rfl,rfl⟩

/-- A pass can drain with a correct result, yet still owe a row.
Resumption uses the earlier quiet row and needs one additional visit. -/
theorem drained_but_open :
    let s := run firstOnly 2 (beginAt true)
    let retry := s.retry (fun _ => true)
    s.queue = [] ∧ s.forms = [false] ∧ s.finished = false ∧
    retry.queue = [true] ∧ (run both 1 retry).finished = true ∧
    (run both 1 retry).forms = [false] := by
  decide

/-- A paused empty list and a complete self-loop have no answers so far.
Only the second is a complete search for reachable normal forms. -/
theorem silence_is_ambiguous :
    let waiting := run (fun _ => ⟨[],false⟩) 1 (beginAt true)
    let looping := run (fun x => ⟨[x],true⟩) 1 (beginAt true)
    waiting.forms = [] ∧ waiting.finished = false ∧
    looping.forms = [] ∧ looping.finished = true := by
  decide

abbrev changed (x y : Bool) : Prop := x = true ∨ x = y

def wake (x : Bool) : Row Bool := if x then both true else ⟨[false],true⟩

theorem reads_changed (x : Bool) : (wake x).Valid changed x := by
  cases x with
  | true =>
    constructor
    · exact fun _ _ => Or.inl rfl
    · intro _ y _
      cases y <;> simp [wake,both]
  | false =>
    constructor
    · simp [wake,changed]
    · simp [wake,changed]

theorem after_edit :
    let s := run both 2 (beginAt true)
    let t := run wake 1 (s.retry id)
    (s.retry id).queue = [false] ∧ t.Valid changed true ∧ t.finished = true ∧
      t.forms = [] := by
  have before : (run both 2 (beginAt true)).Valid live.Step true :=
    initial.run reads_live 2
  have renewed := before.retry (later := changed) id
    (fun _ _ h => .inl h) (fun _ _ _ eq _ _ => eq)
  exact ⟨by decide,renewed.run reads_changed 1,by decide,by decide⟩

/-- Retaining the old dead end because no new state was discovered
would return a normal form that now has an outgoing step. -/
theorem stale_empty :
    let bad := (run both 2 (beginAt true)).retry (fun _ => true)
    bad.finished = true ∧ false ∈ bad.forms ∧ ¬bad.Valid changed true := by
  intro bad
  have h : false ∈ bad.forms := by decide
  exact ⟨by decide,h,fun v => (v.form h).2 ⟨false,.inr rfl⟩⟩

/-- Merging both classes still simulates every step. The new loop at
a quiet spelling has no lift and loses its reachable normal form. -/
theorem projection_too_coarse :
    let code := fun _ : Bool => true
    (∀ x y, live.Step x y → live.Step (code x) (code y)) ∧
    ¬ StepCover live live code := by
  intro code
  refine ⟨fun _ _ _ => rfl, ?_⟩
  intro cover
  obtain ⟨_,bad,_⟩ := cover.liftStep (sourceTerm := false) (targetTerm := true) rfl
  cases show false = true from bad

end Mettapedia.GSLT.Compilation.BottomUp.ReferenceSearch.Controls
