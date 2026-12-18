module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementTyping
public import Mettapedia.GSLT.Core.InferenceColimits

/-!
# The inference theory of a dependent movement program

A public fact is a typed sequent with its entire local context.
An inference uses an actual clause, including a proof of every guard.
Its premise list is exactly the ordered list of calls of that clause.
Repetition is significant even when two requests have equal contents.

The resulting relative consequence relation is the least typed
closure of the source rules over the given hypotheses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ModuleSource
open PathPremises (Shape)

variable {ds : Signature} {n m : Nat}

namespace Consequences

open Hosting.Premises CallReturn
open _root_.CategoryTheory

variable (T : Theory)

abbrev Fact := {x : Query T // Typed T x}

def calls : Body (Query T) Unit Packet → Option (List (Query T))
  | .refuse | .fresh .. => none
  | .yield _ => some []
  | .check p next => if p.verify T.entry then calls next else none
  | .invoke q next => (calls (next ())).map (q :: ·)

theorem calls_iff (D : Query T → Prop) (b : Body (Query T) Unit Packet) :
    (withoutFresh b).holdsIn (fun p => p.verify T.entry) (fun q _ => D q) () ↔
      ∃ ps, calls T b = some ps ∧ ∀ q ∈ ps, D q := by
  induction b with
  | refuse | fresh => simp [calls,withoutFresh,Body.holdsIn]
  | yield v => cases v; simp [calls,withoutFresh,Body.holdsIn]
  | check p b ih =>
    cases ok : p.verify T.entry <;> simp [calls,withoutFresh,Body.holdsIn,ok,ih]
  | invoke q next ih =>
    simp only [calls,withoutFresh,Body.holdsIn,ih,Option.map_eq_some_iff]
    constructor
    · rintro ⟨⟨⟩,first,ps,read,rest⟩
      exact ⟨q :: ps,⟨ps,read,rfl⟩,List.forall_mem_cons.mpr ⟨first,rest⟩⟩
    · rintro ⟨_,⟨ps,read,rfl⟩,used⟩
      obtain ⟨first,rest⟩ := List.forall_mem_cons.mp used
      exact ⟨(),first,ps,read,rest⟩

def Use (x : Query T) (ps : List (Query T)) :=
  ∃ i body, (machine T).entry x i body ∧ calls T body = some ps

theorem used_iff (D : Query T → Prop) (x : Query T) :
    Advance T D x ↔ ∃ ps, Use T x ps ∧ ∀ q ∈ ps, D q := by
  rw [← advance_iff]
  constructor
  · rintro ⟨i,b,declared,seen⟩
    obtain ⟨ps,order,proofs⟩ := (calls_iff T D b).mp seen
    exact ⟨ps,⟨i,b,declared,order⟩,proofs⟩
  · rintro ⟨ps,⟨i,b,declared,order⟩,proofs⟩
    exact ⟨i,b,declared,(calls_iff T D b).mpr ⟨ps,order,proofs⟩⟩

abbrev system : InferenceTheory where
  Judgment := Fact T
  rule x ps := Use T x.val (ps.map Subtype.val)

theorem present (D : Fact T → Prop) (ps : List (Query T))
    (hs : ∀ q ∈ ps, ∃ h, D ⟨q,h⟩) :
    ∃ qs : List (Fact T), qs.map Subtype.val = ps ∧ ∀ p ∈ qs, D p := by
  induction ps with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons p ps ih =>
    obtain ⟨typed,head⟩ := hs _ List.mem_cons_self
    obtain ⟨qs,rfl,tail⟩ := ih (fun q mem => hs _ (List.mem_cons_of_mem _ mem))
    exact ⟨⟨p,typed⟩ :: qs,rfl,List.forall_mem_cons.mpr ⟨head,tail⟩⟩

def Consequence (P : Fact T → Prop) (x : Query T) :=
  ∀ D : Query T → Prop, (∀ p : Fact T, P p → D p.val) →
    (∀ q, Typed T q → Advance T D q → D q) → D x

theorem open_iff (P : Fact T → Prop) (x : Fact T) :
    (system T).Derives P x ↔ Consequence T P x.val := by
  constructor
  · intro proof D premise close
    refine InferenceTheory.Derives.rec (S := system T) (Γ := P)
      (motive := fun y _ => D y.val) (fun {a} m => premise a m) ?_ proof
    intro y ps used _ ih
    apply close _ y.property
    apply (used_iff T D _).mpr
    refine ⟨ps.map Subtype.val,used,?_⟩
    intro q mem
    obtain ⟨p,inside,rfl⟩ := List.mem_map.mp mem
    exact ih p inside
  · intro proof
    let D : Query T → Prop := fun y => ∃ h, (system T).Derives P ⟨y,h⟩
    suffices D x.val from this.choose_spec
    refine proof D (fun p h => ⟨p.property,.hyp h⟩) ?_
    intro r typed h
    obtain ⟨qs,used,available⟩ := (used_iff T D r).mp h
    obtain ⟨ps,rfl,children⟩ := present T ((system T).Derives P) qs available
    exact ⟨typed,.infer (ps := ps) used children⟩

theorem holds_iff (q : Fact T) : (system T).Holds q ↔ TypedDerives T q.val := by
  rw [InferenceTheory.Holds,open_iff]
  exact ⟨fun h D => h D (fun _ impossible => False.elim impossible),
    fun h D _ => h D⟩

end Consequences

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Consequences.open_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Consequences.holds_iff
