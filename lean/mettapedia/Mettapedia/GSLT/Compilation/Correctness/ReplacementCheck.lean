module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementWitnesses

/-!
# Deciding whether a particular proof has an exact image

The relation on trees remembers the changed declaration indices,
actual answered terms and every value, including concrete binder
labels. Matching the receiving declaration fixes key order. Checking
the resulting tree therefore decides existence of an exact image
for this proof, without a shape restriction on its declarations.

Failure concerns this particular image and the requested observation.
It does not rule out a different proof of the translated endpoints.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Readback

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open MatchOrder (Names keys pattern localNames returning)
open Control.OperatorTemplates (Action term)

variable (f : Action) (index : Nat → Nat)

def values (bs cs : Bindings) :=
  decide (keys bs).Nodup && decide (cs.Perm (Replies.image f bs))

theorem values_iff (bs cs : Bindings) : values f bs cs ↔ Assignment f bs cs := by
  simp only [values,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.unique,h.pairs⟩⟩

mutual
def related : Witness → Witness → Bool
  | .base bs,.base cs => values f bs cs
  | .rule i bs ds,.rule j cs es =>
      j == index i && values f bs cs && forest ds es
  | .premiseStep d y bs out,.premiseStep e z cs result =>
      related d e && z == term f y && values f bs cs && values f out result
  | .forAll ds,.forAll es => forest ds es
  | _,_ => false
termination_by structural d => d

def forest : List Witness → List Witness → Bool
  | [],[] => true
  | d :: ds,e :: es => related d e && forest ds es
  | _,_ => false
termination_by structural ds => ds
end

mutual
theorem related_iff (d e : Witness) : related f index d e ↔ Carries f index d e := by
  cases d <;> cases e <;> simp only [related,Bool.and_eq_true,beq_iff_eq,values_iff] <;>
    try exact ⟨by intro h;contradiction,by intro h;cases h⟩
  · exact ⟨fun h => .base h,fun h => by cases h;assumption⟩
  · rw [related_iff]
    constructor
    · rintro ⟨⟨⟨p,rfl⟩,a⟩,b⟩
      exact .step _ p a b
    · intro h
      cases h with
      | step _ p a b => exact ⟨⟨⟨p,rfl⟩,a⟩,b⟩
  · rw [forest_iff]
    constructor
    · rintro ⟨⟨rfl,a⟩,p⟩
      exact .rule _ a p
    · intro h
      cases h with
      | rule _ a p => exact ⟨⟨rfl,a⟩,p⟩
  · rw [forest_iff]
    exact ⟨fun h => .all h,fun h => by cases h;assumption⟩
termination_by structural d

theorem forest_iff (ds es : List Witness) :
    forest f index ds es ↔ List.Forall₂ (Carries f index) ds es := by
  cases ds <;> cases es <;> simp only [forest,Bool.and_eq_true,related_iff,forest_iff,
    List.forall₂_cons,List.forall₂_nil_left_iff,List.forall₂_nil_right_iff]
  all_goals simp
termination_by structural ds
end

variable (k : Syntax.LanguageDef.Source) (other : Engine.RelationEnv)

def receive (x : Pattern) (w : Witness) (y : Pattern) : Option Witness :=
  (step f index k w).filter fun d => related f index w d &&
    checkStep other k (term f x) d == some (term f y)

theorem receive_iff (x y : Pattern) (w d : Witness) :
    receive f index k other x w y = some d ↔
    Carries f index w d ∧ StepValid other k (term f x) d (term f y) := by
  simp only [receive,Option.filter_eq_some_iff,Bool.and_eq_true,related_iff,beq_iff_eq,
    checkStep_eq_some_iff]
  exact ⟨And.right,fun h => ⟨direct h.1 h.2,h⟩⟩

theorem available (x y : Pattern) (w : Witness) :
    (receive f index k other x w y).isSome ↔
    ∃ d, Carries f index w d ∧ StepValid other k (term f x) d (term f y) := by
  simp only [Option.isSome_iff_exists,receive_iff]

variable (l : Syntax.LanguageDef.Source) (env : Engine.RelationEnv)

def transfer (x : Pattern) (w : Witness) : Option (Witness × Pattern) := do
  let y ← checkStep env l x w
  return (← receive f index k other x w y,term f y)

theorem transfer_iff (x : Pattern) (w d : Witness) (z : Pattern) :
    transfer f index k other l env x w = some (d,z) ↔
    ∃ y, StepValid env l x w y ∧
      Carries f index w d ∧ StepValid other k (term f x) d (term f y) ∧ term f y = z := by
  simp only [transfer,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq,checkStep_eq_some_iff,receive_iff]
  constructor
  · rintro ⟨y,h,_,⟨how,valid⟩,rfl,rfl⟩
    exact ⟨y,h,how,valid,rfl⟩
  · rintro ⟨y,h,how,valid,rfl⟩
    exact ⟨y,h,d,⟨how,valid⟩,rfl,rfl⟩

#print axioms available
#print axioms transfer_iff

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Readback
