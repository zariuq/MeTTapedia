module

public import Mettapedia.GSLT.Compilation.Correctness.DependentRefusal
public import Mettapedia.GSLT.Compilation.Correctness.DependentObjects

/-!
# Refuting an application by a mismatch inside one argument

The result of a constructor may have the expected type even though
one of its arguments belongs to the wrong fibre. Recover the actual
substitution of a saturated application, then inspect its fields at
the substituted domains. This works unchanged inside a collection.
A failed attempt to synthesize a proof never supplies a refutation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open DependentFormation (Answers answers_iff arguments assignment regular)
open FormationSensitive.DeclarationSpine (ofObservedTelescope recoverTelescope)

variable (e : Entry)

def fields : Check → List Check
  | .scope _ => []
  | .field Γ x _ =>
    match arguments x [] with
    | none => []
    | some (c,xs) =>
      match (program e).profiles.lookup c with
      | none => []
      | some p =>
        if len : xs.length = p.arity then
          let σ := assignment xs len
          if p.apply (.const c) σ = x then slots p.arguments Γ σ else []
        else []

theorem fields_valid {q : Check} (ok : Answers (program e) q.answer) :
    Valid e (fields e q) := by
  cases q with
  | scope => exact fun _ h => nomatch h
  | field Γ x a =>
    have typed : FormationSensitive.Judgment (rules e) Γ x a := (answers_iff ..).mp ok
    rw [fields]
    split
    · exact fun _ h => nomatch h
    · rename_i c xs seen
      split
      · exact fun _ h => nomatch h
      · rename_i p lookup
        split
        · rename_i len
          dsimp only
          split
          · rename_i same
            obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp lookup
            have member : (c,p) ∈ (program e).profiles := by rw [eq]; simp
            obtain ⟨i,hi⟩ := List.mem_iff_get.mp member
            have known := (program e).registered i
            rw [hi] at known
            rw [← same] at typed
            have root := ofObservedTelescope p.arguments p.result (assignment xs len) known typed.typing
            have boundary := EmptyRootConversion.piConversionBoundary (rules e) rfl
              LevelTower.headEq_symmetric
            exact (slots_iff ..).mpr ⟨typed.context,(recoverTelescope (regular e.registration)
              boundary typed.context p.arguments p.result (assignment xs len) root typed.typing).1⟩
          · exact fun _ h => nomatch h
        · exact fun _ h => nomatch h

/-- A positive answer records the path from the outer demand to a
rigid mismatch. The path indexes the ordered obligations at each call. -/
def conflict : Nat → Check → Option (List Nat)
  | 0,q => if incompatible e q then some [] else none
  | k+1,q =>
    if incompatible e q then some [] else
    (fields e q).zipIdx.findSome? fun (child,i) => (conflict k child).map (i :: ·)

inductive Conflict : Check → List Nat → Prop where
  | here {q} (apart : incompatible e q) : Conflict q []
  | inside {q child i is} (atField : (fields e q)[i]? = some child)
      (bad : Conflict child is) : Conflict q (i :: is)

theorem Conflict.refutes {q path} (bad : Conflict e q path) : ¬ Answers (program e) q.answer := by
  induction bad with
  | @here q apart =>
    cases q with
    | scope => contradiction
    | field Γ x a =>
      exact fun yes => DependentFormation.mismatchAt_refutes apart Γ ((answers_iff ..).mp yes)
  | inside atField _ ih =>
    exact fun yes => ih (fields_valid e yes _ (List.mem_of_getElem? atField))

theorem conflict_sound {fuel : Nat} {q path} (bad : conflict e fuel q = some path) :
    Conflict e q path ∧ path.length ≤ fuel := by
  induction fuel generalizing q path with
  | zero =>
    rw [conflict] at bad
    split at bad
    · cases bad; exact ⟨.here (by assumption),Nat.zero_le _⟩
    · contradiction
  | succ k ih =>
    rw [conflict] at bad
    split at bad
    · cases bad; exact ⟨.here (by assumption),Nat.zero_le _⟩
    · obtain ⟨⟨child,i⟩,atField,found⟩ := List.exists_of_findSome?_eq_some bad
      obtain ⟨rest,h,rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨w,limit⟩ := ih h
      exact ⟨.inside (List.mk_mem_zipIdx_iff_getElem?.mp atField) w,Nat.succ_le_succ limit⟩

/-- Every finite path to an incompatible pair can be detected by the
depth of that path. The diagnostic may select a still earlier conflict. -/
theorem Conflict.detected {q path} (bad : Conflict e q path) :
    ∀ k ≥ path.length, (conflict e k q).isSome := by
  induction bad with
  | here apart =>
    intro k _
    cases k <;> simp [conflict,apart]
  | @inside q child i js atField bad ih =>
    rintro (_|k) le
    · simp at le
    · have h := ih k (Nat.le_of_succ_le_succ le)
      rw [conflict]
      split
      · rfl
      · by_contra nf
        have no := List.findSome?_eq_none_iff.mp
          (Option.not_isSome_iff_eq_none.mp nf) (child,i)
          (List.mk_mem_zipIdx_iff_getElem?.mpr atField)
        obtain ⟨_,yes⟩ := Option.isSome_iff_exists.mp h
        simp [yes] at no

theorem conflict_iff (q : Check) (k : Nat) :
    (conflict e k q).isSome ↔ ∃ path, Conflict e q path ∧ path.length ≤ k := by
  constructor
  · intro h
    obtain ⟨path,hit⟩ := Option.isSome_iff_exists.mp h
    exact ⟨path,conflict_sound e hit⟩
  · rintro ⟨_,bad,h⟩
    exact bad.detected e _ h

namespace Objects

variable {n : Nat} (Γ : Context n) (p : Pattern) (a : Term n)

def mismatch (fuel : Nat) : Option (List Nat) := do
  let (t,_) ← read e Γ p a
  conflict e fuel (.field Γ t a)

theorem mismatch_refutes {fuel path} (bad : mismatch e Γ p a fuel = some path) :
    ¬ Admissible e Γ p a := by
  rintro ⟨_,v,fs,h,_,_,ctx,typed⟩
  simp only [mismatch,h,bind,Option.bind_some] at bad
  exact Conflict.refutes e (conflict_sound e bad).1 ((answers_iff ..).mpr ⟨ctx,typed⟩)

theorem no_receipt {fuel path} (bad : mismatch e Γ p a fuel = some path) :
    IsEmpty (Formed e Γ p a) :=
  ⟨fun x => mismatch_refutes e Γ p a bad ((formed_iff ..).mp ⟨x⟩)⟩

/-- Keep the successful formation itself, or a path whose failure
has been checked. An exhausted proposal supply is inconclusive. -/
inductive Verdict where
  | formed (instance_ : Formed e Γ p a)
  | refused (path : List Nat) (refutation : ¬ Admissible e Γ p a)
  | pending

def review (fuel : Nat) (give : Proposal) : Verdict e Γ p a :=
  match admitWith e Γ p a give with
  | some x => .formed x
  | none =>
    match h : mismatch e Γ p a fuel with
    | some path => .refused path (mismatch_refutes e Γ p a h)
    | none => .pending

#print axioms conflict_iff
#print axioms mismatch_refutes
#print axioms no_receipt

end Objects
end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments
