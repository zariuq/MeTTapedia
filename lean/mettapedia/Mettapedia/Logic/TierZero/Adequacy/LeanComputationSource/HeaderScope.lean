module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScopedConstructors
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Parameter slots and local families of a declaration

Opening a type former adds a name for recursive applications but
preserves the external index space. Opening a parameter grows both
the scope and the external vector, without adding a family.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace HeaderScope
open Mettapedia.Languages.Lean
open FieldIndices (Scope)
open ScopedConstructors (Owners Width)
open FormationSpine (Header enter append)
open FieldFormation (among)
open ConstructorFields (Local)
open FamilyIndices (outside)
open Elimination (inside under)
open BlockFormation (withFormer)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
  {Γ Δ Ξ : List (Ty H V)}

noncomputable section

def push : {Γ Δ : List (Ty H V)} → Header B Γ Δ → Scope B Γ → Scope B Δ
  | _,_,.stop,S => S
  | _,_,.parameter _ p,S => push p S.push
  | _,_,.former _ p,S => push p (outside S)

def parameters : {Γ Δ : List (Ty H V)} → Header B Γ Δ → Nat
  | _,_,.stop => 0
  | _,_,.parameter _ p => parameters p + 1
  | _,_,.former _ p => parameters p

def place : {Γ Δ : List (Ty H V)} → Header B Γ Δ → Var Γ expr → Var Δ expr
  | _,_,.stop,x => x
  | _,_,.parameter _ p,x | _,_,.former _ p,x => place p (.succ x)

/-- Keep the written order of the families as well as their actual
variable positions after all the binders have been introduced. -/
def owners : {Γ Δ : List (Ty H V)} → Header B Γ Δ → Owners Δ
  | _,_,.stop => []
  | _,_,.parameter _ p => owners p
  | _,_,.former _ p => place p .zero :: owners p

theorem width (p : Header B Γ Δ) {env : Scope B Γ} {n : Nat} (start : Width env n) :
    Width (push p env) (n + parameters p) := by
  induction p generalizing n with
  | stop => exact start
  | parameter a p ih =>
    rw [push,parameters,← Nat.add_assoc,Nat.add_right_comm n]
    exact ih start.push
  | former t p ih => exact ih start.outside

theorem shift (p : Header B Γ Δ) (x : Var Γ expr) :
    FormationSpine.lift p (.var x) = .var (place p x) := by
  induction p with
  | stop => rfl
  | parameter _ _ ih | former _ _ ih => exact ih (.succ x)

theorem injective (p : Header B Γ Δ) : Function.Injective (place p) := by
  induction p with
  | stop => exact fun _ _ e => e
  | parameter _ _ ih | former _ _ ih => exact fun _ _ e => Var.succ.inj (ih e)

theorem disjoint (p : Header B Γ Δ) (x : Var Γ expr) : place p x ∉ owners p := by
  induction p with
  | stop => exact List.not_mem_nil
  | parameter _ _ ih => exact ih (.succ x)
  | former _ p ih =>
    rw [owners,place,List.mem_cons]
    exact fun h => h.elim (fun equal => by cases injective p equal) (ih (.succ x))

theorem distinct (p : Header B Γ Δ) : (owners p).Nodup := by
  induction p with
  | stop => exact .nil
  | parameter _ _ ih => exact ih
  | former _ p ih => exact List.nodup_cons.mpr ⟨disjoint p .zero,ih⟩

theorem push_append (p : Header B Γ Δ) (q : Header B Δ Ξ) (env : Scope B Γ) :
    push (append p q) env = push q (push p env) := by
  induction p with
  | stop => rfl
  | parameter _ _ ih => exact ih q _
  | former _ _ ih => exact ih q _

theorem place_append (p : Header B Γ Δ) (q : Header B Δ Ξ) (x : Var Γ expr) :
    place (append p q) x = place q (place p x) := by
  induction p with
  | stop => rfl
  | parameter _ _ ih | former _ _ ih => exact ih q (.succ x)

theorem owners_append (p : Header B Γ Δ) (q : Header B Δ Ξ) :
    owners (append p q) = (owners p).map (place q) ++ owners q := by
  induction p with
  | stop => rfl
  | parameter _ p ih => exact ih q
  | former _ p ih =>
    rw [append,owners,place_append,ih,owners,List.map_cons,List.cons_append]

/-- Parameter slots use de Bruijn order. Family slots use the order
of declaration. The two lists refer to one and the same final scope. -/
def slots : {Γ Δ : List (Ty H V)} → Header B Γ Δ → Owners Δ
  | _,_,.stop => []
  | _,_,.parameter _ p => slots p ++ [place p .zero]
  | _,_,.former _ p => slots p

theorem slot_count (p : Header B Γ Δ) : (slots p).length = parameters p := by
  induction p with
  | stop => rfl
  | parameter a p ih => rw [slots,parameters,List.length_append,ih]; rfl
  | former _ _ ih => exact ih

theorem previous (p : Header B Γ Δ) (x : Var Γ expr) : place p x ∉ slots p := by
  induction p with
  | stop => exact List.not_mem_nil
  | parameter a p ih =>
    rw [slots,place,List.mem_append,List.mem_singleton]
    exact fun h => h.elim (ih (.succ x)) (fun eq => by cases injective p eq)
  | former _ p ih => exact ih (.succ x)

theorem slots_distinct (p : Header B Γ Δ) : (slots p).Nodup := by
  induction p with
  | stop => exact .nil
  | parameter a p ih =>
    rw [slots,List.nodup_append]
    refine ⟨ih,by simp,?_⟩
    intro x h y hy eq
    obtain rfl := List.mem_singleton.mp hy
    exact previous p .zero (eq ▸ h)
  | former _ _ ih => exact ih

theorem separate (p : Header B Γ Δ) (x : Var Δ expr) (slot : x ∈ slots p) :
    x ∉ owners p := by
  induction p with
  | stop => cases slot
  | parameter a p ih =>
    rcases List.mem_append.mp slot with old | newName
    · exact ih x old
    · rw [List.mem_singleton] at newName
      subst x
      exact disjoint p .zero
  | former t p ih =>
    rw [owners,List.mem_cons]
    exact fun h => h.elim (fun eq => previous p .zero (eq ▸ slot)) (ih x slot)

theorem through (p : Header B Γ Δ) {env : Scope B Γ} {i : Nat} {x : Var Γ expr}
    (found : env.localAt i = some (.var x)) :
    (push p env).localAt (i + parameters p) = some (.var (place p x)) := by
  induction p generalizing i with
  | stop => exact found
  | parameter _ p ih =>
    rw [push,parameters,place,← Nat.add_assoc,Nat.add_right_comm i]
    exact ih (env := env.push) (by simp [Scope.push,found]; rfl)
  | former _ p ih =>
    exact ih (env := outside env) (i := i) (x := .succ x)
      (by simp [FamilyIndices.outside,FamilyIndices.move,found]; rfl)

theorem slot_at (p : Header B Γ Δ) (env : Scope B Γ) {i : Nat} {x : Var Δ expr}
    (atIndex : (slots p)[i]? = some x) :
    (push p env).localAt i = some (.var x) := by
  induction p with
  | stop => cases atIndex
  | former _ p ih => exact ih _ atIndex
  | parameter a p ih =>
    rw [slots,List.getElem?_append] at atIndex
    split at atIndex
    · exact ih _ atIndex
    next beyond =>
      have atEnd : i = (slots p).length := by
        have h := (List.getElem?_eq_some_iff.mp atIndex).1
        simp only [List.length_singleton] at h
        omega
      subst i
      rw [Nat.sub_self] at atIndex
      cases Option.some.inj atIndex
      rw [push,slot_count]
      simpa only [Nat.zero_add] using through p (env := env.push) (x := .zero) (i := 0) rfl

theorem indices (p : Header B Γ Δ) {env : Scope B Γ} (start : Width env 0) (i : Nat) :
    (push p env).localAt i = (slots p)[i]?.map (fun x => .var x) := by
  cases h : (slots p)[i]? with
  | some x => exact slot_at p env h
  | none =>
    have short := List.getElem?_eq_none_iff.mp h
    rw [slot_count] at short
    have no := (width p start i).not.mpr (by simpa using Nat.not_lt.mpr short)
    cases read : (push p env).localAt i with
    | none => rfl
    | some a => exact (no (by simp [read])).elim

theorem cannot_capture (p : Header B Γ Δ) {env : Scope B Γ} (start : Width env 0)
    {x : Var Δ expr} (family : x ∈ owners p) (i : Nat) :
    (push p env).localAt i ≠ some (.var x) := by
  rw [indices p start]
  intro wrong
  obtain ⟨y,h,eq⟩ := Option.map_eq_some_iff.mp wrong
  cases eq
  exact separate p _ (List.mem_of_getElem? h) family

variable {hs : Facts Judged B Γ}

/-- Every slot in the registry is licensed by the actual sequence
of assumptions made at type-former introductions. -/
theorem listed (p : Header B Γ Δ) (visible : ∀ a ∈ hs, Local a) (x : Var Δ expr)
    (member : x ∈ owners p) : among (.var x) ∈ enter p hs := by
  induction p with
  | stop => cases member
  | parameter a p ih => exact ih (ConstructorFields.under_field visible a) x member
  | former t p ih =>
    have v := BlockFormation.family_names visible t
    rcases List.mem_cons.mp member with rfl | m
    · have h := (FormationSpine.prior p v .zero).mpr (BlockFormation.fresh t)
      rw [shift] at h
      exact h
    · exact ih v x m

/-- An unrelated variable never becomes a family by shifting through
a header. The converse counts both old and newly introduced families. -/
theorem listed_iff (p : Header B Γ Δ) (visible : ∀ a ∈ hs, Local a) (x : Var Δ expr) :
    among (.var x) ∈ enter p hs ↔ x ∈ owners p ∨
      ∃ old : Var Γ expr, among (.var old) ∈ hs ∧ x = place p old := by
  constructor
  · intro known
    induction p with
    | stop => exact .inr ⟨x,known,rfl⟩
    | parameter t p ih =>
      rcases ih (ConstructorFields.under_field visible t) x known with yes | ⟨y,mem,eq⟩
      · exact .inl yes
      cases y with
      | zero =>
        exfalso
        rcases List.mem_cons.mp mem with wrong | prior
        · cases wrong
        obtain ⟨j,live,wrong⟩ := List.mem_map.mp prior
        rcases (visible j live).family with away | ⟨z,rfl⟩
        · exact away (congrArg (fun u => u.head.index) wrong)
        · change among (B := B) (.var (.succ z)) = _ at wrong
          cases wrong
      | succ y => exact .inr ⟨y,(ConstructorFields.earlier_family visible y t).mp mem,eq⟩
    | former t p ih =>
      rcases ih (BlockFormation.family_names visible t) x known with yes | ⟨y,mem,eq⟩
      · exact .inl (List.mem_cons_of_mem _ yes)
      cases y with
      | zero => exact .inl (List.mem_cons.mpr (.inl eq))
      | succ y => exact .inr ⟨y,(BlockFormation.listed visible y t).mp mem,eq⟩
  · rintro (mem | ⟨y,prior,rfl⟩)
    · exact listed p visible _ mem
    · have h := (FormationSpine.prior p visible y).mpr prior
      rw [shift] at h
      exact h

end

end HeaderScope
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
