module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MemberRendering
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Constructor lookup at a particular declaration

Ordered rows are used both for type checking and for lookup under
the actual locally extended header of the block.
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

namespace IndexedAdmission
open Mettapedia.Languages.Lean
open Articles (Policy publishing)
open Ordinary (params context)
open Files (Names Issued)
open DeclarationOrder (Library Allows after)
open InductiveAdmission (declaration Method)
open ConstructorLookup (Row tableOfRows Lookup chosen)
open ConstructorFields (Obligations Local)
open FormationSpine (Header enter lift)
open DeclaredFeatures (recTy)
open UnseenValues (forAll)
open Determined (Telescope)
open MemberRendering (rows Restored)
open InductiveFiles (Family body)
open HeaderScope (owners)
open FieldIndices (Scope Indexed)
open FieldRepresentatives (Represents)
open Revision.ConstructorTelescopes (displayed)
open Revision.Layout (Request)

variable {N : Type} {n i j : Nat} {Γ Δ : List (Ty H Empty)} {r : Request}
    {old : Library N} {p : Policy} {K : Frame (Constructor.signature Terms Empty)}
    {t : Revision.Theory} {env : Scope K Γ}

private theorem issued : ∀ a, Issued old a → Isolation.apart chosen a := by
  rintro _ ⟨_,_,rfl⟩
  rfl

private theorem levels (N : Type) (n : Nat) :
    ∀ a ∈ context N n, Isolation.apart chosen a := by
  induction n with
  | zero => exact fun _ mem => (List.not_mem_nil mem).elim
  | succ n ih =>
    intro j h
    rcases List.mem_cons.mp h with rfl | rest
    · rfl
    obtain ⟨a,prior,rfl⟩ := List.mem_map.mp rest
    exact ih a prior

private theorem parameter {hs : Facts Judged K Γ} (ok : ∀ a ∈ hs, Isolation.apart chosen a)
    (a : T K Γ expr) : ∀ b ∈ Elimination.inside hs a, Isolation.apart chosen b := by
  intro b mem
  rcases List.mem_cons.mp mem with rfl | prev
  · rfl
  obtain ⟨x,yes,rfl⟩ := List.mem_map.mp prev
  exact ok x yes

private theorem local_lookups {hs : Facts Judged K Δ} (header : Header K Δ Γ)
    (ok : ∀ a ∈ hs, Isolation.apart chosen a) :
    ∀ a ∈ enter header hs, Isolation.apart chosen a := by
  induction header with
  | stop => exact ok
  | parameter a _ ih => exact ih (parameter ok a)
  | former a _ ih =>
    apply ih
    intro b mem
    rcases List.mem_cons.mp mem with rfl | prev
    · rfl
    exact parameter ok a b prev

section

variable (M : Places N) (C : GuardedPremises.Interpretation (Names N))
    {header : Header (Names N) (params n) Γ}
    {members : List (Family (Names N) Γ)}
    {scope : Scope (Names N) Γ} {mark : Nat → Option Bool}

include M in
/-- Each answer of the two authored lookup judgments has a source
position, and each position can be read. The surrounding library
and header cannot answer on behalf of this table. -/
theorem lookup (old : Library N) (header : Header (Names N) (params n) Γ)
    (members : List (Family (Names N) Γ)) (term : T (Names N) Γ expr) :
    Lookup C (Issued old) (enter header (context N n)) (members.map Family.row) i j term ↔
      ∃ m ts, members[i]? = some m ∧ m.constructors[j]? = some ts ∧ term = ts.expression m.head := by
  rw [ConstructorLookup.lookup_iff noParameters M C issued (local_lookups header (levels N n))]
  simp only [List.getElem?_map, Option.map_eq_some_iff]
  constructor
  · rintro ⟨_,⟨m,hm,rfl⟩,h⟩
    rw [Family.row,List.getElem?_map,Option.map_eq_some_iff] at h
    obtain ⟨ts,atIndex,rfl⟩ := h
    exact ⟨_,_,hm,atIndex,rfl⟩
  · rintro ⟨m,ts,hm,h,rfl⟩
    exact ⟨_,⟨m,hm,rfl⟩,by simp [Family.row,h]⟩


include M

theorem position_iff
    (table : rows scope (owners header) mark r.d = some members)
    (term : T (Names N) Γ expr) :
    Lookup C (Issued old) (enter header (context N n)) (members.map Family.row) i j term ↔
      ∃ (ty : InductiveType) (c : Spec.Constructor) (x : Var Γ expr) (ts : Telescope (Names N) Γ),
        r.d.types[i]? = some ty ∧ ty.ctors[j]? = some c ∧
        (owners header)[i]? = some x ∧ ScopedConstructors.readFields c.ret scope
          (owners header) c.fields = some ts ∧ term = ts.expression x := by
  rw [lookup M C]
  constructor
  · rintro ⟨_,_,atRow,atField,rfl⟩
    obtain ⟨ty,c,member,source⟩ := MemberRendering.reflect_position table atRow atField
    obtain ⟨head,_,read⟩ := MemberRendering.aligned table member atRow source atField
    exact ⟨_,_,_,_,member,source,head,read,rfl⟩
  · rintro ⟨ty,c,x,ts,member,source,head,read,rfl⟩
    obtain ⟨f,w,atRow,atField⟩ := MemberRendering.at_constructor table member source
    obtain ⟨h,_,ok⟩ := MemberRendering.aligned table member atRow source atField
    obtain rfl := Option.some.inj (head.symm.trans h)
    obtain rfl := Option.some.inj (read.symm.trans ok)
    exact ⟨_,_,atRow,atField,rfl⟩

theorem outside (table : rows scope (owners header) mark r.d = some members)
    (missing : ∀ ty, r.d.types[i]? = some ty → ty.ctors[j]? = none)
    (term : T (Names N) Γ expr) :
    ¬ Lookup C (Issued old) (enter header (context N n)) (members.map Family.row) i j term := by
  intro hit
  obtain ⟨ty,c,_,_,found,atIndex,_⟩ := (position_iff M C table term).mp hit
  rw [missing ty found] at atIndex
  contradiction

variable [DecidableEq N] {F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))}
  {name : N} {xs ys : List (publishing N p).Step}

/-- At the point of publication each successful lookup returns the
actual scoped telescope. Its restored type is justified in the
independent header theory, and every constructor obligation holds in
the authored presentation at the earlier library. -/
theorem published (stage : Revision.HeaderStage t r)
    (table : rows scope (owners header) mark r.d = some members)
    {l : T (Names N) (params n) level} {e : T (Names N) (params n) elimination}
    {recursion : T (Names N) (params n) recTy}
    (checked : Execution.Checks F p [] (xs ++ .publish name
      (forAll n (declaration l e recursion (body header members))) :: ys))
    (term : T (Names N) Γ expr)
    (hit : Lookup C (Issued (after [] xs)) (enter header (context N n))
      (members.map Family.row) i j term) :
    ∃ (ty : InductiveType) (c : Spec.Constructor) (x : Var Γ expr) (ts : Telescope (Names N) Γ),
      r.d.types[i]? = some ty ∧ ty.ctors[j]? = some c ∧
      (owners header)[i]? = some x ∧ term = ts.expression x ∧
      Indexed c.ret scope c.fields ts ∧ Represents r.d 0 scope (owners header) (displayed r.d i c) term ∧
      Restored t r i c ∧
      Obligations (Issued (after [] xs)) (enter header (context N n)) x
        (lift header l) (lift header e) ts := by
  have allowed := InductiveFiles.in_file C M checked
  obtain ⟨f,ts,atRow,atField,rfl⟩ := (lookup M C _ _ _ _).mp hit
  obtain ⟨ty,c,member,source⟩ := MemberRendering.reflect_position table atRow atField
  obtain ⟨head,_,idx,represented,restored⟩ :=
    MemberRendering.restored stage table member atRow source atField
  have row := allowed.2.1 f (List.mem_of_getElem? atRow)
  exact ⟨ty,c,_,_,member,source,head,rfl,idx,represented,restored,
    (row.2 ts (List.mem_of_getElem? atField)).2⟩

end

end IndexedAdmission
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
