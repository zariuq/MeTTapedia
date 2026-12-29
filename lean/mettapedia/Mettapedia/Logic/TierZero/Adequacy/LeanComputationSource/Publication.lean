module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FirstFamily
public import Mettapedia.Languages.Lean.Spec.OrdinaryHistory
import all Init.Data.Repr
import all Lean.Level

/-!
# Publishing the declared name and its permitted observations

Both views of the reference environment give all the information
exposed by the newly issued statement. All earlier entries retain
their meaning.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace Publication

open Mettapedia.GSLT.LanguageDef
open CodedDerivations
open SignatureIndexedABT (Term Fields)
open ConstantTable (Entry Table Available extend)
open ConstantSchemes (EntryAt)
open OrdinaryLine (Spelling)
open Spec (ConstInfo Revision)
open Spec.Revision (Theory)
open _root_.Lean (Name)

/-- The only body the source can request is that of a definition.
A historical environment may reveal more to its own callers. -/
def entry (ci : ConstInfo) : Entry :=
  ⟨ci.name,ci.uvars,ci.type,ci.hideProof.deltaValue?⟩

variable {D D' : Table} {name : Name} {b : Tree} {ci : ConstInfo}
    {i j : Nat} {t : Theory}

theorem visible (line : Spelling D name b ci) (t : Theory) :
    ∃ c, (entry ci).Found (t.append [ci]) .safe c := by
  have found : (t.append [ci]).env.lookup ci.name = some ci := Spec.Env.lookup_extend_self _ _
  cases tag : (t.append [ci]).revision with
  | v436 =>
    refine ⟨ci,?_,?_,rfl,rfl,?_⟩
    · show (t.append [ci]).visible.lookup ci.name = _
      rw [Theory.visible,tag]
      exact found
    · cases line <;> exact ⟨(fun no => nomatch no), (fun no => nomatch no)⟩
    · intro v defn
      cases line <;> first | exact defn | cases defn
  | v438 =>
    refine ⟨ci.hideProof,?_,?_,?_,?_,fun _ h => h⟩
    · show (t.append [ci]).visible.lookup ci.name = _
      rw [Theory.visible,tag]
      exact Spec.Env.lookup_hideProofs found
    · cases line <;> exact ⟨(fun no => nomatch no), (fun no => nomatch no)⟩
    · cases ci <;> rfl
    · cases ci <;> rfl

theorem keep (free : D i = none) (ci : ConstInfo) :
    ∀ ⦃j c⦄, D j = some c → extend D i (entry ci) j = some c := by
  intro j c seen
  have ne : i ≠ j := fun eq => by rw [← eq,free] at seen; cases seen
  exact (ite_eq_right ne).trans seen

theorem here (D : Table) (i : Nat) (ci : ConstInfo) :
    extend D i (entry ci) i = some (entry ci) := ite_eq_left rfl

theorem issued (free : D i = none) (line : Spelling D name b ci) (closed : b.supportedAt 0 = true) :
    EntryAt (extend D i (entry ci)) i b := by
  cases line with
  | definition domain value =>
    rw [ConstantSchemes.supported,Nat.zero_add] at closed
    exact .mk (here _ _ _) ⟨_,ConstantSchemes.grow (keep free _) domain,rfl⟩
      (.definition rfl ⟨_,ConstantSchemes.grow (keep free _) value,rfl⟩) closed
  | opaqueValue domain _ =>
    rw [ConstantSchemes.supported,Nat.zero_add] at closed
    exact .mk (here _ _ _) ⟨_,ConstantSchemes.grow (keep free _) domain,rfl⟩ (.opaqueValue rfl) closed
  | proof domain _ =>
    rw [ConstantSchemes.supported,Nat.zero_add] at closed
    exact .mk (here _ _ _) ⟨_,ConstantSchemes.grow (keep free _) domain,rfl⟩ (.proof rfl) closed
  | assumption domain =>
    rw [ConstantSchemes.supported,Nat.zero_add] at closed
    exact .mk (here _ _ _) ⟨_,ConstantSchemes.grow (keep free _) domain,rfl⟩ (.assumption rfl) closed

theorem step (seen : Available D t .safe) (fresh : t.env.lookup ci.name = none)
    (line : Spelling D name b ci) :
    Available (extend D i (entry ci)) (t.append [ci]) .safe := by
  obtain ⟨x,yes⟩ := visible line t
  exact ConstantTable.next seen (Spec.OrdinaryHistory.growth fresh) yes


open OrdinaryLibrary (Supplies)
open Files (Names)
open DeclarationOrder (Library)
open FirstFamily (code)

variable {N : Type} {M : Places N} {refer : N → Name} {old : Library N}
    {S : Files.Says N} {c : N}

/-- The correspondence for the visible prefix includes absences.
Neither a recycled article number nor an occupied reference name can
be used to publish a new binding. -/
structure Prefix (M : Places N) (refer : N → Name) (old : Library N) (D : Table) (t : Theory) : Prop where
  supply : Supplies M D old
  reference : Available D t .safe
  unused : ∀ c ∉ old.map Prod.fst, t.env.lookup (refer c) = none ∧ D (M.number c) = none
  names : ∀ c ∈ old.map Prod.fst, ∃ e, D (M.number c) = some e ∧ e.name = refer c
  domain : ∀ ⦃j e⦄, D j = some e → ∃ c ∈ old.map Prod.fst, j = M.number c

theorem start (unoccupied : ∀ c, t.env.lookup (refer c) = none) :
    Prefix M refer [] ConstantTable.start t :=
  ⟨OrdinaryLibrary.initial M,ConstantTable.initial _ _,fun c _ => ⟨unoccupied c,rfl⟩,
    (fun _ h => nomatch h),fun _ _ h => nomatch h⟩

theorem Prefix.origin (world : Prefix M refer old D t) {e : Entry} (member : D i = some e) :
    ∃ c ∈ old.map Prod.fst, i = M.number c ∧ e.name = refer c := by
  obtain ⟨c,hit,rfl⟩ := world.domain member
  obtain ⟨_,stored,corresponds⟩ := world.names _ hit
  cases Option.some.inj (stored.symm.trans member)
  exact ⟨c,hit,rfl,corresponds⟩

theorem Prefix.apart (world : Prefix M refer old D t) (unique : Function.Injective refer) :
    ConstantTable.Apart D := by
  intro i j e f a b same
  obtain ⟨c,_,rfl,left⟩ := world.origin a
  obtain ⟨d,_,rfl,right⟩ := world.origin b
  exact congrArg M.number (unique (left.symm.trans (same.trans right)))

theorem Prefix.publish (world : Prefix M refer old D t) (unique : Function.Injective refer)
    (fresh : c ∉ old.map Prod.fst) (line : Spelling D (refer c) (code M S) ci) :
    Prefix M refer ((c,S)::old) (extend D (M.number c) (entry ci)) (t.append [ci]) := by
  obtain ⟨free,vacant⟩ := world.unused _ fresh
  refine ⟨?_,step world.reference (line.named.symm ▸ free) line,?_,?_,?_⟩
  · intro d s mem
    rcases List.mem_cons.mp mem with eq | prior
    · cases eq
      exact issued vacant line (FirstFamily.supported M S)
    · exact (world.supply d s prior).grow (keep vacant ci)
  · intro d h
    have ne : d ≠ c := fun eq => h (List.mem_cons.mpr (.inl eq))
    have unused : d ∉ old.map Prod.fst := fun mem => h (List.mem_cons_of_mem _ mem)
    obtain ⟨absent,empty⟩ := world.unused d unused
    refine ⟨(Spec.Env.lookup_extend_ne _ _ ?_).trans absent,?_⟩
    · rw [line.named]
      exact fun eq => ne (unique eq)
    · exact (ite_eq_right (fun eq => ne (M.injective eq.symm))).trans empty
  · intro d h
    rcases List.mem_cons.mp h with rfl | prior
    · exact ⟨_,here _ _ _,line.named⟩
    · obtain ⟨e,mem,named⟩ := world.names _ prior
      exact ⟨e,keep vacant ci mem,named⟩
  · intro j e h
    unfold ConstantTable.extend at h
    split at h
    · exact ⟨c,List.mem_cons_self,‹M.number c = j›.symm⟩
    · obtain ⟨d,mem,rfl⟩ := world.domain h
      exact ⟨d,List.mem_cons_of_mem _ mem,rfl⟩

end Publication
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
