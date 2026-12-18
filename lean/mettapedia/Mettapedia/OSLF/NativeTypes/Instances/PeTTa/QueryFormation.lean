module

public import Mettapedia.OSLF.MeTTaIL.StructuredQueries
public import Mettapedia.Languages.MeTTa.PeTTa.ConfigurationLanguageDef

/-!
# The data returned by PeTTa queries

Every field of a service response either comes from the request or is
assembled from encoded data. The argument applies to programs with any
equations and any state. In particular it covers the list tails that
occur inside an expression pattern.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.Instances.PeTTa

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open StructuredQueries (Clean Closed)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.MeTTa.PeTTa.ConfigurationLanguageDef
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.OSLFCore.Bridge.GroundData

mutual
theorem encoded_metadata (a : Atom) : (encode a).hasCanonicalBinderMetadata := by
  cases a with
  | symbol | var => rw [encode]; rfl
  | grounded v =>
    cases v <;> try (rw [encode]; rfl)
    rename_i b
    cases b <;> rw [encode] <;> rfl
  | expression vs =>
    rw [encode]
    simpa only [Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList,
      Bool.and_true] using encoded_list_metadata vs
termination_by sizeOf a

theorem encoded_list_metadata (vs : List Atom) : Pattern.hasCanonicalBinderMetadataList (encodeList vs) := by
  cases vs with
  | nil => rw [encodeList]; rfl
  | cons v vs =>
    rw [encodeList]
    exact Bool.and_eq_true_iff.mpr ⟨encoded_metadata v,encoded_list_metadata vs⟩
termination_by sizeOf vs
end

private def Produces (answer : Option (List Pattern)) : Prop :=
  ∀ tuple, answer = some tuple → Clean tuple

private theorem follows {α : Type} {value : Option α} {f : α → Option (List Pattern)}
    (ok : ∀ a, Produces (f a)) : Produces (value >>= f) := by
  cases value with
  | none => exact fun _ h => by cases h
  | some a => exact ok a

private theorem done {vs : List Pattern} (stable : Clean vs) : Produces (some vs) :=
  fun _ h => Option.some.inj h ▸ stable

private theorem empty : Produces none := fun _ h => by cases h

private theorem emitted {answer : Option (List Pattern)} (ok : Produces answer) :
    ∀ tuple ∈ results answer, Clean tuple := by
  intro tuple m
  exact ok tuple (Option.mem_toList.mp m)

private theorem queryRows (name : String) (args : List Pattern) (h : Clean args) :
    ∀ t ∈ queryRelationRows name args, Clean t := by
  unfold queryRelationRows
  split
  all_goals try exact fun _ impossible => by cases impossible
  all_goals
    simp [Clean] at h
    apply emitted
    repeat (apply follows; intro a)
    apply done
    simp [Clean, encodedControls,encodedList,encoded,encoded_metadata, *]

set_option maxHeartbeats 1000000 in
theorem services (program : SpaceSemantics.Program) : Closed (relationEnv program) := by
  intro name args clean
  change ∀ t ∈ relationRows program name args, Clean t
  unfold relationRows
  split
  all_goals try exact queryRows _ _ clean
  all_goals
    simp [Clean] at clean
    apply emitted
    repeat' first | (apply follows; intro a) | split
    all_goals
      first
      | exact empty
      | apply done
        simp [Clean,encodedControls,encodedList,encoded,encoded_metadata,Pattern.hasCanonicalBinderMetadata,
          encoded_list_metadata, *]

theorem localReading (program : SpaceSemantics.Program) (config : Eval.Configuration) (names : List String) :
    LocalReading (relationEnv program) language (ConfigurationEncoding.encode config names) :=
  StructuredQueries.reading (by decide +kernel) (services program) (encoded_metadata _)

#print axioms localReading

end Mettapedia.OSLF.NativeTypes.Instances.PeTTa
