module

public import Mettapedia.Languages.Lean.Spec.Versions.StringLibrary
public import Mettapedia.Languages.Lean.Spec.Versions.StringMajor
public import Mettapedia.Languages.Lean.Spec.Versions.ByteRights

/-!
# Direct string observations without a character encoder

These histories start with the empty signature and admit no assumptions.
A projection through three records can be typed even with all three
eta flags disabled. Conversely each projection permission is necessary
for the nested expression to be typed at all.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace Mettapedia.Languages.Lean.Spec.Revision.Text.Library

open Bytes

abbrev source := theory readers Shape.canonical

theorem admitted : verified readers Shape.canonical := by decide +kernel

theorem original : History policy source := history admitted

theorem no_encoder :
    source.env.lookup `String.ofList = none ∧ source.env.lookup `Char = none :=
  ⟨Option.isNone_iff_eq_none.mp (by decide +kernel), Option.isNone_iff_eq_none.mp (by decide +kernel)⟩

def bytesOf (s : String) := expand constructors (utf8 s)
def word (s : String) := mk (bytesOf s) proof

variable {Γ : List LocalDecl}

local notation "J" => Derives source 0 _root_.Lean.DefinitionSafety.safe Γ

theorem readiness : Bytes.Ready source.visible constructors := check_iff.mp (by decide +kernel)

theorem evidence_for_payload (s : String) : J proof proof (valid (bytesOf s)) :=
  Condition.prove (g := .applied `ByteArray.IsValidUTF8) (c := `True.intro)
    (by rfl) (readiness.typed_revised (utf8 s))

theorem spelled (s : String) : render source constructors s = some (word s) :=
  render_iff.mpr ⟨Shape.canonical, Shape.present_iff.mp (by decide +kernel), readiness,
    some proof, by rfl, rfl⟩

theorem data_read (s : String) : J (field (word s)) (bytesOf s) bytes :=
  direct (spelled s) (by decide +kernel)

theorem members (s : String) :
    J (dataField constructors (word s)) (elements (utf8 s)) list :=
  read_list (spelled s) (by decide +kernel) (by decide +kernel)

theorem actual (s : String) :
    Text.readField source constructors stringName 0 (.lit (.strVal s)) = some (utf8 s) :=
  Text.readField_iff.mpr ⟨s,rfl,rfl,rfl,by decide +kernel,available_iff.mp
    (Option.isSome_iff_exists.mpr ⟨_,spelled s⟩),rfl⟩

theorem proof_field (s : String) :
    Text.readField source constructors stringName 1 (.lit (.strVal s)) = none :=
  readField_none.mpr (.inr (.inl (by decide)))

theorem no_eta : source.allow Features.eta stringName = false ∧
    source.allow Features.eta `ByteArray = false ∧ source.allow Features.eta `Array = false := by
  decide +kernel

theorem no_restore (s : String) : canRestore source constructors s = false := by
  rw [canRestore,no_eta.1,Bool.and_false]

theorem no_expansion (s : String) : canExpand source constructors s = false := by
  rw [canExpand,no_restore,Bool.false_and]

/-- The wrapper has no proof field. The other cases change both names
or use a fixed proposition. Each example is an admitted declaration,
and the proof comes from its own constructor table. -/
theorem forms : [wrapper,renamed,fixed].all (fun d =>
    verified readers d && (render (theory readers d) constructors "").isSome) := by
  decide +kernel

theorem variant {d : Shape} (member : d ∈ [wrapper,renamed,fixed]) (s : String) :
    History policy (theory readers d) ∧ ∃ e, render (theory readers d) constructors s = some e ∧
      Derives (theory readers d) 0 .safe Γ e e typeOf := by
  obtain ⟨yes,present⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp forms d member)
  obtain ⟨e,good⟩ := Option.isSome_iff_exists.mp
    ((available_iff (s := s)).mpr (available_iff.mp present))
  exact ⟨history yes,e,good,typed good⟩

def omitted : List Permissions :=
  [{readers with text := noProjection}, {readers with bytes := noProjection},
    {readers with array := noProjection}]

theorem missing_projection : omitted.all (fun ps =>
    let t := theory ps Shape.canonical
    verified ps Shape.canonical && (render t constructors "").isSome &&
      arrays t constructors && !projections t constructors) := by
  decide +kernel

/-- On each omitted edge, the history and the literal representative
are admitted, while no comparison may contain this nested read. -/
theorem no_nested {ps : Permissions} (missing : ps ∈ omitted) (s : String) :
    History policy (theory ps Shape.canonical) ∧
    ∃ e, render (theory ps Shape.canonical) constructors s = some e ∧
      Derives (theory ps Shape.canonical) 0 .safe [] e e typeOf ∧
      ∀ y T, ¬ Derives (theory ps Shape.canonical) 0 .safe [] (dataField constructors e) y T := by
  have details := List.all_eq_true.mp missing_projection ps missing
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at details
  obtain ⟨⟨⟨yes,ready⟩,_⟩,absent⟩ := details
  obtain ⟨e,good⟩ := Option.isSome_iff_exists.mp
    ((available_iff (s := s)).mpr (available_iff.mp ready))
  exact ⟨history yes,e,good,typed good,fun _ _ h => Bool.false_ne_true
    (absent.symm.trans (required (history yes).valid.scoped (by intro A v m; cases m) h))⟩

def opaqueTest : List Core.Event :=
  prelude readers ++ [
    .constant (.opaqueInfo `ByteArray.IsValidUTF8 0 predType (.lam bytes truth) false),
    block (stringFamily Shape.canonical) readers.text]

abbrev opaqueTheory := Core.result Theory.empty opaqueTest

theorem opaque_admitted : History policy opaqueTheory :=
  (Core.from_empty (p := policy) (fuel := 48) (events := opaqueTest) (by decide +kernel)).1

theorem unavailable (s : String) : render opaqueTheory constructors s = none := by
  apply unavailable_iff.mpr
  rw [← available_iff (s := "")]
  decide +kernel

/-- The predicate is opaque. Failure of the constant-body test does
not bar an independently supplied proof at the required bytes. -/
theorem local_evidence :
    Observed opaqueTheory constructors [.cdecl (valid (bytesOf ""))] ""
      (mk (bytesOf "") (.bvar 0)) (bytesOf "") :=
  ((reads_iff (t := opaqueTheory)).mp (by decide +kernel)).realize
    (by decide +kernel) (.bvar .zeroC)

def emptyTest : List Core.Event :=
  let no : InductDecl := ⟨0,[],[⟨`Void,proposition,[],.zero,[],none⟩]⟩
  let d : Shape := ⟨`String.checked,some (.fixed `Void)⟩
  prelude readers ++ [block no Controls.propOnly, block (stringFamily d) readers.text]

theorem missing_constructor :
    Core.replay policy 48 Theory.empty [] emptyTest = true ∧
    ((Condition.fixed `Void).witness (Core.result Theory.empty emptyTest).visible).isSome = false ∧
    (render (Core.result Theory.empty emptyTest) constructors "").isSome = false := by
  decide +kernel

end Mettapedia.Languages.Lean.Spec.Revision.Text.Library
