module

public import Mettapedia.Languages.MeTTa.HE.RawBindingSupport
public import Mettapedia.Languages.MeTTa.HE.RawBindingEditRenaming
public import Mettapedia.Languages.MeTTa.HE.EquationFreshening
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeFreshReadEquivalence
import all Mettapedia.Languages.MeTTa.HE.RawBindingScopeExit

/-!
# Name support commutes with the raw comparison action

The same coordinate change acts on the selected request and the whole
ordered reply, including representatives and variables in payloads.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawBindingReconciliation

open Spec.Eval.Entry (Value)
open RawBindingScopeExit (Class Frame renameFrame)
open RawBindingNarrowing (payloadNames)
open EquationFreshening (atomOccurs_iff_mem_atomVariables)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply (variables_rename)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeFreshReadEquivalence (atom_rename_presentation)
open RawBindingScopeExit (substitute_congr_at_occurrences)

theorem termSupport_renamed (p : Equiv.Perm String) (value : Value) :
    termSupport (value.rename p) = (termSupport value).map p := by
  simp only [termSupport, Value.rename_erase, ← atom_rename_presentation, variables_rename]

private theorem payloadNames_renamed (p : Equiv.Perm String) (group : Class) :
    payloadNames (group.rename p) = (payloadNames group).map p := by
  cases saved : group.payload with
  | none => simp [Class.rename, payloadNames, saved]
  | some value =>
    simpa only [Class.rename, payloadNames, saved, Option.map_some, Option.elim_some, Function.comp_apply,
      termSupport] using termSupport_renamed p value

theorem classSupport_renamed (p : Equiv.Perm String) (group : Class) :
    classSupport (group.rename p) = (classSupport group).map p := by
  change group.members.map p ++ p group.representative :: payloadNames (group.rename p) =
    (group.members ++ group.representative :: payloadNames group).map p
  simp only [payloadNames_renamed, List.map_append, List.map_cons]

theorem frameSupport_renamed (p : Equiv.Perm String) (frame : Frame) :
    frameSupport (renameFrame p frame) = (frameSupport frame).map p := by
  simp only [frameSupport, renameFrame, List.flatMap_map, List.map_flatMap, classSupport_renamed]

theorem wordSupport_renamed (p : Equiv.Perm String) (word : List Frame) :
    wordSupport (renameWord p word) = (wordSupport word).map p := by
  simp only [wordSupport, renameWord, List.flatMap_map, List.map_flatMap, frameSupport_renamed]

private theorem termsSupport_renamed (p : Equiv.Perm String) (terms : List Value) :
    (terms.map (Value.rename p)).flatMap termSupport = (terms.flatMap termSupport).map p := by
  simp only [List.flatMap_map, List.map_flatMap, termSupport_renamed]

theorem replySupport_renamed (p : Equiv.Perm String) (reply : Reply) :
    replySupport (renameReply p reply) = (replySupport reply).map p := by
  cases reply <;> simp only [renameReply, replySupport, Option.map_none, Option.map_some,
    Option.elim_none, Option.elim_some, List.map_nil, wordSupport_renamed]

theorem Edit.support_renamed (p : Equiv.Perm String) (edit : Edit) :
    (edit.rename p).support = edit.support.map p := by
  cases edit <;> simp only [Edit.rename, Edit.support, termSupport_renamed, List.map_cons, List.map_nil]

theorem Request.support_renamed (p : Equiv.Perm String) (request : Request) :
    (request.rename p).support = request.support.map p := by
  cases request <;> simp only [Request.rename, Request.support, termSupport_renamed,
    termsSupport_renamed, frameSupport_renamed, wordSupport_renamed, Edit.support_renamed, List.map_append]

def renameRead (p : Equiv.Perm String) (event : Request × Reply) : Request × Reply :=
  (event.1.rename p,renameReply p event.2)

theorem readSupport_renamed (p : Equiv.Perm String) (event : Request × Reply) :
    readSupport (renameRead p event) = (readSupport event).map p := by
  simp only [readSupport, renameRead, Request.support_renamed, replySupport_renamed, List.map_append]

section Agreement

variable {p q : Equiv.Perm String} {live : List String}

theorem term_rename_agrees (term : Value) (covered : termSupport term ⊆ live)
    (agrees : ∀ name ∈ live, p name = q name) : term.rename p = term.rename q := by
  unfold Value.rename
  apply substitute_congr_at_occurrences
  intro name occurs
  exact congrArg Value.var (agrees name (covered (atomOccurs_iff_mem_atomVariables.mp occurs)))

private theorem map_rename_agrees {A B : Type} (names : A → List String) (first second : A → B)
    (word : List A) (covered : word.flatMap names ⊆ live)
    (localAgreement : ∀ value, names value ⊆ live → first value = second value) :
    word.map first = word.map second := by
  apply List.map_congr_left
  intro value present
  exact localAgreement value (fun _ member => covered (List.mem_flatMap.mpr ⟨value,present,member⟩))

theorem class_rename_agrees (group : Class) (covered : classSupport group ⊆ live)
    (agrees : ∀ name ∈ live, p name = q name) : group.rename p = group.rename q := by
  have members : group.members.map p = group.members.map q :=
    List.map_congr_left fun name member => agrees name (covered (List.mem_append_left _ member))
  have representative : p group.representative = q group.representative :=
    agrees _ (covered (List.mem_append_right _ List.mem_cons_self))
  have payload : group.payload.map (Value.rename p) = group.payload.map (Value.rename q) := by
    cases saved : group.payload with
    | none => rfl
    | some term =>
      apply congrArg some
      apply term_rename_agrees term _ agrees
      intro name present
      have inside : name ∈ payloadNames group := by
        simpa only [payloadNames, saved, Option.elim_some, Function.comp_apply, termSupport] using present
      exact covered (List.mem_append_right _ (List.mem_cons_of_mem _ inside))
  simp only [Class.rename, members, representative, payload]

theorem frame_rename_agrees (frame : Frame) (covered : frameSupport frame ⊆ live)
    (agrees : ∀ name ∈ live, p name = q name) : renameFrame p frame = renameFrame q frame :=
  map_rename_agrees classSupport _ _ frame covered (fun group support => class_rename_agrees group support agrees)

theorem word_rename_agrees (word : List Frame) (covered : wordSupport word ⊆ live)
    (agrees : ∀ name ∈ live, p name = q name) : renameWord p word = renameWord q word :=
  map_rename_agrees frameSupport _ _ word covered (fun frame support => frame_rename_agrees frame support agrees)

theorem reply_rename_agrees (reply : Reply) (covered : replySupport reply ⊆ live)
    (agrees : ∀ name ∈ live, p name = q name) : renameReply p reply = renameReply q reply := by
  cases reply with
  | none => rfl
  | some word => exact congrArg some (word_rename_agrees word covered agrees)

theorem Edit.rename_agrees (edit : Edit) (covered : edit.support ⊆ live)
    (agrees : ∀ name ∈ live, p name = q name) : edit.rename p = edit.rename q := by
  cases edit with
  | binding name value =>
    exact congrArg₂ Edit.binding (agrees name (covered List.mem_cons_self))
      (term_rename_agrees value (fun _ member => covered (List.mem_cons_of_mem _ member)) agrees)
  | equality first second =>
    exact congrArg₂ Edit.equality (agrees first (covered List.mem_cons_self))
      (agrees second (covered (List.mem_cons_of_mem _ List.mem_cons_self)))

theorem Request.rename_agrees (request : Request) (covered : request.support ⊆ live)
    (agrees : ∀ name ∈ live, p name = q name) : request.rename p = request.rename q := by
  cases request with
  | atoms first second =>
    exact congrArg₂ Request.atoms
      (term_rename_agrees first (fun _ member => covered (List.mem_append_left _ member)) agrees)
      (term_rename_agrees second (fun _ member => covered (List.mem_append_right _ member)) agrees)
  | lists first second seeds =>
    have l : first.map (Value.rename p) = first.map (Value.rename q) :=
      map_rename_agrees termSupport _ _ first
        (fun _ member => covered (List.mem_append_left _ (List.mem_append_left _ member)))
        (fun term support => term_rename_agrees term support agrees)
    have r : second.map (Value.rename p) = second.map (Value.rename q) :=
      map_rename_agrees termSupport _ _ second
        (fun _ member => covered (List.mem_append_left _ (List.mem_append_right _ member)))
        (fun term support => term_rename_agrees term support agrees)
    have s := word_rename_agrees seeds
      (fun _ member => covered (List.mem_append_right _ member)) agrees
    simp only [Request.rename, l, r, s]
  | merge first second =>
    exact congrArg₂ Request.merge
      (frame_rename_agrees first (fun _ member => covered (List.mem_append_left _ member)) agrees)
      (frame_rename_agrees second (fun _ member => covered (List.mem_append_right _ member)) agrees)
  | edit frame edit =>
    exact congrArg₂ Request.edit
      (frame_rename_agrees frame (fun _ member => covered (List.mem_append_left _ member)) agrees)
      (edit.rename_agrees (fun _ member => covered (List.mem_append_right _ member)) agrees)

theorem read_rename_agrees (event : Request × Reply) (covered : readSupport event ⊆ live)
    (agrees : ∀ name ∈ live, p name = q name) : renameRead p event = renameRead q event :=
  congrArg₂ Prod.mk
    (event.1.rename_agrees (fun _ member => covered (List.mem_append_left _ member)) agrees)
    (reply_rename_agrees event.2 (fun _ member => covered (List.mem_append_right _ member)) agrees)

theorem trace_rename_agrees (reads : List (Request × Reply)) (covered : reads.flatMap readSupport ⊆ live)
    (agrees : ∀ name ∈ live, p name = q name) : reads.map (renameRead p) = reads.map (renameRead q) :=
  map_rename_agrees readSupport _ _ reads covered (fun event support => read_rename_agrees event support agrees)

end Agreement

#print axioms readSupport_renamed
#print axioms frame_rename_agrees
#print axioms trace_rename_agrees

end Mettapedia.Languages.MeTTa.HE.RawBindingReconciliation
