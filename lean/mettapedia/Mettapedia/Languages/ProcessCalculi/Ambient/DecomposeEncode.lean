module

public import Mettapedia.Languages.ProcessCalculi.Ambient.DecodingEncode
public import Mettapedia.Languages.ProcessCalculi.Ambient.Plain
public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.FormComputable

/-!
# The located block of a process reads back as the process

The block of an ambient process's located form (`decompose`, read off the located form with no normalizing), read back
at the process's location, is the process with its free variables renamed as the located form renames them, and is
well-located there (`decompose_encode_sorted`, in a context of names and capabilities; `decompose_encode`, in one of
names). Its components are object patterns, with no opened marker and no replication.

The proof follows the process, as for the canonical block (`decode_encode_sorted`): inaction is the empty block; a
restriction closes its body's block; an ambient closes its marker beside its content's block; a bag joins its members'
blocks side by side. A capability, a prefix by a capability term and an input are one component each, their
continuation or body kept as located: the component reads its continuation or body back through that pattern's own
block (`encodeFacts_capability_decompose`, `encodeFacts_cap_decompose`, `encodeFacts_input_decompose`). An output is
one component.

The process has no replication. The located form of a replication is one component holding its argument's located form,
and that component is placed where the first component of its argument's block placed outside the argument is: the
located form of `!0` is `LRep[LZero]`, whose argument's block has no component, so it is placed nowhere and is not
well-located.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.Ambient.Decoding

open Mettapedia.Languages.ProcessCalculi.Ambient.Comm (ambientCoreCalc commTerms capRule capType)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (liftIndex)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (Prenex ProcEquiv rename decompose decomposeList
  decompose_unit decompose_restrict decompose_bag par_nil labels mem_labelsList isObject_decompose size rename_typed
  rename_apply rename_lambda rename_collection)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks.FormCodes (decomposeList_eq_foldr)
open Mettapedia.GSLT.LanguageDef.BagNormalForm (elementsHaveType_iff isObjectPatternList_iff)
open Mettapedia.Languages.ProcessCalculi.Ambient.Full (ambientBlock terms prefixRule prefix_fill acap_fill input_fill)
open Mettapedia.Languages.ProcessCalculi.Ambient.Located (locatedCalc locatedBlock)
open Mettapedia.Languages.ProcessCalculi.Ambient.Encoding (NameContext LocatedFrame nameType procType encode
  encode_zero encode_nu encode_amb encode_in encode_out encode_open encode_cap encode_inName encode_inCap
  encode_outName encode_outCap encode_bag encode_typed_frame encode_object capability_typed lcap_typed linput_typed
  rename_name_sorted rename_cap_typed name_cases_ambient)

variable {free : FreeTypeContext}

/-! ## Blocks of located patterns -/

/-- Inaction is the empty block. -/
theorem decompose_located_zero : decompose locatedBlock (.apply "LZero" []) = Prenex.nil :=
  decompose_unit locatedBlock

/-- A restriction's block is its body's block, closed. -/
theorem decompose_located_restrict (binder : Option String) (body : Pattern) :
    decompose locatedBlock (.apply "LNu" [.lambda binder body]) = (decompose locatedBlock body).close :=
  decompose_restrict locatedBlock binder body

/-- **A constructor applied to two arguments or more is its own block.** -/
theorem decompose_long (block : Mettapedia.GSLT.LanguageDef.RestrictionBlocks.Block) (label : String)
    (first second : Pattern) (rest : List Pattern) :
    decompose block (.apply label (first :: second :: rest)) =
      Prenex.atom (.apply label (first :: second :: rest)) := by
  simp [decompose]

/-! ## Plain located patterns -/

/-- An abstraction over a plain body is plain. -/
theorem Plain.lambda {binder : Option String} {body : Pattern} (plain : Plain body) : Plain (.lambda binder body) :=
  ⟨fun inside => plain.1 (by rwa [labels] at inside), fun inside => plain.2 (by rwa [labels] at inside)⟩

/-- A collection of plain members is plain. -/
theorem Plain.collection {kind : CollType} {elements : List Pattern} {rest : Option String}
    (plain : ∀ element ∈ elements, Plain element) : Plain (.collection kind elements rest) := by
  refine ⟨fun inside => ?_, fun inside => ?_⟩
  · rw [labels, mem_labelsList] at inside
    obtain ⟨element, member, inElement⟩ := inside
    exact (plain element member).1 inElement
  · rw [labels, mem_labelsList] at inside
    obtain ⟨element, member, inElement⟩ := inside
    exact (plain element member).2 inElement

/-- A bound variable is plain. -/
theorem plain_bvar (index : Nat) : Plain (.bvar index) := ⟨by simp [labels], by simp [labels]⟩

/-- A free variable is plain. -/
theorem plain_fvar (name : String) : Plain (.fvar name) := ⟨by simp [labels], by simp [labels]⟩

/-- **A variable is plain.** -/
theorem plain_of_isVariable {pattern : Pattern} (isVar : isVariable pattern = true) : Plain pattern := by
  cases pattern with
  | bvar index => exact plain_bvar index
  | fvar name => exact plain_fvar name
  | _ => simp [isVariable] at isVar

/-- A constructor application is plain when it is neither an opened marker nor a replication and its arguments are
plain. -/
theorem plain_apply_iff {label : String} {arguments : List Pattern} :
    Plain (.apply label arguments) ↔
      label ≠ "LOpened" ∧ label ≠ "LRep" ∧ ∀ argument ∈ arguments, Plain argument := by
  refine ⟨fun plain => ⟨?_, ?_, Plain.argument plain⟩,
    fun ⟨notOpened, notRep, plain⟩ => Plain.apply notOpened notRep plain⟩
  · rintro rfl; exact not_plain_opened arguments plain
  · rintro rfl; exact not_plain_rep arguments plain

/-- An abstraction is plain when its body is. -/
theorem plain_lambda_iff {binder : Option String} {body : Pattern} : Plain (.lambda binder body) ↔ Plain body :=
  ⟨Plain.body, Plain.lambda⟩

/-- A collection is plain when its members are. -/
theorem plain_collection_iff {kind : CollType} {elements : List Pattern} {rest : Option String} :
    Plain (.collection kind elements rest) ↔ ∀ element ∈ elements, Plain element :=
  ⟨Plain.element, Plain.collection⟩

/-- **A message is plain.** -/
theorem plain_of_isMessage : ∀ {message : Pattern}, isMessage message = true → Plain message
  | .bvar _, _ => plain_of_isVariable rfl
  | .fvar _, _ => plain_of_isVariable rfl
  | .apply label [], isMsg => by
      simp only [isMessage, beq_iff_eq] at isMsg
      subst isMsg
      exact Plain.apply (by decide) (by decide) (by simp)
  | .apply label [name], isMsg => by
      simp only [isMessage, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, List.not_mem_nil,
        or_false] at isMsg
      obtain ⟨listed, nameVar⟩ := isMsg
      refine Plain.apply ?_ ?_ (by simpa using plain_of_isVariable nameVar) <;>
        rcases listed with rfl | rfl | rfl <;> decide
  | .apply label [first, second], isMsg => by
      simp only [isMessage, Bool.and_eq_true, beq_iff_eq] at isMsg
      obtain ⟨⟨rfl, firstMsg⟩, secondMsg⟩ := isMsg
      exact Plain.apply (by decide) (by decide)
        (by simp [plain_of_isMessage firstMsg, plain_of_isMessage secondMsg])
  | .apply _ (_ :: _ :: _ :: _), isMsg => by simp [isMessage] at isMsg
  | .lambda _ _, isMsg => by simp [isMessage] at isMsg
  | .multiLambda _ _ _, isMsg => by simp [isMessage] at isMsg
  | .subst _ _, isMsg => by simp [isMessage] at isMsg
  | .collection _ _ _, isMsg => by simp [isMessage] at isMsg

/-- An argument of a pattern without replication has none. -/
theorem notRep_argument {label : String} {arguments : List Pattern}
    (notRep : "ARep" ∉ labels (.apply label arguments)) {argument : Pattern} (member : argument ∈ arguments) :
    "ARep" ∉ labels argument :=
  fun inside => notRep (by rw [labels, List.mem_cons, mem_labelsList]; exact .inr ⟨argument, member, inside⟩)

/-- A member of a collection without replication has none. -/
theorem notRep_element {kind : CollType} {elements : List Pattern} {rest : Option String}
    (notRep : "ARep" ∉ labels (.collection kind elements rest)) {element : Pattern} (member : element ∈ elements) :
    "ARep" ∉ labels element :=
  fun inside => notRep (by rw [labels, mem_labelsList]; exact ⟨element, member, inside⟩)

/-! ## One located component -/

private theorem insideLoc_zero_location {isLoc : Pattern → Prop} {components : List Pattern} {pattern : Pattern}
    (inside : insideLoc isLoc 0 components pattern) : isLoc pattern := by
  cases pattern with
  | bvar _ | fvar _ => simpa [insideLoc] using inside
  | _ => simp [insideLoc] at inside

/-- A block of one component placed at `here`, read back at `here`, is the component read. -/
private theorem decodeForm_placedAtom (step here : Nat) {component : Pattern}
    (placed : placeAt component = some (.bvar here)) :
    Prenex.toPattern ambientBlock (decodeForm (step + 3) (.bvar here) (Prenex.atom component)) =
      readComponent (step + 1) (.bvar here) component [] := by
  have placedHere : placedAt (.bvar here) component = true := by simp [placedAt, placed]
  have lifted : liftBVars 0 0 (Pattern.bvar here) = .bvar here := by simp [liftBVars]
  simp only [decodeForm, Prenex.atom, readPlaced_succ, lifted, List.filter_cons, placedHere,
    Bool.not_true, Bool.false_eq_true, ite_true, ite_false, List.filter_nil, List.map_cons,
    List.map_nil, Prenex.toPattern, Prenex.restricts, Prenex.body]

/-- What a block of one component placed at `here` keeps, from what the component keeps: no marker and no
replication, a name and a message apart from the locations, continuations and bodies well-located at their places. -/
private theorem encodeFacts_placedAtom {isLoc : Pattern → Prop} {here : Nat} {bound : List TypeExpr}
    {component reading : Pattern} (least : Nat)
    (hereLoc : isLoc (.bvar here))
    (kind : ComponentKind 0 component)
    (placed : placeAt component = some (.bvar here))
    (typed : HasType locatedCalc free bound component procType)
    (notRep : ∀ argument, component ≠ .apply "LRep" [argument])
    (notChild : ∀ child : Nat, childOf component ≠ some (.bvar child))
    (hName : ∀ found, nameOf component = some found →
      isVariable found = true ∧ ¬ insideLoc isLoc 0 [component] found)
    (hCap : ∀ label' at' name' continuation, component = .apply label' [at', name', continuation] →
      label' ∈ capabilities →
        WellLocated (insideLoc isLoc 0 [component]) at' (decompose locatedBlock continuation))
    (hMsg : ∀ message, messageOf component = some message →
      isMessage message = true ∧ ∀ name ∈ messageVariables message, ¬ insideLoc isLoc 0 [component] name)
    (hLCap : ∀ at' message continuation, component = .apply "LCap" [at', message, continuation] →
      WellLocated (insideLoc isLoc 0 [component]) at' (decompose locatedBlock continuation))
    (hInput : ∀ label' at' binder body, component = .apply label' [at', .lambda binder body] →
      label' ∈ inputs →
        WellLocated (underName (insideLoc isLoc 0 [component])) (liftBVars 0 1 at')
          (decompose locatedBlock body))
    (hRead : ∀ step, least ≤ step →
      ProcEquiv ambientCoreCalc ambientBlock free bound
        (readComponent (step + 1) (.bvar here) component []) reading) :
    EncodeFacts free isLoc here bound (Prenex.atom component) reading := by
  refine ⟨.intro hereLoc ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨id, ?_⟩ ?_ ?_ ?_, ?_, least + 3, fun fuel enough => ?_⟩
  · intro _ h; rw [List.mem_singleton.mp h]; exact kind
  · intro _ h at' hp; rw [List.mem_singleton.mp h, placed, Option.some.injEq] at hp
    exact .inl (by rw [← hp]; simp [liftBVars])
  · intro _; exact (List.length_filter_le _ _).trans (by simp)
  · intro _ h found hn; rw [List.mem_singleton.mp h] at hn; exact hName found hn
  · intro _ h l a n c hc hl; rw [List.mem_singleton.mp h] at hc; exact hCap l a n c hc hl
  · intro _ h arg _ hr; rw [List.mem_singleton.mp h] at hr; exact absurd hr (notRep arg)
  · intro _ h arg hr; rw [List.mem_singleton.mp h] at hr; exact absurd hr (notRep arg)
  · intro _ h _ child _ _ _ hc; rw [List.mem_singleton.mp h] at hc; exact absurd hc (notChild child)
  · intro _ h msg hm; rw [List.mem_singleton.mp h] at hm; exact hMsg msg hm
  · intro _ h a m c hc; rw [List.mem_singleton.mp h] at hc; exact hLCap a m c hc
  · intro _ h l a b body hi hl; rw [List.mem_singleton.mp h] at hi; exact hInput l a b body hi hl
  · intro _ h; simp only [Prenex.atom, List.mem_singleton] at h; subst h; simpa [Prenex.atom] using typed
  · obtain ⟨step, rfl⟩ : ∃ step, fuel = step + 3 := ⟨fuel - 3, by omega⟩
    rw [decodeForm_placedAtom step here placed]
    exact hRead step (by omega)

/-- **A capability's located form is one component, its continuation kept as located**, which reads back, its
continuation read through the continuation's block at its place, as the capability on the continuation's reading. -/
theorem encodeFacts_capability_decompose {isLoc : Pattern → Prop} {here : Nat} {bound : List TypeExpr}
    {label : String} (listed : label ∈ capabilities) {name continuation reading : Pattern}
    (locVariables : LocVariables isLoc) (hereLoc : isLoc (.bvar here)) (hereTyped : bound[here]? = some nameType)
    (nameVar : isVariable name = true) (nameApart : ¬ isLoc name)
    (nameTyped : HasType locatedCalc free bound name nameType)
    (continuationTyped : HasType locatedCalc free bound continuation procType)
    (facts : EncodeFacts free isLoc here bound (decompose locatedBlock continuation) reading) :
    EncodeFacts free isLoc here bound (Prenex.atom (.apply label [.bvar here, name, continuation]))
      (.apply (ambientCapability label) [name, reading]) := by
  obtain ⟨innerWell, -, least, reads⟩ := facts
  have notMarker := not_marker_of_capability listed
  have notCap : label ≠ "LCap" := by rintro rfl; simp at listed
  refine encodeFacts_placedAtom least hereLoc (.capability listed) (placeAt_capability listed _ _ _)
    (capability_typed listed (.bvar hereTyped) nameTyped continuationTyped)
    (fun _ h => by simp at h)
    (fun _ h => by simp [childOf, notMarker] at h)
    (fun found hn => by
      simp only [nameOf, ite_eq_right notMarker, ite_eq_left listed, Option.some.injEq] at hn
      subst hn; exact ⟨nameVar, fun inside => nameApart (insideLoc_zero_location inside)⟩)
    (fun _ _ _ _ hc _ => by
      simp only [Pattern.apply.injEq, List.cons.injEq, and_true] at hc
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
      exact innerWell.mono locVariables (fun _ => insideLoc_zero_location) (by simpa [insideLoc] using hereLoc))
    (fun _ hm => by simp [messageOf, notCap] at hm)
    (fun _ _ _ hc => by simp only [Pattern.apply.injEq] at hc; exact absurd hc.1 notCap)
    (fun _ _ _ _ hi _ => by simp at hi)
    (fun step enough => by
      simp only [readComponent, ite_eq_right notMarker, ite_eq_left listed, ite_eq_left nameVar]
      exact prefix_fill (ambientCapability_mem listed) (variable_typed nameTyped nameVar) (reads step enough))

/-- **A prefix by a capability term's located form is one component, its continuation kept as located**, which reads
back, its continuation read through the continuation's block at its place, as the prefix on the continuation's
reading. -/
theorem encodeFacts_cap_decompose {isLoc : Pattern → Prop} {here : Nat} {bound : List TypeExpr}
    {message continuation reading : Pattern} (locVariables : LocVariables isLoc) (hereLoc : isLoc (.bvar here))
    (hereTyped : bound[here]? = some nameType) (messageIs : isMessage message = true)
    (messageApart : ∀ name ∈ messageVariables message, ¬ isLoc name)
    (messageTyped : HasType locatedCalc free bound message capType)
    (continuationTyped : HasType locatedCalc free bound continuation procType)
    (facts : EncodeFacts free isLoc here bound (decompose locatedBlock continuation) reading) :
    EncodeFacts free isLoc here bound (Prenex.atom (.apply "LCap" [.bvar here, message, continuation]))
      (.apply "ACap" [message, reading]) := by
  obtain ⟨innerWell, -, least, reads⟩ := facts
  refine encodeFacts_placedAtom least hereLoc .cap (placeAt_cap _ _ _)
    (lcap_typed (.bvar hereTyped) messageTyped continuationTyped)
    (fun _ h => by simp at h)
    (fun _ h => by simp [childOf, markers] at h)
    (fun _ hn => by simp [nameOf, markers, capabilities] at hn)
    (fun _ _ _ _ hc hl => by
      simp only [Pattern.apply.injEq] at hc; obtain ⟨rfl, -⟩ := hc; simp [capabilities] at hl)
    (fun msg hm => by
      simp only [messageOf, ite_true, Option.some.injEq] at hm
      subst hm; exact ⟨messageIs, fun n hn inside => messageApart n hn (insideLoc_zero_location inside)⟩)
    (fun _ _ _ hc => by
      simp only [Pattern.apply.injEq, List.cons.injEq, and_true, true_and] at hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      exact innerWell.mono locVariables (fun _ => insideLoc_zero_location) (by simpa [insideLoc] using hereLoc))
    (fun _ _ _ _ hi _ => by simp at hi)
    (fun step enough => by
      rw [readComponent_cap, ite_eq_left messageIs]
      simp only [decodeAt]
      exact acap_fill (message_typed messageTyped messageIs) (reads step enough))

/-- **An input's located form is one component, its body kept as located**, which reads back, its body read through the
body's block at its place under the binder, as the input over the body's reading. -/
theorem encodeFacts_input_decompose {isLoc : Pattern → Prop} {here : Nat} {bound : List TypeExpr}
    {label sort : String} (listed : (label, sort) ∈ [("LInName", "Name"), ("LInCap", "Cap")])
    {binder : Option String} {body reading : Pattern} (hereLoc : isLoc (.bvar here))
    (hereTyped : bound[here]? = some nameType)
    (bodyTyped : HasType locatedCalc free (.base sort :: bound) body procType)
    (facts : EncodeFacts free (underName isLoc) (here + 1) (.base sort :: bound) (decompose locatedBlock body)
      reading) :
    EncodeFacts free isLoc here bound (Prenex.atom (.apply label [.bvar here, .lambda binder body]))
      (.apply (ambientInput label) [.lambda binder reading]) := by
  obtain ⟨innerWell, -, least, reads⟩ := facts
  have isInput : label ∈ inputs := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
    rcases listed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have componentTyped : HasType locatedCalc free bound (.apply label [.bvar here, .lambda binder body]) procType :=
    linput_typed (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed ⊢
      rcases listed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) (.bvar hereTyped) bodyTyped
  have liftedHere : liftBVars 0 1 (Pattern.bvar here) = .bvar (here + 1) := by simp [liftBVars]
  refine encodeFacts_placedAtom least hereLoc (.input isInput) (placeAt_input isInput _ _) componentTyped
    (fun _ h => by simp at h)
    (fun _ h => by simp [childOf] at h)
    (fun _ hn => by simp [nameOf] at hn)
    (fun _ _ _ _ hc _ => by simp at hc)
    (fun _ hm => by simp [messageOf, not_output_of_input isInput] at hm)
    (fun _ _ _ hc => by simp at hc)
    (fun _ _ _ _ hi _ => by
      simp only [Pattern.apply.injEq, List.cons.injEq, Pattern.lambda.injEq, and_true] at hi
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hi
      rw [liftedHere]
      exact innerWell.mono (underName_locVariables _) (underName_mono (fun _ => insideLoc_zero_location))
        (by simpa [underName, insideLoc] using hereLoc))
    (fun step enough => by
      rw [readComponent_input isInput]
      simp only [decodeAt]
      rw [liftedHere]
      exact input_fill (ambientInput_listed listed) (reads step enough) binder)

/-! ## The located block reads back as the process -/

/-- The induction: the block of the located form keeps what a block keeps, and the located form is plain. -/
private theorem decompose_encode_within (names : NameContext free) :
    ∀ (fuel : Nat) {bound bound' : List TypeExpr} {relabel : Nat → Nat} {here : Nat} {isLoc : Pattern → Prop}
      {process : Pattern}, size process < fuel → LocatedFrame bound bound' relabel →
      (∀ type ∈ bound', type = nameType ∨ type = capType) → bound'[here]? = some nameType →
      LocVariables isLoc → isLoc (.bvar here) → (∀ index < bound.length, ¬ isLoc (.bvar (relabel index))) →
      (∀ name, ¬ isLoc (.fvar name)) →
      HasType ambientCoreCalc free bound process procType → isObjectPattern process = true →
      "ARep" ∉ labels process →
      EncodeFacts free isLoc here bound' (decompose locatedBlock (encode relabel (.bvar here) process))
        (rename relabel process) ∧ Plain (encode relabel (.bvar here) process)
  | 0, _, _, _, _, _, _, small, _, _, _, _, _, _, _, _, _, _ => absurd small (Nat.not_lt_zero _)
  | fuel + 1, bound, bound', relabel, here, isLoc, process, small, frame, sorted', hereTyped, locVariables, hereLoc,
      namesApart, fvarsApart, typed, object, notRep => by
      have hereLocated : HasType locatedCalc free bound' (.bvar here) nameType := .bvar hereTyped
      have liftedApart : ∀ sort : TypeExpr, ∀ index < (sort :: bound).length,
          ¬ underName isLoc (.bvar (liftIndex 1 relabel index)) := by
        intro sort index below
        cases index with
        | zero => simp [liftIndex, underName]
        | succ index =>
            simp only [liftIndex, show ¬ index + 1 < 1 by omega, ite_false, Nat.add_sub_cancel, underName]
            exact namesApart index (by simpa using below)
      have sortedCons : ∀ sort : TypeExpr, sort = nameType ∨ sort = capType →
          ∀ type ∈ sort :: bound', type = nameType ∨ type = capType := by
        intro sort sortIs type member
        rcases List.mem_cons.mp member with rfl | inside
        · exact sortIs
        · exact sorted' type inside
      cases process with
      | bvar index =>
          cases typed with
          | bvar found =>
              rcases frame.sorted _ (List.mem_of_getElem? found) with same | same <;> exact absurd same (by decide)
      | fvar name =>
          cases typed with
          | fvar found => exact absurd (names.free _ _ found) (by decide)
      | lambda _ _ => cases typed
      | multiLambda _ _ _ => cases typed
      | subst _ _ => simp [isObjectPattern] at object
      | collection kind elements rest =>
          rcases hasType_collection_inversion typed with ⟨_, typeIs, _⟩ |
            ⟨rule, parameterName, elementType, member, shape, typeIs, elementsTyped⟩
          · cases typeIs
          · simp only [ambientCoreCalc, terms, commTerms, prefixRule, capRule, List.cons_append,
              List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
            rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl <;> simp [GrammarRule.bareParams] at shape
            obtain ⟨rfl, rfl, rfl⟩ := shape
            have tailNone : rest = none := by
              simpa [isObjectPattern] using (Bool.and_eq_true _ _).mp object |>.1
            subst tailNone
            have objects : ∀ element ∈ elements, isObjectPattern element = true := by
              simpa [isObjectPattern, isObjectPatternList_iff] using object
            have elementTyped : ∀ element ∈ elements, HasType ambientCoreCalc free bound element procType :=
              fun element member => elementsHaveType_iff.mp elementsTyped element member
            have elementSmall : ∀ element ∈ elements, size element < fuel := by
              intro element member
              have := Mettapedia.GSLT.LanguageDef.RestrictionBlocks.size_lt_of_mem member
              simp only [size] at small; omega
            have each : ∀ element ∈ elements,
                EncodeFacts free isLoc here bound' (decompose locatedBlock (encode relabel (.bvar here) element))
                  (rename relabel element) ∧ Plain (encode relabel (.bvar here) element) :=
              fun element member => decompose_encode_within names fuel (elementSmall element member) frame sorted'
                hereTyped locVariables hereLoc namesApart fvarsApart (elementTyped element member)
                (objects element member) (notRep_element notRep member)
            rw [encode_bag, rename_collection]
            refine ⟨?_, Plain.collection fun element member => ?_⟩
            · rw [decompose_bag, decomposeList_eq_foldr, List.foldr_map]
              have joined := encodeFacts_bag hereLoc elements (fun element member => (each element member).1)
                (fun element member => rename_typed (language := ambientCoreCalc) (elementTyped element member)
                  frame.sorts)
              rwa [List.foldr_map] at joined
            · obtain ⟨original, inElements, rfl⟩ := List.mem_map.mp member
              exact (each original inElements).2
      | apply label arguments =>
          obtain ⟨rule, member, rfl, notBare, typeIs, argumentsTyped⟩ := hasType_apply_inversion typed
          have objects : ∀ argument ∈ arguments, isObjectPattern argument = true := by
            simpa [isObjectPattern, isObjectPatternList_iff] using object
          have argumentSmall : ∀ argument ∈ arguments, size argument < fuel := by
            intro argument inArguments
            have := Mettapedia.GSLT.LanguageDef.RestrictionBlocks.size_lt_of_mem inArguments
            simp only [size] at small; omega
          have argumentNotRep : ∀ argument ∈ arguments, "ARep" ∉ labels argument :=
            fun _ member => notRep_argument notRep member
          have nameFacts : ∀ {name : Pattern}, HasType ambientCoreCalc free bound name nameType →
              isObjectPattern name = true →
              isVariable (rename relabel name) = true ∧ ¬ isLoc (rename relabel name) ∧
                ¬ underLocation isLoc (liftBVars 0 1 (rename relabel name)) := by
            intro name nameTyped nameObject
            rcases name_cases_ambient nameTyped rfl nameObject with ⟨index, rfl, found⟩ | ⟨name, rfl, found⟩
            · have below : index < bound.length := (List.getElem?_eq_some_iff.mp found).1
              refine ⟨rfl, namesApart index below, ?_⟩
              simpa [Mettapedia.GSLT.LanguageDef.RestrictionBlocks.rename_bvar, liftBVars, underLocation] using
                namesApart index below
            · exact ⟨rfl, fvarsApart name, fvarsApart name⟩
          have handleInput : ∀ (lLabel sort : String),
              (lLabel, sort) ∈ [("LInName", "Name"), ("LInCap", "Cap")] →
              (.base sort : TypeExpr) = nameType ∨ (.base sort : TypeExpr) = capType →
              ∀ {binder : Option String} {body : Pattern}, size body < fuel → isObjectPattern body = true →
              HasType ambientCoreCalc free (.base sort :: bound) body procType → "ARep" ∉ labels body →
              EncodeFacts free isLoc here bound'
                (Prenex.atom (.apply lLabel [.bvar here,
                  .lambda binder (encode (liftIndex 1 relabel) (.bvar (here + 1)) body)]))
                (.apply (ambientInput lLabel) [.lambda binder (rename (liftIndex 1 relabel) body)]) ∧
              Plain (.apply lLabel [.bvar here,
                .lambda binder (encode (liftIndex 1 relabel) (.bvar (here + 1)) body)]) := by
            intro lLabel sort listed sortIs binder body bodySmall bodyObject bodyTyped bodyNotRep
            have lifted := frame.lift (sort := .base sort) sortIs
            have inner := decompose_encode_within names fuel (here := here + 1) (isLoc := underName isLoc)
              bodySmall lifted (sortedCons (.base sort) sortIs) (by simpa using hereTyped)
              (underName_locVariables isLoc) (by simpa [underName] using hereLoc) (liftedApart (.base sort))
              (fun name => by simpa [underName] using fvarsApart name) bodyTyped bodyObject bodyNotRep
            have encodedTyped : HasType locatedCalc free (.base sort :: bound')
                (encode (liftIndex 1 relabel) (.bvar (here + 1)) body) procType :=
              encode_typed_frame names lifted (.bvar (by simpa using hereTyped)) rfl bodyTyped bodyObject
            have notOpened : lLabel ≠ "LOpened" := by
              rintro rfl; simp at listed
            have notReplication : lLabel ≠ "LRep" := by
              rintro rfl; simp at listed
            exact ⟨encodeFacts_input_decompose listed hereLoc hereTyped encodedTyped inner.1,
              Plain.apply notOpened notReplication (by simp [plain_bvar, plain_lambda_iff, inner.2])⟩
          simp only [ambientCoreCalc, terms, commTerms, prefixRule, capRule, List.cons_append,
            List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl <;>
            simp only [procType, TypeExpr.base.injEq] at typeIs <;> try (exact absurd typeIs (by decide))
          · -- inaction
            cases argumentsTyped
            rw [encode_zero, decompose_located_zero, rename_apply, List.map_nil]
            exact ⟨encodeFacts_zero hereLoc, Plain.apply (by decide) (by decide) (by simp)⟩
          · exact absurd ⟨"ps", .hashBag, .base "Proc", rfl⟩ notBare
          · -- restriction
            cases argumentsTyped with
            | cons representation parameterType argumentTyped rest =>
                cases rest
                obtain ⟨binder, body, rfl⟩ :=
                  (matchesParameterRepresentation_abstractionNamed_iff _ _ _ _).mp representation
                simp only [parameterType?, Option.some.injEq] at parameterType
                subst parameterType
                cases argumentTyped with
                | lambda bodyTyped =>
                    have bodySmall : size body < fuel := by
                      have := argumentSmall _ List.mem_cons_self; simp only [size] at this; omega
                    have bodyObject : isObjectPattern body = true := by
                      simpa [isObjectPattern] using objects _ List.mem_cons_self
                    have bodyNotRep : "ARep" ∉ labels body := by
                      simpa [labels] using argumentNotRep _ List.mem_cons_self
                    have inner := decompose_encode_within names fuel (here := here + 1) (isLoc := underName isLoc)
                      bodySmall (frame.lift (sort := nameType) (.inl rfl)) (sortedCons nameType (.inl rfl))
                      (by simpa using hereTyped) (underName_locVariables isLoc) (by simpa [underName] using hereLoc)
                      (liftedApart nameType) (fun name => by simpa [underName] using fvarsApart name) bodyTyped
                      bodyObject bodyNotRep
                    rw [encode_nu, shiftName_bvar, decompose_located_restrict, rename_apply, List.map_cons,
                      List.map_nil, rename_lambda]
                    -- the block names no restriction; the static theory drops the display name
                    have renamedTyped := rename_typed (language := ambientCoreCalc) bodyTyped
                      (frame.lift (sort := nameType) (.inl rfl)).sorts
                    exact ⟨(encodeFacts_close inner.1).congr
                        (.symm _ _ (Mettapedia.GSLT.LanguageDef.RestrictionBlocks.relabel_equivalent (binder := binder)
                          renamedTyped)),
                      Plain.apply (by decide) (by decide) (by simp [plain_lambda_iff, inner.2])⟩
          · -- replication
            exact absurd (by simp [labels]) notRep
          · -- an ambient
            cases argumentsTyped with
            | @cons _ name _ _ _ _ nameRepresentation nameParameter nameTyped rest =>
                cases rest with
                | @cons _ content _ _ _ _ contentRepresentation contentParameter contentTyped last =>
                    cases last
                    simp only [parameterType?, Option.some.injEq] at nameParameter contentParameter
                    subst nameParameter contentParameter
                    have nameObject : isObjectPattern name = true := objects _ List.mem_cons_self
                    have contentObject : isObjectPattern content = true :=
                      objects _ (List.mem_cons_of_mem _ List.mem_cons_self)
                    have contentSmall : size content < fuel :=
                      argumentSmall _ (List.mem_cons_of_mem _ List.mem_cons_self)
                    obtain ⟨nameVar, -, nameApart⟩ := nameFacts nameTyped nameObject
                    obtain ⟨innerFacts, innerPlain⟩ := decompose_encode_within names fuel
                      (relabel := Nat.succ ∘ relabel) (here := 0) (isLoc := underLocation isLoc) contentSmall
                      frame.location (sortedCons nameType (.inl rfl)) (by simp) (underLocation_locVariables isLoc)
                      (by simp [underLocation])
                      (fun index below => by simpa [underLocation, Function.comp] using namesApart index below)
                      (fun name => by simpa [underLocation] using fvarsApart name) contentTyped contentObject
                      (argumentNotRep _ (List.mem_cons_of_mem _ List.mem_cons_self))
                    rw [rename_succ_comp] at innerFacts
                    have renamedVar : isVariable (rename (Nat.succ ∘ relabel) name) = true := by
                      rw [isVariable_rename, ← isVariable_rename relabel name]; exact nameVar
                    rw [encode_amb]
                    refine ⟨?_, by simp [plain_apply_iff, plain_lambda_iff, plain_collection_iff, plain_bvar,
                      shiftName_bvar, plain_of_isVariable renamedVar, innerPlain]⟩
                    rw [decompose_located_restrict, decompose_bag, decomposeList, decomposeList, decomposeList, par_nil,
                      decompose_long, rename_succ_comp, rename_apply, List.map_cons, List.map_cons, List.map_nil]
                    have ambientFacts := encodeFacts_marker (show "LAmb" ∈ markers by simp [markers]) hereLoc
                      hereTyped nameVar nameApart (rename_name_sorted frame.sorts nameTyped nameObject)
                      (rename_typed (language := ambientCoreCalc) contentTyped frame.sorts) innerFacts
                    rwa [wrapContent_amb] at ambientFacts
          rotate_left 3
          · -- a prefix by a capability term
            cases argumentsTyped with
            | @cons _ capability _ _ _ _ capRepresentation capParameter capabilityTyped rest =>
                cases rest with
                | @cons _ content _ _ _ _ contentRepresentation contentParameter contentTyped last =>
                    cases last
                    simp only [parameterType?, Option.some.injEq] at capParameter contentParameter
                    subst capParameter contentParameter
                    have capabilityObject : isObjectPattern capability = true := objects _ List.mem_cons_self
                    have contentObject : isObjectPattern content = true :=
                      objects _ (List.mem_cons_of_mem _ List.mem_cons_self)
                    have contentSmall : size content < fuel :=
                      argumentSmall _ (List.mem_cons_of_mem _ List.mem_cons_self)
                    have renamedMessage : isMessage (rename relabel capability) = true := by
                      rw [isMessage_rename]; exact cap_isMessage capabilityTyped capabilityObject
                    have inner := decompose_encode_within names fuel contentSmall frame sorted' hereTyped
                      locVariables hereLoc namesApart fvarsApart contentTyped contentObject
                      (argumentNotRep _ (List.mem_cons_of_mem _ List.mem_cons_self))
                    have encodedTyped := encode_typed_frame names frame hereLocated rfl contentTyped contentObject
                    rw [encode_cap, decompose_long, rename_apply, List.map_cons, List.map_cons, List.map_nil]
                    exact ⟨encodeFacts_cap_decompose locVariables hereLoc hereTyped renamedMessage
                      (messageVariables_apart namesApart fvarsApart capabilityTyped.isWellScopedAt)
                      (rename_cap_typed names (size capability + 1) (Nat.lt_succ_self _) frame.sorts capabilityTyped
                        capabilityObject) encodedTyped inner.1,
                      Plain.apply (by decide) (by decide)
                        (by simp [plain_bvar, plain_of_isMessage renamedMessage, inner.2])⟩
          · -- an input of a name
            cases argumentsTyped with
            | cons representation parameterType argumentTyped rest =>
                cases rest
                obtain ⟨binder, body, rfl⟩ :=
                  (matchesParameterRepresentation_abstractionNamed_iff _ _ _ _).mp representation
                simp only [parameterType?, Option.some.injEq] at parameterType; subst parameterType
                cases argumentTyped with
                | lambda bodyTyped =>
                    have bodySmall : size body < fuel := by
                      have := argumentSmall _ List.mem_cons_self; simp only [size] at this; omega
                    have bodyObject : isObjectPattern body = true := by
                      simpa [isObjectPattern] using objects _ List.mem_cons_self
                    have bodyNotRep : "ARep" ∉ labels body := by
                      simpa [labels] using argumentNotRep _ List.mem_cons_self
                    rw [encode_inName, shiftName_bvar, decompose_long, rename_apply, List.map_cons, List.map_nil,
                      rename_lambda]
                    simpa [ambientInput] using handleInput "LInName" "Name" (by simp) (.inl rfl)
                      bodySmall bodyObject bodyTyped bodyNotRep
          · -- an output of a name
            cases argumentsTyped with
            | @cons _ message _ _ _ _ representation parameterType messageTyped rest =>
                cases rest
                simp only [parameterType?, Option.some.injEq] at parameterType; subst parameterType
                have messageObject : isObjectPattern message = true := objects _ List.mem_cons_self
                obtain ⟨messageVar, -, -⟩ := nameFacts messageTyped messageObject
                have renamedMessage := message_of_variable messageVar
                rw [encode_outName _ _ (fun _ _ h => by subst h; cases messageTyped), decompose_long,
                  rename_apply, List.map_cons, List.map_nil]
                refine ⟨?_, Plain.apply (by decide) (by decide)
                  (by simp [plain_bvar, plain_of_isMessage renamedMessage])⟩
                simpa [ambientOutput] using encodeFacts_output (label := "LOutName") (sort := "Name") (by simp)
                  hereLoc hereTyped renamedMessage
                  (messageVariables_apart namesApart fvarsApart messageTyped.isWellScopedAt)
                  (rename_name_sorted frame.sorts messageTyped messageObject)
          · -- an input of a capability
            cases argumentsTyped with
            | cons representation parameterType argumentTyped rest =>
                cases rest
                obtain ⟨binder, body, rfl⟩ :=
                  (matchesParameterRepresentation_abstractionNamed_iff _ _ _ _).mp representation
                simp only [parameterType?, Option.some.injEq] at parameterType; subst parameterType
                cases argumentTyped with
                | lambda bodyTyped =>
                    have bodySmall : size body < fuel := by
                      have := argumentSmall _ List.mem_cons_self; simp only [size] at this; omega
                    have bodyObject : isObjectPattern body = true := by
                      simpa [isObjectPattern] using objects _ List.mem_cons_self
                    have bodyNotRep : "ARep" ∉ labels body := by
                      simpa [labels] using argumentNotRep _ List.mem_cons_self
                    rw [encode_inCap, shiftName_bvar, decompose_long, rename_apply, List.map_cons, List.map_nil,
                      rename_lambda]
                    simpa [ambientInput] using handleInput "LInCap" "Cap" (by simp) (.inr rfl)
                      bodySmall bodyObject bodyTyped bodyNotRep
          · -- an output of a capability
            cases argumentsTyped with
            | @cons _ message _ _ _ _ representation parameterType messageTyped rest =>
                cases rest
                simp only [parameterType?, Option.some.injEq] at parameterType; subst parameterType
                have messageObject : isObjectPattern message = true := objects _ List.mem_cons_self
                have renamedMessage : isMessage (rename relabel message) = true := by
                  rw [isMessage_rename]; exact cap_isMessage messageTyped messageObject
                rw [encode_outCap _ _ (fun _ _ h => by subst h; cases messageTyped), decompose_long,
                  rename_apply, List.map_cons, List.map_nil]
                refine ⟨?_, Plain.apply (by decide) (by decide)
                  (by simp [plain_bvar, plain_of_isMessage renamedMessage])⟩
                simpa [ambientOutput] using encodeFacts_output (label := "LOutCap") (sort := "Cap") (by simp)
                  hereLoc hereTyped renamedMessage
                  (messageVariables_apart namesApart fvarsApart messageTyped.isWellScopedAt)
                  (rename_cap_typed names (size message + 1) (Nat.lt_succ_self _) frame.sorts messageTyped
                    messageObject)
          -- `in n.P`, `out n.P`, `open n.P`
          all_goals
            cases argumentsTyped with
            | @cons _ name _ _ _ _ nameRepresentation nameParameter nameTyped rest =>
                cases rest with
                | @cons _ content _ _ _ _ contentRepresentation contentParameter contentTyped last =>
                    cases last
                    simp only [parameterType?, Option.some.injEq] at nameParameter contentParameter
                    subst nameParameter contentParameter
                    have nameObject : isObjectPattern name = true := objects _ List.mem_cons_self
                    have contentObject : isObjectPattern content = true :=
                      objects _ (List.mem_cons_of_mem _ List.mem_cons_self)
                    have contentSmall : size content < fuel :=
                      argumentSmall _ (List.mem_cons_of_mem _ List.mem_cons_self)
                    obtain ⟨nameVar, nameApart, -⟩ := nameFacts nameTyped nameObject
                    have inner := decompose_encode_within names fuel contentSmall frame sorted' hereTyped
                      locVariables hereLoc namesApart fvarsApart contentTyped contentObject
                      (argumentNotRep _ (List.mem_cons_of_mem _ List.mem_cons_self))
                    have encodedTyped := encode_typed_frame names frame hereLocated rfl contentTyped contentObject
                    have capabilityOf : ∀ label ∈ capabilities,
                        EncodeFacts free isLoc here bound'
                          (Prenex.atom (.apply label [.bvar here, rename relabel name,
                            encode relabel (.bvar here) content]))
                          (.apply (ambientCapability label) [rename relabel name, rename relabel content]) ∧
                        Plain (.apply label [.bvar here, rename relabel name, encode relabel (.bvar here) content]) :=
                      fun label listed => ⟨encodeFacts_capability_decompose listed locVariables hereLoc hereTyped
                        nameVar nameApart (rename_name_sorted frame.sorts nameTyped nameObject) encodedTyped inner.1,
                        Plain.apply (by rintro rfl; simp at listed) (by rintro rfl; simp at listed)
                          (by simp [plain_bvar, plain_of_isVariable nameVar, inner.2])⟩
                    first
                      | rw [encode_in, decompose_long, rename_apply, List.map_cons, List.map_cons, List.map_nil]
                        simpa [ambientCapability] using capabilityOf "LIn" (by simp)
                      | rw [encode_out, decompose_long, rename_apply, List.map_cons, List.map_cons, List.map_nil]
                        simpa [ambientCapability] using capabilityOf "LOut" (by simp)
                      | rw [encode_open, decompose_long, rename_apply, List.map_cons, List.map_cons, List.map_nil]
                        simpa [ambientCapability] using capabilityOf "LOpen" (by simp)

/-- **The located block of an ambient process without replication reads back as the process**, in a context of names
and capabilities: well-located at the process's location, its components typed, its reading the process with its free
variables renamed as the located form renames them; every component is an object pattern, with no opened marker and no
replication. -/
theorem decompose_encode_sorted (names : NameContext free) {bound bound' : List TypeExpr} {relabel : Nat → Nat}
    {here : Nat} {isLoc : Pattern → Prop} {process : Pattern} (frame : LocatedFrame bound bound' relabel)
    (sorted' : ∀ type ∈ bound', type = nameType ∨ type = capType) (hereTyped : bound'[here]? = some nameType)
    (locVariables : LocVariables isLoc) (hereLoc : isLoc (.bvar here))
    (namesApart : ∀ index < bound.length, ¬ isLoc (.bvar (relabel index)))
    (fvarsApart : ∀ name, ¬ isLoc (.fvar name)) (typed : HasType ambientCoreCalc free bound process procType)
    (object : isObjectPattern process = true) (notRep : "ARep" ∉ labels process) :
    EncodeFacts free isLoc here bound' (decompose locatedBlock (encode relabel (.bvar here) process))
        (rename relabel process) ∧
      ∀ component ∈ (decompose locatedBlock (encode relabel (.bvar here) process)).components,
        isObjectPattern component = true ∧ Plain component := by
  obtain ⟨facts, plain⟩ := decompose_encode_within names (size process + 1) (Nat.lt_succ_self _) frame sorted'
    hereTyped locVariables hereLoc namesApart fvarsApart typed object notRep
  have encodedObject : isObjectPattern (encode relabel (.bvar here) process) = true :=
    encode_object (size process + 1) (Nat.lt_succ_self _) rfl object
  rw [isObject_decompose (block := locatedBlock), List.all_eq_true] at encodedObject
  exact ⟨facts, fun component member =>
    ⟨encodedObject component member, plain.decompose locatedBlock component member⟩⟩

/-- **The located block of an ambient process without replication reads back as the process**, in a context of names:
well-located at the process's location, its reading the process with its free variables renamed as the located form
renames them; every component is an object pattern, with no opened marker and no replication. -/
theorem decompose_encode (names : NameContext free) {count count' : Nat} {relabel : Nat → Nat} {here : Nat}
    {isLoc : Pattern → Prop} {process : Pattern} (inside : ∀ index < count, relabel index < count')
    (hereBelow : here < count') (locVariables : LocVariables isLoc) (hereLoc : isLoc (.bvar here))
    (namesApart : ∀ index < count, ¬ isLoc (.bvar (relabel index))) (fvarsApart : ∀ name, ¬ isLoc (.fvar name))
    (typed : HasType ambientCoreCalc free (List.replicate count nameType) process procType)
    (object : isObjectPattern process = true) (notRep : "ARep" ∉ labels process) :
    EncodeFacts free isLoc here (List.replicate count' nameType)
        (decompose locatedBlock (encode relabel (.bvar here) process)) (rename relabel process) ∧
      ∀ component ∈ (decompose locatedBlock (encode relabel (.bvar here) process)).components,
        isObjectPattern component = true ∧ Plain component :=
  decompose_encode_sorted names (LocatedFrame.ofNames inside) (fun _ member => .inl (List.eq_of_mem_replicate member))
    (by simp [hereBelow]) locVariables hereLoc (fun index below => namesApart index (by simpa using below)) fvarsApart
    typed object notRep

#print axioms decompose_encode_sorted
#print axioms decompose_encode

end Mettapedia.Languages.ProcessCalculi.Ambient.Decoding
