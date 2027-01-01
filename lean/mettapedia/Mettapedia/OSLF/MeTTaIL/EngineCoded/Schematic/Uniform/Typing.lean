module

public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.Equations
public import Mettapedia.Computability.CodedDerivations
public import Mettapedia.GSLT.LanguageDef.WellSortedChecker

/-!
# Typing evidence, on codes

Whether a pattern has a type in a language (`WellSorted.HasType`) cannot be read off the pattern: a substitution node
hides the type of what it substitutes, and free names are typed by an arbitrary context. Typing therefore gets positive
evidence. A claim (`Typing`) says that a pattern has a type, that arguments fit a constructor's parameters, that the
elements of a collection share a type, or that a collection type occurs in a type; free names are typed by a finite
list (`freeTypes`). The rules (`typingRules`) read a claim with a label naming the grammar rule used, the hidden domain
of a substitution, and which rule applies when two could, and name the claims the claim rests on. They read a language
only through the signatures of its grammar rules (`signature`), so checking evidence is computable on codes uniformly in
signature lists (`typingRules_computable`). Exactly the true claims are derivable (`typing_sound`, `typing_complete`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform

open Mettapedia.Computability
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.PatternCode
open Mettapedia.OSLF.MeTTaIL.PatternCode.CodeComputable'
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType ArgumentsHaveTypes ElementsHaveType CollectionTypeOccurs
  parameterType? UsesBareCollection matchesParameterRepresentation? matchesParameterRepresentation?_eq_true_iff)
open CodeComputable

variable {α : Type} [Coded α]

/-! ## Cases on type expressions and parameters -/

private theorem tagOf {track : ℕ → ℕ} (computable : Computable track) :
    Computable fun n => (track n).unpair.1 :=
  Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp computable)

private theorem fieldsOf {track : ℕ → ℕ} (computable : Computable track) :
    Computable fun n => Nat.pair n (track n).unpair.2 :=
  Primrec₂.natPair.to_comp.comp Computable.id (Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp computable))

/-- Cases on a type expression are computable on codes. -/
theorem typeExpr_cases {γ : Type} [Coded γ] {type : α → TypeExpr} {onBase : α → String → γ}
    {onArrow : α → TypeExpr → TypeExpr → γ} {onBinder : α → TypeExpr → γ}
    {onCollection : α → CollType → TypeExpr → γ} (hType : CodeComputable type) (hBase : CodeComputable₂ onBase)
    (hArrow : CodeComputable fun x : α × TypeExpr × TypeExpr => onArrow x.1 x.2.1 x.2.2)
    (hBinder : CodeComputable₂ onBinder)
    (hCollection : CodeComputable fun x : α × CollType × TypeExpr => onCollection x.1 x.2.1 x.2.2) :
    CodeComputable fun a => @TypeExpr.casesOn (fun _ => γ) (type a) (onBase a) (onArrow a) (onBinder a)
      (onCollection a) := by
  obtain ⟨trackType, computableType, tracksType⟩ := hType
  obtain ⟨t0, c0, h0⟩ := hBase
  obtain ⟨t1, c1, h1⟩ := hArrow
  obtain ⟨t2, c2, h2⟩ := hBinder
  obtain ⟨t3, c3, h3⟩ := hCollection
  let fields : ℕ → ℕ := fun n => Nat.pair n (trackType n).unpair.2
  have isTag : ∀ value : ℕ, Computable fun n => (trackType n).unpair.1 == value :=
    fun value => (Primrec.beq.to_comp).comp (tagOf computableType) (Computable.const value)
  refine ⟨fun n => _root_.cond ((trackType n).unpair.1 == 0) (t0 (fields n))
      (_root_.cond ((trackType n).unpair.1 == 1) (t1 (fields n))
      (_root_.cond ((trackType n).unpair.1 == 2) (t2 (fields n)) (t3 (fields n)))), ?_, ?_⟩
  · exact Computable.cond (isTag 0) (c0.comp (fieldsOf computableType))
      (Computable.cond (isTag 1) (c1.comp (fieldsOf computableType))
      (Computable.cond (isTag 2) (c2.comp (fieldsOf computableType)) (c3.comp (fieldsOf computableType))))
  · intro a
    beta_reduce
    simp only [fields]
    rw [tracksType]
    cases type a with
    | base name => simpa [Decode.code_type, typeExprCode, code_pair] using h0 (a, name)
    | arrow domain codomain => simpa [Decode.code_type, typeExprCode, code_pair] using h1 (a, domain, codomain)
    | multiBinder body => simpa [Decode.code_type, typeExprCode, code_pair] using h2 (a, body)
    | collection kind element => simpa [Decode.code_type, typeExprCode, code_pair] using h3 (a, kind, element)

/-- Cases on a constructor parameter are computable on codes. -/
theorem termParam_cases {γ : Type} [Coded γ] {parameter : α → TermParam} {onSimple : α → String → TypeExpr → γ}
    {onAbstraction : α → Option String → String → TypeExpr → γ}
    {onMulti : α → List String → String → TypeExpr → γ} (hParameter : CodeComputable parameter)
    (hSimple : CodeComputable fun x : α × String × TypeExpr => onSimple x.1 x.2.1 x.2.2)
    (hAbstraction : CodeComputable fun x : α × Option String × String × TypeExpr =>
      onAbstraction x.1 x.2.1 x.2.2.1 x.2.2.2)
    (hMulti : CodeComputable fun x : α × List String × String × TypeExpr => onMulti x.1 x.2.1 x.2.2.1 x.2.2.2) :
    CodeComputable fun a => @TermParam.casesOn (fun _ => γ) (parameter a) (onSimple a) (onAbstraction a)
      (onMulti a) := by
  obtain ⟨trackParameter, computableParameter, tracksParameter⟩ := hParameter
  obtain ⟨t0, c0, h0⟩ := hSimple
  obtain ⟨t1, c1, h1⟩ := hAbstraction
  obtain ⟨t2, c2, h2⟩ := hMulti
  let fields : ℕ → ℕ := fun n => Nat.pair n (trackParameter n).unpair.2
  have isTag : ∀ value : ℕ, Computable fun n => (trackParameter n).unpair.1 == value :=
    fun value => (Primrec.beq.to_comp).comp (tagOf computableParameter) (Computable.const value)
  refine ⟨fun n => _root_.cond ((trackParameter n).unpair.1 == 0) (t0 (fields n))
      (_root_.cond ((trackParameter n).unpair.1 == 1) (t1 (fields n)) (t2 (fields n))), ?_, ?_⟩
  · exact Computable.cond (isTag 0) (c0.comp (fieldsOf computableParameter))
      (Computable.cond (isTag 1) (c1.comp (fieldsOf computableParameter)) (c2.comp (fieldsOf computableParameter)))
  · intro a
    beta_reduce
    simp only [fields]
    rw [tracksParameter]
    cases parameter a with
    | simple name type => simpa [code_termParam, termParamCode, code_pair] using h0 (a, name, type)
    | abstractionNamed binder name type =>
        simpa [code_termParam, termParamCode, code_pair] using h1 (a, binder, name, type)
    | multiAbstractionNamed binders name type =>
        simpa [code_termParam, termParamCode, code_pair] using h2 (a, binders, name, type)

theorem simpleParam_computable : CodeComputable fun x : String × TypeExpr => TermParam.simple x.1 x.2 :=
  Decode.tagged 0 fun _ => rfl
theorem abstractionParam_computable :
    CodeComputable fun x : Option String × String × TypeExpr => TermParam.abstractionNamed x.1 x.2.1 x.2.2 :=
  Decode.tagged 1 fun _ => rfl
theorem multiParam_computable :
    CodeComputable fun x : List String × String × TypeExpr => TermParam.multiAbstractionNamed x.1 x.2.1 x.2.2 :=
  Decode.tagged 2 fun _ => rfl

/-- The constructor parameter a number codes. -/
def termParamOf (n : ℕ) : TermParam :=
  if n.unpair.1 = 0 then
    (fun x : String × TypeExpr => TermParam.simple x.1 x.2) ((Decoder.pair string Decode.typeExpr).read n.unpair.2)
  else if n.unpair.1 = 1 then
    (fun x : Option String × String × TypeExpr => TermParam.abstractionNamed x.1 x.2.1 x.2.2)
      ((Decoder.pair optionString (Decoder.pair string Decode.typeExpr)).read n.unpair.2)
  else
    (fun x : List String × String × TypeExpr => TermParam.multiAbstractionNamed x.1 x.2.1 x.2.2)
      ((Decoder.pair strings (Decoder.pair string Decode.typeExpr)).read n.unpair.2)

theorem termParamOf_code (parameter : TermParam) : termParamOf (code parameter) = parameter := by
  cases parameter <;> simp [termParamOf, code_termParam, termParamCode, Decoder.read_code]

theorem termParamOf_computable : CodeComputable termParamOf :=
  (CodeComputable.ite (Decode.tagIs 0)
    (simpleParam_computable.comp ((Decoder.pair string Decode.typeExpr).computable.comp Decode.second))
    (CodeComputable.ite (Decode.tagIs 1)
      (abstractionParam_computable.comp
        ((Decoder.pair optionString (Decoder.pair string Decode.typeExpr)).computable.comp Decode.second))
      (multiParam_computable.comp
        ((Decoder.pair strings (Decoder.pair string Decode.typeExpr)).computable.comp Decode.second)))).of_eq
    fun n => by simp only [decide_eq_true_eq, termParamOf]

/-- Reading constructor parameters. -/
def Decode.termParam : Decoder TermParam := ⟨termParamOf, termParamOf_code, termParamOf_computable⟩

/-! ## Views -/

theorem stringDecEq : CodeComputable₂ fun left right : String => decide (left = right) :=
  beq_of_injective stringCode_injective'
theorem typeDecEq : CodeComputable₂ fun left right : TypeExpr => decide (left = right) :=
  beq_of_injective Decode.typeExpr.injective
theorem optionTypeDecEq : CodeComputable₂ fun left right : Option TypeExpr => decide (left = right) :=
  beq_of_injective (option_code_injective Decode.typeExpr.injective)
theorem collTypeDecEq : CodeComputable₂ fun left right : CollType => decide (left = right) :=
  beq_of_injective collType.injective

/-- The domain and codomain of an arrow. -/
def arrowParts : TypeExpr → Option (TypeExpr × TypeExpr)
  | .arrow domain codomain => some (domain, codomain)
  | _ => none

/-- The domain and codomain of an arrow out of a binder. -/
def binderArrowParts : TypeExpr → Option (TypeExpr × TypeExpr)
  | .arrow (.multiBinder domain) codomain => some (domain, codomain)
  | _ => none

/-- The kind and element type of a collection type. -/
def collectionParts : TypeExpr → Option (CollType × TypeExpr)
  | .collection kind element => some (kind, element)
  | _ => none

/-- The name and type of a simple parameter. -/
def simpleParts : TermParam → Option (String × TypeExpr)
  | .simple name type => some (name, type)
  | _ => none

/-- The only parameter of a list of one simple parameter. -/
def singleSimple : List TermParam → Option (String × TypeExpr)
  | [parameter] => simpleParts parameter
  | _ => none

theorem arrowParts_eq_some {type domain codomain : TypeExpr} :
    arrowParts type = some (domain, codomain) ↔ type = .arrow domain codomain := by
  cases type <;> simp [arrowParts]

theorem binderArrowParts_eq_some {type domain codomain : TypeExpr} :
    binderArrowParts type = some (domain, codomain) ↔ type = .arrow (.multiBinder domain) codomain := by
  cases type with
  | arrow first codomain' => cases first <;> simp [binderArrowParts]
  | _ => simp [binderArrowParts]

theorem collectionParts_eq_some {type element : TypeExpr} {kind : CollType} :
    collectionParts type = some (kind, element) ↔ type = .collection kind element := by
  cases type <;> simp [collectionParts]

theorem singleSimple_eq_some {parameters : List TermParam} {name : String} {type : TypeExpr} :
    singleSimple parameters = some (name, type) ↔ parameters = [.simple name type] := by
  rcases parameters with _ | ⟨parameter, _ | ⟨next, rest⟩⟩
  · simp [singleSimple]
  · cases parameter <;> simp [singleSimple, simpleParts]
  · simp [singleSimple]

theorem arrowParts_computable : CodeComputable arrowParts :=
  (typeExpr_cases (type := fun type : TypeExpr => type) (onBase := fun _ _ => none)
    (onArrow := fun _ domain codomain => some (domain, codomain)) (onBinder := fun _ _ => none)
    (onCollection := fun _ _ _ => none) CodeComputable.id (const none) (option_some snd) (const none)
    (const none)).of_eq fun type => by cases type <;> rfl

theorem binderArrowParts_computable : CodeComputable binderArrowParts :=
  (typeExpr_cases (type := fun type : TypeExpr => type) (onBase := fun _ _ => none)
    (onArrow := fun _ domain codomain => @TypeExpr.casesOn (fun _ => Option (TypeExpr × TypeExpr)) domain
      (fun _ => none) (fun _ _ => none) (fun inner => some (inner, codomain)) (fun _ _ => none))
    (onBinder := fun _ _ => none) (onCollection := fun _ _ _ => none) CodeComputable.id (const none)
    (typeExpr_cases (type := fun x : TypeExpr × TypeExpr × TypeExpr => x.2.1) (fst.comp snd) (const none)
      (const none) (option_some (pair snd (snd.comp (snd.comp fst)))) (const none))
    (const none) (const none)).of_eq fun type => by
    cases type with
    | arrow domain codomain => cases domain <;> rfl
    | _ => rfl

theorem collectionParts_computable : CodeComputable collectionParts :=
  (typeExpr_cases (type := fun type : TypeExpr => type) (onBase := fun _ _ => none)
    (onArrow := fun _ _ _ => none) (onBinder := fun _ _ => none)
    (onCollection := fun _ kind element => some (kind, element)) CodeComputable.id (const none) (const none)
    (const none) (option_some snd)).of_eq fun type => by cases type <;> rfl

theorem simpleParts_computable : CodeComputable simpleParts :=
  (termParam_cases (parameter := fun parameter : TermParam => parameter)
    (onSimple := fun _ name type => some (name, type)) (onAbstraction := fun _ _ _ _ => none)
    (onMulti := fun _ _ _ _ => none) CodeComputable.id (option_some snd) (const none) (const none)).of_eq
    fun parameter => by cases parameter <;> rfl

theorem singleSimple_computable : CodeComputable singleSimple :=
  (CodeComputable.ite (nat_eq (list_length CodeComputable.id) (const 1))
    (simpleParts_computable.comp (list_getD (.simple "" (.base "")) CodeComputable.id (const 0)))
    (const none)).of_eq fun parameters => by
    rcases parameters with _ | ⟨parameter, _ | ⟨next, rest⟩⟩ <;> simp [singleSimple]

/-- Typing a parameter's argument, as computed on codes. -/
theorem parameterType_computable : CodeComputable parameterType? :=
  (termParam_cases (parameter := fun parameter : TermParam => parameter)
    (onSimple := fun _ _ type => some type)
    (onAbstraction := fun _ _ _ type => @TypeExpr.casesOn (fun _ => Option TypeExpr) type
      (fun sort => some (.arrow (.base sort) (.base sort))) (fun domain codomain => some (.arrow domain codomain))
      (fun _ => none) (fun _ _ => none))
    (onMulti := fun _ _ _ type => @TypeExpr.casesOn (fun _ => Option TypeExpr) type
      (fun sort => some (.arrow (.multiBinder (.base sort)) (.base sort)))
      (fun domain codomain => @TypeExpr.casesOn (fun _ => Option TypeExpr) domain (fun _ => none)
        (fun _ _ => none) (fun inner => some (.arrow (.multiBinder inner) codomain)) (fun _ _ => none))
      (fun _ => none) (fun _ _ => none))
    CodeComputable.id (option_some (snd.comp snd))
    (typeExpr_cases (type := fun x : TermParam × Option String × String × TypeExpr => x.2.2.2)
      (snd.comp (snd.comp snd))
      (option_some (Decode.arrow_computable.comp (pair (Decode.base_computable.comp snd)
        (Decode.base_computable.comp snd))))
      (option_some (Decode.arrow_computable.comp (pair (fst.comp snd) (snd.comp snd)))) (const none) (const none))
    (typeExpr_cases (type := fun x : TermParam × List String × String × TypeExpr => x.2.2.2)
      (snd.comp (snd.comp snd))
      (option_some (Decode.arrow_computable.comp (pair (Decode.multiBinder_computable.comp
        (Decode.base_computable.comp snd)) (Decode.base_computable.comp snd))))
      (typeExpr_cases (type := fun x : (TermParam × List String × String × TypeExpr) × TypeExpr × TypeExpr => x.2.1)
        (fst.comp snd) (const none) (const none)
        (option_some (Decode.arrow_computable.comp (pair (Decode.multiBinder_computable.comp snd)
          (snd.comp (snd.comp fst))))) (const none))
      (const none) (const none))).of_eq fun parameter => by
    cases parameter with
    | simple name type => rfl
    | abstractionNamed binder name type => cases type <;> rfl
    | multiAbstractionNamed binders name type =>
        cases type with
        | arrow domain codomain => cases domain <;> rfl
        | _ => rfl

/-- Whether an argument has the representation a parameter requires, as computed on codes. -/
theorem matchesRepresentation_computable : CodeComputable₂ matchesParameterRepresentation? :=
  (termParam_cases (parameter := fun x : TermParam × Pattern => x.1)
    (onSimple := fun _ _ _ => true)
    (onAbstraction := fun x _ _ _ => @Pattern.casesOn (fun _ => Bool) x.2 (fun _ => false) (fun _ => false)
      (fun _ _ => false) (fun _ _ => true) (fun _ _ _ => false) (fun _ _ => false) (fun _ _ _ => false))
    (onMulti := fun x _ _ _ => @Pattern.casesOn (fun _ => Bool) x.2 (fun _ => false) (fun _ => false)
      (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => true) (fun _ _ => false) (fun _ _ _ => false))
    fst (const true)
    (casesOn (pattern := fun x : (TermParam × Pattern) × Option String × String × TypeExpr => x.1.2) (snd.comp fst)
      (const false) (const false) (const false) (const true) (const false) (const false) (const false))
    (casesOn (pattern := fun x : (TermParam × Pattern) × List String × String × TypeExpr => x.1.2) (snd.comp fst)
      (const false) (const false) (const false) (const false) (const true) (const false) (const false))).of_eq
    fun x => by
    rcases x with ⟨parameter, pattern⟩
    cases parameter <;> cases pattern <;> rfl

/-! ## Signatures of grammar rules

A grammar rule is read through its signature, coded in `Uniform.Codes`. -/

theorem signature_fields : CodeComputable fun s : Signature =>
    (s.label, s.category, s.params, s.algebra, s.representation) := ⟨fun n => n, Computable.id, fun _ => rfl⟩
theorem signature_label : CodeComputable Signature.label := fst.comp signature_fields
theorem signature_category : CodeComputable Signature.category := (fst.comp snd).comp signature_fields
theorem signature_params : CodeComputable Signature.params := (fst.comp (snd.comp snd)).comp signature_fields
theorem signature_algebra : CodeComputable Signature.algebra :=
  (fst.comp (snd.comp (snd.comp snd))).comp signature_fields
theorem signature_representation : CodeComputable Signature.representation :=
  (snd.comp (snd.comp (snd.comp snd))).comp signature_fields

theorem algebra_fields : CodeComputable fun algebra : CollectionAlgebra => (algebra.flatten, algebra.unit) :=
  ⟨fun n => n, Computable.id, fun _ => rfl⟩
theorem algebra_flatten : CodeComputable CollectionAlgebra.flatten := fst.comp algebra_fields
theorem algebra_unit : CodeComputable CollectionAlgebra.unit := snd.comp algebra_fields

namespace Signature

/-- The parameters a bare collection node is typed through. -/
def bareParams (s : Signature) : List TermParam :=
  match s.representation with
  | .bare => s.params
  | .wrapped => []

/-- The element type through which a bare collection node of a kind is typed, if any. -/
def bareElement (s : Signature) (kind : CollType) : Option TypeExpr :=
  (singleSimple s.bareParams).bind fun parameter => (collectionParts parameter.2).bind fun parts =>
    if parts.1 = kind then some parts.2 else none

/-- Whether the rule is represented by its bare collection node. -/
def usesBare (s : Signature) : Bool :=
  (singleSimple s.bareParams).any fun parameter => (collectionParts parameter.2).isSome

end Signature

theorem bareParams_signature (rule : GrammarRule) : (signature rule).bareParams = rule.bareParams := by
  cases h : rule.collectionRepresentation <;>
    simp [Signature.bareParams, signature, GrammarRule.bareParams, h]

theorem usesBare_iff (rule : GrammarRule) : (signature rule).usesBare = true ↔ UsesBareCollection rule := by
  unfold Signature.usesBare UsesBareCollection
  rw [bareParams_signature]
  constructor
  · intro uses
    cases single : singleSimple rule.bareParams with
    | none => simp [single] at uses
    | some parameter =>
        obtain ⟨name, type⟩ := parameter
        simp only [single, Option.any_some] at uses
        cases parts : collectionParts type with
        | none => simp [parts] at uses
        | some found =>
            obtain ⟨kind, element⟩ := found
            exact ⟨name, kind, element, by rw [singleSimple_eq_some.mp single, collectionParts_eq_some.mp parts]⟩
  · rintro ⟨name, kind, element, same⟩
    simp [same, singleSimple, simpleParts, collectionParts]

theorem bareElement_iff (rule : GrammarRule) (kind : CollType) (element : TypeExpr) :
    (signature rule).bareElement kind = some element ↔
      ∃ name, rule.bareParams = [.simple name (.collection kind element)] := by
  unfold Signature.bareElement
  rw [bareParams_signature]
  constructor
  · intro found
    cases single : singleSimple rule.bareParams with
    | none => simp [single] at found
    | some parameter =>
        obtain ⟨name, type⟩ := parameter
        cases parts : collectionParts type with
        | none => simp [single, parts] at found
        | some inner =>
            obtain ⟨actual, inner⟩ := inner
            simp only [single, parts, Option.bind_some] at found
            split_ifs at found with same
            simp only [Option.some.injEq] at found
            subst found same
            exact ⟨name, by rw [singleSimple_eq_some.mp single, collectionParts_eq_some.mp parts]⟩
  · rintro ⟨name, same⟩
    simp [same, singleSimple, simpleParts, collectionParts]

theorem bareParams_computable : CodeComputable Signature.bareParams :=
  (CodeComputable.ite (nat_eq (code_computable.comp signature_representation) (const 0)) signature_params
    (const [])).of_eq fun s => by
    cases h : s.representation <;> simp [Signature.bareParams, h, code_representation, representationCode]

theorem bareElement_computable : CodeComputable₂ Signature.bareElement :=
  bindOf (fun (x : Signature × CollType) (parameter : String × TypeExpr) =>
      (collectionParts parameter.2).bind fun parts => if parts.1 = x.2 then some parts.2 else none)
    (singleSimple_computable.comp (bareParams_computable.comp fst))
    (bindOf (fun (y : (Signature × CollType) × String × TypeExpr) (parts : CollType × TypeExpr) =>
        if parts.1 = y.1.2 then some parts.2 else none)
      (collectionParts_computable.comp (snd.comp snd))
      ((CodeComputable.ite (collTypeDecEq.comp (pair (fst.comp snd) (snd.comp (fst.comp fst))))
        (option_some (snd.comp snd)) (const none)).of_eq fun _ => by simp only [decide_eq_true_eq]))

theorem usesBare_computable : CodeComputable Signature.usesBare :=
  (option_casesOn (option := fun s : Signature => singleSimple s.bareParams) (onNone := fun _ => false)
    (onSome := fun _ parameter => (collectionParts parameter.2).isSome)
    (singleSimple_computable.comp bareParams_computable) (const false)
    (option_isSome (collectionParts_computable.comp (snd.comp snd)))).of_eq fun s => by
    unfold Signature.usesBare
    cases singleSimple s.bareParams <;> rfl

/-! ## Typing claims -/

/-- Free names typed by a finite list: the first entry for a name wins. -/
abbrev freeTypes (free : List (String × TypeExpr)) : Mettapedia.GSLT.LanguageDef.WellSorted.FreeTypeContext :=
  Mettapedia.GSLT.LanguageDef.WellSorted.FreeTypeContext.ofList free

theorem freeTypes_eq (free : List (String × TypeExpr)) (name : String) :
    freeTypes free name = (free.find? fun entry => entry.1 == name).map fun entry => entry.2 := by
  induction free with
  | nil => rfl
  | cons entry free recurse =>
      obtain ⟨key, type⟩ := entry
      by_cases same : key = name
      · subst same
        simp [freeTypes, Mettapedia.GSLT.LanguageDef.WellSorted.FreeTypeContext.ofList]
      · simpa [freeTypes, Mettapedia.GSLT.LanguageDef.WellSorted.FreeTypeContext.ofList, same] using recurse

theorem freeTypes_computable : CodeComputable₂ freeTypes :=
  (option_map (image := fun (_ : List (String × TypeExpr) × String) (entry : String × TypeExpr) => entry.2)
    (list_find? (members := fun x : List (String × TypeExpr) × String => x.1)
      (test := fun (x : List (String × TypeExpr) × String) (entry : String × TypeExpr) => entry.1 == x.2) fst
      (EngineCoded.stringBEq.comp (pair (fst.comp snd) (snd.comp fst)))) (snd.comp snd)).of_eq
    fun x => (freeTypes_eq x.1 x.2).symm

/-- **Typing claims**: a pattern has a type, arguments fit parameters, elements share a type, a collection type occurs
in a type. Free names are typed by a finite list. -/
inductive Typing where
  | term (free : List (String × TypeExpr)) (bound : List TypeExpr) (pattern : Pattern) (type : TypeExpr)
  | arguments (free : List (String × TypeExpr)) (bound : List TypeExpr) (arguments : List Pattern)
      (parameters : List TermParam)
  | elements (free : List (String × TypeExpr)) (bound : List TypeExpr) (elements : List Pattern) (type : TypeExpr)
  | occurs (kind : CollType) (element type : TypeExpr)

/-- What a typing claim says about a language. -/
def Typing.Holds (language : LanguageDef.Source) : Typing → Prop
  | .term free bound pattern type => HasType language (freeTypes free) bound pattern type
  | .arguments free bound given parameters => ArgumentsHaveTypes language (freeTypes free) bound given parameters
  | .elements free bound members type => ElementsHaveType language (freeTypes free) bound members type
  | .occurs kind element type => CollectionTypeOccurs kind element type

/-- The code of a typing claim: a tag and the code of its fields. -/
def typingCode : Typing → ℕ
  | .term free bound pattern type => Nat.pair 0 (code (free, bound, pattern, type))
  | .arguments free bound arguments parameters => Nat.pair 1 (code (free, bound, arguments, parameters))
  | .elements free bound elements type => Nat.pair 2 (code (free, bound, elements, type))
  | .occurs kind element type => Nat.pair 3 (code (kind, element, type))

instance : Coded Typing := ⟨typingCode⟩

theorem code_typing (claim : Typing) : code claim = typingCode claim := rfl

/-- Reading finite typings of free names. -/
def Decode.free : Decoder (List (String × TypeExpr)) := Decoder.list (Decoder.pair string Decode.typeExpr)
/-- Reading bound contexts. -/
def Decode.types : Decoder (List TypeExpr) := Decoder.list Decode.typeExpr
def Decode.termFields : Decoder (List (String × TypeExpr) × List TypeExpr × Pattern × TypeExpr) :=
  Decoder.pair Decode.free (Decoder.pair Decode.types (Decoder.pair pattern Decode.typeExpr))
def Decode.argumentFields :
    Decoder (List (String × TypeExpr) × List TypeExpr × List Pattern × List TermParam) :=
  Decoder.pair Decode.free (Decoder.pair Decode.types (Decoder.pair patterns (Decoder.list Decode.termParam)))
def Decode.elementFields : Decoder (List (String × TypeExpr) × List TypeExpr × List Pattern × TypeExpr) :=
  Decoder.pair Decode.free (Decoder.pair Decode.types (Decoder.pair patterns Decode.typeExpr))
def Decode.occursFields : Decoder (CollType × TypeExpr × TypeExpr) :=
  Decoder.pair collType (Decoder.pair Decode.typeExpr Decode.typeExpr)

theorem typingTerm_computable : CodeComputable fun x : List (String × TypeExpr) × List TypeExpr × Pattern × TypeExpr =>
    Typing.term x.1 x.2.1 x.2.2.1 x.2.2.2 := Decode.tagged 0 fun _ => rfl
theorem typingArguments_computable :
    CodeComputable fun x : List (String × TypeExpr) × List TypeExpr × List Pattern × List TermParam =>
      Typing.arguments x.1 x.2.1 x.2.2.1 x.2.2.2 := Decode.tagged 1 fun _ => rfl
theorem typingElements_computable :
    CodeComputable fun x : List (String × TypeExpr) × List TypeExpr × List Pattern × TypeExpr =>
      Typing.elements x.1 x.2.1 x.2.2.1 x.2.2.2 := Decode.tagged 2 fun _ => rfl
theorem typingOccurs_computable : CodeComputable fun x : CollType × TypeExpr × TypeExpr =>
    Typing.occurs x.1 x.2.1 x.2.2 := Decode.tagged 3 fun _ => rfl

/-- The typing claim a number codes. -/
def typingOf (n : ℕ) : Typing :=
  if n.unpair.1 = 0 then
    (fun x : List (String × TypeExpr) × List TypeExpr × Pattern × TypeExpr => Typing.term x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Decode.termFields.read n.unpair.2)
  else if n.unpair.1 = 1 then
    (fun x : List (String × TypeExpr) × List TypeExpr × List Pattern × List TermParam =>
      Typing.arguments x.1 x.2.1 x.2.2.1 x.2.2.2) (Decode.argumentFields.read n.unpair.2)
  else if n.unpair.1 = 2 then
    (fun x : List (String × TypeExpr) × List TypeExpr × List Pattern × TypeExpr =>
      Typing.elements x.1 x.2.1 x.2.2.1 x.2.2.2) (Decode.elementFields.read n.unpair.2)
  else
    (fun x : CollType × TypeExpr × TypeExpr => Typing.occurs x.1 x.2.1 x.2.2) (Decode.occursFields.read n.unpair.2)

theorem typingOf_code (claim : Typing) : typingOf (code claim) = claim := by
  cases claim <;> simp [typingOf, code_typing, typingCode, Decoder.read_code]

theorem typingOf_computable : CodeComputable typingOf :=
  (CodeComputable.ite (Decode.tagIs 0) (typingTerm_computable.comp (Decode.termFields.computable.comp Decode.second))
    (CodeComputable.ite (Decode.tagIs 1)
      (typingArguments_computable.comp (Decode.argumentFields.computable.comp Decode.second))
    (CodeComputable.ite (Decode.tagIs 2)
      (typingElements_computable.comp (Decode.elementFields.computable.comp Decode.second))
      (typingOccurs_computable.comp (Decode.occursFields.computable.comp Decode.second))))).of_eq
    fun n => by simp only [decide_eq_true_eq, typingOf]

/-- Reading typing claims. -/
def Decode.typing : Decoder Typing := ⟨typingOf, typingOf_code, typingOf_computable⟩

instance : DecidableEq Typing := fun left right =>
  decidable_of_iff (code left = code right) ⟨fun same => Decode.typing.injective same, fun same => same ▸ rfl⟩

/-! ## Rules -/

/-- **The label of a typing claim**: which rule applies when two could (only for collections: zero for the plain
collection rule, otherwise a declared collection constructor), which grammar rule is used, and the domain hidden by a
substitution. -/
abbrev TypingLabel := ℕ × ℕ × TypeExpr

/-- Reading typing labels. -/
def Decode.typingLabel : Decoder TypingLabel := Decoder.pair Decoder.nat (Decoder.pair Decoder.nat Decode.typeExpr)

def bvarRule (bound : List TypeExpr) (type : TypeExpr) (index : ℕ) : Option (List Typing) :=
  if bound[index]? = some type then some [] else none

def fvarRule (free : List (String × TypeExpr)) (type : TypeExpr) (name : String) : Option (List Typing) :=
  if freeTypes free name = some type then some [] else none

def applyRule (terms : List Signature) (free : List (String × TypeExpr)) (bound : List TypeExpr) (type : TypeExpr)
    (index : ℕ) (constructor : String) (arguments : List Pattern) : Option (List Typing) :=
  (terms[index]?).bind fun s =>
    if s.label = constructor ∧ type = .base s.category ∧ s.usesBare = false then
      some [.arguments free bound arguments s.params]
    else none

def lambdaRule (free : List (String × TypeExpr)) (bound : List TypeExpr) (type : TypeExpr) (body : Pattern) :
    Option (List Typing) :=
  (arrowParts type).map fun parts => [.term free (parts.1 :: bound) body parts.2]

def multiLambdaRule (free : List (String × TypeExpr)) (bound : List TypeExpr) (type : TypeExpr) (arity : ℕ)
    (body : Pattern) : Option (List Typing) :=
  (binderArrowParts type).map fun parts => [.term free (List.replicate arity parts.1 ++ bound) body parts.2]

def substRule (free : List (String × TypeExpr)) (bound : List TypeExpr) (type domain : TypeExpr)
    (body replacement : Pattern) : Option (List Typing) :=
  some [.term free (domain :: bound) body type, .term free bound replacement domain]

def collectionRule (terms : List Signature) (free : List (String × TypeExpr)) (bound : List TypeExpr)
    (type : TypeExpr) (choice index : ℕ) (kind : CollType) (elements : List Pattern) : Option (List Typing) :=
  if choice = 0 then
    (collectionParts type).bind fun parts =>
      if parts.1 = kind then some [.elements free bound elements parts.2] else none
  else
    (terms[index]?).bind fun s => (s.bareElement kind).bind fun element =>
      if type = .base s.category then some [.elements free bound elements element] else none

/-- The rule for a claim that a pattern has a type. -/
def termRule (terms : List Signature) (free : List (String × TypeExpr)) (bound : List TypeExpr) (type : TypeExpr)
    (label : TypingLabel) : Pattern → Option (List Typing)
  | .bvar index => bvarRule bound type index
  | .fvar name => fvarRule free type name
  | .apply constructor arguments => applyRule terms free bound type label.2.1 constructor arguments
  | .lambda _ body => lambdaRule free bound type body
  | .multiLambda arity _ body => multiLambdaRule free bound type arity body
  | .subst body replacement => substRule free bound type label.2.2 body replacement
  | .collection kind elements _ => collectionRule terms free bound type label.1 label.2.1 kind elements

/-- The rule for a claim that arguments fit parameters. -/
def argumentsRule (free : List (String × TypeExpr)) (bound : List TypeExpr) :
    List Pattern → List TermParam → Option (List Typing)
  | [], [] => some []
  | argument :: arguments, parameter :: parameters =>
      if matchesParameterRepresentation? parameter argument = true then
        (parameterType? parameter).map fun expected =>
          [.term free bound argument expected, .arguments free bound arguments parameters]
      else none
  | _, _ => none

/-- The rule for a claim that elements share a type. -/
def elementsRule (free : List (String × TypeExpr)) (bound : List TypeExpr) (type : TypeExpr) :
    List Pattern → Option (List Typing)
  | [] => some []
  | element :: elements => some [.term free bound element type, .elements free bound elements type]

/-- The rule for a claim that a collection type occurs in a type: the choice selects the domain of an arrow (zero) or
its codomain, and a collection type itself (zero) or its element type. -/
def occursRule (kind : CollType) (element : TypeExpr) (choice : ℕ) : TypeExpr → Option (List Typing)
  | .base _ => none
  | .arrow domain codomain =>
      if choice = 0 then some [.occurs kind element domain] else some [.occurs kind element codomain]
  | .multiBinder body => some [.occurs kind element body]
  | .collection outer body =>
      if choice = 0 then (if outer = kind ∧ body = element then some [] else none)
      else some [.occurs kind element body]

/-- **The typing rules**, reading a language through the signatures of its grammar rules. -/
def typingRules (terms : List Signature) : Rules Typing TypingLabel
  | .term free bound pattern type, label => termRule terms free bound type label pattern
  | .arguments free bound arguments parameters, _ => argumentsRule free bound arguments parameters
  | .elements free bound elements type, _ => elementsRule free bound type elements
  | .occurs kind element type, label => occursRule kind element label.1 type

/-! ## Soundness -/

section Soundness

variable (language : LanguageDef.Source)

theorem term_sound {free : List (String × TypeExpr)} {bound : List TypeExpr} {type : TypeExpr}
    {label : TypingLabel} {premises : List Typing} :
    ∀ {pattern : Pattern}, termRule (language.terms.map signature) free bound type label pattern = some premises →
      (∀ premise ∈ premises, premise.Holds language) → HasType language (freeTypes free) bound pattern type
  | .bvar index, found, _ => by
      simp only [termRule, bvarRule] at found
      split_ifs at found with typed
      exact .bvar typed
  | .fvar name, found, _ => by
      simp only [termRule, fvarRule] at found
      split_ifs at found with typed
      exact .fvar typed
  | .apply constructor arguments, found, holds => by
      simp only [termRule, applyRule, List.getElem?_map] at found
      cases rule? : language.terms[label.2.1]? with
      | none => simp [rule?] at found
      | some rule =>
          simp only [rule?, Option.map_some, Option.bind_some] at found
          split_ifs at found with fits
          obtain ⟨sameLabel, sameType, plain⟩ := fits
          simp only [Option.some.injEq] at found
          subst found sameLabel sameType
          exact .constructor (List.mem_of_getElem? rule?)
            (fun uses => Bool.false_ne_true (plain.symm.trans ((usesBare_iff rule).mpr uses)))
            (holds _ (List.mem_singleton_self _))
  | .lambda binder body, found, holds => by
      simp only [termRule, lambdaRule] at found
      cases parts : arrowParts type with
      | none => simp [parts] at found
      | some inner =>
          obtain ⟨domain, codomain⟩ := inner
          simp only [parts, Option.map_some, Option.some.injEq] at found
          subst found
          rw [arrowParts_eq_some.mp parts]
          exact .lambda (holds _ (List.mem_singleton_self _))
  | .multiLambda arity binders body, found, holds => by
      simp only [termRule, multiLambdaRule] at found
      cases parts : binderArrowParts type with
      | none => simp [parts] at found
      | some inner =>
          obtain ⟨domain, codomain⟩ := inner
          simp only [parts, Option.map_some, Option.some.injEq] at found
          subst found
          rw [binderArrowParts_eq_some.mp parts]
          exact .multiLambda (holds _ (List.mem_singleton_self _))
  | .subst body replacement, found, holds => by
      simp only [termRule, substRule, Option.some.injEq] at found
      subst found
      exact .subst (holds (.term free (label.2.2 :: bound) body type) (by simp))
        (holds (.term free bound replacement label.2.2) (by simp))
  | .collection kind elements rest, found, holds => by
      simp only [termRule, collectionRule] at found
      split_ifs at found with plain
      · cases parts : collectionParts type with
        | none => simp [parts] at found
        | some inner =>
            obtain ⟨actual, element⟩ := inner
            simp only [parts, Option.bind_some] at found
            split_ifs at found with same
            simp only [Option.some.injEq] at found
            subst found same
            rw [collectionParts_eq_some.mp parts]
            exact .collection (holds _ (List.mem_singleton_self _))
      · simp only [List.getElem?_map] at found
        cases rule? : language.terms[label.2.1]? with
        | none => simp [rule?] at found
        | some rule =>
            simp only [rule?, Option.map_some, Option.bind_some] at found
            cases element? : (signature rule).bareElement kind with
            | none => simp [element?] at found
            | some element =>
                simp only [element?, Option.bind_some] at found
                split_ifs at found with sameType
                simp only [Option.some.injEq] at found
                subst found sameType
                obtain ⟨name, shape⟩ := (bareElement_iff rule kind element).mp element?
                exact .collectionConstructor (List.mem_of_getElem? rule?) shape (holds _ (List.mem_singleton_self _))

theorem arguments_sound {free : List (String × TypeExpr)} {bound : List TypeExpr} {premises : List Typing} :
    ∀ {arguments : List Pattern} {parameters : List TermParam},
      argumentsRule free bound arguments parameters = some premises →
      (∀ premise ∈ premises, premise.Holds language) →
        ArgumentsHaveTypes language (freeTypes free) bound arguments parameters
  | [], [], _, _ => .nil
  | [], _ :: _, found, _ => by simp [argumentsRule] at found
  | _ :: _, [], found, _ => by simp [argumentsRule] at found
  | argument :: arguments, parameter :: parameters, found, holds => by
      simp only [argumentsRule] at found
      split_ifs at found with fits
      cases expected? : parameterType? parameter with
      | none => simp [expected?] at found
      | some expected =>
          simp only [expected?, Option.map_some, Option.some.injEq] at found
          subst found
          exact .cons ((matchesParameterRepresentation?_eq_true_iff _ _).mp fits) expected?
            (holds (.term free bound argument expected) (by simp))
            (holds (.arguments free bound arguments parameters) (by simp))

theorem elements_sound {free : List (String × TypeExpr)} {bound : List TypeExpr} {type : TypeExpr}
    {premises : List Typing} :
    ∀ {elements : List Pattern}, elementsRule free bound type elements = some premises →
      (∀ premise ∈ premises, premise.Holds language) → ElementsHaveType language (freeTypes free) bound elements type
  | [], _, _ => .nil _ _
  | element :: elements, found, holds => by
      simp only [elementsRule, Option.some.injEq] at found
      subst found
      exact .cons (holds (.term free bound element type) (by simp))
        (holds (.elements free bound elements type) (by simp))

theorem occurs_sound {kind : CollType} {element : TypeExpr} {choice : ℕ} {premises : List Typing} :
    ∀ {type : TypeExpr}, occursRule kind element choice type = some premises →
      (∀ premise ∈ premises, premise.Holds language) → CollectionTypeOccurs kind element type
  | .base _, found, _ => by simp [occursRule] at found
  | .arrow domain codomain, found, holds => by
      simp only [occursRule] at found
      by_cases first : choice = 0
      · simp only [first, ↓reduceIte, Option.some.injEq] at found
        subst found
        exact .domain (holds (.occurs kind element domain) (by simp))
      · simp only [first, ↓reduceIte, Option.some.injEq] at found
        subst found
        exact .codomain (holds (.occurs kind element codomain) (by simp))
  | .multiBinder body, found, holds => by
      simp only [occursRule, Option.some.injEq] at found
      subst found
      exact .binder (holds (.occurs kind element body) (by simp))
  | .collection outer body, found, holds => by
      simp only [occursRule] at found
      by_cases here : choice = 0
      · simp only [here, ↓reduceIte] at found
        by_cases same : outer = kind ∧ body = element
        · obtain ⟨rfl, rfl⟩ := same
          exact .here
        · simp [same] at found
      · simp only [here, ↓reduceIte, Option.some.injEq] at found
        subst found
        exact .element (holds (.occurs kind element body) (by simp))

/-- **Typing evidence is sound**: every derivable claim holds. -/
theorem typing_sound {claim : Typing} (derivable : Derivable (typingRules (language.terms.map signature)) claim) :
    claim.Holds language := by
  induction derivable with
  | @rule claim label premises found _ holds =>
      cases claim with
      | term free bound pattern type => exact term_sound language found holds
      | arguments free bound arguments parameters => exact arguments_sound language found holds
      | elements free bound elements type => exact elements_sound language found holds
      | occurs kind element type => exact occurs_sound language found holds

end Soundness

/-! ## Completeness -/

section Steps

variable {terms : List Signature} {free : List (String × TypeExpr)} {bound : List TypeExpr}

theorem derivable_bvar {index : ℕ} {type : TypeExpr} (found : bound[index]? = some type) :
    Derivable (typingRules terms) (.term free bound (.bvar index) type) :=
  .rule (label := (0, 0, .base "")) (premises := []) (by simp [typingRules, termRule, bvarRule, found]) (by simp)

theorem derivable_fvar {name : String} {type : TypeExpr} (found : freeTypes free name = some type) :
    Derivable (typingRules terms) (.term free bound (.fvar name) type) :=
  .rule (label := (0, 0, .base "")) (premises := []) (by simp [typingRules, termRule, fvarRule, found]) (by simp)

theorem derivable_apply {index : ℕ} {s : Signature} {arguments : List Pattern} (found : terms[index]? = some s)
    (plain : s.usesBare = false) (typed : Derivable (typingRules terms) (.arguments free bound arguments s.params)) :
    Derivable (typingRules terms) (.term free bound (.apply s.label arguments) (.base s.category)) :=
  .rule (label := (0, index, .base "")) (premises := [.arguments free bound arguments s.params])
    (by simp [typingRules, termRule, applyRule, found, plain]) (by simpa using typed)

theorem derivable_lambda {binder : Option String} {body : Pattern} {domain codomain : TypeExpr}
    (typed : Derivable (typingRules terms) (.term free (domain :: bound) body codomain)) :
    Derivable (typingRules terms) (.term free bound (.lambda binder body) (.arrow domain codomain)) :=
  .rule (label := (0, 0, .base "")) (premises := [.term free (domain :: bound) body codomain])
    (by simp [typingRules, termRule, lambdaRule, arrowParts]) (by simpa using typed)

theorem derivable_multiLambda {arity : ℕ} {binders : List String} {body : Pattern} {domain codomain : TypeExpr}
    (typed : Derivable (typingRules terms) (.term free (List.replicate arity domain ++ bound) body codomain)) :
    Derivable (typingRules terms)
      (.term free bound (.multiLambda arity binders body) (.arrow (.multiBinder domain) codomain)) :=
  .rule (label := (0, 0, .base "")) (premises := [.term free (List.replicate arity domain ++ bound) body codomain])
    (by simp [typingRules, termRule, multiLambdaRule, binderArrowParts]) (by simpa using typed)

theorem derivable_subst {body replacement : Pattern} {domain type : TypeExpr}
    (typedBody : Derivable (typingRules terms) (.term free (domain :: bound) body type))
    (typedReplacement : Derivable (typingRules terms) (.term free bound replacement domain)) :
    Derivable (typingRules terms) (.term free bound (.subst body replacement) type) :=
  .rule (label := (0, 0, domain))
    (premises := [.term free (domain :: bound) body type, .term free bound replacement domain])
    (by simp [typingRules, termRule, substRule]) (by simp [typedBody, typedReplacement])

theorem derivable_collection {kind : CollType} {elements : List Pattern} {rest : Option String} {element : TypeExpr}
    (typed : Derivable (typingRules terms) (.elements free bound elements element)) :
    Derivable (typingRules terms) (.term free bound (.collection kind elements rest) (.collection kind element)) :=
  .rule (label := (0, 0, .base "")) (premises := [.elements free bound elements element])
    (by simp [typingRules, termRule, collectionRule, collectionParts]) (by simpa using typed)

theorem derivable_collectionConstructor {index : ℕ} {s : Signature} {kind : CollType} {elements : List Pattern}
    {rest : Option String} {element : TypeExpr} (found : terms[index]? = some s)
    (bare : s.bareElement kind = some element)
    (typed : Derivable (typingRules terms) (.elements free bound elements element)) :
    Derivable (typingRules terms) (.term free bound (.collection kind elements rest) (.base s.category)) :=
  .rule (label := (1, index, .base "")) (premises := [.elements free bound elements element])
    (by simp [typingRules, termRule, collectionRule, found, bare]) (by simpa using typed)

theorem derivable_arguments_nil : Derivable (typingRules terms) (.arguments free bound [] []) :=
  .rule (label := (0, 0, .base "")) (premises := []) (by simp [typingRules, argumentsRule]) (by simp)

theorem derivable_arguments_cons {argument : Pattern} {arguments : List Pattern} {parameter : TermParam}
    {parameters : List TermParam} {expected : TypeExpr}
    (fits : Mettapedia.GSLT.LanguageDef.WellSorted.MatchesParameterRepresentation parameter argument)
    (typedParameter : parameterType? parameter = some expected)
    (head : Derivable (typingRules terms) (.term free bound argument expected))
    (tail : Derivable (typingRules terms) (.arguments free bound arguments parameters)) :
    Derivable (typingRules terms) (.arguments free bound (argument :: arguments) (parameter :: parameters)) :=
  .rule (label := (0, 0, .base ""))
    (premises := [.term free bound argument expected, .arguments free bound arguments parameters])
    (by simp [typingRules, argumentsRule, (matchesParameterRepresentation?_eq_true_iff _ _).mpr fits, typedParameter])
    (by simp [head, tail])

theorem derivable_elements_nil {type : TypeExpr} : Derivable (typingRules terms) (.elements free bound [] type) :=
  .rule (label := (0, 0, .base "")) (premises := []) (by simp [typingRules, elementsRule]) (by simp)

theorem derivable_elements_cons {element : Pattern} {elements : List Pattern} {type : TypeExpr}
    (head : Derivable (typingRules terms) (.term free bound element type))
    (tail : Derivable (typingRules terms) (.elements free bound elements type)) :
    Derivable (typingRules terms) (.elements free bound (element :: elements) type) :=
  .rule (label := (0, 0, .base "")) (premises := [.term free bound element type, .elements free bound elements type])
    (by simp [typingRules, elementsRule]) (by simp [head, tail])

end Steps

theorem occurs_complete {terms : List Signature} {kind : CollType} {element type : TypeExpr}
    (occurs : CollectionTypeOccurs kind element type) : Derivable (typingRules terms) (.occurs kind element type) := by
  induction occurs with
  | here => exact .rule (label := (0, 0, .base "")) (premises := []) (by simp [typingRules, occursRule]) (by simp)
  | @domain domain codomain _ recurse =>
      exact .rule (label := (0, 0, .base "")) (premises := [.occurs kind element domain])
        (by simp [typingRules, occursRule]) (by simpa using recurse)
  | @codomain domain codomain _ recurse =>
      exact .rule (label := (1, 0, .base "")) (premises := [.occurs kind element codomain])
        (by simp [typingRules, occursRule]) (by simpa using recurse)
  | @binder body _ recurse =>
      exact .rule (label := (0, 0, .base "")) (premises := [.occurs kind element body])
        (by simp [typingRules, occursRule]) (by simpa using recurse)
  | @element outer body _ recurse =>
      exact .rule (label := (1, 0, .base "")) (premises := [.occurs kind element body])
        (by simp [typingRules, occursRule]) (by simpa using recurse)

mutual

theorem term_complete (language : LanguageDef.Source) {free : List (String × TypeExpr)} {bound : List TypeExpr}
    {pattern : Pattern} {type : TypeExpr} (typed : HasType language (freeTypes free) bound pattern type) :
    Derivable (typingRules (language.terms.map signature)) (.term free bound pattern type) := by
  cases typed with
  | bvar found => exact derivable_bvar found
  | fvar found => exact derivable_fvar found
  | @constructor bound rule arguments member bare typedArguments =>
      obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
      exact derivable_apply (s := signature rule) (index := index) (by simp [List.getElem?_map, found])
        (Bool.eq_false_iff.mpr fun uses => bare ((usesBare_iff rule).mp uses))
        (arguments_complete language typedArguments)
  | lambda typedBody => exact derivable_lambda (term_complete language typedBody)
  | multiLambda typedBody => exact derivable_multiLambda (term_complete language typedBody)
  | subst typedBody typedReplacement =>
      exact derivable_subst (term_complete language typedBody) (term_complete language typedReplacement)
  | collection typedElements => exact derivable_collection (elements_complete language typedElements)
  | @collectionConstructor bound rule name kind elements rest element member shape typedElements =>
      obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
      exact derivable_collectionConstructor (s := signature rule) (index := index)
        (by simp [List.getElem?_map, found]) ((bareElement_iff rule kind element).mpr ⟨name, shape⟩)
        (elements_complete language typedElements)

theorem arguments_complete (language : LanguageDef.Source) {free : List (String × TypeExpr)} {bound : List TypeExpr}
    {arguments : List Pattern} {parameters : List TermParam}
    (typed : ArgumentsHaveTypes language (freeTypes free) bound arguments parameters) :
    Derivable (typingRules (language.terms.map signature)) (.arguments free bound arguments parameters) := by
  cases typed with
  | nil => exact derivable_arguments_nil
  | cons fits typedParameter typedArgument typedArguments =>
      exact derivable_arguments_cons fits typedParameter (term_complete language typedArgument)
        (arguments_complete language typedArguments)

theorem elements_complete (language : LanguageDef.Source) {free : List (String × TypeExpr)} {bound : List TypeExpr}
    {elements : List Pattern} {type : TypeExpr}
    (typed : ElementsHaveType language (freeTypes free) bound elements type) :
    Derivable (typingRules (language.terms.map signature)) (.elements free bound elements type) := by
  cases typed with
  | nil => exact derivable_elements_nil
  | cons typedElement typedElements =>
      exact derivable_elements_cons (term_complete language typedElement) (elements_complete language typedElements)

end

/-- **Typing evidence is complete**: every claim that holds is derivable. -/
theorem typing_complete (language : LanguageDef.Source) : ∀ claim : Typing, claim.Holds language →
    Derivable (typingRules (language.terms.map signature)) claim
  | .term _ _ _ _, typed => term_complete language typed
  | .arguments _ _ _ _, typed => arguments_complete language typed
  | .elements _ _ _ _, typed => elements_complete language typed
  | .occurs _ _ _, occurs => occurs_complete occurs

/-- **Exactly the true typing claims are derivable.** -/
theorem typing_iff (language : LanguageDef.Source) (claim : Typing) :
    Derivable (typingRules (language.terms.map signature)) claim ↔ claim.Holds language :=
  ⟨typing_sound language, typing_complete language claim⟩

/-- Whatever context types the free names of a pattern, a finite list typing them does as well. -/
theorem term_iff (language : LanguageDef.Source) (bound : List TypeExpr) (pattern : Pattern) (type : TypeExpr) :
    (∃ free, HasType language free bound pattern type) ↔
      ∃ free, Derivable (typingRules (language.terms.map signature)) (.term free bound pattern type) := by
  constructor
  · rintro ⟨free, typed⟩
    exact ⟨free.entriesOn pattern.freeFvarNames, term_complete language
      ((Mettapedia.GSLT.LanguageDef.WellSorted.HasType.finiteFree_iff language free bound pattern type).mpr typed)⟩
  · rintro ⟨free, derivable⟩
    exact ⟨freeTypes free, typing_sound language derivable⟩

/-- A bound variable has the type its context gives it; with an empty context it has none. -/
theorem typing_examples (language : LanguageDef.Source) :
    Derivable (typingRules (language.terms.map signature)) (.term [] [.base "A"] (.bvar 0) (.base "A")) ∧
      ¬ Derivable (typingRules (language.terms.map signature)) (.term [] [] (.bvar 0) (.base "A")) := by
  refine ⟨derivable_bvar rfl, fun derivable => ?_⟩
  have typed : HasType language (freeTypes []) [] (.bvar 0) (.base "A") := typing_sound language derivable
  cases typed with
  | bvar found => simp at found

/-! ## Checking is computable -/

theorem replicate_computable {β : Type} [Coded β] {count : α → ℕ} {value : α → β} (hCount : CodeComputable count)
    (hValue : CodeComputable value) : CodeComputable fun a => List.replicate (count a) (value a) :=
  (list_map (image := fun a (_ : ℕ) => value a) (list_range hCount) (hValue.comp fst)).of_eq fun a => by
    simp [List.map_const']

theorem bvarRule_computable : CodeComputable fun x : List TypeExpr × TypeExpr × ℕ => bvarRule x.1 x.2.1 x.2.2 :=
  (CodeComputable.ite (optionTypeDecEq.comp (pair (getElem?_computable fst (snd.comp snd))
      (option_some (fst.comp snd)))) (const (some [])) (const none)).of_eq fun _ => by
    simp only [bvarRule, decide_eq_true_eq]

theorem fvarRule_computable :
    CodeComputable fun x : List (String × TypeExpr) × TypeExpr × String => fvarRule x.1 x.2.1 x.2.2 :=
  (CodeComputable.ite (optionTypeDecEq.comp (pair (freeTypes_computable.comp (pair fst (snd.comp snd)))
      (option_some (fst.comp snd)))) (const (some [])) (const none)).of_eq fun _ => by
    simp only [fvarRule, decide_eq_true_eq]

/-- What the rule for an application reads. -/
abbrev ApplyInput := List Signature × List (String × TypeExpr) × List TypeExpr × TypeExpr × ℕ × String × List Pattern

theorem applyRule_computable : CodeComputable fun x : ApplyInput =>
    applyRule x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 := by
  have free : CodeComputable fun x : ApplyInput => x.2.1 := fst.comp snd
  have bound : CodeComputable fun x : ApplyInput => x.2.2.1 := fst.comp (snd.comp snd)
  have type : CodeComputable fun x : ApplyInput => x.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have index : CodeComputable fun x : ApplyInput => x.2.2.2.2.1 := fst.comp (snd.comp (snd.comp (snd.comp snd)))
  have constructor : CodeComputable fun x : ApplyInput => x.2.2.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))
  have arguments : CodeComputable fun x : ApplyInput => x.2.2.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))
  have test : CodeComputable₂ fun (x : ApplyInput) (s : Signature) =>
      decide (s.label = x.2.2.2.2.2.1) && (decide (x.2.2.2.1 = .base s.category) && !s.usesBare) :=
    CodeComputable.and (stringDecEq.comp (pair (signature_label.comp snd) (constructor.comp fst)))
      (CodeComputable.and (typeDecEq.comp (pair (type.comp fst) (Decode.base_computable.comp (signature_category.comp snd))))
        (CodeComputable.not (usesBare_computable.comp snd)))
  exact (bindOf (fun (x : ApplyInput) (s : Signature) =>
      if s.label = x.2.2.2.2.2.1 ∧ x.2.2.2.1 = .base s.category ∧ s.usesBare = false then
        some [Typing.arguments x.2.1 x.2.2.1 x.2.2.2.2.2.2 s.params] else none)
    (getElem?_computable fst index)
    ((CodeComputable.ite test (option_some (list_cons (typingArguments_computable.comp
        (pair (free.comp fst) (pair (bound.comp fst) (pair (arguments.comp fst) (signature_params.comp snd)))))
        list_nil)) (const none)).of_eq fun _ => by simp [Bool.and_eq_true, decide_eq_true_eq])).of_eq fun _ => rfl

theorem lambdaRule_computable : CodeComputable fun x : List (String × TypeExpr) × List TypeExpr × TypeExpr × Pattern =>
    lambdaRule x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  mapOf (fun (x : List (String × TypeExpr) × List TypeExpr × TypeExpr × Pattern) (parts : TypeExpr × TypeExpr) =>
      [Typing.term x.1 (parts.1 :: x.2.1) x.2.2.2 parts.2])
    (arrowParts_computable.comp (fst.comp (snd.comp snd)))
    (list_cons (typingTerm_computable.comp (pair (fst.comp fst) (pair (list_cons (fst.comp snd) (fst.comp (snd.comp fst)))
      (pair (snd.comp (snd.comp (snd.comp fst))) (snd.comp snd))))) list_nil)

theorem multiLambdaRule_computable :
    CodeComputable fun x : List (String × TypeExpr) × List TypeExpr × TypeExpr × ℕ × Pattern =>
      multiLambdaRule x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 :=
  mapOf (fun (x : List (String × TypeExpr) × List TypeExpr × TypeExpr × ℕ × Pattern) (parts : TypeExpr × TypeExpr) =>
      [Typing.term x.1 (List.replicate x.2.2.2.1 parts.1 ++ x.2.1) x.2.2.2.2 parts.2])
    (binderArrowParts_computable.comp (fst.comp (snd.comp snd)))
    (list_cons (typingTerm_computable.comp (pair (fst.comp fst)
      (pair (list_append (replicate_computable (fst.comp (snd.comp (snd.comp (snd.comp fst)))) (fst.comp snd))
        (fst.comp (snd.comp fst)))
      (pair (snd.comp (snd.comp (snd.comp (snd.comp fst)))) (snd.comp snd))))) list_nil)

theorem substRule_computable :
    CodeComputable fun x : List (String × TypeExpr) × List TypeExpr × TypeExpr × TypeExpr × Pattern × Pattern =>
      substRule x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 :=
  option_some (list_cons (typingTerm_computable.comp (pair fst (pair (list_cons (fst.comp (snd.comp (snd.comp snd)))
      (fst.comp snd)) (pair (fst.comp (snd.comp (snd.comp (snd.comp snd)))) (fst.comp (snd.comp snd))))))
    (list_cons (typingTerm_computable.comp (pair fst (pair (fst.comp snd)
      (pair (snd.comp (snd.comp (snd.comp (snd.comp snd)))) (fst.comp (snd.comp (snd.comp snd))))))) list_nil))

/-- What the rule for a collection reads. -/
abbrev CollectionInput :=
  List Signature × List (String × TypeExpr) × List TypeExpr × TypeExpr × ℕ × ℕ × CollType × List Pattern

theorem collectionRule_computable : CodeComputable fun x : CollectionInput =>
    collectionRule x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 := by
  have free : CodeComputable fun x : CollectionInput => x.2.1 := fst.comp snd
  have bound : CodeComputable fun x : CollectionInput => x.2.2.1 := fst.comp (snd.comp snd)
  have type : CodeComputable fun x : CollectionInput => x.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have choice : CodeComputable fun x : CollectionInput => x.2.2.2.2.1 := fst.comp (snd.comp (snd.comp (snd.comp snd)))
  have index : CodeComputable fun x : CollectionInput => x.2.2.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))
  have kind : CodeComputable fun x : CollectionInput => x.2.2.2.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))))
  have elements : CodeComputable fun x : CollectionInput => x.2.2.2.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))))
  have claimOf : ∀ {δ : Type} [Coded δ] {input : δ → CollectionInput} {element : δ → TypeExpr},
      CodeComputable input → CodeComputable element → CodeComputable fun d =>
        some [Typing.elements (input d).2.1 (input d).2.2.1 (input d).2.2.2.2.2.2.2 (element d)] :=
    fun hInput hElement => option_some (list_cons (typingElements_computable.comp (pair (free.comp hInput)
      (pair (bound.comp hInput) (pair (elements.comp hInput) hElement)))) list_nil)
  have plain : CodeComputable fun x : CollectionInput => (collectionParts x.2.2.2.1).bind fun parts =>
      if parts.1 = x.2.2.2.2.2.2.1 then some [Typing.elements x.2.1 x.2.2.1 x.2.2.2.2.2.2.2 parts.2] else none :=
    bindOf (fun (x : CollectionInput) (parts : CollType × TypeExpr) =>
        if parts.1 = x.2.2.2.2.2.2.1 then some [Typing.elements x.2.1 x.2.2.1 x.2.2.2.2.2.2.2 parts.2] else none)
      (collectionParts_computable.comp type)
      ((CodeComputable.ite (collTypeDecEq.comp (pair (fst.comp snd) (kind.comp fst))) (claimOf fst (snd.comp snd))
        (const none)).of_eq fun _ => by simp only [decide_eq_true_eq])
  have declared : CodeComputable fun x : CollectionInput => (x.1[x.2.2.2.2.2.1]?).bind fun s =>
      (s.bareElement x.2.2.2.2.2.2.1).bind fun element =>
        if x.2.2.2.1 = .base s.category then some [Typing.elements x.2.1 x.2.2.1 x.2.2.2.2.2.2.2 element] else none :=
    bindOf (fun (x : CollectionInput) (s : Signature) => (s.bareElement x.2.2.2.2.2.2.1).bind fun element =>
        if x.2.2.2.1 = .base s.category then some [Typing.elements x.2.1 x.2.2.1 x.2.2.2.2.2.2.2 element] else none)
      (getElem?_computable fst index)
      (bindOf (fun (y : CollectionInput × Signature) (element : TypeExpr) =>
          if y.1.2.2.2.1 = .base y.2.category then some [Typing.elements y.1.2.1 y.1.2.2.1 y.1.2.2.2.2.2.2.2 element]
          else none)
        (bareElement_computable.comp (pair snd (kind.comp fst)))
        ((CodeComputable.ite (typeDecEq.comp (pair (type.comp (fst.comp fst))
            (Decode.base_computable.comp (signature_category.comp (snd.comp fst)))))
          (claimOf (fst.comp fst) snd) (const none)).of_eq fun _ => by simp only [decide_eq_true_eq]))
  exact (CodeComputable.ite (nat_eq choice (const 0)) plain declared).of_eq fun _ => by
    simp only [collectionRule, decide_eq_true_eq]

/-- What the rule for a typing claim about a pattern reads besides the pattern. -/
abbrev TermInput := List Signature × List (String × TypeExpr) × List TypeExpr × TypeExpr × TypingLabel

theorem termRule_computable : CodeComputable fun x : TermInput × Pattern =>
    termRule x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2 := by
  have terms : CodeComputable fun x : TermInput × Pattern => x.1.1 := fst.comp fst
  have free : CodeComputable fun x : TermInput × Pattern => x.1.2.1 := fst.comp (snd.comp fst)
  have bound : CodeComputable fun x : TermInput × Pattern => x.1.2.2.1 := fst.comp (snd.comp (snd.comp fst))
  have type : CodeComputable fun x : TermInput × Pattern => x.1.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp fst)))
  have label : CodeComputable fun x : TermInput × Pattern => x.1.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp fst)))
  exact (casesOn (pattern := fun x : TermInput × Pattern => x.2)
    (onBVar := fun x index => bvarRule x.1.2.2.1 x.1.2.2.2.1 index)
    (onFVar := fun x name => fvarRule x.1.2.1 x.1.2.2.2.1 name)
    (onApply := fun x constructor arguments =>
      applyRule x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.2.1 constructor arguments)
    (onLambda := fun x _ body => lambdaRule x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 body)
    (onMultiLambda := fun x arity _ body => multiLambdaRule x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 arity body)
    (onSubst := fun x body replacement => substRule x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.2.2 body replacement)
    (onCollection := fun x kind elements _ =>
      collectionRule x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2.1 kind elements)
    snd
    (bvarRule_computable.comp (pair (bound.comp fst) (pair (type.comp fst) snd)))
    (fvarRule_computable.comp (pair (free.comp fst) (pair (type.comp fst) snd)))
    (applyRule_computable.comp (pair (terms.comp fst) (pair (free.comp fst) (pair (bound.comp fst)
      (pair (type.comp fst) (pair ((fst.comp snd).comp (label.comp fst)) snd))))))
    (lambdaRule_computable.comp (pair (free.comp fst) (pair (bound.comp fst) (pair (type.comp fst)
      (snd.comp snd)))))
    (multiLambdaRule_computable.comp (pair (free.comp fst) (pair (bound.comp fst) (pair (type.comp fst)
      (pair (fst.comp snd) (snd.comp (snd.comp snd)))))))
    (substRule_computable.comp (pair (free.comp fst) (pair (bound.comp fst) (pair (type.comp fst)
      (pair ((snd.comp snd).comp (label.comp fst)) snd)))))
    (collectionRule_computable.comp (pair (terms.comp fst) (pair (free.comp fst) (pair (bound.comp fst)
      (pair (type.comp fst) (pair (fst.comp (label.comp fst)) (pair ((fst.comp snd).comp (label.comp fst))
        (pair (fst.comp snd) (fst.comp (snd.comp snd))))))))))).of_eq fun x => by
    rcases x with ⟨input, pattern⟩
    cases pattern <;> rfl

theorem argumentsRule_computable :
    CodeComputable fun x : (List (String × TypeExpr) × List TypeExpr) × List Pattern × List TermParam =>
      argumentsRule x.1.1 x.1.2 x.2.1 x.2.2 := by
  have arguments : CodeComputable fun x : (List (String × TypeExpr) × List TypeExpr) × List Pattern × List TermParam =>
      x.2.1 := fst.comp snd
  have parameters : CodeComputable fun x : (List (String × TypeExpr) × List TypeExpr) × List Pattern ×
      List TermParam => x.2.2 := snd.comp snd
  have argument := list_getD (.bvar 0) arguments (const 0)
  have parameter := list_getD (.simple "" (.base "")) parameters (const 0)
  have consCase : CodeComputable fun x : (List (String × TypeExpr) × List TypeExpr) × List Pattern × List TermParam =>
      if matchesParameterRepresentation? (x.2.2.getD 0 (.simple "" (.base ""))) (x.2.1.getD 0 (.bvar 0)) = true then
        (parameterType? (x.2.2.getD 0 (.simple "" (.base "")))).map fun expected =>
          [Typing.term x.1.1 x.1.2 (x.2.1.getD 0 (.bvar 0)) expected,
            Typing.arguments x.1.1 x.1.2 x.2.1.tail x.2.2.tail]
      else none :=
    CodeComputable.ite (matchesRepresentation_computable.comp (pair parameter argument))
      (mapOf (fun (x : (List (String × TypeExpr) × List TypeExpr) × List Pattern × List TermParam)
          (expected : TypeExpr) => [Typing.term x.1.1 x.1.2 (x.2.1.getD 0 (.bvar 0)) expected,
            Typing.arguments x.1.1 x.1.2 x.2.1.tail x.2.2.tail])
        (parameterType_computable.comp parameter)
        (list_cons (typingTerm_computable.comp (pair (fst.comp (fst.comp fst)) (pair (snd.comp (fst.comp fst))
          (pair (argument.comp fst) snd))))
          (list_cons (typingArguments_computable.comp (pair (fst.comp (fst.comp fst)) (pair (snd.comp (fst.comp fst))
            (pair (list_tail (arguments.comp fst)) (list_tail (parameters.comp fst)))))) list_nil)))
      (const none)
  exact (CodeComputable.ite (CodeComputable.and (isEmpty_computable'.comp arguments)
      (isEmpty_computable'.comp parameters)) (const (some []))
    (CodeComputable.ite (CodeComputable.or (isEmpty_computable'.comp arguments)
      (isEmpty_computable'.comp parameters)) (const none) consCase)).of_eq fun x => by
    rcases x with ⟨context, arguments, parameters⟩
    cases arguments <;> cases parameters <;> rfl

theorem elementsRule_computable :
    CodeComputable fun x : (List (String × TypeExpr) × List TypeExpr × TypeExpr) × List Pattern =>
      elementsRule x.1.1 x.1.2.1 x.1.2.2 x.2 :=
  (CodeComputable.ite (isEmpty_computable'.comp snd) (const (some []))
    (option_some (list_cons (typingTerm_computable.comp (pair (fst.comp fst) (pair (fst.comp (snd.comp fst))
      (pair (list_getD (.bvar 0) snd (const 0)) (snd.comp (snd.comp fst))))))
      (list_cons (typingElements_computable.comp (pair (fst.comp fst) (pair (fst.comp (snd.comp fst))
        (pair (list_tail snd) (snd.comp (snd.comp fst)))))) list_nil)))).of_eq fun x => by
    rcases x with ⟨context, elements⟩
    cases elements <;> simp [elementsRule]

theorem occursRule_computable :
    CodeComputable fun x : (CollType × TypeExpr × ℕ) × TypeExpr => occursRule x.1.1 x.1.2.1 x.1.2.2 x.2 :=
  (typeExpr_cases (type := fun x : (CollType × TypeExpr × ℕ) × TypeExpr => x.2)
    (onBase := fun _ _ => none)
    (onArrow := fun x domain codomain => if x.1.2.2 = 0 then some [Typing.occurs x.1.1 x.1.2.1 domain]
      else some [Typing.occurs x.1.1 x.1.2.1 codomain])
    (onBinder := fun x body => some [Typing.occurs x.1.1 x.1.2.1 body])
    (onCollection := fun x outer body => if x.1.2.2 = 0 then
        (if outer = x.1.1 ∧ body = x.1.2.1 then some [] else none)
      else some [Typing.occurs x.1.1 x.1.2.1 body])
    snd (const none)
    ((CodeComputable.ite (nat_eq (snd.comp (snd.comp (fst.comp fst))) (const 0))
      (option_some (list_cons (typingOccurs_computable.comp (pair (fst.comp (fst.comp fst))
        (pair (fst.comp (snd.comp (fst.comp fst))) (fst.comp snd)))) list_nil))
      (option_some (list_cons (typingOccurs_computable.comp (pair (fst.comp (fst.comp fst))
        (pair (fst.comp (snd.comp (fst.comp fst))) (snd.comp snd)))) list_nil))).of_eq fun _ => by
      simp only [decide_eq_true_eq])
    (option_some (list_cons (typingOccurs_computable.comp (pair (fst.comp (fst.comp fst))
      (pair (fst.comp (snd.comp (fst.comp fst))) snd))) list_nil))
    ((CodeComputable.ite (nat_eq (snd.comp (snd.comp (fst.comp fst))) (const 0))
      (CodeComputable.ite (CodeComputable.and (collTypeDecEq.comp (pair (fst.comp snd) (fst.comp (fst.comp fst))))
          (typeDecEq.comp (pair (snd.comp snd) (fst.comp (snd.comp (fst.comp fst)))))) (const (some []))
        (const none))
      (option_some (list_cons (typingOccurs_computable.comp (pair (fst.comp (fst.comp fst))
        (pair (fst.comp (snd.comp (fst.comp fst))) (snd.comp snd)))) list_nil))).of_eq fun _ => by
      simp only [decide_eq_true_eq, Bool.and_eq_true])).of_eq fun x => by
    rcases x with ⟨context, type⟩
    cases type <;> rfl

/-- **Checking a typing rule is computable on codes**, uniformly in the signature list. -/
theorem typingRules_computable :
    CodeComputable fun x : List Signature × Typing × TypingLabel => typingRules x.1 x.2.1 x.2.2 := by
  have tag : CodeComputable fun x : List Signature × Typing × TypingLabel => (code x.2.1).unpair.1 :=
    Decode.first.comp (code_computable.comp (fst.comp snd))
  have payload : CodeComputable fun x : List Signature × Typing × TypingLabel => (code x.2.1).unpair.2 :=
    Decode.second.comp (code_computable.comp (fst.comp snd))
  have termFields := Decode.termFields.computable.comp payload
  have argumentFields := Decode.argumentFields.computable.comp payload
  have elementFields := Decode.elementFields.computable.comp payload
  have occursFields := Decode.occursFields.computable.comp payload
  have label : CodeComputable fun x : List Signature × Typing × TypingLabel => x.2.2 := snd.comp snd
  exact (CodeComputable.ite (nat_eq tag (const 0))
    (termRule_computable.comp (pair (pair fst (pair (fst.comp termFields) (pair (fst.comp (snd.comp termFields))
      (pair (snd.comp (snd.comp (snd.comp termFields))) label)))) (fst.comp (snd.comp (snd.comp termFields)))))
    (CodeComputable.ite (nat_eq tag (const 1))
      (argumentsRule_computable.comp (pair (pair (fst.comp argumentFields) (fst.comp (snd.comp argumentFields)))
        (pair (fst.comp (snd.comp (snd.comp argumentFields))) (snd.comp (snd.comp (snd.comp argumentFields))))))
    (CodeComputable.ite (nat_eq tag (const 2))
      (elementsRule_computable.comp (pair (pair (fst.comp elementFields) (pair (fst.comp (snd.comp elementFields))
        (snd.comp (snd.comp (snd.comp elementFields))))) (fst.comp (snd.comp (snd.comp elementFields)))))
      (occursRule_computable.comp (pair (pair (fst.comp occursFields) (pair (fst.comp (snd.comp occursFields))
        (fst.comp label))) (snd.comp (snd.comp occursFields))))))).of_eq fun x => by
    rcases x with ⟨terms, claim, label⟩
    cases claim <;> simp [typingRules, code_typing, typingCode, Decoder.read_code]

#print axioms typing_sound
#print axioms typing_complete
#print axioms term_iff
#print axioms typingRules_computable

end Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform
