module

public import Mettapedia.OSLF.MeTTaIL.EngineCoded.ReferencePremises
public import Mettapedia.OSLF.MeTTaIL.PatternCodeRecursion

/-!
# Reading numbers as syntax, computably on codes

Every number is read as a string, a pattern, bindings or a witness, and the code of a value is read as that value
(`Decoder`). Reading is computable on codes: the code of what a number is read as is a computable function of the
number. A pattern or a witness is read by recursion within a fuel on the codes of its immediate parts, which are
smaller than its own code (`readPatternWithin_code`, `readWitnessWithin_code`).

So the values read from the numbers below a bound form a list computable on codes, and every value is in that list
from one more than its code on (`Decoder.upTo_computable`, `Decoder.mem_upTo`). A definition by cases on a witness
is computable on codes when each case is (`witness_cases`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic

open Mettapedia.Computability
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (Bindings)
open Mettapedia.OSLF.MeTTaIL.PatternCode
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Witness)
open Mettapedia.OSLF.MeTTaIL.EngineCoded (witnessCode witnessListCode witnessListCode_eq base_computable
  premiseStep_computable rule_computable forAll_computable fvar_computable)
open CodeComputable

/-- **A reading of numbers as values** that reads the code of each value as that value, computably on codes. -/
structure Decoder (α : Type) [Coded α] where
  read : ℕ → α
  read_code : ∀ value, read (code value) = value
  computable : CodeComputable read

namespace Decoder

variable {α β : Type} [Coded α] [Coded β]

theorem unpair_fst : CodeComputable fun n : ℕ => n.unpair.1 :=
  of_computable (Primrec.fst.comp Primrec.unpair).to_comp

theorem unpair_snd : CodeComputable fun n : ℕ => n.unpair.2 :=
  of_computable (Primrec.snd.comp Primrec.unpair).to_comp

/-- A number read as the list of numbers it encodes. -/
theorem numbers_computable : CodeComputable fun n : ℕ => (Denumerable.ofNat (List ℕ) n : List ℕ) :=
  ⟨fun n => n, Computable.id, fun n => by
    rw [code_list, list_map_code_nat, Denumerable.encode_ofNat]; rfl⟩

def nat : Decoder ℕ := ⟨fun n => n, fun _ => rfl, CodeComputable.id⟩

def pair (left : Decoder α) (right : Decoder β) : Decoder (α × β) where
  read n := (left.read n.unpair.1, right.read n.unpair.2)
  read_code value := by rw [code_pair, Nat.unpair_pair, left.read_code, right.read_code]
  computable := (left.computable.comp unpair_fst).pair (right.computable.comp unpair_snd)

def list (member : Decoder α) : Decoder (List α) where
  read n := (Denumerable.ofNat (List ℕ) n).map member.read
  read_code values := by
    rw [ofNat_code_list, List.map_map]
    simp [Function.comp_def, member.read_code]
  computable := list_map numbers_computable (member.computable.comp snd)

/-- The values read from the numbers below a bound. -/
def upTo (decoder : Decoder α) (bound : ℕ) : List α := (List.range bound).map decoder.read

theorem upTo_computable (decoder : Decoder α) : CodeComputable decoder.upTo :=
  list_map (list_range CodeComputable.id) (decoder.computable.comp snd)

/-- **Every value is read below every bound beyond its code.** -/
theorem mem_upTo (decoder : Decoder α) (value : α) {bound : ℕ} (beyond : code value < bound) :
    value ∈ decoder.upTo bound :=
  List.mem_map.mpr ⟨code value, List.mem_range.mpr beyond, decoder.read_code value⟩

end Decoder

/-! ## Strings, names and collection kinds -/

/-- The code of the character a number is read as. -/
def charValue (n : ℕ) : ℕ :=
  if (decide (n < 0xd800) || (decide (0xdfff < n) && decide (n < 0x110000))) then n else 0

theorem toNat_ofNat (n : ℕ) : (Char.ofNat n).toNat = charValue n := by
  unfold Char.ofNat charValue
  by_cases valid : n.isValidChar
  · have yes : (decide (n < 0xd800) || (decide (0xdfff < n) && decide (n < 0x110000))) = true := by
      simpa [Nat.isValidChar] using valid
    simp only [valid, yes, ↓reduceDIte, ↓reduceIte]
    rfl
  · have no : (decide (n < 0xd800) || (decide (0xdfff < n) && decide (n < 0x110000))) = false := by
      simpa [Nat.isValidChar] using valid
    simp only [valid, no, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    rfl

theorem charValue_computable : CodeComputable charValue :=
  (CodeComputable.ite (or (nat_lt CodeComputable.id (const 0xd800))
    (and (nat_lt (const 0xdfff) CodeComputable.id) (nat_lt CodeComputable.id (const 0x110000))))
    CodeComputable.id (const 0)).of_eq fun _ => rfl

theorem charListCode_eq : ∀ characters : List Char,
    charListCode characters = Encodable.encode (characters.map Char.toNat)
  | [] => rfl
  | character :: characters => by
      rw [charListCode, List.map_cons, Encodable.encode_list_cons, charListCode_eq characters]
      rfl

def string : Decoder String where
  read n := String.ofList ((Denumerable.ofNat (List ℕ) n).map Char.ofNat)
  read_code value := by
    rw [code_string, stringCode, charListCode_eq, Denumerable.ofNat_encode, List.map_map]
    rw [show (Char.ofNat ∘ Char.toNat) = id from funext Char.ofNat_toNat, List.map_id, String.ofList_toList]
  computable := by
    obtain ⟨track, computable, tracks⟩ :=
      list_map (image := fun _ c => charValue c) Decoder.numbers_computable (charValue_computable.comp snd)
    refine ⟨track, computable, fun n => ?_⟩
    rw [tracks n, code_list, code_string, stringCode, String.toList_ofList, charListCode_eq, List.map_map,
      List.map_map]
    congr 1
    exact List.map_congr_left fun c _ => (toNat_ofNat c).symm

theorem read_stringCode (name : String) : string.read (stringCode name) = name := string.read_code name

theorem someString_computable : CodeComputable fun name : String => (some name : Option String) :=
  ⟨fun n => Nat.pair 1 n, Primrec₂.natPair.to_comp.comp (Computable.const 1) Computable.id, fun _ => rfl⟩

def optionString : Decoder (Option String) where
  read n := if n.unpair.1 = 1 then some (string.read n.unpair.2) else none
  read_code value := by
    cases value with
    | none => simp [optionStringCode]
    | some name => simp [optionStringCode, read_stringCode]
  computable :=
    (CodeComputable.ite (nat_eq Decoder.unpair_fst (const 1))
      (someString_computable.comp (string.computable.comp Decoder.unpair_snd)) (const none)).of_eq
      fun n => by by_cases tag : n.unpair.1 = 1 <;> simp [tag]

theorem read_optionStringCode (name : Option String) : optionString.read (optionStringCode name) = name :=
  optionString.read_code name

def strings : Decoder (List String) := Decoder.list string

theorem read_stringListCode (names : List String) : strings.read (stringListCode names) = names := by
  rw [← code_strings]; exact strings.read_code names

def collType : Decoder CollType where
  read n := if n = 0 then .vec else if n = 1 then .hashBag else .hashSet
  read_code kind := by cases kind <;> rfl
  computable :=
    (CodeComputable.ite (nat_eq CodeComputable.id (const 0)) (const .vec)
      (CodeComputable.ite (nat_eq CodeComputable.id (const 1)) (const .hashBag) (const .hashSet))).of_eq
      fun n => by by_cases zero : n = 0 <;> by_cases one : n = 1 <;> simp [zero, one]

theorem read_collectionCode (kind : CollType) : collType.read (collectionCode kind) = kind := collType.read_code kind

/-! ## Patterns -/

/-- The codes of the immediate parts of the pattern a number codes. -/
def patternCalls (n : ℕ) : List ℕ :=
  if n.unpair.1 = 2 then Denumerable.ofNat (List ℕ) n.unpair.2.unpair.2
  else if n.unpair.1 = 3 then [n.unpair.2.unpair.2]
  else if n.unpair.1 = 4 then [n.unpair.2.unpair.2.unpair.2]
  else if n.unpair.1 = 5 then [n.unpair.2.unpair.1, n.unpair.2.unpair.2]
  else if n.unpair.1 = 6 then Denumerable.ofNat (List ℕ) n.unpair.2.unpair.2.unpair.1
  else []

/-- The pattern a number codes, from the patterns its immediate parts code. -/
def patternNode (n : ℕ) (parts : List Pattern) : Pattern :=
  if n.unpair.1 = 0 then .bvar n.unpair.2
  else if n.unpair.1 = 1 then .fvar (string.read n.unpair.2)
  else if n.unpair.1 = 2 then .apply (string.read n.unpair.2.unpair.1) parts
  else if n.unpair.1 = 3 then .lambda (optionString.read n.unpair.2.unpair.1) (parts.getD 0 (.bvar 0))
  else if n.unpair.1 = 4 then
    .multiLambda n.unpair.2.unpair.1 (strings.read n.unpair.2.unpair.2.unpair.1) (parts.getD 0 (.bvar 0))
  else if n.unpair.1 = 5 then .subst (parts.getD 0 (.bvar 0)) (parts.getD 1 (.bvar 0))
  else if n.unpair.1 = 6 then
    .collection (collType.read n.unpair.2.unpair.1) parts (optionString.read n.unpair.2.unpair.2.unpair.2)
  else .bvar 0

/-- Reading a pattern within a fuel. -/
def readPatternWithin : ℕ → ℕ → Pattern
  | 0, _ => .bvar 0
  | fuel + 1, n => patternNode n ((patternCalls n).map (readPatternWithin fuel))

private theorem tagIs (tag : ℕ) : CodeComputable fun n : ℕ => decide (n.unpair.1 = tag) :=
  nat_eq Decoder.unpair_fst (const tag)

private theorem field {f : ℕ → ℕ} (hf : Computable f) : CodeComputable f := of_computable hf

private theorem p_ : Computable fun n : ℕ => n.unpair.2 := (Primrec.snd.comp Primrec.unpair).to_comp
private theorem t_ : Computable fun n : ℕ => n.unpair.1 := (Primrec.fst.comp Primrec.unpair).to_comp
private theorem p1_ : Computable fun n : ℕ => n.unpair.2.unpair.1 := t_.comp p_
private theorem p2_ : Computable fun n : ℕ => n.unpair.2.unpair.2 := p_.comp p_
private theorem p21_ : Computable fun n : ℕ => n.unpair.2.unpair.2.unpair.1 := t_.comp p2_
private theorem p22_ : Computable fun n : ℕ => n.unpair.2.unpair.2.unpair.2 := p_.comp p2_
private theorem p221_ : Computable fun n : ℕ => n.unpair.2.unpair.2.unpair.2.unpair.1 := t_.comp p22_
private theorem p222_ : Computable fun n : ℕ => n.unpair.2.unpair.2.unpair.2.unpair.2 := p_.comp p22_

theorem patternCalls_computable : CodeComputable patternCalls :=
  (CodeComputable.ite (tagIs 2) (Decoder.numbers_computable.comp (field p2_))
    (CodeComputable.ite (tagIs 3) (list_cons (field p2_) list_nil)
    (CodeComputable.ite (tagIs 4) (list_cons (field p22_) list_nil)
    (CodeComputable.ite (tagIs 5) (list_cons (field p1_) (list_cons (field p2_) list_nil))
    (CodeComputable.ite (tagIs 6) (Decoder.numbers_computable.comp (field p21_)) list_nil))))).of_eq
    fun n => by simp only [decide_eq_true_eq, patternCalls]

theorem patternNode_computable :
    CodeComputable fun input : ℕ × ℕ × List Pattern => patternNode input.2.1 input.2.2 := by
  have parts : CodeComputable fun input : ℕ × ℕ × List Pattern => input.2.2 := snd.comp snd
  have at' : ∀ {f : ℕ → ℕ}, Computable f → CodeComputable fun input : ℕ × ℕ × List Pattern => f input.2.1 :=
    fun hf => (field hf).comp (fst.comp snd)
  have isTag : ∀ value : ℕ, CodeComputable fun input : ℕ × ℕ × List Pattern =>
      decide (input.2.1.unpair.1 = value) :=
    fun value => nat_eq (at' t_) (const value)
  have part : ∀ index : ℕ, CodeComputable fun input : ℕ × ℕ × List Pattern => input.2.2.getD index (.bvar 0) :=
    fun index => list_getD _ parts (const index)
  refine (CodeComputable.ite (isTag 0) (CodeComputable'.bvar (at' p_))
    (CodeComputable.ite (isTag 1) (fvar_computable.comp (string.computable.comp (at' p_)))
    (CodeComputable.ite (isTag 2) (CodeComputable'.apply (string.computable.comp (at' p1_)) parts)
    (CodeComputable.ite (isTag 3) (CodeComputable'.lambda (optionString.computable.comp (at' p1_)) (part 0))
    (CodeComputable.ite (isTag 4)
      (CodeComputable'.multiLambda (at' p1_) (strings.computable.comp (at' p21_)) (part 0))
    (CodeComputable.ite (isTag 5) (CodeComputable'.subst (part 0) (part 1))
    (CodeComputable.ite (isTag 6) (CodeComputable'.collection (collType.computable.comp (at' p1_)) parts
      (optionString.computable.comp (at' p22_)))
      (CodeComputable'.bvar (const 0))))))))).of_eq fun input => by
    simp only [decide_eq_true_eq, patternNode]

theorem readPatternWithin_computable : CodeComputable₂ readPatternWithin :=
  CodeComputable.fuel (base := fun _ => Pattern.bvar 0) (calls := fun _ n => patternCalls n)
    (combine := fun _ n parts => patternNode n parts) (fun _ => rfl) (fun _ _ => rfl)
    (CodeComputable'.bvar (const 0)) (patternCalls_computable.comp snd) patternNode_computable

theorem readPatternWithin_code (n : ℕ) :
    ∀ pattern : Pattern, patternCode pattern = n → ∀ fuel, n < fuel → readPatternWithin fuel n = pattern := by
  induction n using Nat.strong_induction_on with
  | _ n recurse =>
    intro pattern coded fuel bounded
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    have read : ∀ part : Pattern, patternCode part < n → readPatternWithin fuel (patternCode part) = part :=
      fun part smaller => recurse _ smaller part rfl fuel (by omega)
    have readAll : ∀ parts : List Pattern, (∀ part ∈ parts, patternCode part < n) →
        (parts.map patternCode).map (readPatternWithin fuel) = parts := fun parts smaller => by
      rw [List.map_map]
      exact (List.map_congr_left fun part member => read part (smaller part member)).trans (List.map_id' parts)
    subst coded
    show patternNode _ ((patternCalls _).map (readPatternWithin fuel)) = _
    cases pattern with
    | bvar index => simp [patternNode, patternCode]
    | fvar name => simp [patternNode, patternCode, read_stringCode]
    | apply label arguments =>
        have calls : patternCalls (patternCode (.apply label arguments)) = arguments.map patternCode := by
          simp [patternCalls, patternCode, ofNat_patternListCode]
        rw [calls, readAll arguments fun part member => patternCode_lt_apply member]
        simp [patternNode, patternCode, read_stringCode]
    | lambda binder body =>
        have calls : patternCalls (patternCode (.lambda binder body)) = [patternCode body] := by
          simp [patternCalls, patternCode]
        rw [calls, List.map_singleton, read body (patternCode_lt_lambda binder body)]
        simp [patternNode, patternCode, read_optionStringCode]
    | multiLambda arity binders body =>
        have calls : patternCalls (patternCode (.multiLambda arity binders body)) = [patternCode body] := by
          simp [patternCalls, patternCode]
        rw [calls, List.map_singleton, read body (patternCode_lt_multiLambda arity binders body)]
        simp [patternNode, patternCode, read_stringListCode]
    | subst body replacement =>
        have calls : patternCalls (patternCode (.subst body replacement)) =
            [patternCode body, patternCode replacement] := by
          simp [patternCalls, patternCode]
        rw [calls, List.map_cons, List.map_singleton, read body (patternCode_lt_subst_body body replacement),
          read replacement (patternCode_lt_subst_replacement body replacement)]
        simp [patternNode, patternCode]
    | collection kind elements rest =>
        have calls : patternCalls (patternCode (.collection kind elements rest)) = elements.map patternCode := by
          simp [patternCalls, patternCode, ofNat_patternListCode]
        rw [calls, readAll elements fun part member => patternCode_lt_collection member]
        simp [patternNode, patternCode, read_collectionCode, read_optionStringCode]

def pattern : Decoder Pattern where
  read n := readPatternWithin (n + 1) n
  read_code value := readPatternWithin_code _ value rfl _ (Nat.lt_succ_self _)
  computable := readPatternWithin_computable.comp (pair (nat_add CodeComputable.id (const 1)) CodeComputable.id)

theorem read_patternCode (value : Pattern) : pattern.read (patternCode value) = value := pattern.read_code value

def bindings : Decoder Bindings := Decoder.list (Decoder.pair string pattern)

/-! ## Witnesses -/

/-- Cases on a witness. -/
def caseWitness {β : Type} (onBase : Bindings → β) (onStep : Witness → Pattern → Bindings → Bindings → β)
    (onRule : ℕ → Bindings → List Witness → β) (onForAll : List Witness → β) : Witness → β
  | .base result => onBase result
  | .premiseStep step candidate matched result => onStep step candidate matched result
  | .rule index initial premises => onRule index initial premises
  | .forAll bodies => onForAll bodies

theorem code_witness (witness : Witness) : code witness = witnessCode witness := rfl

/-- **A definition by cases on a witness is computable on codes** when each case is, as a function of the
argument and the constructor's fields. -/
theorem witness_cases {γ β : Type} [Coded γ] [Coded β] {witness : γ → Witness} {onBase : γ → Bindings → β}
    {onStep : γ → Witness → Pattern → Bindings → Bindings → β} {onRule : γ → ℕ → Bindings → List Witness → β}
    {onForAll : γ → List Witness → β} (hWitness : CodeComputable witness) (hBase : CodeComputable₂ onBase)
    (hStep : CodeComputable fun x : γ × Witness × Pattern × Bindings × Bindings =>
      onStep x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (hRule : CodeComputable fun x : γ × ℕ × Bindings × List Witness => onRule x.1 x.2.1 x.2.2.1 x.2.2.2)
    (hForAll : CodeComputable₂ onForAll) :
    CodeComputable fun a => caseWitness (onBase a) (onStep a) (onRule a) (onForAll a) (witness a) := by
  obtain ⟨trackWitness, computableWitness, tracksWitness⟩ := hWitness
  obtain ⟨track0, computable0, tracks0⟩ := hBase
  obtain ⟨track1, computable1, tracks1⟩ := hStep
  obtain ⟨track2, computable2, tracks2⟩ := hRule
  obtain ⟨track3, computable3, tracks3⟩ := hForAll
  let fields : ℕ → ℕ := fun n => Nat.pair n (trackWitness n).unpair.2
  have fieldsComputable : Computable fields :=
    Primrec₂.natPair.to_comp.comp Computable.id (Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp
      computableWitness))
  have tagOf : Computable fun n => (trackWitness n).unpair.1 :=
    Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp computableWitness)
  have isTag : ∀ value : ℕ, Computable fun n => (trackWitness n).unpair.1 == value :=
    fun value => (Primrec.beq.to_comp).comp tagOf (Computable.const value)
  refine ⟨fun n => _root_.cond ((trackWitness n).unpair.1 == 0) (track0 (fields n))
      (_root_.cond ((trackWitness n).unpair.1 == 1) (track1 (fields n))
      (_root_.cond ((trackWitness n).unpair.1 == 2) (track2 (fields n)) (track3 (fields n)))), ?_, ?_⟩
  · exact Computable.cond (isTag 0) (computable0.comp fieldsComputable)
      (Computable.cond (isTag 1) (computable1.comp fieldsComputable)
      (Computable.cond (isTag 2) (computable2.comp fieldsComputable) (computable3.comp fieldsComputable)))
  · intro argument
    beta_reduce
    simp only [fields]
    rw [tracksWitness]
    cases witness argument with
    | base result => simpa [code_witness, witnessCode, code_pair, caseWitness] using tracks0 (argument, result)
    | premiseStep step candidate matched result =>
        simpa [code_witness, witnessCode, code_pair, caseWitness] using
          tracks1 (argument, step, candidate, matched, result)
    | rule index initial premises =>
        simpa [code_witness, witnessCode, code_pair, caseWitness, witnessListCode_eq] using
          tracks2 (argument, index, initial, premises)
    | forAll bodies =>
        simpa [code_witness, witnessCode, code_pair, caseWitness, witnessListCode_eq] using
          tracks3 (argument, bodies)

/-- The codes of the immediate sub-witnesses of the witness a number codes. -/
def witnessCalls (n : ℕ) : List ℕ :=
  if n.unpair.1 = 1 then [n.unpair.2.unpair.1]
  else if n.unpair.1 = 2 then Denumerable.ofNat (List ℕ) n.unpair.2.unpair.2.unpair.2
  else if n.unpair.1 = 3 then Denumerable.ofNat (List ℕ) n.unpair.2
  else []

/-- The witness a number codes, from the witnesses its immediate sub-witnesses code. -/
def witnessNode (n : ℕ) (parts : List Witness) : Witness :=
  if n.unpair.1 = 0 then .base (bindings.read n.unpair.2)
  else if n.unpair.1 = 1 then
    .premiseStep (parts.getD 0 (.base [])) (pattern.read n.unpair.2.unpair.2.unpair.1)
      (bindings.read n.unpair.2.unpair.2.unpair.2.unpair.1) (bindings.read n.unpair.2.unpair.2.unpair.2.unpair.2)
  else if n.unpair.1 = 2 then .rule n.unpair.2.unpair.1 (bindings.read n.unpair.2.unpair.2.unpair.1) parts
  else .forAll parts

def readWitnessWithin : ℕ → ℕ → Witness
  | 0, _ => .base []
  | fuel + 1, n => witnessNode n ((witnessCalls n).map (readWitnessWithin fuel))

theorem witnessCalls_computable : CodeComputable witnessCalls :=
  (CodeComputable.ite (tagIs 1) (list_cons (field p1_) list_nil)
    (CodeComputable.ite (tagIs 2) (Decoder.numbers_computable.comp (field p22_))
    (CodeComputable.ite (tagIs 3) (Decoder.numbers_computable.comp (field p_)) list_nil))).of_eq
    fun n => by simp only [decide_eq_true_eq, witnessCalls]

theorem witnessNode_computable :
    CodeComputable fun input : ℕ × ℕ × List Witness => witnessNode input.2.1 input.2.2 := by
  have parts : CodeComputable fun input : ℕ × ℕ × List Witness => input.2.2 := snd.comp snd
  have at' : ∀ {f : ℕ → ℕ}, Computable f → CodeComputable fun input : ℕ × ℕ × List Witness => f input.2.1 :=
    fun hf => (field hf).comp (fst.comp snd)
  have isTag : ∀ value : ℕ, CodeComputable fun input : ℕ × ℕ × List Witness =>
      decide (input.2.1.unpair.1 = value) :=
    fun value => nat_eq (at' t_) (const value)
  refine (CodeComputable.ite (isTag 0) (base_computable.comp (bindings.computable.comp (at' p_)))
    (CodeComputable.ite (isTag 1) (premiseStep_computable.comp (pair (list_getD (Witness.base []) parts (const 0))
      (pair (pattern.computable.comp (at' p21_)) (pair (bindings.computable.comp (at' p221_))
        (bindings.computable.comp (at' p222_))))))
    (CodeComputable.ite (isTag 2) (rule_computable.comp (pair (at' p1_) (pair (bindings.computable.comp (at' p21_))
      parts)))
      (forAll_computable.comp parts)))).of_eq fun input => by
    simp only [decide_eq_true_eq, witnessNode]

theorem readWitnessWithin_computable : CodeComputable₂ readWitnessWithin :=
  CodeComputable.fuel (base := fun _ => Witness.base []) (calls := fun _ n => witnessCalls n)
    (combine := fun _ n parts => witnessNode n parts) (fun _ => rfl) (fun _ _ => rfl)
    (base_computable.comp (const [])) (witnessCalls_computable.comp snd) witnessNode_computable

theorem lt_encode_of_mem {members : List ℕ} {member : ℕ} (found : member ∈ members) :
    member < Encodable.encode members := by
  induction members with
  | nil => cases found
  | cons head tail recurse =>
      rw [Encodable.encode_list_cons]
      rcases List.mem_cons.mp found with same | later
      · subst same
        exact Nat.lt_succ_of_le (Nat.left_le_pair _ _)
      · exact Nat.lt_succ_of_le ((recurse later).le.trans (Nat.right_le_pair _ _))

theorem witnessCode_lt_list {witness : Witness} {witnesses : List Witness} (member : witness ∈ witnesses) :
    witnessCode witness < witnessListCode witnesses := by
  rw [witnessListCode_eq, code_list]
  exact lt_encode_of_mem (List.mem_map.mpr ⟨witness, member, rfl⟩)

theorem witnessCode_lt_step (step : Witness) (candidate : Pattern) (matched result : Bindings) :
    witnessCode step < witnessCode (.premiseStep step candidate matched result) := by
  rw [witnessCode]
  exact (Nat.left_le_pair _ _).trans_lt (lt_pair_of_pos (tag := 1) (by omega) _)

theorem witnessCode_lt_rule {witness : Witness} (index : ℕ) (initial : Bindings) {premises : List Witness}
    (member : witness ∈ premises) : witnessCode witness < witnessCode (.rule index initial premises) := by
  rw [witnessCode]
  exact (witnessCode_lt_list member).trans_le ((Nat.right_le_pair _ _).trans ((Nat.right_le_pair _ _).trans
    (lt_pair_of_pos (tag := 2) (by omega) _).le))

theorem witnessCode_lt_forAll {witness : Witness} {bodies : List Witness} (member : witness ∈ bodies) :
    witnessCode witness < witnessCode (.forAll bodies) := by
  rw [witnessCode]
  exact (witnessCode_lt_list member).trans (lt_pair_of_pos (tag := 3) (by omega) _)

theorem readWitnessWithin_code (n : ℕ) :
    ∀ witness : Witness, witnessCode witness = n → ∀ fuel, n < fuel → readWitnessWithin fuel n = witness := by
  induction n using Nat.strong_induction_on with
  | _ n recurse =>
    intro witness coded fuel bounded
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    have read : ∀ part : Witness, witnessCode part < n → readWitnessWithin fuel (witnessCode part) = part :=
      fun part smaller => recurse _ smaller part rfl fuel (by omega)
    have readAll : ∀ parts : List Witness, (∀ part ∈ parts, witnessCode part < n) →
        (parts.map witnessCode).map (readWitnessWithin fuel) = parts := fun parts smaller => by
      rw [List.map_map]
      exact (List.map_congr_left fun part member => read part (smaller part member)).trans (List.map_id' parts)
    have listed : ∀ parts : List Witness,
        Denumerable.ofNat (List ℕ) (witnessListCode parts) = parts.map witnessCode := fun parts => by
      rw [witnessListCode_eq, ofNat_code_list]; rfl
    subst coded
    show witnessNode _ ((witnessCalls _).map (readWitnessWithin fuel)) = _
    cases witness with
    | base result =>
        simp only [witnessNode, witnessCode, Nat.unpair_pair, ↓reduceIte]
        rw [bindings.read_code]
    | premiseStep step candidate matched result =>
        have calls : witnessCalls (witnessCode (.premiseStep step candidate matched result)) = [witnessCode step] := by
          simp [witnessCalls, witnessCode]
        rw [calls, List.map_singleton, read step (witnessCode_lt_step step candidate matched result)]
        simp only [witnessNode, witnessCode, Nat.unpair_pair]
        simp [read_patternCode, bindings.read_code]
    | rule index initial premises =>
        have calls : witnessCalls (witnessCode (.rule index initial premises)) = premises.map witnessCode := by
          simp [witnessCalls, witnessCode, listed]
        rw [calls, readAll premises fun part member => witnessCode_lt_rule index initial member]
        simp only [witnessNode, witnessCode, Nat.unpair_pair]
        simp [bindings.read_code]
    | forAll bodies =>
        have calls : witnessCalls (witnessCode (.forAll bodies)) = bodies.map witnessCode := by
          simp [witnessCalls, witnessCode, listed]
        rw [calls, readAll bodies fun part member => witnessCode_lt_forAll member]
        simp [witnessNode, witnessCode]

def witness : Decoder Witness where
  read n := readWitnessWithin (n + 1) n
  read_code value := readWitnessWithin_code _ value rfl _ (Nat.lt_succ_self _)
  computable := readWitnessWithin_computable.comp (pair (nat_add CodeComputable.id (const 1)) CodeComputable.id)

#print axioms Decoder.mem_upTo
#print axioms witness_cases
#print axioms readPatternWithin_code
#print axioms readWitnessWithin_code

end Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic
