module

public import Mettapedia.GSLT.Compilation.DemandSaturation
public import Mettapedia.GSLT.Compilation.Uniform.DemandRules

/-!
# Computing the external premises of compiled clauses

The compiler asks for relation answers and checks freshness on its encoded
syntax. Decode the requests, use the source's actual relation and freshness
functions, and encode their outputs. The decoded term is checked against
the original code, and authored encodings pass that check.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.DemandPremises

open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep
open Mettapedia.GSLT.Compilation.Uniform.DemandRules (premiseRelations)
open Mettapedia.GSLT.Compilation.Uniform.QueryPremises (queryRows)
open Mettapedia.GSLT.Compilation.DemandSaturation (AnswerSource)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.Substitution (checkFreshness)
open Mettapedia.OSLF.MeTTaIL.PatternCode (collectionCode)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions.Executable (Builtins)

def readChars (code : ℕ) : List Char :=
  if zero : code = 0 then [] else
    Char.ofNat (code % 1114113 - 1) :: readChars (code / 1114113)
termination_by code
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero zero) (by decide)

private theorem readChars_encoded (characters : List Char) : readChars (charsCode characters) = characters := by
  induction characters with
  | nil => rw [charsCode, readChars]; rfl
  | cons char rest ih =>
      have bound := char_toNat_lt char
      have positive : charsCode (char :: rest) ≠ 0 := by simp [charsCode]
      have digit : charsCode (char :: rest) % 1114113 - 1 = char.toNat := by
        simp only [charsCode]
        omega
      have tail : charsCode (char :: rest) / 1114113 = charsCode rest := by
        simp only [charsCode]
        omega
      rw [readChars, dite_eq_right positive, digit, tail, Char.ofNat_toNat, ih]

def checkedDecode {A B : Type} [DecidableEq B] (raw : B → Option A)
    (encode : A → B) (code : B) : Option A :=
  do
    let value ← raw code
    if encode value = code then some value else none

private theorem checkedDecode_sound {A B : Type} [DecidableEq B] {raw : B → Option A}
    {encode : A → B} {code : B} {value : A} (decoded : checkedDecode raw encode code = some value) :
    encode value = code := by
  unfold checkedDecode at decoded
  obtain ⟨found, _, checked⟩ := Option.bind_eq_some_iff.mp decoded
  split at checked
  · obtain rfl := Option.some.inj checked
    assumption
  · cases checked

def decodeName : ℕ → Option String :=
  checkedDecode (fun code => some (String.ofList (readChars code))) labelCode

@[simp] theorem decodeName_encoded (name : String) : decodeName (labelCode name) = some name := by
  simp [decodeName, checkedDecode, labelCode, readChars_encoded]

def readNumber : Expr → Option ℕ
  | .sym 0 => some 0
  | .app (.sym 1) tail => Nat.succ <$> readNumber tail
  | _ => none

@[simp] private theorem readNumber_encoded (number : ℕ) : readNumber (numeral number) = some number := by
  induction number with
  | zero => rfl
  | succ number ih => simp [numeral, readNumber, ih]

def readOptionalName : Expr → Option (Option String)
  | .sym 0 => some none
  | .code (.sym label) => some <$> decodeName label
  | _ => none

@[simp] private theorem readOptionalName_encoded (name : Option String) :
    readOptionalName (optionRow name) = some name := by
  cases name <;> simp [readOptionalName, optionRow]

def readNames : Expr → Option (List String)
  | .sym 0 => some []
  | .app (.sym label) tail => List.cons <$> decodeName label <*> readNames tail
  | _ => none

@[simp] private theorem readNames_encoded (names : List String) : readNames (namesRow names) = some names := by
  induction names with
  | nil => rfl
  | cons name names ih => simp [readNames, namesRow, ih]

def readCollection : ℕ → Option CollType
  | 0 => some .vec
  | 1 => some .hashBag
  | 2 => some .hashSet
  | _ => none

@[simp] private theorem readCollection_encoded (kind : CollType) :
    readCollection (collectionCode kind) = some kind := by
  cases kind <;> rfl

mutual
  def readPattern : Expr → Option Pattern
    | .app (.sym 0) index => .bvar <$> readNumber index
    | .app (.sym 1) (.sym name) => .fvar <$> decodeName name
    | .app (.sym 2) (.app (.sym label) args) => .apply <$> decodeName label <*> readPatterns args
    | .app (.sym 3) (.app binder body) => .lambda <$> readOptionalName binder <*> readPattern body
    | .app (.sym 4) (.app arity (.app binders body)) =>
        .multiLambda <$> readNumber arity <*> readNames binders <*> readPattern body
    | .app (.sym 5) (.app body value) => .subst <$> readPattern body <*> readPattern value
    | .app (.sym 6) (.app (.sym kind) (.app elements rest)) =>
        .collection <$> readCollection kind <*> readPatterns elements <*> readOptionalName rest
    | _ => none

  def readPatterns : Expr → Option (List Pattern)
    | .sym 0 => some []
    | .app term tail => List.cons <$> readPattern term <*> readPatterns tail
    | _ => none
end

mutual
  private theorem readPattern_encoded : ∀ term : Pattern, readPattern (encode term) = some term
    | .bvar _ => by simp [encode, readPattern]
    | .fvar _ => by simp [encode, readPattern]
    | .apply _ arguments => by simp [encode, readPattern, readPatterns_encoded arguments]
    | .lambda _ body => by simp [encode, readPattern, readPattern_encoded body]
    | .multiLambda _ _ body => by simp [encode, readPattern, readPattern_encoded body]
    | .subst body value => by simp [encode, readPattern, readPattern_encoded body, readPattern_encoded value]
    | .collection _ elements _ => by simp [encode, readPattern, readPatterns_encoded elements]

  private theorem readPatterns_encoded : ∀ terms : List Pattern, readPatterns (encodeList terms) = some terms
    | [] => rfl
    | term :: terms => by simp [encodeList, readPatterns, readPattern_encoded term, readPatterns_encoded terms]
end

def decodePattern : Expr → Option Pattern := checkedDecode readPattern encode
def decodePatterns : Expr → Option (List Pattern) := checkedDecode readPatterns encodeList

@[simp] theorem decodePattern_encoded (term : Pattern) : decodePattern (encode term) = some term := by
  simp [decodePattern, checkedDecode, readPattern_encoded]

@[simp] theorem decodePatterns_encoded (terms : List Pattern) : decodePatterns (encodeList terms) = some terms := by
  simp [decodePatterns, checkedDecode, readPatterns_encoded]

/-- Interpret exactly the two external premise forms of the compiler.
Their argument lengths distinguish relational queries from freshness. -/
def builtins (relEnv : RelationEnv) (language : LanguageDef.Source) : Builtins :=
  fun relation args => match args with
  | [request] =>
      match decodeName relation, decodePatterns request with
      | some name, some request => (queryRows relEnv language name request).map encodeList
      | _, _ => []
  | [name, term] =>
      match decodePattern name, decodePattern term with
      | some (.fvar name), some term =>
          if checkFreshness { varName := name, term := term } then [.sym 0] else []
      | _, _ => []
  | _ => []

theorem builtins_iff (relEnv : RelationEnv) (language : LanguageDef.Source) (name : ℕ) (args : List Expr) (value : Expr) :
    (builtins relEnv language).relates name args value ↔ premiseRelations relEnv language name args value := by
  constructor
  · intro present
    change value ∈ builtins relEnv language name args at present
    unfold builtins at present
    split at present
    next request =>
      split at present
      next relation asked decodedName decodedRequest =>
        obtain ⟨row, found, rfl⟩ := List.mem_map.mp present
        exact .inl ⟨relation, asked, row, (checkedDecode_sound decodedName).symm,
          congrArg List.singleton (checkedDecode_sound decodedRequest).symm, rfl, found⟩
      next => exact False.elim (List.not_mem_nil present)
    next rawName rawTerm =>
      split at present
      next name term decodedName decodedTerm =>
        split at present
        next fresh =>
          exact .inr ⟨name, term, congrArg₂ (fun a b => [a, b])
            (checkedDecode_sound decodedName).symm (checkedDecode_sound decodedTerm).symm,
            List.mem_singleton.mp present, fresh⟩
        next => exact False.elim (List.not_mem_nil present)
      next => exact False.elim (List.not_mem_nil present)
    next => exact False.elim (List.not_mem_nil present)
  · rintro (⟨relation, request, row, rfl, rfl, rfl, present⟩ |
      ⟨name, term, rfl, rfl, fresh⟩)
    · simpa [Builtins.relates, builtins] using
        List.mem_map_of_mem (f := encodeList) present
    · simp [Builtins.relates, builtins, fresh]

/-- The finite descriptions returned for a call are directly executable.
The relation agreement is used only in the three semantic fields. -/
def source (relEnv : RelationEnv) (language : LanguageDef.Source) : AnswerSource (premiseRelations relEnv language) :=
  let provider := AnswerSource.finite (builtins relEnv language)
  { answers := provider.answers
    exhausted := provider.exhausted
    sound := fun n key args v h => (builtins_iff relEnv language key args v).mp (provider.sound n key args v h)
    complete := fun key args v h => provider.complete key args v ((builtins_iff relEnv language key args v).mpr h)
    monotone := provider.monotone
    exhaustion_sound := fun n key args done_ v h =>
      provider.exhaustion_sound n key args done_ v ((builtins_iff relEnv language key args v).mpr h)
    exhaustion_monotone := provider.exhaustion_monotone }

theorem source_answers (relEnv : RelationEnv) (language : LanguageDef.Source) (budget : Nat) :
    (source relEnv language).answers budget = builtins relEnv language := rfl

theorem source_exhausted (relEnv : RelationEnv) (language : LanguageDef.Source) (budget key : Nat) (args : List Expr) :
    (source relEnv language).exhausted budget key args = true := rfl

end Mettapedia.GSLT.Compilation.DemandPremises
