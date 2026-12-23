module

public import Mettapedia.OSLF.MeTTaIL.PatternEnumeration
public import Mettapedia.OSLF.MeTTaIL.PatternCoded
public import Mettapedia.OSLF.MeTTaIL.Match

/-!
# The enumeration of syntax, read on codes

The finite search lists `PatternEnumeration.initial` read numbers as strings, patterns and bindings through a
numbering of their own, which is not the structural code of `PatternCode`. Every number reads as some value
(`decode_string`, `decode_pattern`, `decode_bindings`), and the code of what a number reads as is computable: a string
is read character by character, and a pattern within a fuel on the number, as `Rank.termAt` reads it
(`readCode_eq`). So the finite search lists of bindings are computable on codes (`initial_bindings_computable`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.PatternEnumeration

open Mettapedia.Computability Syntax PatternCode
open Encodable (decode)
open Denumerable (ofNat)
open CodeComputable

/-! ## Every number reads as a value -/

/-- Lists of values that every number reads as are read member by member. -/
theorem decode_list {α : Type} [Encodable α] (read : ℕ → α) (total : ∀ n, (decode n : Option α) = some (read n))
    (n : ℕ) : (decode n : Option (List α)) = some ((ofNat (List ℕ) n).map read) := by
  induction n using Nat.strong_induction_on with
  | _ n recurse =>
    cases n with
    | zero => simp
    | succ n =>
      have shorter : n.unpair.2 < n + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le n)
      show (decode (Nat.succ n) : Option (List α)) = some ((ofNat (List ℕ) (Nat.succ n)).map read)
      rw [Encodable.decode_list_succ, total, recurse _ shorter, Denumerable.list_ofNat_succ, Denumerable.ofNat_nat]
      rfl

theorem decode_char (n : ℕ) : (decode n : Option Char) = some (Char.ofNat n) := rfl

/-- The string a number reads as. -/
def stringRead (n : ℕ) : String := String.ofList ((ofNat (List ℕ) n).map Char.ofNat)

theorem decode_string (n : ℕ) : (decode n : Option String) = some (stringRead n) := by
  change (decode n : Option (List Char)).bind (some ∘ String.ofList) = _
  rw [decode_list Char.ofNat decode_char n]
  rfl

/-- The optional string a number reads as. -/
def optionRead (n : ℕ) : Option String := if n = 0 then none else some (stringRead (n - 1))

theorem decode_optionString (n : ℕ) : (decode n : Option (Option String)) = some (optionRead n) := by
  cases n with
  | zero => rfl
  | succ n =>
    show (decode (Nat.succ n) : Option (Option String)) = _
    rw [Encodable.decode_option_succ, decode_string]
    rfl

/-- The strings a number reads as. -/
def stringsRead (n : ℕ) : List String := (ofNat (List ℕ) n).map stringRead

theorem decode_strings (n : ℕ) : (decode n : Option (List String)) = some (stringsRead n) :=
  decode_list stringRead decode_string n

/-- The collection kind a number reads as. -/
def kindRead (n : ℕ) : CollType := match n with | 0 => .vec | 1 => .hashBag | _ => .hashSet

theorem decode_kind (n : ℕ) : (decode n : Option CollType) = some (kindRead n) := rfl

/-- The tag and the three fields a number reads as. -/
def fields (i : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (i.unpair.1, i.unpair.2.unpair.1, i.unpair.2.unpair.2.unpair.1, i.unpair.2.unpair.2.unpair.2)

theorem readAs_node (i : ℕ) : readAs Rank.Node (0, 0, 0, 0) i = fields i := by
  simp [readAs, fields]

theorem readAs_pair (k : ℕ) : readAs (ℕ × ℕ) (0, 0) k = (k.unpair.1, k.unpair.2) := by
  simp [readAs]

/-- The pattern a number reads as: a fuel and a number, read as `Rank.termAt` reads them. -/
def patternRead (n : ℕ) : Pattern := PatternCountability.decode (Rank.termAt n.unpair.1 n.unpair.2)

theorem decode_pattern (n : ℕ) : (decode n : Option Pattern) = some (patternRead n) := by
  change ((decode n : Option (ℕ × ℕ)).bind (some ∘ fun k => Rank.termAt k.1 k.2)).bind
    (some ∘ PatternCountability.decode) = _
  simp [patternRead]

/-- The bindings a number reads as. -/
def bindingsRead (n : ℕ) : Match.Bindings :=
  (ofNat (List ℕ) n).map fun m => (stringRead m.unpair.1, patternRead m.unpair.2)

theorem decode_bindings (n : ℕ) : (decode n : Option Match.Bindings) = some (bindingsRead n) :=
  decode_list (fun m => (stringRead m.unpair.1, patternRead m.unpair.2))
    (fun m => by simp [Encodable.decode_prod_val, decode_string, decode_pattern]) n

/-- **The finite search list of bindings reads every number up to the rank.** -/
theorem initial_bindings (rank : ℕ) : initial Match.Bindings rank = (List.range (rank + 1)).map bindingsRead := by
  simp only [initial, decode_bindings]
  exact congrFun List.filterMap_eq_map' _

/-! ## The codes of what a number reads as -/

/-- A number read as a character, as a number. -/
def charRead (n : ℕ) : ℕ := if n.isValidChar then n else 0

theorem charListCode_eq (chars : List Char) : charListCode chars = Encodable.encode (chars.map Char.toNat) := by
  induction chars with
  | nil => rfl
  | cons c cs recurse => rw [charListCode, recurse, List.map_cons, Encodable.encode_list_cons]; rfl

/-- The code of the string a number reads as. -/
def stringCodeOf (n : ℕ) : ℕ := Encodable.encode ((ofNat (List ℕ) n).map charRead)

theorem code_stringRead (n : ℕ) : stringCode (stringRead n) = stringCodeOf n := by
  simp only [stringCode, stringRead, String.toList_ofList, charListCode_eq, List.map_map, stringCodeOf]
  congr 1
  exact List.map_congr_left fun m _ => Char.toNat_ofNat m

/-- The code of the optional string a number reads as. -/
def optionCodeOf (n : ℕ) : ℕ := if n = 0 then Nat.pair 0 0 else Nat.pair 1 (stringCodeOf (n - 1))

theorem code_optionRead (n : ℕ) : optionStringCode (optionRead n) = optionCodeOf n := by
  unfold optionRead optionCodeOf
  by_cases zero : n = 0
  · simp [zero, optionStringCode]
  · simp [zero, optionStringCode, code_stringRead]

/-- The code of the strings a number reads as. -/
def stringsCodeOf (n : ℕ) : ℕ := Encodable.encode ((ofNat (List ℕ) n).map stringCodeOf)

theorem stringListCode_eq (strings : List String) :
    stringListCode strings = Encodable.encode (strings.map stringCode) := by
  induction strings with
  | nil => rfl
  | cons s ss recurse => rw [stringListCode, recurse, List.map_cons, Encodable.encode_list_cons]; rfl

theorem code_stringsRead (n : ℕ) : stringListCode (stringsRead n) = stringsCodeOf n := by
  rw [stringListCode_eq, stringsRead, List.map_map, stringsCodeOf]
  congr 1
  exact List.map_congr_left fun m _ => code_stringRead m

/-- The code of the collection kind a number reads as. -/
def kindCodeOf (n : ℕ) : ℕ := if n = 0 then 0 else if n = 1 then 1 else 2

theorem code_kindRead (n : ℕ) : collectionCode (kindRead n) = kindCodeOf n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 => rfl

/-- What reading a number as a term (`false`) or as arguments (`true`) asks of the fuel below. -/
def readCalls (x : Bool × ℕ) : List (Bool × ℕ) :=
  if x.1 then [(false, (x.2 - 1).unpair.1), (true, (x.2 - 1).unpair.2)]
  else [(false, (fields x.2).2.1), (false, (fields x.2).2.2.1), (false, (fields x.2).2.2.2),
    (true, (fields x.2).2.2.1)]

/-- The code of what a number reads as, from the codes of what it asks. -/
def readCombine (x : Bool × ℕ) (values : List ℕ) : ℕ :=
  if x.1 then (if x.2 = 0 then 0 else Nat.succ (Nat.pair (values.getD 0 0) (values.getD 1 0)))
  else if (fields x.2).1 = 0 then Nat.pair 0 (fields x.2).2.1
  else if (fields x.2).1 = 1 then Nat.pair 1 (stringCodeOf (fields x.2).2.1)
  else if (fields x.2).1 = 2 then Nat.pair 2 (Nat.pair (stringCodeOf (fields x.2).2.1) (values.getD 3 0))
  else if (fields x.2).1 = 3 then Nat.pair 3 (Nat.pair (optionCodeOf (fields x.2).2.1) (values.getD 1 0))
  else if (fields x.2).1 = 4 then
    Nat.pair 4 (Nat.pair (fields x.2).2.1 (Nat.pair (stringsCodeOf (fields x.2).2.2.1) (values.getD 2 0)))
  else if (fields x.2).1 = 5 then Nat.pair 5 (Nat.pair (values.getD 0 0) (values.getD 1 0))
  else Nat.pair 6 (Nat.pair (kindCodeOf (fields x.2).2.1) (Nat.pair (values.getD 3 0) (optionCodeOf (fields x.2).2.2.2)))

/-- The code of what a number reads as, within a fuel: a term (`false`) or arguments (`true`). -/
def readCode : ℕ → Bool × ℕ → ℕ
  | 0, x => if x.1 then 0 else Nat.pair 0 0
  | n + 1, x => readCombine x ((readCalls x).map (readCode n))

/-- **The code of what a number reads as is read within the same fuel.** -/
theorem readCode_eq : ∀ n : ℕ,
    (∀ i, readCode n (false, i) = patternCode (PatternCountability.decode (Rank.termAt n i))) ∧
      ∀ k, readCode n (true, k) = patternListCode (PatternCountability.decodeArguments (Rank.spineAt n k))
  | 0 => ⟨fun _ => rfl, fun _ => rfl⟩
  | n + 1 => by
      obtain ⟨terms, spines⟩ := readCode_eq n
      refine ⟨fun i => ?_, fun k => ?_⟩
      · simp only [readCode, readCalls, readCombine, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
          List.getD_cons_zero, List.getD_cons_succ, terms, spines, Rank.termAt, readAs_node]
        rcases fields i with ⟨tag, a, b, c⟩
        rcases tag with _ | _ | _ | _ | _ | _ | tag
        · rfl
        · simp [PatternCountability.decode, patternCode, ← code_stringRead, readAs, decode_string]
        · simp [PatternCountability.decode, patternCode, ← code_stringRead, readAs, decode_string]
        · simp [PatternCountability.decode, patternCode, ← code_optionRead, readAs, decode_optionString]
        · simp [PatternCountability.decode, patternCode, ← code_stringsRead, readAs, decode_strings]
        · simp [PatternCountability.decode, patternCode]
        · simp [PatternCountability.decode, patternCode, ← code_kindRead, ← code_optionRead, readAs,
            decode_kind, decode_optionString]
      · cases k with
        | zero => rfl
        | succ k =>
          simp only [readCode, readCalls, readCombine, ↓reduceIte, List.map_cons, List.map_nil, List.getD_cons_zero,
            List.getD_cons_succ, terms, spines, Rank.spineAt, readAs_pair, Nat.add_sub_cancel, Nat.succ_ne_zero]
          rfl

/-! ## Computability -/

theorem recode {α β γ : Type} [Coded α] [Coded β] [Coded γ] {f : α → β} {g : α → γ} (hf : CodeComputable f)
    (same : ∀ a, code (g a) = code (f a)) : CodeComputable g := by
  obtain ⟨track, computable, tracks⟩ := hf
  exact ⟨track, computable, fun a => by rw [tracks, same]⟩

theorem natPair_computable {α : Type} [Coded α] {f g : α → ℕ} (hf : CodeComputable f) (hg : CodeComputable g) :
    CodeComputable fun a => Nat.pair (f a) (g a) :=
  (of_computable₂ Primrec₂.natPair.to_comp).comp (pair hf hg)

theorem unpairFst_computable : CodeComputable fun n : ℕ => n.unpair.1 :=
  of_computable (Primrec.fst.comp Primrec.unpair).to_comp

theorem unpairSnd_computable : CodeComputable fun n : ℕ => n.unpair.2 :=
  of_computable (Primrec.snd.comp Primrec.unpair).to_comp

theorem ofNat_computable : CodeComputable (ofNat (List ℕ)) :=
  ⟨_root_.id, Computable.id, fun n => by rw [code_list, list_map_code_nat, Denumerable.encode_ofNat]; rfl⟩

theorem encode_computable {α : Type} [Coded α] {f : α → List ℕ} (hf : CodeComputable f) :
    CodeComputable fun a => Encodable.encode (f a) :=
  recode hf fun a => by rw [code_list, list_map_code_nat]; rfl

theorem charRead_computable : CodeComputable charRead :=
  (CodeComputable.ite (CodeComputable.or (nat_lt id (const 0xd800))
    (CodeComputable.and (nat_lt (const 0xdfff) id) (nat_lt id (const 0x110000)))) id (const 0)).of_eq fun n => by
    unfold charRead Nat.isValidChar
    by_cases low : n < 0xd800
    · simp [low]
    · by_cases high : 0xdfff < n ∧ n < 0x110000 <;> simp [low, high]

theorem stringCodeOf_computable : CodeComputable stringCodeOf :=
  encode_computable (list_map ofNat_computable (charRead_computable.comp snd))

theorem optionCodeOf_computable : CodeComputable optionCodeOf :=
  (CodeComputable.ite (nat_eq id (const 0)) (const (Nat.pair 0 0))
    (natPair_computable (const 1) (stringCodeOf_computable.comp (nat_sub id (const 1))))).of_eq fun n => by
    unfold optionCodeOf
    by_cases zero : n = 0 <;> simp [zero]

theorem stringsCodeOf_computable : CodeComputable stringsCodeOf :=
  encode_computable (list_map ofNat_computable (stringCodeOf_computable.comp snd))

theorem kindCodeOf_computable : CodeComputable kindCodeOf :=
  (CodeComputable.ite (nat_eq id (const 0)) (const 0)
    (CodeComputable.ite (nat_eq id (const 1)) (const 1) (const 2))).of_eq fun n => by
    unfold kindCodeOf
    by_cases zero : n = 0 <;> by_cases one : n = 1 <;> simp [zero, one]

theorem fields_computable : CodeComputable fields :=
  pair unpairFst_computable (pair (unpairFst_computable.comp unpairSnd_computable)
    (pair (unpairFst_computable.comp (unpairSnd_computable.comp unpairSnd_computable))
      (unpairSnd_computable.comp (unpairSnd_computable.comp unpairSnd_computable))))

theorem readCalls_computable : CodeComputable₂ fun (_ : ℕ) (x : Bool × ℕ) => readCalls x := by
  have below : CodeComputable fun y : ℕ × Bool × ℕ => y.2.2 - 1 := nat_sub (snd.comp snd) (const 1)
  have read : CodeComputable fun y : ℕ × Bool × ℕ => fields y.2.2 := fields_computable.comp (snd.comp snd)
  exact CodeComputable.ite (fst.comp snd)
    (list_cons (pair (const false) (unpairFst_computable.comp below))
      (list_cons (pair (const true) (unpairSnd_computable.comp below)) list_nil))
    (list_cons (pair (const false) (fst.comp (snd.comp read)))
      (list_cons (pair (const false) (fst.comp (snd.comp (snd.comp read))))
        (list_cons (pair (const false) (snd.comp (snd.comp (snd.comp read))))
          (list_cons (pair (const true) (fst.comp (snd.comp (snd.comp read)))) list_nil))))

theorem readCombine_computable :
    CodeComputable fun y : ℕ × (Bool × ℕ) × List ℕ => readCombine y.2.1 y.2.2 := by
  have read : CodeComputable fun y : ℕ × (Bool × ℕ) × List ℕ => fields y.2.1.2 :=
    fields_computable.comp (snd.comp (fst.comp snd))
  have tag := fst.comp read
  have a := fst.comp (snd.comp read)
  have b := fst.comp (snd.comp (snd.comp read))
  have c := snd.comp (snd.comp (snd.comp read))
  have value : ∀ j : ℕ, CodeComputable fun y : ℕ × (Bool × ℕ) × List ℕ => y.2.2.getD j 0 :=
    fun j => list_getD 0 (snd.comp snd) (const j)
  have is : ∀ j : ℕ, CodeComputable fun y : ℕ × (Bool × ℕ) × List ℕ => decide ((fields y.2.1.2).1 = j) :=
    fun j => nat_eq tag (const j)
  refine (CodeComputable.ite (fst.comp (fst.comp snd))
    (CodeComputable.ite (nat_eq (snd.comp (fst.comp snd)) (const 0)) (const 0)
      (nat_add (natPair_computable (value 0) (value 1)) (const 1)))
    (CodeComputable.ite (is 0) (natPair_computable (const 0) a)
    (CodeComputable.ite (is 1) (natPair_computable (const 1) (stringCodeOf_computable.comp a))
    (CodeComputable.ite (is 2) (natPair_computable (const 2)
      (natPair_computable (stringCodeOf_computable.comp a) (value 3)))
    (CodeComputable.ite (is 3) (natPair_computable (const 3)
      (natPair_computable (optionCodeOf_computable.comp a) (value 1)))
    (CodeComputable.ite (is 4) (natPair_computable (const 4)
      (natPair_computable a (natPair_computable (stringsCodeOf_computable.comp b) (value 2))))
    (CodeComputable.ite (is 5) (natPair_computable (const 5) (natPair_computable (value 0) (value 1)))
      (natPair_computable (const 6) (natPair_computable (kindCodeOf_computable.comp a)
        (natPair_computable (value 3) (optionCodeOf_computable.comp c))))))))))).of_eq fun y => ?_
  simp only [readCombine, decide_eq_true_eq, Nat.succ_eq_add_one]

theorem readCode_computable : CodeComputable₂ readCode :=
  fuel (base := fun x => if x.1 then 0 else Nat.pair 0 0) (calls := fun _ x => readCalls x)
    (combine := fun _ x values => readCombine x values) (fun _ => rfl) (fun _ _ => rfl)
    (CodeComputable.ite fst (const 0) (const (Nat.pair 0 0))) readCalls_computable readCombine_computable

theorem patternRead_computable : CodeComputable patternRead :=
  recode (readCode_computable.comp (pair unpairFst_computable (pair (const false) unpairSnd_computable)))
    fun n => (readCode_eq n.unpair.1).1 n.unpair.2 ▸ rfl

theorem stringRead_computable : CodeComputable stringRead :=
  recode stringCodeOf_computable fun n => code_stringRead n

theorem bindingsRead_computable : CodeComputable bindingsRead := by
  have image : CodeComputable fun p : ℕ × ℕ => (stringRead p.2.unpair.1, patternRead p.2.unpair.2) :=
    pair (stringRead_computable.comp (unpairFst_computable.comp snd))
      (patternRead_computable.comp (unpairSnd_computable.comp snd))
  exact (list_map (image := fun (_ : ℕ) (m : ℕ) => (stringRead m.unpair.1, patternRead m.unpair.2))
    ofNat_computable image).of_eq fun _ => rfl

/-- **The finite search lists of bindings are computable on codes.** -/
theorem initial_bindings_computable : CodeComputable (initial Match.Bindings) :=
  (list_map (list_range (nat_add id (const 1))) (bindingsRead_computable.comp snd)).of_eq fun rank =>
    (initial_bindings rank).symm

#print axioms readCode_eq
#print axioms initial_bindings_computable

end Mettapedia.OSLF.MeTTaIL.PatternEnumeration
