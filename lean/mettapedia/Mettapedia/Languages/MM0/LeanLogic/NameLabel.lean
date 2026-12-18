module

public import Lean.Data.Name

/-!
# Uniform Reversible Injective MM0 Theorem Label Encoding (`NameLabel`)

Encodes every `Lean.Name` into a valid MM0 identifier by a single stateless rule,
independent of any base MM0 vocabulary version:
- `.anonymous` encodes as `"_a"` (rejected as a public declaration label by `mm0Label`);
- every component of a non-anonymous name is encoded uniformly, the first included:
  - string component `s` ↦ `"_d" ++ escapeStr s`,
  - numeric component `m` ↦ `"_n" ++ decimal m`,
- where `escapeStr s` walks the UTF-8 bytes of `s`, keeping ASCII `[A-Za-z0-9]`,
  mapping `'_'` to `"_u"`, and mapping every other byte `b` to `"_x"` plus two
  lowercase hexadecimal digits.

Proves (zero `sorry`, strictly standard Lean axioms):
1. `decodeNameLabel_encodeNameLabel`: exact left-inverse roundtrip (`decode (encode n) = some n`),
   hence `encodeNameLabel_injective : Function.Injective encodeNameLabel`.
2. `encodeNameLabel_head_eq_underscore`: every encoded label starts with `'_'`,
   making all labels disjoint from any base MM0 layer obeying the no-leading-underscore convention.
3. `encodeNameLabel_noDoubleUnderscore` / `encodeNameLabel_hasDoubleUnderscore_false`:
   no encoded label contains `"__"`, making base labels, `"__prop"` formation labels,
   and `"__let<i>"` let-obligation labels pairwise disjoint and injective.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.NameLabel

/-- ASCII alphanumeric predicate matching `[A-Za-z0-9]`. -/
def isPlainByte (b : UInt8) : Bool :=
  (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122)

/-- Lowercase hexadecimal digit for `n < 16`. -/
def hexDigitLower (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- Inverse of `hexDigitLower` on lowercase hex characters `'0'..'9'`, `'a'..'f'`. -/
def hexValLower? (c : Char) : Option Nat :=
  let v := c.toNat
  if 48 ≤ v && v ≤ 57 then some (v - 48)
  else if 97 ≤ v && v ≤ 102 then some (v - 87)
  else none

/-- Escape a single UTF-8 byte into `[A-Za-z0-9]`, `"_u"`, or `"_x<hh>"`. -/
def escapeByte (b : UInt8) : List Char :=
  if isPlainByte b then
    [Char.ofNat b.toNat]
  else if b == 95 then
    ['_', 'u']
  else
    ['_', 'x', hexDigitLower (b.toNat / 16), hexDigitLower (b.toNat % 16)]

/-- Escape a list of UTF-8 bytes. -/
def escapeBytes (bs : List UInt8) : List Char :=
  bs.flatMap escapeByte

/-- Escape a `String` over its UTF-8 bytes. -/
def escapeStr (s : String) : String :=
  String.ofList (escapeBytes s.toUTF8.data.toList)

/-- Decimal digit character for `d < 10`. -/
def decDigitChar (d : Nat) : Char :=
  Char.ofNat (48 + d)

/-- Inverse of `decDigitChar` on `'0'..'9'`. -/
def decDigitVal? (c : Char) : Option Nat :=
  let v := c.toNat
  if 48 ≤ v && v ≤ 57 then some (v - 48) else none

/-- Canonical decimal digits of a `Nat`. -/
def encodeNatDec (n : Nat) : List Char :=
  if _ : n < 10 then [decDigitChar n]
  else encodeNatDec (n / 10) ++ [decDigitChar (n % 10)]
termination_by n

/-- Canonical decimal string of a `Nat` (matches standard decimal notation). -/
def encodeNatDecStr (n : Nat) : String :=
  String.ofList (encodeNatDec n)

/-- Uniform component encoding of a `Lean.Name` (`.anonymous` ↦ `[]`). -/
def encodeNameComponents : Lean.Name → List Char
  | .anonymous => []
  | .str p s => encodeNameComponents p ++ ['_', 'd'] ++ escapeBytes s.toUTF8.data.toList
  | .num p m => encodeNameComponents p ++ ['_', 'n'] ++ encodeNatDec m

/-- Uniform reversible injective MM0 identifier encoding for every `Lean.Name`. -/
def encodeNameLabel : Lean.Name → String
  | .anonymous => "_a"
  | n => String.ofList (encodeNameComponents n)

/-! ## Decoder (exact left inverse of `encodeNameLabel`) -/

/-- Decode escaped bytes until `[]` or a component delimiter `('_', 'd' :: _)` / `('_', 'n' :: _)`. -/
def decodeEscapeBytes : List Char → Option (List UInt8 × List Char)
  | [] => some ([], [])
  | '_' :: 'd' :: rest => some ([], '_' :: 'd' :: rest)
  | '_' :: 'n' :: rest => some ([], '_' :: 'n' :: rest)
  | '_' :: 'u' :: rest => do
      let (bs, rem) ← decodeEscapeBytes rest
      pure ((95 : UInt8) :: bs, rem)
  | '_' :: 'x' :: h1 :: h2 :: rest => do
      let hi ← hexValLower? h1
      let lo ← hexValLower? h2
      let (bs, rem) ← decodeEscapeBytes rest
      pure (UInt8.ofNat (hi * 16 + lo) :: bs, rem)
  | c :: rest =>
      if c.toNat < 256 && isPlainByte (UInt8.ofNat c.toNat) then do
        let (bs, rem) ← decodeEscapeBytes rest
        pure (UInt8.ofNat c.toNat :: bs, rem)
      else none

/-- Consume maximal run of decimal digits, accumulating into `acc`. -/
def decodeDecLoop (acc : Nat) : List Char → Nat × List Char
  | [] => (acc, [])
  | c :: rest =>
      match decDigitVal? c with
      | some d => decodeDecLoop (acc * 10 + d) rest
      | none => (acc, c :: rest)

/-- Decode a non-empty canonical decimal numeral followed by `[]` or `'_' :: _`. -/
def decodeNatDec : List Char → Option (Nat × List Char)
  | [] => none
  | c :: rest =>
      match decDigitVal? c with
      | none => none
      | some d =>
          let (v, rem) := decodeDecLoop d rest
          match rem with
          | [] => some (v, [])
          | '_' :: _ => some (v, rem)
          | _ => none

/-- Decode a sequence of `_d...` / `_n...` components onto `acc`. -/
def decodeNameComponents (acc : Lean.Name) : List Char → Option Lean.Name
  | [] => some acc
  | '_' :: 'd' :: rest =>
      match decodeEscapeBytes rest with
      | none => none
      | some (bs, rem) =>
          match String.fromUTF8? ⟨bs.toArray⟩ with
          | none => none
          | some s =>
              if _ : rem.length < ('_' :: 'd' :: rest).length then
                decodeNameComponents (.str acc s) rem
              else none
  | '_' :: 'n' :: rest =>
      match decodeNatDec rest with
      | none => none
      | some (m, rem) =>
          if _ : rem.length < ('_' :: 'n' :: rest).length then
            decodeNameComponents (.num acc m) rem
          else none
  | _ => none
termination_by cs => cs.length

/-- Exact left inverse of `encodeNameLabel`. -/
def decodeNameLabel (s : String) : Option Lean.Name :=
  if s == "_a" then some .anonymous
  else
    match s.toList with
    | [] => none
    | cs => decodeNameComponents .anonymous cs

/-! ## Proof of roundtrip & injectivity -/

private theorem isPlainByte_char_check :
    ∀ b : UInt8, isPlainByte b = true →
      (Char.ofNat b.toNat).toNat < 256 ∧
      isPlainByte (UInt8.ofNat (Char.ofNat b.toNat).toNat) = true ∧
      UInt8.ofNat (Char.ofNat b.toNat).toNat = b ∧
      Char.ofNat b.toNat ≠ '_' := by
  decide

private theorem hexValLower_hexDigitLower (k : Nat) (hk : k < 16) :
    hexValLower? (hexDigitLower k) = some k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
  | k + 16 => omega

private theorem decodeEscapeBytes_plain_cons (c : Char) (rest : List Char)
    (hne : c ≠ '_') (hlt : c.toNat < 256) (hpl : isPlainByte (UInt8.ofNat c.toNat) = true) :
    decodeEscapeBytes (c :: rest) =
      (decodeEscapeBytes rest).map (fun p => (UInt8.ofNat c.toNat :: p.1, p.2)) := by
  have hstep : decodeEscapeBytes (c :: rest) =
      if c.toNat < 256 && isPlainByte (UInt8.ofNat c.toNat) then
        (decodeEscapeBytes rest).bind (fun p => pure (UInt8.ofNat c.toNat :: p.1, p.2))
      else none := by
    cases rest with
    | nil => simp [decodeEscapeBytes]
    | cons c2 rest2 =>
      by_cases h2d : c2 = 'd'
      · subst h2d; simp [decodeEscapeBytes, hne]
      · by_cases h2n : c2 = 'n'
        · subst h2n; simp [decodeEscapeBytes, hne]
        · by_cases h2u : c2 = 'u'
          · subst h2u; simp [decodeEscapeBytes, hne]
          · by_cases h2x : c2 = 'x'
            · subst h2x
              cases rest2 with
              | nil => simp [decodeEscapeBytes, hne]
              | cons c3 rest3 =>
                cases rest3 with
                | nil => simp [decodeEscapeBytes, hne]
                | cons c4 rest4 => simp [decodeEscapeBytes, hne]
            · simp [decodeEscapeBytes, hne, h2d, h2n, h2u, h2x]
  rw [hstep]
  have hcond : (c.toNat < 256 && isPlainByte (UInt8.ofNat c.toNat)) = true := by
    simp [hlt, hpl]
  rw [hcond]
  simp only [↓reduceIte]
  cases decodeEscapeBytes rest <;> rfl

private theorem decodeEscapeBytes_step (b : UInt8) (rest : List Char) :
    decodeEscapeBytes (escapeByte b ++ rest) =
      (decodeEscapeBytes rest).map (fun p => (b :: p.1, p.2)) := by
  unfold escapeByte
  split
  · rename_i hplain
    obtain ⟨hlt, hpl, hbq, hne⟩ := isPlainByte_char_check b hplain
    simp only [List.cons_append, List.nil_append]
    rw [decodeEscapeBytes_plain_cons (Char.ofNat b.toNat) rest hne hlt hpl, hbq]
  · split
    · rename_i _ h95
      have hb : b = 95 := eq_of_beq h95
      subst hb
      simp only [List.cons_append, List.nil_append, decodeEscapeBytes]
      cases decodeEscapeBytes rest <;> rfl
    · simp only [List.cons_append, List.nil_append, decodeEscapeBytes]
      have hlt : b.toNat < 256 := b.toNat_lt
      rw [hexValLower_hexDigitLower (b.toNat / 16) (by omega),
          hexValLower_hexDigitLower (b.toNat % 16) (by omega)]
      have hre : b.toNat / 16 * 16 + b.toNat % 16 = b.toNat := by omega
      have hbind : (some (b.toNat / 16) >>= fun hi => some (b.toNat % 16) >>= fun lo =>
          (decodeEscapeBytes rest) >>= fun p => pure (UInt8.ofNat (hi * 16 + lo) :: p.1, p.2)) =
          (decodeEscapeBytes rest).map (fun p => (b :: p.1, p.2)) := by
        change (decodeEscapeBytes rest >>= fun p => pure (UInt8.ofNat (b.toNat / 16 * 16 + b.toNat % 16) :: p.1, p.2)) = _
        rw [hre, UInt8.ofNat_toNat]
        cases decodeEscapeBytes rest <;> rfl
      exact hbind

/-- Boundary predicate for suffixes after an encoded component: `[]` or starting with `_d`/`_n`. -/
def isCompBoundary : List Char → Prop
  | [] => True
  | '_' :: 'd' :: _ => True
  | '_' :: 'n' :: _ => True
  | _ => False

private theorem decodeEscapeBytes_boundary {suf : List Char} (h : isCompBoundary suf) :
    decodeEscapeBytes suf = some ([], suf) := by
  cases suf with
  | nil => rfl
  | cons c1 cs1 =>
    cases cs1 with
    | nil => simp [isCompBoundary] at h
    | cons c2 cs2 =>
      by_cases h1 : c1 = '_'
      · subst h1
        by_cases h2d : c2 = 'd'
        · subst h2d; rfl
        · by_cases h2n : c2 = 'n'
          · subst h2n; rfl
          · simp [isCompBoundary, h2d, h2n] at h
      · simp [isCompBoundary, h1] at h

private theorem decodeEscapeBytes_escapeBytes (bs : List UInt8) {suf : List Char}
    (hsuf : isCompBoundary suf) :
    decodeEscapeBytes (escapeBytes bs ++ suf) = some (bs, suf) := by
  induction bs with
  | nil =>
      simpa [escapeBytes] using decodeEscapeBytes_boundary hsuf
  | cons b rest ih =>
      have happ : escapeBytes (b :: rest) ++ suf = escapeByte b ++ (escapeBytes rest ++ suf) := by
        simp [escapeBytes, List.append_assoc]
      rw [happ, decodeEscapeBytes_step, ih]
      rfl

private theorem decDigitVal_decDigitChar (d : Nat) (hd : d < 10) :
    decDigitVal? (decDigitChar d) = some d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
  | d + 10 => omega

private theorem decodeDecLoop_encodeNatDec (n : Nat) :
    ∀ suf : List Char, decodeDecLoop 0 (encodeNatDec n ++ suf) = decodeDecLoop n suf := by
  refine Nat.strongRecOn n fun n ih suf => ?_
  unfold encodeNatDec
  split
  · rename_i hlt
    simp only [List.cons_append, List.nil_append, decodeDecLoop,
      decDigitVal_decDigitChar n hlt, Nat.zero_mul, Nat.zero_add]
  · rename_i hge
    rw [List.append_assoc]
    have hsub := ih (n / 10) (by omega) ([decDigitChar (n % 10)] ++ suf)
    rw [hsub]
    simp only [List.cons_append, List.nil_append, decodeDecLoop,
      decDigitVal_decDigitChar (n % 10) (by omega)]
    have hdiv : n / 10 * 10 + n % 10 = n := by omega
    rw [hdiv]

private theorem decodeDecLoop_boundary (acc : Nat) {suf : List Char} (hsuf : isCompBoundary suf) :
    decodeDecLoop acc suf = (acc, suf) := by
  cases suf with
  | nil => rfl
  | cons c1 cs1 =>
    cases cs1 with
    | nil => simp [isCompBoundary] at hsuf
    | cons c2 cs2 =>
      by_cases h1 : c1 = '_'
      · subst h1; rfl
      · simp [isCompBoundary, h1] at hsuf

private theorem encodeNatDec_head_digit (n : Nat) :
    ∃ c cs d, encodeNatDec n = c :: cs ∧ decDigitVal? c = some d := by
  refine Nat.strongRecOn n fun n ih => ?_
  unfold encodeNatDec
  split
  · rename_i hlt
    exact ⟨decDigitChar n, [], n, rfl, decDigitVal_decDigitChar n hlt⟩
  · rename_i hge
    obtain ⟨c0, cs0, d0, hpre, hd0⟩ := ih (n / 10) (by omega)
    refine ⟨c0, cs0 ++ [decDigitChar (n % 10)], d0, ?_, hd0⟩
    rw [hpre, List.cons_append]

private theorem decodeNatDec_encodeNatDec (n : Nat) {suf : List Char} (hsuf : isCompBoundary suf) :
    decodeNatDec (encodeNatDec n ++ suf) = some (n, suf) := by
  have hloop : decodeDecLoop 0 (encodeNatDec n ++ suf) = (n, suf) := by
    rw [decodeDecLoop_encodeNatDec, decodeDecLoop_boundary n hsuf]
  obtain ⟨c, cs, d, hcs, hd⟩ := encodeNatDec_head_digit n
  rw [hcs] at hloop ⊢
  simp only [List.cons_append, decodeDecLoop, hd, Nat.zero_mul, Nat.zero_add] at hloop
  simp only [List.cons_append, decodeNatDec, hd, hloop]
  cases suf with
  | nil => rfl
  | cons c1 cs1 =>
    cases cs1 with
    | nil => simp [isCompBoundary] at hsuf
    | cons c2 cs2 =>
      by_cases h1 : c1 = '_'
      · subst h1; rfl
      · simp [isCompBoundary, h1] at hsuf

/-- Append the components of `n` onto prefix `acc` (`appendName .anonymous n = n`). -/
def appendName (acc : Lean.Name) : Lean.Name → Lean.Name
  | .anonymous => acc
  | .str p s => .str (appendName acc p) s
  | .num p m => .num (appendName acc p) m

private theorem appendName_anonymous (n : Lean.Name) : appendName .anonymous n = n := by
  induction n with
  | anonymous => rfl
  | str p s ih => simp [appendName, ih]
  | num p m ih => simp [appendName, ih]

private theorem encodeNameComponents_boundary (n : Lean.Name) {suf : List Char}
    (hsuf : isCompBoundary suf) :
    isCompBoundary (encodeNameComponents n ++ suf) := by
  induction n generalizing suf with
  | anonymous => simpa [encodeNameComponents] using hsuf
  | str p s ih =>
      simp only [encodeNameComponents, List.append_assoc]
      exact ih (by simp [isCompBoundary])
  | num p m ih =>
      simp only [encodeNameComponents, List.append_assoc]
      exact ih (by simp [isCompBoundary])

private theorem decodeNameComponents_str_step (acc : Lean.Name) (s : String) (suf : List Char)
    (hsuf : isCompBoundary suf) :
    decodeNameComponents acc ('_' :: 'd' :: (escapeBytes s.toUTF8.data.toList ++ suf)) =
      decodeNameComponents (.str acc s) suf := by
  rw [decodeNameComponents]
  rw [decodeEscapeBytes_escapeBytes s.toUTF8.data.toList hsuf]
  dsimp only
  have hutf : String.fromUTF8? ⟨s.toUTF8.data.toList.toArray⟩ = some s := by
    have hba : (⟨s.toUTF8.data.toList.toArray⟩ : ByteArray) = s.toByteArray := by
      simp [String.toUTF8_eq_toByteArray]
    rw [hba]
    simp [String.fromUTF8?, String.isValidUTF8]
  rw [hutf]
  dsimp only
  split
  · rfl
  · rename_i hge; simp at hge; omega

private theorem decodeNameComponents_num_step (acc : Lean.Name) (m : Nat) (suf : List Char)
    (hsuf : isCompBoundary suf) :
    decodeNameComponents acc ('_' :: 'n' :: (encodeNatDec m ++ suf)) =
      decodeNameComponents (.num acc m) suf := by
  rw [decodeNameComponents]
  rw [decodeNatDec_encodeNatDec m hsuf]
  dsimp only
  split
  · rfl
  · rename_i hge; simp at hge; omega

private theorem decodeNameComponents_encode (acc n : Lean.Name) {suf : List Char}
    (hsuf : isCompBoundary suf) :
    decodeNameComponents acc (encodeNameComponents n ++ suf) =
      decodeNameComponents (appendName acc n) suf := by
  induction n generalizing acc suf with
  | anonymous =>
      simp [encodeNameComponents, appendName]
  | str p s ih =>
      simp only [encodeNameComponents, List.append_assoc, appendName]
      have hbd : isCompBoundary (['_', 'd'] ++ (escapeBytes s.toUTF8.data.toList ++ suf)) := by
        simp [isCompBoundary]
      rw [ih acc hbd]
      exact decodeNameComponents_str_step (appendName acc p) s suf hsuf
  | num p m ih =>
      simp only [encodeNameComponents, List.append_assoc, appendName]
      have hbd : isCompBoundary (['_', 'n'] ++ (encodeNatDec m ++ suf)) := by
        simp [isCompBoundary]
      rw [ih acc hbd]
      exact decodeNameComponents_num_step (appendName acc p) m suf hsuf

private theorem encodeNameComponents_ne_nil {n : Lean.Name} (hne : n ≠ .anonymous) :
    encodeNameComponents n ≠ [] := by
  cases n with
  | anonymous => exact absurd rfl hne
  | str p s => simp [encodeNameComponents]
  | num p m => simp [encodeNameComponents]

private theorem encodeNameComponents_ne_a (n : Lean.Name) :
    encodeNameComponents n ≠ ['_', 'a'] := by
  have hbd := encodeNameComponents_boundary n (suf := []) (by simp [isCompBoundary])
  rw [List.append_nil] at hbd
  intro heq
  rw [heq] at hbd
  simp [isCompBoundary] at hbd

/-- **Roundtrip theorem:** `decodeNameLabel` is an exact left inverse of `encodeNameLabel`. -/
theorem decodeNameLabel_encodeNameLabel (n : Lean.Name) :
    decodeNameLabel (encodeNameLabel n) = some n := by
  cases n with
  | anonymous => rfl
  | str p s =>
      have hne_a : (encodeNameLabel (.str p s) == "_a") = false := by
        rw [beq_eq_false_iff_ne]
        intro h
        have hl : (encodeNameLabel (.str p s)).toList = ("_a").toList := congrArg String.toList h
        simp only [encodeNameLabel, String.toList_ofList] at hl
        exact encodeNameComponents_ne_a (.str p s) hl
      unfold decodeNameLabel
      rw [hne_a]
      simp only [Bool.false_eq_true, ↓reduceIte, encodeNameLabel, String.toList_ofList]
      have hne := encodeNameComponents_ne_nil (n := .str p s) (by simp)
      cases hcs : encodeNameComponents (.str p s) with
      | nil => exact absurd hcs hne
      | cons c cs =>
          have hstep := decodeNameComponents_encode .anonymous (.str p s) (suf := []) (by simp [isCompBoundary])
          rw [List.append_nil, hcs, appendName_anonymous] at hstep
          simpa [decodeNameComponents] using hstep
  | num p m =>
      have hne_a : (encodeNameLabel (.num p m) == "_a") = false := by
        rw [beq_eq_false_iff_ne]
        intro h
        have hl : (encodeNameLabel (.num p m)).toList = ("_a").toList := congrArg String.toList h
        simp only [encodeNameLabel, String.toList_ofList] at hl
        exact encodeNameComponents_ne_a (.num p m) hl
      unfold decodeNameLabel
      rw [hne_a]
      simp only [Bool.false_eq_true, ↓reduceIte, encodeNameLabel, String.toList_ofList]
      have hne := encodeNameComponents_ne_nil (n := .num p m) (by simp)
      cases hcs : encodeNameComponents (.num p m) with
      | nil => exact absurd hcs hne
      | cons c cs =>
          have hstep := decodeNameComponents_encode .anonymous (.num p m) (suf := []) (by simp [isCompBoundary])
          rw [List.append_nil, hcs, appendName_anonymous] at hstep
          simpa [decodeNameComponents] using hstep

/-- **Injectivity theorem:** distinct `Lean.Name`s always have distinct MM0 theorem labels. -/
theorem encodeNameLabel_injective : Function.Injective encodeNameLabel := by
  intro n1 n2 h
  have h1 := decodeNameLabel_encodeNameLabel n1
  have h2 := decodeNameLabel_encodeNameLabel n2
  rw [h, h2] at h1
  exact Option.some.inj h1.symm

/-! ## Structural invariants: leading `'_'` and no `"__"` -/

/-- No two adjacent `'_'` characters occur anywhere in `cs`. -/
def hasDoubleUnderscoreChars : List Char → Bool
  | [] => false
  | [_] => false
  | '_' :: '_' :: _ => true
  | _ :: c2 :: rest => hasDoubleUnderscoreChars (c2 :: rest)

def NoDoubleUnderscore (cs : List Char) : Prop :=
  hasDoubleUnderscoreChars cs = false

private theorem hasDoubleUnderscore_cons_ne {x y : Char} {rest : List Char}
    (h : x ≠ '_' ∨ y ≠ '_') :
    hasDoubleUnderscoreChars (x :: y :: rest) = hasDoubleUnderscoreChars (y :: rest) := by
  rcases h with hx | hy
  · by_cases hy' : y = '_'
    · subst hy'; simp [hasDoubleUnderscoreChars, hx]
    · simp [hasDoubleUnderscoreChars, hx, hy']
  · by_cases hx' : x = '_'
    · subst hx'; simp [hasDoubleUnderscoreChars, hy]
    · simp [hasDoubleUnderscoreChars, hx', hy]

private theorem noDoubleUnderscore_append {xs ys : List Char}
    (hx : NoDoubleUnderscore xs) (hy : NoDoubleUnderscore ys)
    (hlast : xs.getLast? ≠ some '_') :
    NoDoubleUnderscore (xs ++ ys) := by
  induction xs with
  | nil => simpa using hy
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, ne_eq, Option.some.injEq] at hlast
      cases ys with
      | nil => exact hx
      | cons y ys =>
        simp only [List.singleton_append, NoDoubleUnderscore]
        rw [hasDoubleUnderscore_cons_ne (.inl hlast)]
        exact hy
    | cons x2 xs2 =>
      simp only [List.getLast?_cons_cons] at hlast
      simp only [List.cons_append, NoDoubleUnderscore] at hx ⊢
      have hne : x ≠ '_' ∨ x2 ≠ '_' := by
        by_cases h1 : x = '_'
        · subst h1
          by_cases h2 : x2 = '_'
          · subst h2; simp [hasDoubleUnderscoreChars] at hx
          · exact .inr h2
        · exact .inl h1
      rw [hasDoubleUnderscore_cons_ne hne] at hx ⊢
      exact ih hx hlast

private theorem escapeByte_props :
    ∀ b : UInt8,
      hasDoubleUnderscoreChars (escapeByte b) = false ∧ (escapeByte b).getLast? ≠ some '_' := by
  decide

private theorem getLast?_append_ne_underscore {xs ys : List Char}
    (hx : xs.getLast? ≠ some '_') (hy : ys.getLast? ≠ some '_') :
    (xs ++ ys).getLast? ≠ some '_' := by
  rw [List.getLast?_append]
  cases h : ys.getLast? with
  | none => simpa using hx
  | some c =>
    intro hc
    have hc' : some c = some '_' := by simpa using hc
    exact hy (h.trans hc')

private theorem escapeBytes_props (bs : List UInt8) :
    NoDoubleUnderscore (escapeBytes bs) ∧ (escapeBytes bs).getLast? ≠ some '_' := by
  induction bs with
  | nil => simp [escapeBytes, NoDoubleUnderscore, hasDoubleUnderscoreChars]
  | cons b rest ih =>
    change NoDoubleUnderscore (escapeByte b ++ escapeBytes rest) ∧
      (escapeByte b ++ escapeBytes rest).getLast? ≠ some '_'
    obtain ⟨hb1, hb2⟩ := escapeByte_props b
    exact ⟨noDoubleUnderscore_append hb1 ih.1 hb2, getLast?_append_ne_underscore hb2 ih.2⟩

private theorem decDigitChar_ne_underscore (d : Nat) (hd : d < 10) :
    decDigitChar d ≠ '_' := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
  | k + 10 => omega

private theorem encodeNatDec_props (m : Nat) :
    NoDoubleUnderscore (encodeNatDec m) ∧ (encodeNatDec m).getLast? ≠ some '_' := by
  refine Nat.strongRecOn m fun m ih => ?_
  unfold encodeNatDec
  split
  · rename_i hlt
    exact ⟨rfl, by simpa using decDigitChar_ne_underscore m hlt⟩
  · rename_i hge
    obtain ⟨h1, h2⟩ := ih (m / 10) (by omega)
    have hne := decDigitChar_ne_underscore (m % 10) (by omega)
    refine ⟨noDoubleUnderscore_append h1 rfl h2, ?_⟩
    rw [List.getLast?_append]
    simpa using hne

private theorem encodeNameComponents_props (n : Lean.Name) :
    NoDoubleUnderscore (encodeNameComponents n) ∧ (encodeNameComponents n).getLast? ≠ some '_' := by
  induction n with
  | anonymous => simp [encodeNameComponents, NoDoubleUnderscore, hasDoubleUnderscoreChars]
  | str p s ih =>
    simp only [encodeNameComponents, List.append_assoc]
    obtain ⟨he1, he2⟩ := escapeBytes_props s.toUTF8.data.toList
    have htag : NoDoubleUnderscore (['_', 'd'] ++ escapeBytes s.toUTF8.data.toList) :=
      noDoubleUnderscore_append rfl he1 (by decide)
    have htag_last : (['_', 'd'] ++ escapeBytes s.toUTF8.data.toList).getLast? ≠ some '_' :=
      getLast?_append_ne_underscore (by decide) he2
    exact ⟨noDoubleUnderscore_append ih.1 htag ih.2,
      getLast?_append_ne_underscore ih.2 htag_last⟩
  | num p m ih =>
    simp only [encodeNameComponents, List.append_assoc]
    obtain ⟨hm1, hm2⟩ := encodeNatDec_props m
    have htag : NoDoubleUnderscore (['_', 'n'] ++ encodeNatDec m) :=
      noDoubleUnderscore_append rfl hm1 (by decide)
    have htag_last : (['_', 'n'] ++ encodeNatDec m).getLast? ≠ some '_' :=
      getLast?_append_ne_underscore (by decide) hm2
    exact ⟨noDoubleUnderscore_append ih.1 htag ih.2,
      getLast?_append_ne_underscore ih.2 htag_last⟩

/-- Every encoded name label has no adjacent `'_'` characters (`"__"` never occurs). -/
theorem encodeNameLabel_noDoubleUnderscore (n : Lean.Name) :
    NoDoubleUnderscore (encodeNameLabel n).toList := by
  cases n with
  | anonymous => rfl
  | str p s =>
    simpa [encodeNameLabel, String.toList_ofList] using (encodeNameComponents_props (.str p s)).1
  | num p m =>
    simpa [encodeNameLabel, String.toList_ofList] using (encodeNameComponents_props (.num p m)).1

theorem encodeNameLabel_hasDoubleUnderscore_false (n : Lean.Name) :
    hasDoubleUnderscoreChars (encodeNameLabel n).toList = false :=
  encodeNameLabel_noDoubleUnderscore n

/-- Every encoded name label's last character is never `'_'`. -/
theorem encodeNameLabel_getLast_ne_underscore (n : Lean.Name) :
    (encodeNameLabel n).toList.getLast? ≠ some '_' := by
  cases n with
  | anonymous => decide
  | str p s =>
    simpa [encodeNameLabel, String.toList_ofList] using (encodeNameComponents_props (.str p s)).2
  | num p m =>
    simpa [encodeNameLabel, String.toList_ofList] using (encodeNameComponents_props (.num p m)).2

private theorem noDoubleUnderscore_tail {x : Char} {xs : List Char}
    (h : NoDoubleUnderscore (x :: xs)) : NoDoubleUnderscore xs := by
  cases xs with
  | nil => rfl
  | cons x2 xs2 =>
    simp only [NoDoubleUnderscore] at h ⊢
    by_cases hx : x = '_'
    · subst hx
      by_cases hx2 : x2 = '_'
      · subst hx2; simp [hasDoubleUnderscoreChars] at h
      · rw [hasDoubleUnderscore_cons_ne (.inr hx2)] at h; exact h
    · rw [hasDoubleUnderscore_cons_ne (.inl hx)] at h; exact h

/-- No list satisfying `NoDoubleUnderscore` can contain `'_' :: '_' :: _` as a contiguous sublist. -/
theorem noDoubleUnderscore_not_infix {cs : List Char} (h : NoDoubleUnderscore cs)
    (pre suf : List Char) : cs ≠ pre ++ '_' :: '_' :: suf := by
  induction pre generalizing cs with
  | nil =>
    intro heq
    rw [heq] at h
    simp [NoDoubleUnderscore, hasDoubleUnderscoreChars] at h
  | cons x xs ih =>
    intro heq
    rw [heq] at h
    exact ih (noDoubleUnderscore_tail h) rfl

/-- Every encoded name label starts with `'_'`. -/
theorem encodeNameLabel_head_eq_underscore (n : Lean.Name) :
    (encodeNameLabel n).toList.head? = some '_' := by
  cases n with
  | anonymous => rfl
  | str p s =>
    have hbd := encodeNameComponents_boundary (.str p s) (suf := []) (by simp [isCompBoundary])
    have hne := encodeNameComponents_ne_nil (n := .str p s) (by simp)
    rw [List.append_nil] at hbd
    simp only [encodeNameLabel, String.toList_ofList]
    cases hcs : encodeNameComponents (.str p s) with
    | nil => exact absurd hcs hne
    | cons c1 rest1 =>
      rw [hcs] at hbd
      cases rest1 with
      | nil => simp [isCompBoundary] at hbd
      | cons c2 rest2 =>
        by_cases h1 : c1 = '_'
        · simp [h1]
        · simp [isCompBoundary, h1] at hbd
  | num p m =>
    have hbd := encodeNameComponents_boundary (.num p m) (suf := []) (by simp [isCompBoundary])
    have hne := encodeNameComponents_ne_nil (n := .num p m) (by simp)
    rw [List.append_nil] at hbd
    simp only [encodeNameLabel, String.toList_ofList]
    cases hcs : encodeNameComponents (.num p m) with
    | nil => exact absurd hcs hne
    | cons c1 rest1 =>
      rw [hcs] at hbd
      cases rest1 with
      | nil => simp [isCompBoundary] at hbd
      | cons c2 rest2 =>
        by_cases h1 : c1 = '_'
        · simp [h1]
        · simp [isCompBoundary, h1] at hbd

/-- Any base identifier that does not start with `'_'` is disjoint from every encoded label. -/
theorem encodeNameLabel_ne_of_head_ne_underscore {n : Lean.Name} {s : String}
    (hs : s.toList.head? ≠ some '_') :
    encodeNameLabel n ≠ s := by
  intro heq
  apply hs
  rw [← heq]
  exact encodeNameLabel_head_eq_underscore n

/-- Disjointness of base labels from `"__prop"` formation labels. -/
theorem encodeNameLabel_ne_prop (n m : Lean.Name) :
    encodeNameLabel n ≠ encodeNameLabel m ++ "__prop" := by
  intro heq
  have hl : (encodeNameLabel n).toList = (encodeNameLabel m).toList ++ ['_', '_', 'p', 'r', 'o', 'p'] := by
    simpa [String.toList_append] using congrArg String.toList heq
  exact noDoubleUnderscore_not_infix (encodeNameLabel_noDoubleUnderscore n)
    (encodeNameLabel m).toList ['p', 'r', 'o', 'p'] hl

/-- Disjointness of base labels from `"__let<i>"` let-obligation labels. -/
theorem encodeNameLabel_ne_let (n m : Lean.Name) (i : Nat) :
    encodeNameLabel n ≠ encodeNameLabel m ++ "__let" ++ encodeNatDecStr i := by
  intro heq
  have hl : (encodeNameLabel n).toList =
      (encodeNameLabel m).toList ++ '_' :: '_' :: (['l', 'e', 't'] ++ encodeNatDec i) := by
    simpa [String.toList_append, List.append_assoc, encodeNatDecStr, String.toList_ofList]
      using congrArg String.toList heq
  exact noDoubleUnderscore_not_infix (encodeNameLabel_noDoubleUnderscore n)
    (encodeNameLabel m).toList (['l', 'e', 't'] ++ encodeNatDec i) hl

private theorem split_before_double_underscore {a1 a2 b1 b2 : List Char}
    (h1 : NoDoubleUnderscore a1) (hl1 : a1.getLast? ≠ some '_')
    (h2 : NoDoubleUnderscore a2) (hl2 : a2.getLast? ≠ some '_')
    (heq : a1 ++ '_' :: '_' :: b1 = a2 ++ '_' :: '_' :: b2) :
    a1 = a2 ∧ b1 = b2 := by
  induction a1 generalizing a2 with
  | nil =>
    cases a2 with
    | nil => simpa using heq
    | cons x xs =>
      cases xs with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, _⟩
        exact absurd rfl hl2
      | cons x2 xs2 =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl, _⟩
        simp [NoDoubleUnderscore, hasDoubleUnderscoreChars] at h2
  | cons x xs ih =>
    cases a2 with
    | nil =>
      cases xs with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, _⟩
        exact absurd rfl hl1
      | cons x2 xs2 =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl, _⟩
        simp [NoDoubleUnderscore, hasDoubleUnderscoreChars] at h1
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, hrest⟩
      have hl1' : xs.getLast? ≠ some '_' := by
        cases xs with
        | nil => simp
        | cons _ _ => simpa using hl1
      have hl2' : ys.getLast? ≠ some '_' := by
        cases ys with
        | nil => simp
        | cons _ _ => simpa using hl2
      obtain ⟨hxs, hb⟩ := ih (noDoubleUnderscore_tail h1) hl1' (noDoubleUnderscore_tail h2) hl2' hrest
      exact ⟨congrArg (x :: ·) hxs, hb⟩

/-- Disjointness of `"__prop"` formation labels from `"__let<i>"` let-obligation labels. -/
theorem encodeNameLabel_prop_ne_let (n m : Lean.Name) (i : Nat) :
    encodeNameLabel n ++ "__prop" ≠ encodeNameLabel m ++ "__let" ++ encodeNatDecStr i := by
  intro heq
  have hl : (encodeNameLabel n).toList ++ '_' :: '_' :: ['p', 'r', 'o', 'p'] =
      (encodeNameLabel m).toList ++ '_' :: '_' :: (['l', 'e', 't'] ++ encodeNatDec i) := by
    simpa [String.toList_append, List.append_assoc, encodeNatDecStr, String.toList_ofList]
      using congrArg String.toList heq
  have ⟨_, hsuf⟩ := split_before_double_underscore
    (encodeNameLabel_noDoubleUnderscore n) (encodeNameLabel_getLast_ne_underscore n)
    (encodeNameLabel_noDoubleUnderscore m) (encodeNameLabel_getLast_ne_underscore m) hl
  simp at hsuf

/-- Injectivity of `"__prop"` formation labels. -/
theorem encodeNameLabel_prop_inj {n m : Lean.Name}
    (h : encodeNameLabel n ++ "__prop" = encodeNameLabel m ++ "__prop") : n = m := by
  have hl : (encodeNameLabel n).toList ++ '_' :: '_' :: ['p', 'r', 'o', 'p'] =
      (encodeNameLabel m).toList ++ '_' :: '_' :: ['p', 'r', 'o', 'p'] := by
    simpa [String.toList_append] using congrArg String.toList h
  have ⟨hpre, _⟩ := split_before_double_underscore
    (encodeNameLabel_noDoubleUnderscore n) (encodeNameLabel_getLast_ne_underscore n)
    (encodeNameLabel_noDoubleUnderscore m) (encodeNameLabel_getLast_ne_underscore m) hl
  exact encodeNameLabel_injective (by rw [← String.ofList_toList (s := encodeNameLabel n),
    ← String.ofList_toList (s := encodeNameLabel m), hpre])

/-- Injectivity of `"__let<i>"` let-obligation labels in both declaration name and index. -/
theorem encodeNameLabel_let_inj {n m : Lean.Name} {i j : Nat}
    (h : encodeNameLabel n ++ "__let" ++ encodeNatDecStr i =
         encodeNameLabel m ++ "__let" ++ encodeNatDecStr j) :
    n = m ∧ i = j := by
  have hl : (encodeNameLabel n).toList ++ '_' :: '_' :: (['l', 'e', 't'] ++ encodeNatDec i) =
      (encodeNameLabel m).toList ++ '_' :: '_' :: (['l', 'e', 't'] ++ encodeNatDec j) := by
    simpa [String.toList_append, List.append_assoc, encodeNatDecStr, String.toList_ofList]
      using congrArg String.toList h
  have ⟨hpre, hsuf⟩ := split_before_double_underscore
    (encodeNameLabel_noDoubleUnderscore n) (encodeNameLabel_getLast_ne_underscore n)
    (encodeNameLabel_noDoubleUnderscore m) (encodeNameLabel_getLast_ne_underscore m) hl
  have hnm : n = m := encodeNameLabel_injective (by
    rw [← String.ofList_toList (s := encodeNameLabel n),
      ← String.ofList_toList (s := encodeNameLabel m), hpre])
  have hsuf' : encodeNatDec i = encodeNatDec j := by
    simpa only [List.cons_append, List.nil_append, List.cons.injEq, true_and] using hsuf
  have h1 := decodeNatDec_encodeNatDec i (suf := []) (by simp [isCompBoundary])
  have h2 := decodeNatDec_encodeNatDec j (suf := []) (by simp [isCompBoundary])
  rw [List.append_nil] at h1 h2
  rw [hsuf', h2] at h1
  exact ⟨hnm, (Prod.mk.inj (Option.some.inj h1)).1.symm⟩

end Mettapedia.Languages.MM0.LeanLogic.NameLabel
