module

public import Mettapedia.GSLT.Compilation.Correctness.ModuleNotation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualLexer.WordsAsNames

/-!
# Scanning long module files

The reference lexer compares lengths of the entire remaining input to
justify recursion. Carry that bound once and measure only the quoted
token in progress. The two scanners agree on every string.

The reference lexer also reserves every word of the grammar. In the reader
of this file a word is a name wherever the grammar cannot go on with the
word (`ContextualLexer.WordsAsNames`). It reads every page that the
reference reader reads, with the same derivation (`reader_extends`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualLexer

open Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Notation

/-- Count characters in the source spelling, including the closing
delimiter. An escaped character occupies two source positions. -/
def width (delimiter : Char) : List Char → Nat
  | [] => 0
  | '\\' :: _ :: xs => 2 + width delimiter xs
  | c :: xs => if c = delimiter then 1 else 1 + width delimiter xs

theorem consumed (c : Char) (xs body rest : List Char) (ok : quoted c xs = some (body,rest)) :
    width c xs + rest.length = xs.length := by
  induction xs using quoted.induct c generalizing body rest with
  | case1 => contradiction
  | case2 x xs ih =>
    rw [quoted] at ok
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨_,_,⟨ys,zs⟩,h,_,rfl⟩ := ok
    have := ih ys zs h
    simp only [width,List.length_cons]
    omega
  | case3 xs diff =>
    rw [quoted] at ok
    · simp only [↓reduceIte] at ok
      cases ok
      rw [width]
      · simp [Nat.add_comm]
      · exact diff
    · exact diff
  | case4 x xs diff ne ih =>
    rw [quoted] at ok
    · simp only [ne,↓reduceIte,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at ok
      obtain ⟨_,_,⟨ys,zs⟩,found,_,rfl⟩ := ok
      rw [width]
      · simp only [ne,↓reduceIte,List.length_cons]
        have := ih ys zs found
        omega
      · exact diff
    · exact diff

def single (words : List String) (c : Char) (cs : List Char) : Option (Token × List Char) := do
  if c = '"' ∨ c = '\'' then
    let (value,rest) ← quoted c cs
    guard (c ≠ '\'' ∨ value.length = 1)
    let name := if c = '"' then "String" else "Char"
    return (scalar name (String.ofList value)
      (String.ofList (c :: cs.take (width c cs))),rest)
  next words c cs

theorem single_eq (words : List String) (c : Char) (cs : List Char) :
    single words c cs = next words c cs := by
  by_cases quote : c = '"' ∨ c = '\''
  · unfold single next
    simp only [quote,ite_true]
    cases h : quoted c cs with
    | none => rfl
    | some row =>
      obtain ⟨body,rest⟩ := row
      have := consumed c cs body rest h
      rw [show width c cs = cs.length - rest.length by omega]
      rfl
  · simp [single,quote]

theorem shorter (words : List String) (c : Char) (cs : List Char)
    (t : Token) (tail : List Char) (ok : next words c cs = some (t,tail)) :
    tail.length ≤ cs.length := by
  unfold next at ok
  split at ok
  · simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨⟨body,rest⟩,q,_,_,_,rfl⟩ := ok
    have := consumed c cs body rest q
    dsimp only
    omega
  dsimp only at ok
  by_cases quotedName : c = '«'
  · simp only [quotedName,↓reduceIte] at ok
    split at ok
    · rename_i eq
      cases ok
      have := congrArg List.length eq
      simp only [List.length_drop,List.length_cons] at this
      omega
    · contradiction
  simp only [quotedName,↓reduceIte] at ok
  split at ok
  · cases ok
    exact (List.dropWhile_suffix _).length_le
  split at ok
  · cases ok
    exact (List.drop_suffix ..).length_le
  let mark := longest words (c :: cs)
  have nonempty : mark ≠ [] := by
    intro eq
    change longest words (c :: cs) = [] at eq
    simp [eq,guard] at ok
  simp only [guard,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,_,rfl⟩ := ok
  have pos := List.length_pos_iff.mpr nonempty
  change 0 < (longest words (c :: cs)).length at pos
  simp only [List.length_drop,List.length_cons]
  omega

def scanBounded (words : List String) : Nat → List Char → Option Input
  | _, [] => some []
  | 0, _ :: _ => none
  | n+1, '-' :: '-' :: rest =>
    scanBounded words n (rest.dropWhile (· != '\n'))
  | n+1, '{' :: '-' :: rest => do
    let tail ← block 0 rest
    if tail.length ≤ rest.length then scanBounded words n tail else none
  | n+1, c :: rest => do
    if c.isWhitespace then scanBounded words n rest else
      let (t,tail) ← single words c rest
      return t :: (← scanBounded words n tail)

theorem scanBounded_eq (words : List String) (n : Nat) (cs : List Char) (len : cs.length ≤ n) :
    scanBounded words n cs = scan words cs := by
  induction cs using scan.induct generalizing n with
  | case1 => cases n <;> rw [scanBounded,scan]
  | case2 rest ih =>
    cases n with
    | zero => simp at len
    | succ k =>
      rw [scanBounded,scan,ih]
      simp only [List.length_cons] at len
      have := (List.dropWhile_suffix (l := rest) (fun c : Char => c != '\n')).length_le
      omega
  | case3 rest ih =>
    cases n with
    | zero => simp at len
    | succ k =>
      rw [scanBounded,scan]
      cases h : block 0 rest with
      | none => rfl
      | some tail =>
        by_cases le : tail.length ≤ rest.length
        · simp only [bind,Option.bind_some,le,↓reduceIte]
          exact ih tail le k (by simp only [List.length_cons] at len; omega)
        · simp [le]
  | case4 c rest dash brace white ih =>
    cases n with
    | zero => simp at len
    | succ k =>
      rw [scanBounded,scan]
      · simp only [white,↓reduceIte]
        exact ih k (by simpa using len)
      all_goals assumption
  | case5 c rest dash brace other ih =>
    cases n with
    | zero => simp at len
    | succ k =>
      rw [scanBounded,scan,single_eq]
      · simp only [other]
        cases h : next words c rest with
        | none => rfl
        | some row =>
          obtain ⟨t,tail⟩ := row
          have bound := shorter words c rest t tail h
          simp only [bind,Option.bind_some,bound]
          rw [ih tail bound k (by simp only [List.length_cons] at len; omega)]
          simp
      all_goals assumption

def scanner (words : List String) (s : String) : Option Input :=
  scanBounded words s.toList.length s.toList

def reader? (fmt : Format) : Option Reader :=
  let words := fmt.literals
  (build fmt.grammar).map fun plan => ⟨fmt.grammar,plan,scanner words⟩

def reader := ((readFormat source).bind reader?).map fun R => withNames R

theorem reader_eq : reader = moduleReader.map fun R => withNames R := by
  have eq (words : List String) : scanner words = fun s => scan words s.toList :=
    funext fun s => scanBounded_eq words s.toList.length s.toList (Nat.le_refl _)
  have ext : reader? = Notation.reader? := by
    funext f
    simp only [reader?,Notation.reader?,eq]
  rw [reader,ext,moduleReader]

theorem reader_extends {R : Reader} (plain : moduleReader = some R) :
    ∃ S, reader = some S ∧ ∀ text c d, R.check text c = some d → S.check text c = some d :=
  ⟨withNames R, by rw [reader_eq,plain]; rfl, fun _ _ _ => withNames_check⟩

end Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualLexer
