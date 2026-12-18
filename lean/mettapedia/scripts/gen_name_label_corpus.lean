import Mettapedia.Languages.MM0.LeanLogic.NameLabel
import Std.Data.HashSet.Basic

/-!
Generates `Mettapedia/metta/mm0/lean/labels/corpus.tsv` (`name TAB label`) directly from the
proved `NameLabel.encodeNameLabel` encoder, verifying roundtrip decoding, leading underscore,
no `"__"`, and strict pairwise distinctness across all rows.
-/

open Mettapedia.Languages.MM0.LeanLogic.NameLabel

private def mkStr (ps : List String) : Lean.Name :=
  ps.foldl Lean.Name.str .anonymous

private def corpusNames : List Lean.Name := [
  -- Anonymous
  .anonymous,
  -- Basic & Arena names
  mkStr ["pImpliesP"],
  mkStr ["thmProof"],
  mkStr ["Nat"],
  mkStr ["Nat", "add"],
  mkStr ["Nat", "div"],
  mkStr ["Nat", "shiftRight"],
  mkStr ["String", "ofList"],
  -- Collision pairs
  mkStr ["Int", "ofNat", "inj"],
  mkStr ["Int", "ofNat_inj"],
  mkStr ["Foo", "bar", "baz"],
  mkStr ["Foo", "bar_baz"],
  mkStr ["Foo_bar", "baz"],
  mkStr ["Foo_bar_baz"],
  mkStr ["A", "B"],
  mkStr ["A_dB"],
  .num (mkStr ["A"]) 1,
  mkStr ["A", "1"],
  mkStr ["A_n1"],
  mkStr ["A_d1"],
  mkStr ["A_B"],
  mkStr ["A_uB"],
  mkStr ["a b"],
  mkStr ["a_x20b"],
  mkStr ["a.b"],
  mkStr ["a", "b"],
  mkStr ["a_x2eb"],
  mkStr ["a"],
  mkStr ["_a"],
  mkStr ["loop", "unfolded"],
  mkStr ["loop_unfolded"],
  -- Digits & numeric components
  .num .anonymous 0,
  .num .anonymous 1,
  .num .anonymous 42,
  .num .anonymous 1000000,
  .num (mkStr ["Foo"]) 0,
  .num (mkStr ["Foo"]) 1,
  .num (mkStr ["Foo"]) 12345,
  .str (.num (mkStr ["Foo"]) 0) "bar",
  .str (.num (.num (mkStr ["Foo"]) 1) 2) "baz",
  mkStr ["0"],
  mkStr ["01"],
  mkStr ["0a"],
  mkStr ["a0"],
  mkStr ["x99"],
  -- Underscores, double underscores, suffixes, private names
  mkStr ["_"],
  mkStr ["__"],
  mkStr ["___"],
  mkStr ["_x"],
  mkStr ["x_"],
  mkStr ["a__b"],
  mkStr ["foo__prop"],
  mkStr ["foo__let0"],
  mkStr ["_d"],
  mkStr ["_n"],
  mkStr ["_u"],
  mkStr ["_x00"],
  mkStr ["decl_eq"],
  mkStr ["thm_0"],
  .str (.str (.num (mkStr ["_private", "Init", "Data", "Nat", "Basic"]) 0) "Nat") "div",
  -- Non-ASCII UTF-8 bytes (2-, 3-, and 4-byte sequences)
  mkStr ["é"],
  mkStr ["α"],
  mkStr ["λ"],
  mkStr ["€"],
  mkStr ["∀"],
  mkStr ["ℕ"],
  mkStr ["中"],
  mkStr ["😀"],
  mkStr ["Nat", "α_β", "😀"],
  -- ASCII punctuation & empty components
  mkStr ["foo'"],
  mkStr ["foo-bar"],
  mkStr ["foo+bar"],
  mkStr ["foo*bar"],
  mkStr ["foo/bar"],
  mkStr ["foo:bar"],
  mkStr ["foo$bar"],
  mkStr ["foo(0)"],
  mkStr [""],
  mkStr ["", ""],
  mkStr ["Foo", "", "bar"],
  -- MM0 keywords & base-layer vocabulary names
  mkStr ["sort"],
  mkStr ["term"],
  mkStr ["def"],
  mkStr ["axiom"],
  mkStr ["theorem"],
  mkStr ["pub"],
  mkStr ["strict"],
  mkStr ["pure"],
  mkStr ["provable"],
  mkStr ["free"],
  mkStr ["import"],
  mkStr ["claim"],
  mkStr ["world"],
  mkStr ["scope"],
  mkStr ["expr"],
  mkStr ["eq"],
  mkStr ["has"],
  mkStr ["lam"],
  mkStr ["pi"],
  mkStr ["app"],
  mkStr ["var"],
  mkStr ["symm"],
  mkStr ["trans"],
  mkStr ["beta"],
  mkStr ["eta"],
  mkStr ["conv"],
  mkStr ["proj"],
  mkStr ["natLit"],
  mkStr ["strLit"],
  mkStr ["wconj"],
  mkStr ["isNatDiv"],
  mkStr ["isStrLit"],
  mkStr ["bDivMod"],
  mkStr ["bbit"]
]

private def escapeJsonStr (s : String) : String :=
  String.ofList <| s.toList.flatMap fun c =>
    match c with
    | '"' => ['\\', '"']
    | '\\' => ['\\', '\\']
    | '\n' => ['\\', 'n']
    | '\r' => ['\\', 'r']
    | '\t' => ['\\', 't']
    | _ => [c]

private def nameComponentsJson : Lean.Name → List String
  | .anonymous => []
  | .str p s => nameComponentsJson p ++ [s!"[\"s\",\"{escapeJsonStr s}\"]"]
  | .num p m => nameComponentsJson p ++ [s!"[\"n\",{m}]"]

private def encodeComponentsJson (n : Lean.Name) : String :=
  "[" ++ String.intercalate "," (nameComponentsJson n) ++ "]"

def main (args : List String) : IO UInt32 := do
  let outPath : System.FilePath :=
    match args with
    | [p] => p
    | _ => "../../metta/mm0/lean/labels/corpus.tsv"
  let mut seen : Std.HashSet String := ∅
  let mut lines : Array String := Array.mkEmpty (corpusNames.length + 1)
  lines := lines.push "components_json\tdisplay\tmm0_label"
  for n in corpusNames do
    let lbl := encodeNameLabel n
    unless decodeNameLabel lbl == some n do
      IO.eprintln s!"ERROR: roundtrip failed for {n} -> {lbl}"
      return 1
    unless lbl.toList.head? == some '_' do
      IO.eprintln s!"ERROR: missing leading '_' for {n} -> {lbl}"
      return 1
    unless hasDoubleUnderscoreChars lbl.toList == false do
      IO.eprintln s!"ERROR: '__' appeared in {n} -> {lbl}"
      return 1
    if seen.contains lbl then
      IO.eprintln s!"ERROR: duplicate label {lbl} for {n}"
      return 1
    seen := seen.insert lbl
    lines := lines.push s!"{encodeComponentsJson n}\t{n.toString}\t{lbl}"
  if let some parent := outPath.parent then
    IO.FS.createDirAll parent
  IO.FS.writeFile outPath (String.intercalate "\n" lines.toList ++ "\n")
  IO.println s!"Wrote {lines.size - 1} verified rows to {outPath}"
  return 0
