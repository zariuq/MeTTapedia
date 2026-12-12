module

public meta import Lean.Elab.Command

/-! Character views select consecutive slices. Chunk boundaries reconstruct the
named lists used by the source checkers. -/

public meta section

set_option autoImplicit false

namespace Mettapedia.GSLT.Parsing.SourceCharacterViews

open Lean Elab Command

private def indexLabel (index : Nat) : String :=
  let digits := toString index
  String.ofList (List.replicate (3 - digits.length) '0') ++ digits

private def slices (anchor : Syntax) (first size : Nat) : Array (TSyntax `term) :=
  ((List.range' first size).map fun index =>
    ⟨(mkIdentFrom anchor (Name.mkSimple ("sourceSlice_" ++ indexLabel index))).raw⟩).toArray

/-- Each cut ends a chunk. The starting offset and cuts are slice indices. -/
syntax (name := characterView) "source_character_view " ident " from " num " cuts " "[" num,* "]" :
  command

elab_rules : command
  | `(command| source_character_view $name:ident from $first:num cuts [$ends:num,*]) => do
      let mut start := first.getNat
      let mut chunks : Array (TSyntax `term) := #[]
      let mut blocks : Array (TSyntax `term) := #[]
      for (cut, index) in ends.getElems.zipIdx do
        unless start < cut.getNat do
          throwErrorAt cut "expected a later slice cut"
        let chunk := mkIdentFrom name (name.getId.appendAfter ("_" ++ indexLabel index))
        let block := mkIdentFrom name (name.getId.appendAfter ("Block_" ++ indexLabel index))
        let pieces := slices name start (cut.getNat - start)
        elabCommand (← `(def $block : List (List Char) := [$pieces,*]))
        elabCommand (← `(def $chunk : List Char := ($block).flatten))
        chunks := chunks.push ⟨chunk.raw⟩
        blocks := blocks.push ⟨block.raw⟩
        start := cut.getNat
      let allBlocks := mkIdentFrom name (name.getId.appendAfter "Blocks")
      let allSlices := mkIdentFrom name (name.getId.appendAfter "Slices")
      let assembled := mkIdentFrom name (name.getId.appendAfter "FromSlices")
      elabCommand (← `(private def $allBlocks : List (List (List Char)) := [$blocks,*]))
      elabCommand (← `(private def $allSlices : List (List Char) := ($allBlocks).flatten))
      elabCommand (← `(def $name : List Char := ([$chunks,*] : List (List Char)).flatten))
      elabCommand (← `(private theorem $assembled : $name = ($allSlices).flatten :=
        (List.flatten_flatten (L := $allBlocks)).symm))


/-- Declare exact character lists at the supplied positions in the joined text.
Cuts count characters and must partition the complete text in order. -/
syntax (name := characterSlices) "source_character_slices " ident " from " "[" str,* "]"
    " cuts " "[" num,* "]" : command

private def characterName (anchor : Syntax) (code : Nat) : Ident :=
  mkIdentFrom anchor (Name.mkSimple ("character_" ++ toString code))

elab_rules : command
  | `(command| source_character_slices $name:ident from [$text:str,*] cuts [$ends:num,*]) => do
      let characters := (String.join (text.getElems.toList.map (·.getString))).toList.toArray
      let mut start := 0
      for cut in ends.getElems do
        unless start < cut.getNat && cut.getNat ≤ characters.size do
          throwErrorAt cut "expected a later cut within the source text"
        start := cut.getNat
      unless start = characters.size do
        throwErrorAt name "cuts must cover the complete source text"
      let codes := ((characters.toList.map Char.toNat).mergeSort (· ≤ ·)).eraseDups
      for code in codes do
        let character := characterName name code
        let value := Syntax.mkNumLit (toString code)
        elabCommand (← `(def $character : Char := Char.ofNat $value:num))
      start := 0
      for (cut, index) in ends.getElems.zipIdx do
        let slice := mkIdentFrom name (name.getId.appendAfter (indexLabel index))
        let pieces : Array (TSyntax `term) := (characters.extract start cut.getNat).map fun character =>
          ⟨(characterName name character.toNat).raw⟩
        elabCommand (← `(def $slice : List Char := [$pieces,*]))
        start := cut.getNat


end Mettapedia.GSLT.Parsing.SourceCharacterViews
