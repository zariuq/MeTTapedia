module

public meta import Lean.Elab.Command
public import Mettapedia.Data.List.AdjacentCheck
public meta import Mettapedia.Data.List.AdjacentCheck

/-! Declare an exact table of consecutive chunks and prove that the projected
labels of its flattening are strictly increasing. Each leaf and join is a
separate kernel-checked declaration. -/

public meta section

set_option autoImplicit false

namespace Mettapedia.Data.List.LabelChunkProof

open Lean Elab Command

private structure CheckedTable where
  chunks : Term
  first : Term
  last : Term
  proof : Term
  property : Option Term := none
  deriving Inhabited

private def issue (chunks first last evidence : Term) : CommandElabM CheckedTable := do
  let name := mkIdent (← liftCoreM (mkFreshUserName `labelOrder))
  elabCommand (← `(private theorem $name :
    OrderedChunks (fun left right : String => left < right) $chunks $first $last := $evidence))
  pure ⟨chunks, first, last, ⟨name.raw⟩, none⟩

private def issueProperty (propertyName : Name) (chunks predicate evidence : Term) : CommandElabM Term := do
  let name := mkIdent propertyName
  elabCommand (← `(private theorem $name : (List.flatten $chunks).all $predicate = true :=
    $evidence))
  pure ⟨name.raw⟩

private def verifyChunk (projection chunk : Term) (predicate : Option Term) (propertyName : Name) :
    CommandElabM CheckedTable := do
  let labels ← `(List.map $projection $chunk)
  let leaf ← issue (← `([$labels])) (← `(List.head $labels (by decide +kernel)))
    (← `(List.getLast $labels (by decide +kernel))) (← `(OrderedChunks.single
      (relation := fun left right : String => left < right) $labels (by decide +kernel)
      (by simp only [Mettapedia.Data.List.decide_string_lt_toList]; decide +kernel)))

  match predicate with
  | none => pure leaf
  | some predicate =>
    let property ← issueProperty propertyName leaf.chunks predicate (← `(by
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      decide +kernel))
    pure { leaf with property := some property }

private def merge (left right : CheckedTable) (predicate : Option Term) (propertyName : Name) :
    CommandElabM CheckedTable := do
  let joined ← issue (← `($(left.chunks) ++ $(right.chunks))) left.first right.last
    (← `(OrderedChunks.append $(left.proof) $(right.proof) (by exact String.toList_lt_toList_iff.mp (by decide +kernel))))

  match predicate, left.property, right.property with
  | some predicate, some leftProof, some rightProof =>
    let property ← issueProperty propertyName joined.chunks predicate
      (← `(Mettapedia.Data.List.all_flatten_append_true $leftProof $rightProof))
    pure { joined with property := some property }
  | none, none, none => pure joined
  | _, _, _ => throwError "inconsistent label property evidence"

private def certifyLabelChunks (flat : Bool) (table ordered : Ident)
    (project : Term) (chunks : Syntax.TSepArray `term ",") (test : Option Term)
    (valid : Option Ident) : CommandElabM Unit := do
  if flat then
    elabCommand (← `(@[expose] public def $table := ([$chunks,*]).flatten))
  else
    elabCommand (← `(private def $table := [$chunks,*]))
  let proofChunks ← if flat then
    chunks.getElems.mapIdxM fun index chunk => do
      let name := mkIdent (← liftCoreM (mkFreshUserName
        (Name.str table.getId s!"_checkBlock_{index}")))
      elabCommand (← `(private def $name := $chunk))
      pure (⟨name.raw⟩ : Term)
  else
    pure chunks.getElems
  let proofChunks := Syntax.TSepArray.ofElems proofChunks
  let labels ← if flat then `(List.map $project $table)
    else `((List.map (List.map $project) $table).flatten)
  let unfoldFlat ← if flat then `(tactic| rw [$table:term, List.map_flatten])
    else `(tactic| skip)
  let propertyName (index : Nat) := Name.str table.getId s!"_labelProperty_{index}"
  let mut serial := 0
  let mut proofs : Array CheckedTable := #[]
  for chunk in proofChunks.getElems do
    proofs := proofs.push (← verifyChunk project chunk test (propertyName serial))
    serial := serial + 1
  while proofs.size > 1 do
    let mut joined := #[]
    for index in [:proofs.size / 2] do
      let left := proofs[2 * index]!
      let right := proofs[2 * index + 1]!
      joined := joined.push (← merge left right test (propertyName serial))
      serial := serial + 1
    if proofs.size % 2 = 1 then
      joined := joined.push proofs.back!
    proofs := joined
  let proof := proofs[0]!.proof
  elabCommand (← `(private theorem $ordered :
      List.IsChain (fun left right : String => left < right)
        $labels := by
    $unfoldFlat:tactic
    change List.IsChain (fun left right : String => left < right)
      (List.map (List.map $project) [$proofChunks,*]).flatten
    simpa only [List.map_flatten, List.map_cons, List.map_nil, List.append_assoc, List.nil_append,
      List.append_nil, List.cons_append] using ($proof).segment.ordered))
  if let (some test, some valid, some property) := (test, valid, proofs[0]!.property) then
    elabCommand (← `(private theorem $valid :
        ($labels).all $test = true := by
      $unfoldFlat:tactic
      change (List.map (List.map $project) [$proofChunks,*]).flatten.all $test = true
      simpa only [List.map_flatten, List.map_cons, List.map_nil, List.append_assoc, List.nil_append,
        List.append_nil, List.cons_append] using $property))

/-- Check an ordered table of projected labels without revisiting the whole table. -/
syntax (name := certifiedLabelChunks) "certified_label_chunks " ident " as " ident
  " via " term " from " "[" term,+ "]" (" satisfying " term " as " ident)? : command

/-- Publish a reducible flattened table. The individual check blocks stay private. -/
syntax (name := certifiedFlatLabelChunks) "certified_flat_label_chunks " ident " as " ident
  " via " term " from " "[" term,+ "]" (" satisfying " term " as " ident)? : command

elab_rules : command
  | `(command| certified_label_chunks $table:ident as $ordered:ident via $project:term from [$chunks:term,*] $[satisfying $test:term as $valid:ident]?) =>
      certifyLabelChunks false table ordered project chunks test valid
  | `(command| certified_flat_label_chunks $table:ident as $ordered:ident via $project:term from [$chunks:term,*] $[satisfying $test:term as $valid:ident]?) =>
      certifyLabelChunks true table ordered project chunks test valid

end Mettapedia.Data.List.LabelChunkProof
