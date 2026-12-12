module

public import Mettapedia.Languages.ProcessCalculi.Ambient.EncodingReacts

/-!
# Entering and leaving in located form

An ambient entering a sibling, or leaving its parent, is in located form a reaction of three located atoms at the
front of a block with two restrictions: the target's location outside, the mover's inside, as the contractum nests
them. Both located forms are read as such blocks: two ambients side by side are one block of their locations
(`par_equivalent`), and the content bags are regrouped so that the capability, or its continuation, stands beside the
rest of the mover's content as one bag (`regroup`).

## References

- L. Cardelli & A. D. Gordon (2000), *"Mobile Ambients"*, Theoretical Computer
  Science 240(1), 177–213 (ambient `in`/`out` reduction and structural congruence).
- M. Merro & F. Zappa Nardelli (2005), *"Behavioral Theory for Mobile Ambients"*,
  JACM 52(6), 961–1023 (ambient structural laws and located context equivalence).
- L. G. Meredith & M. Radestock (2005), *"A Reflective Higher-Order Calculus"*,
  ENTCS 141(5), 49–67 (located multiset/restriction block encodings).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.Ambient.Steps

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType FreeTypeContext isObjectPattern isObjectPatternList)
open Mettapedia.GSLT.LanguageDef.BagNormalForm (elementsHaveType_iff)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (BlockSignature Prenex ProcEquiv Members SortedEquiv
  rename rename_bvar rename_comp liftBVars_eq_rename shiftAbove bag_perm_equivalent par_equivalent par_members
  restricts_congr restrict_fill members_of_bag isObjectPattern_rename size ReplicationStepAt ReactsAt)
open Mettapedia.Languages.ProcessCalculi.Ambient.Located (locatedCalc locatedBlock locatedRepBlock locatedLanguage)
open Mettapedia.Languages.ProcessCalculi.Ambient.Encoding (nameType procType encode shiftName rename_encode
  encode_amb encode_bag encode_in encode_out encode_object)
open Mettapedia.Languages.ProcessCalculi.Ambient.Decoding (shiftName_bvar)

variable {free : FreeTypeContext}

/-! ## Bags of located processes -/

/-- **A bag inside a bag is flattened.** -/
theorem flatten_equivalent {bound : List TypeExpr} {pre inner post : List Pattern}
    (members : Members locatedCalc locatedBlock free bound (pre ++ inner ++ post)) :
    ProcEquiv locatedCalc locatedBlock free bound
      (.collection .hashBag (pre ++ .collection .hashBag inner none :: post) none)
      (.collection .hashBag (pre ++ inner ++ post) none) := by
  have signature : BlockSignature locatedCalc locatedBlock := locatedLanguage.toBlockSignature
  have innerTyped : HasType locatedCalc free bound (.collection .hashBag inner none) procType :=
    signature.bag_typed (rest := none) (elementsHaveType_iff.mpr fun e h => members e (by simp [h]))
  have sourceTyped : HasType locatedCalc free bound
      (.collection .hashBag (pre ++ .collection .hashBag inner none :: post) none) procType :=
    signature.bag_typed (rest := none) (elementsHaveType_iff.mpr fun e h => by
      simp only [List.mem_append, List.mem_cons] at h
      rcases h with h | rfl | h
      · exact members e (by simp [h])
      · exact innerTyped
      · exact members e (by simp [h]))
  have targetTyped : HasType locatedCalc free bound (.collection .hashBag (pre ++ inner ++ post) none) procType :=
    signature.bag_typed (rest := none) (elementsHaveType_iff.mpr members)
  exact SortedEquiv.ofDerived (signature.flatten sourceTyped) sourceTyped targetTyped

/-- **A bag holding one more member is regrouped**: the member that the mover's content holds first, the rest of the
content as one bag, and the other members after. -/
theorem regroup {bound : List TypeExpr} {front inner rest : List Pattern} {head : Pattern}
    (permutation : inner.Perm (head :: rest))
    (members : Members locatedCalc locatedBlock free bound (front ++ inner)) :
    ProcEquiv locatedCalc locatedBlock free bound
      (.collection .hashBag (front ++ [.collection .hashBag inner none]) none)
      (.collection .hashBag (head :: .collection .hashBag rest none :: front) none) := by
  have flattened := flatten_equivalent (pre := front) (post := []) (by simpa using members)
  simp only [List.append_nil] at flattened
  have permuted : (front ++ inner).Perm ([head] ++ rest ++ front) :=
    List.perm_append_comm.trans (List.Perm.append_right front permutation)
  have unflattened := flatten_equivalent (pre := [head]) (inner := rest) (post := front)
    (fun e h => members e (permuted.symm.subset h))
  exact .trans _ _ _ flattened (.trans _ _ _ (bag_perm_equivalent (language := locatedCalc)
    (block := locatedRepBlock) members permuted) (.symm _ _ unflattened))

/-! ## Lifting located forms past the locations -/

theorem shiftAbove_one_succ : shiftAbove 1 1 ∘ Nat.succ = Nat.succ ∘ Nat.succ := by
  funext index; simp [shiftAbove]

theorem shiftAbove_zero_succ : shiftAbove 0 1 ∘ Nat.succ = Nat.succ ∘ Nat.succ := by
  funext index; simp [shiftAbove]

/-- A located form read one location deeper, its own location innermost. -/
theorem lift_inner_encode (relabel : Nat → Nat) (process : Pattern) :
    liftBVars 1 1 (encode (Nat.succ ∘ relabel) (.bvar 0) process) =
      encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 0) process := by
  rw [liftBVars_eq_rename, rename_encode _ (Nat.lt_succ_self _), rename_bvar]; congr 1

/-- A located form read under one more location outside it. -/
theorem lift_outer_encode (relabel : Nat → Nat) (process : Pattern) :
    liftBVars 0 1 (encode (Nat.succ ∘ relabel) (.bvar 0) process) =
      encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 1) process := by
  rw [liftBVars_eq_rename, rename_encode _ (Nat.lt_succ_self _), rename_bvar]; congr 1

theorem lift_inner_name (relabel : Nat → Nat) (name : Pattern) :
    liftBVars 1 1 (rename (Nat.succ ∘ relabel) name) = rename (Nat.succ ∘ Nat.succ ∘ relabel) name := by
  rw [liftBVars_eq_rename, rename_comp]; congr 1

theorem lift_outer_name (relabel : Nat → Nat) (name : Pattern) :
    liftBVars 0 1 (rename (Nat.succ ∘ relabel) name) = rename (Nat.succ ∘ Nat.succ ∘ relabel) name := by
  rw [liftBVars_eq_rename, rename_comp]; congr 1

/-- The place of the ambients, read under both locations, alike from either. -/
theorem lift_place (here : Pattern) : liftBVars 1 1 (shiftName here) = liftBVars 0 1 (shiftName here) := by
  rw [liftBVars_eq_rename, liftBVars_eq_rename, shiftName, rename_comp, rename_comp,
    shiftAbove_one_succ, shiftAbove_zero_succ]

/-- Lifting a bag lifts its members. -/
theorem liftBVars_bag (cutoff shift : Nat) (elements : List Pattern) :
    liftBVars cutoff shift (.collection .hashBag elements none) =
      .collection .hashBag (elements.map (liftBVars cutoff shift)) none := by
  simp [liftBVars, Mettapedia.OSLF.MeTTaIL.Substitution.liftBVarsList_eq_map]

/-! ## Shared sibling and nested two-ambient block normalizations -/

private theorem members_of_restrict2 {bound : List TypeExpr} {items : List Pattern}
    (typed : HasType locatedCalc free bound
      (Prenex.restricts locatedBlock 2 (.collection .hashBag items none)) procType) :
    Members locatedCalc locatedBlock free (List.replicate 2 nameType ++ bound) items := by
  have sig : BlockSignature locatedCalc locatedBlock := locatedLanguage.toBlockSignature
  obtain ⟨outerBody, -, -⟩ := sig.restriction_typed typed
  obtain ⟨innerBody, -, -⟩ := sig.restriction_typed outerBody
  exact members_of_bag (language := locatedCalc) (block := locatedBlock) innerBody

private theorem members_front_bag {bound : List TypeExpr} {front content : List Pattern}
    (whole : Members locatedCalc locatedBlock free bound (front ++ [.collection .hashBag content none])) :
    Members locatedCalc locatedBlock free bound (front ++ content) := fun e h => by
  have : BlockSignature locatedCalc locatedBlock := locatedLanguage.toBlockSignature
  rcases List.mem_append.mp h with h | h
  · exact whole e (List.mem_append_left _ h)
  · exact members_of_bag (language := locatedCalc) (block := locatedBlock)
      (whole _ (List.mem_append_right _ (List.mem_singleton_self _))) e h

private theorem restricts2_regroup_reorder {bound : List TypeExpr}
    {a b c head : Pattern} {content rest : List Pattern}
    (hPerm : content.Perm (head :: rest))
    (leftTyped : HasType locatedCalc free bound
      (Prenex.restricts locatedBlock 2 (.collection .hashBag ([a, b, c] ++ [.collection .hashBag content none]) none))
      procType) :
    ProcEquiv locatedCalc locatedBlock free bound
      (Prenex.restricts locatedBlock 2 (.collection .hashBag ([a, b, c] ++ [.collection .hashBag content none]) none))
      (Prenex.restricts locatedBlock 2 (.collection .hashBag
        [c, head, a, .collection .hashBag rest none, b] none)) := by
  have : BlockSignature locatedCalc locatedBlock := locatedLanguage.toBlockSignature
  have contentMembers := members_front_bag (members_of_restrict2 leftTyped)
  have regrouped := restricts_congr (language := locatedCalc) (block := locatedBlock) 2
    (regroup hPerm contentMembers)
  have rightMembers := members_of_restrict2 ((SortedEquiv.typed_iff regrouped).mp leftTyped)
  have reordered := restricts_congr (language := locatedCalc) (block := locatedBlock) 2
    (bag_perm_equivalent (language := locatedCalc) (block := locatedRepBlock) rightMembers
      ((List.perm_middle (l₁ := [_, _, _, _]) (l₂ := [])).trans
        (((List.Perm.swap _ _ [_]).cons _).cons _)))
  exact .trans _ _ _ regrouped reordered

/-- Two sibling ambients, the first holding a distinguished component `head` among `inner`, normalize to a
2-restriction block with the peer's location outside and the mover's inside. Used symmetrically for both
`enter_source_block` and `exit_target_block`. -/
private theorem siblingAmbients_block {bound : List TypeExpr} {relabel : Nat → Nat}
    {here name peerName peerHost head : Pattern} {inner rest : List Pattern}
    (hPerm : inner.Perm (head :: rest))
    (pairTyped : HasType locatedCalc free bound (.collection .hashBag
      [encode relabel here (.apply "AAmb" [name, .collection .hashBag inner none]),
        encode relabel here (.apply "AAmb" [peerName, peerHost])] none) procType) :
    ProcEquiv locatedCalc locatedBlock free bound
      (.collection .hashBag [encode relabel here (.apply "AAmb" [name, .collection .hashBag inner none]),
        encode relabel here (.apply "AAmb" [peerName, peerHost])] none)
      (Prenex.restricts locatedBlock 2 (.collection .hashBag
        [.apply "LAmb" [liftBVars 0 1 (shiftName here), .bvar 0, rename (Nat.succ ∘ Nat.succ ∘ relabel) name],
          encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 0) head,
          .apply "LAmb" [liftBVars 0 1 (shiftName here), .bvar 1, rename (Nat.succ ∘ Nat.succ ∘ relabel) peerName],
          .collection .hashBag (rest.map (encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 0))) none,
          encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 1) peerHost] none)) := by
  have signature : BlockSignature locatedCalc locatedBlock := locatedLanguage.toBlockSignature
  set moverBlock : Prenex := ⟨1, [.apply "LAmb" [shiftName here, .bvar 0, rename (Nat.succ ∘ relabel) name],
    .collection .hashBag (inner.map (encode (Nat.succ ∘ relabel) (.bvar 0))) none]⟩ with moverBlockIs
  set peerBlock : Prenex := ⟨1, [.apply "LAmb" [shiftName here, .bvar 0, rename (Nat.succ ∘ relabel) peerName],
    encode (Nat.succ ∘ relabel) (.bvar 0) peerHost]⟩ with peerBlockIs
  have moverIs : encode relabel here (.apply "AAmb" [name, .collection .hashBag inner none]) =
      moverBlock.toPattern locatedBlock := by rw [encode_amb, encode_bag]; rfl
  have peerIs : encode relabel here (.apply "AAmb" [peerName, peerHost]) = peerBlock.toPattern locatedBlock := by
    rw [encode_amb]; rfl
  rw [moverIs, peerIs] at pairTyped ⊢
  have pairMembers := members_of_bag (language := locatedCalc) (block := locatedBlock) pairTyped
  obtain ⟨moverBody, -, -⟩ := signature.restriction_typed (pairMembers (moverBlock.toPattern locatedBlock) (by simp))
  obtain ⟨peerBody, -, -⟩ := signature.restriction_typed (pairMembers (peerBlock.toPattern locatedBlock) (by simp))
  have moverMembers : Members locatedCalc locatedBlock free (List.replicate moverBlock.count nameType ++ bound)
      moverBlock.components := members_of_bag (language := locatedCalc) (block := locatedBlock) moverBody
  have peerMembers : Members locatedCalc locatedBlock free (List.replicate peerBlock.count nameType ++ bound)
      peerBlock.components := members_of_bag (language := locatedCalc) (block := locatedBlock) peerBody
  have swapped := bag_perm_equivalent (language := locatedCalc) (block := locatedRepBlock) pairMembers
    (List.Perm.swap (peerBlock.toPattern locatedBlock) (moverBlock.toPattern locatedBlock) [])
  have joined := par_equivalent (language := locatedCalc) (block := locatedBlock) peerMembers moverMembers
  have combined : ProcEquiv locatedCalc locatedBlock free bound _ _ := .trans _ _ _ swapped joined
  have joinedTyped := (SortedEquiv.typed_iff combined).mp pairTyped
  have flatIs : (peerBlock.par moverBlock).toPattern locatedBlock = Prenex.restricts locatedBlock 2
      (.collection .hashBag
        ([.apply "LAmb" [liftBVars 0 1 (shiftName here), .bvar 1, rename (Nat.succ ∘ Nat.succ ∘ relabel) peerName],
          encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 1) peerHost,
          .apply "LAmb" [liftBVars 0 1 (shiftName here), .bvar 0, rename (Nat.succ ∘ Nat.succ ∘ relabel) name]] ++
        [.collection .hashBag (inner.map (encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 0))) none]) none) := by
    simp only [Prenex.toPattern, Prenex.par, peerBlockIs, moverBlockIs, List.map_cons, List.map_nil,
      liftBVars, Mettapedia.OSLF.MeTTaIL.Substitution.liftBVarsList_eq_map, lift_outer_name,
      lift_outer_encode, lift_inner_name, lift_place]
    have hInner : List.map (liftBVars 1 1) (List.map (encode (Nat.succ ∘ relabel) (.bvar 0)) inner) =
        inner.map (encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 0)) := by
      rw [List.map_map]; exact List.map_congr_left fun _ _ => lift_inner_encode relabel _
    rw [hInner]; rfl
  rw [flatIs] at combined joinedTyped
  exact .trans _ _ _ combined (restricts2_regroup_reorder (hPerm.map _) joinedTyped)

/-- A parent ambient's outer body `[marker, outerRest, moverBlock]` under one restriction normalizes to a
2-restriction block with the parent's location outside and the mover's inside. Used symmetrically for both
`enter_target_block` and `exit_source_block`. -/
private theorem nestedJoin_block {bound : List TypeExpr} {relabel : Nat → Nat}
    {here name hostName outerRest head : Pattern} {inner rest : List Pattern}
    (hPerm : inner.Perm (head :: rest))
    (outerTyped : HasType locatedCalc free bound
      (.apply "LNu" [.lambda none (.collection .hashBag
        [.apply "LAmb" [shiftName here, .bvar 0, rename (Nat.succ ∘ relabel) hostName],
          outerRest,
          (Prenex.mk 1 [.apply "LAmb" [.bvar 1, .bvar 0, rename (Nat.succ ∘ Nat.succ ∘ relabel) name],
            .collection .hashBag (inner.map (encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 0))) none]).toPattern
              locatedBlock] none)]) procType) :
    ProcEquiv locatedCalc locatedBlock free bound
      (.apply "LNu" [.lambda none (.collection .hashBag
        [.apply "LAmb" [shiftName here, .bvar 0, rename (Nat.succ ∘ relabel) hostName],
          outerRest,
          (Prenex.mk 1 [.apply "LAmb" [.bvar 1, .bvar 0, rename (Nat.succ ∘ Nat.succ ∘ relabel) name],
            .collection .hashBag (inner.map (encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 0))) none]).toPattern
              locatedBlock] none)])
      (Prenex.restricts locatedBlock 2 (.collection .hashBag
        [.apply "LAmb" [.bvar 1, .bvar 0, rename (Nat.succ ∘ Nat.succ ∘ relabel) name],
          encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 0) head,
          .apply "LAmb" [liftBVars 0 1 (shiftName here), .bvar 1, rename (Nat.succ ∘ Nat.succ ∘ relabel) hostName],
          .collection .hashBag (rest.map (encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 0))) none,
          liftBVars 0 1 outerRest] none)) := by
  have signature : BlockSignature locatedCalc locatedBlock := locatedLanguage.toBlockSignature
  set marker := Pattern.apply "LAmb" [shiftName here, .bvar 0, rename (Nat.succ ∘ relabel) hostName] with markerIs
  set moverBlock : Prenex := ⟨1, [.apply "LAmb" [.bvar 1, .bvar 0, rename (Nat.succ ∘ Nat.succ ∘ relabel) name],
    .collection .hashBag (inner.map (encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 0))) none]⟩ with moverBlockIs
  set outerBlock : Prenex := ⟨0, [marker, outerRest]⟩ with outerBlockIs
  obtain ⟨insideTyped, -, -⟩ := signature.restriction_typed outerTyped
  have tripleMembers := members_of_bag (language := locatedCalc) (block := locatedBlock) insideTyped
  have markerTyped := tripleMembers marker (by simp)
  have outerRestTyped := tripleMembers outerRest (by simp)
  have moverTyped := tripleMembers (moverBlock.toPattern locatedBlock) (by simp)
  obtain ⟨moverBody, -, -⟩ := signature.restriction_typed moverTyped
  have moverMembers : Members locatedCalc locatedBlock free (List.replicate moverBlock.count nameType ++
      (nameType :: bound)) moverBlock.components := members_of_bag (language := locatedCalc) (block := locatedBlock)
    moverBody
  have outerMembers : Members locatedCalc locatedBlock free (List.replicate outerBlock.count nameType ++
      (nameType :: bound)) outerBlock.components := fun e h => by
    simp only [outerBlockIs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> assumption
  have grouped := flatten_equivalent (pre := []) (inner := [marker, outerRest])
    (post := [moverBlock.toPattern locatedBlock]) (by simpa using tripleMembers)
  simp only [List.nil_append, List.cons_append] at grouped
  have joined := par_equivalent (language := locatedCalc) (block := locatedBlock) outerMembers moverMembers
  have closed := restrict_fill (language := locatedCalc) (block := locatedBlock)
    (.trans _ _ _ (.symm _ _ grouped) joined)
  have closedTyped := (SortedEquiv.typed_iff closed).mp outerTyped
  have flatIs : Pattern.apply locatedBlock.restrict [.lambda none ((outerBlock.par moverBlock).toPattern locatedBlock)] =
      Prenex.restricts locatedBlock 2 (.collection .hashBag
        ([.apply "LAmb" [liftBVars 0 1 (shiftName here), .bvar 1, rename (Nat.succ ∘ Nat.succ ∘ relabel) hostName],
          liftBVars 0 1 outerRest,
          .apply "LAmb" [.bvar 1, .bvar 0, rename (Nat.succ ∘ Nat.succ ∘ relabel) name]] ++
        [.collection .hashBag (inner.map (encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 0))) none]) none) := by
    simp only [Prenex.toPattern, Prenex.par, outerBlockIs, moverBlockIs, markerIs, List.map_cons, List.map_nil,
      liftBVars, Mettapedia.OSLF.MeTTaIL.Substitution.liftBVarsList_eq_map, lift_outer_name, List.map_map]
    simp only [Function.comp_def, Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars_zero]
    rfl
  rw [flatIs] at closed closedTyped
  exact .trans _ _ _ closed (restricts2_regroup_reorder (hPerm.map _) closedTyped)

/-! ## Entering: the redex as a block -/

/-- **Two sibling ambients, the first holding an entry capability, are a block of their locations**: the target's
location outside, the mover's inside, the redex's parts in front of the rest of the mover's content as one bag and
the target's content. -/
theorem enter_source_block {bound : List TypeExpr} {relabel : Nat → Nat} {here name target process host : Pattern}
    {inner : List Pattern} {k : Nat} (inside : k < inner.length)
    (capability : inner[k] = .apply "AIn" [target, process])
    (pairTyped : HasType locatedCalc free bound (.collection .hashBag
      [encode relabel here (.apply "AAmb" [name, .collection .hashBag inner none]),
        encode relabel here (.apply "AAmb" [target, host])] none) procType) :
    ProcEquiv locatedCalc locatedBlock free bound
      (.collection .hashBag [encode relabel here (.apply "AAmb" [name, .collection .hashBag inner none]),
        encode relabel here (.apply "AAmb" [target, host])] none)
      (Prenex.restricts locatedBlock 2 (.collection .hashBag
        (LocRedex.parts (.move true (liftBVars 0 1 (shiftName here)) (.bvar 0) (.bvar 1)
            (rename (Nat.succ ∘ Nat.succ ∘ relabel) name) (rename (Nat.succ ∘ Nat.succ ∘ relabel) target)
            (encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 0) process)) ++
          [.collection .hashBag ((inner.eraseIdx k).map (encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 0))) none,
            encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 1) host]) none)) := by
  have eqv := siblingAmbients_block (List.getElem_cons_eraseIdx_perm inside).symm pairTyped
  rw [capability, encode_in] at eqv
  exact eqv

/-- **The ambient that was entered, holding the mover, is a block of their locations**, the redex's results in
front of the same rest. -/
theorem enter_target_block {bound : List TypeExpr} {relabel : Nat → Nat} {here name target process host : Pattern}
    {inner : List Pattern}
    (typed : HasType locatedCalc free bound (encode relabel here (.apply "AAmb" [target, .collection .hashBag
      [.apply "AAmb" [name, .collection .hashBag (process :: inner) none], host] none])) procType) :
    ProcEquiv locatedCalc locatedBlock free bound
      (encode relabel here (.apply "AAmb" [target, .collection .hashBag
        [.apply "AAmb" [name, .collection .hashBag (process :: inner) none], host] none]))
      (Prenex.restricts locatedBlock 2 (.collection .hashBag
        (LocRedex.result (.move true (liftBVars 0 1 (shiftName here)) (.bvar 0) (.bvar 1)
            (rename (Nat.succ ∘ Nat.succ ∘ relabel) name) (rename (Nat.succ ∘ Nat.succ ∘ relabel) target)
            (encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 0) process)) ++
          [.collection .hashBag (inner.map (encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 0))) none,
            encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 1) host]) none)) := by
  have signature : BlockSignature locatedCalc locatedBlock := locatedLanguage.toBlockSignature
  set marker := Pattern.apply "LAmb" [shiftName here, .bvar 0, rename (Nat.succ ∘ relabel) target]
  set hostRead := encode (Nat.succ ∘ relabel) (.bvar 0) host
  set moverPat := (Prenex.mk 1 [.apply "LAmb" [.bvar 1, .bvar 0, rename (Nat.succ ∘ Nat.succ ∘ relabel) name],
    .collection .hashBag ((process :: inner).map (encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 0))) none]).toPattern
      locatedBlock
  have readIs : encode relabel here (.apply "AAmb" [target, .collection .hashBag
      [.apply "AAmb" [name, .collection .hashBag (process :: inner) none], host] none]) =
      .apply "LNu" [.lambda none (.collection .hashBag
        [marker, .collection .hashBag [moverPat, hostRead] none] none)] := by
    rw [encode_amb, encode_bag]; simp only [List.map_cons, List.map_nil]
    rw [encode_amb, encode_bag, shiftName_bvar]; rfl
  rw [readIs] at typed ⊢
  obtain ⟨insideTyped, -, -⟩ := signature.restriction_typed typed
  have insideMembers := members_of_bag (language := locatedCalc) (block := locatedBlock) insideTyped
  have pairMembers := members_of_bag (language := locatedCalc) (block := locatedBlock)
    (insideMembers (.collection .hashBag [moverPat, hostRead] none) (by simp))
  have flatMembers : Members locatedCalc locatedBlock free (nameType :: bound)
      ([marker] ++ [moverPat, hostRead] ++ []) := fun e h => by
    simp only [List.append_nil, List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact insideMembers _ (by simp)
    · exact pairMembers _ (by simp)
    · exact pairMembers _ (by simp)
  have flattened := flatten_equivalent (pre := [marker]) (post := []) flatMembers
  simp only [List.append_nil, List.singleton_append] at flattened
  have swapped := bag_perm_equivalent (language := locatedCalc) (block := locatedRepBlock)
    (by simpa using flatMembers) ((List.Perm.swap hostRead moverPat []).cons marker)
  have pre := restrict_fill (language := locatedCalc) (block := locatedBlock) (.trans _ _ _ flattened swapped)
  have joined := nestedJoin_block (relabel := relabel) (here := here) (name := name) (hostName := target)
    (outerRest := hostRead) (List.Perm.refl (process :: inner)) ((SortedEquiv.typed_iff pre).mp typed)
  rw [lift_outer_encode] at joined
  exact .trans _ _ _ pre joined

/-! ## Entering as a reaction -/

theorem perm_two (elements : List Pattern) (first : Nat) (firstInside : first < elements.length) (second : Nat)
    (secondInside : second < (elements.eraseIdx first).length) :
    elements.Perm (elements[first] :: (elements.eraseIdx first)[second] ::
      (elements.eraseIdx first).eraseIdx second) :=
  (List.getElem_cons_eraseIdx_perm firstInside).symm.trans
    ((List.getElem_cons_eraseIdx_perm secondInside).symm.cons _)

theorem lift_object {pattern : Pattern} (cutoff shift : Nat) (object : isObjectPattern pattern = true) :
    isObjectPattern (liftBVars cutoff shift pattern) = true := by
  rw [liftBVars_eq_rename, isObjectPattern_rename]; exact object

theorem encode_object' {relabel : Nat → Nat} {here process : Pattern} (hereObject : isObjectPattern here = true)
    (object : isObjectPattern process = true) : isObjectPattern (encode relabel here process) = true :=
  encode_object (size process + 1) (Nat.lt_succ_self _) hereObject object

private theorem isObject_encode_bag {relabel : Nat → Nat} {here : Pattern} {items : List Pattern}
    (hereObj : isObjectPattern here = true) (itemsObj : ∀ e ∈ items, isObjectPattern e = true) :
    isObjectPattern (.collection .hashBag (items.map (encode relabel here)) none) = true := by
  simp only [isObjectPattern, Bool.and_eq_true, Option.isNone_none, true_and,
    Mettapedia.GSLT.LanguageDef.BagNormalForm.isObjectPatternList_iff]
  intro e h
  obtain ⟨orig, hOrig, rfl⟩ := List.mem_map.mp h
  exact encode_object' hereObj (itemsObj orig hOrig)

private theorem move_objects {entering : Bool} {relabel : Nat → Nat} {here name target process tail : Pattern}
    {inner : List Pattern}
    (hereObj : isObjectPattern here = true) (nameObj : isObjectPattern name = true)
    (targetObj : isObjectPattern target = true) (procObj : isObjectPattern process = true)
    (innerObj : ∀ e ∈ inner, isObjectPattern e = true) (tailObj : isObjectPattern tail = true) :
    ∀ e ∈ locatedReactions.parts (.move entering (liftBVars 0 1 (shiftName here)) (.bvar 0) (.bvar 1)
        (rename (Nat.succ ∘ Nat.succ ∘ relabel) name) (rename (Nat.succ ∘ Nat.succ ∘ relabel) target)
        (encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 0) process)) ++
      [.collection .hashBag (inner.map (encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 0))) none, tail],
      isObjectPattern e = true := by
  have placeObj : isObjectPattern (liftBVars 0 1 (shiftName here)) = true :=
    lift_object 0 1 (by rw [shiftName, isObjectPattern_rename]; exact hereObj)
  have renObj : ∀ {p : Pattern}, isObjectPattern p = true →
      isObjectPattern (rename (Nat.succ ∘ Nat.succ ∘ relabel) p) = true := fun h => by
    rw [isObjectPattern_rename]; exact h
  intro e h
  cases entering <;>
    simp only [locatedReactions, LocRedex.parts, LocRedex.before, LocRedex.capability, Bool.false_eq_true,
      ite_true, ite_false, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
  · rcases h with rfl | rfl | rfl | rfl | rfl
    · simp [isObjectPattern, isObjectPatternList, renObj nameObj]
    · simp [isObjectPattern, isObjectPatternList, renObj targetObj, encode_object' (here := .bvar 0) rfl procObj]
    · simp [isObjectPattern, isObjectPatternList, placeObj, renObj targetObj]
    · exact isObject_encode_bag rfl innerObj
    · exact tailObj
  · rcases h with rfl | rfl | rfl | rfl | rfl
    · simp [isObjectPattern, isObjectPatternList, placeObj, renObj nameObj]
    · simp [isObjectPattern, isObjectPatternList, renObj targetObj, encode_object' (here := .bvar 0) rfl procObj]
    · simp [isObjectPattern, isObjectPatternList, placeObj, renObj targetObj]
    · exact isObject_encode_bag rfl innerObj
    · exact tailObj

/-- **Two sibling ambients, one entering the other, react as located atoms** at the front of the block of their
locations. -/
theorem reacts_enter_core {bound : List TypeExpr} {relabel : Nat → Nat} {here name target process host : Pattern}
    {inner : List Pattern} {k : Nat} (inside : k < inner.length)
    (capability : inner[k] = .apply "AIn" [target, process])
    (hereObject : isObjectPattern here = true) (nameObject : isObjectPattern name = true)
    (targetObject : isObjectPattern target = true) (processObject : isObjectPattern process = true)
    (hostObject : isObjectPattern host = true) (innerObjects : ∀ element ∈ inner, isObjectPattern element = true)
    (pairTyped : HasType locatedCalc free bound (.collection .hashBag
      [encode relabel here (.apply "AAmb" [name, .collection .hashBag inner none]),
        encode relabel here (.apply "AAmb" [target, host])] none) procType)
    (contractumTyped : HasType locatedCalc free bound (encode relabel here (.apply "AAmb" [target,
      .collection .hashBag [.apply "AAmb" [name, .collection .hashBag (process :: inner.eraseIdx k) none], host] none]))
      procType) :
    ∃ count redex rest, ReplicationStepAt locatedReactions free bound
      (.collection .hashBag [encode relabel here (.apply "AAmb" [name, .collection .hashBag inner none]),
        encode relabel here (.apply "AAmb" [target, host])] none)
      (encode relabel here (.apply "AAmb" [target, .collection .hashBag
        [.apply "AAmb" [name, .collection .hashBag (process :: inner.eraseIdx k) none], host] none]))
      count redex rest := by
  have source := enter_source_block inside capability pairTyped
  have target' := enter_target_block (inner := inner.eraseIdx k) contractumTyped
  exact ⟨2, LocRedex.move true (liftBVars 0 1 (shiftName here)) (.bvar 0) (.bvar 1)
      (rename (Nat.succ ∘ Nat.succ ∘ relabel) name) (rename (Nat.succ ∘ Nat.succ ∘ relabel) target)
      (encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 0) process),
    [.collection .hashBag ((inner.eraseIdx k).map (encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 0))) none,
      encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 1) host],
    ⟨members_of_restrict2 ((SortedEquiv.typed_iff source).mp pairTyped),
     move_objects hereObject nameObject targetObject processObject
       (fun e h => innerObjects e (List.mem_of_mem_eraseIdx h)) (encode_object' rfl hostObject),
     source.toEquationEquiv, target'.toEquationEquiv⟩⟩

/-- **An ambient entering a sibling, among other components, reacts as located atoms** at the front of a block. -/
theorem reacts_enter {bound : List TypeExpr} {relabel : Nat → Nat} {here : Pattern} {elements : List Pattern}
    {i j k : Nat} (hi : i < elements.length) (hj : j < (elements.eraseIdx i).length)
    {name target process host : Pattern} {inner : List Pattern} (hk : k < inner.length)
    (mover : elements[i] = .apply "AAmb" [name, .collection .hashBag inner none])
    (capability : inner[k] = .apply "AIn" [target, process])
    (destination : (elements.eraseIdx i)[j] = .apply "AAmb" [target, host])
    (hereObject : isObjectPattern here = true) (objects : ∀ element ∈ elements, isObjectPattern element = true)
    (sourceTyped : HasType locatedCalc free bound (encode relabel here (.collection .hashBag elements none)) procType)
    (contractumTyped : HasType locatedCalc free bound (encode relabel here (.collection .hashBag
      (.apply "AAmb" [target, .collection .hashBag [.apply "AAmb" [name, .collection .hashBag
        (process :: inner.eraseIdx k) none], host] none] :: (elements.eraseIdx i).eraseIdx j) none)) procType) :
    ∃ count redex rest, ReplicationStepAt locatedReactions free bound
      (encode relabel here (.collection .hashBag elements none))
      (encode relabel here (.collection .hashBag
        (.apply "AAmb" [target, .collection .hashBag [.apply "AAmb" [name, .collection .hashBag
          (process :: inner.eraseIdx k) none], host] none] :: (elements.eraseIdx i).eraseIdx j) none))
      count redex rest := by
  have signature : BlockSignature locatedCalc locatedRepBlock.toBlock := locatedLanguage.toBlockSignature
  set others := (elements.eraseIdx i).eraseIdx j
  have moverObject := objects _ (List.getElem_mem hi)
  have destinationObject := objects _ (List.mem_of_mem_eraseIdx (List.getElem_mem hj))
  rw [mover] at moverObject; rw [destination] at destinationObject
  obtain ⟨nameObject, innerBagObject⟩ := pair_objects moverObject
  obtain ⟨targetObject, hostObject⟩ := pair_objects destinationObject
  obtain ⟨-, innerObjects⟩ := bag_objects innerBagObject
  have capabilityObject := innerObjects _ (List.getElem_mem hk)
  rw [capability] at capabilityObject
  obtain ⟨-, processObject⟩ := pair_objects capabilityObject
  have permutation := perm_two elements i hi j hj
  rw [mover, destination] at permutation
  rw [encode_bag] at sourceTyped ⊢
  rw [encode_bag, List.map_cons] at contractumTyped ⊢
  have sourceMembers := members_of_bag (language := locatedCalc) (block := locatedBlock) sourceTyped
  have mappedPerm := permutation.map (encode relabel here)
  simp only [List.map_cons] at mappedPerm
  have pairMembers : Members locatedCalc locatedBlock free bound
      [encode relabel here (.apply "AAmb" [name, .collection .hashBag inner none]),
        encode relabel here (.apply "AAmb" [target, host])] := fun e h =>
    sourceMembers e (mappedPerm.symm.subset (by simp at h ⊢; tauto))
  have pairTyped := signature.bag_typed (rest := none) (elementsHaveType_iff.mpr pairMembers)
  have contractumMembers := members_of_bag (language := locatedCalc) (block := locatedBlock) contractumTyped
  obtain ⟨count, redex, rest, core⟩ := reacts_enter_core hk capability hereObject nameObject targetObject
    processObject hostObject innerObjects pairTyped (contractumMembers _ List.mem_cons_self)
  have othersMembers : Members locatedCalc locatedBlock free bound (others.map (encode relabel here)) :=
    fun e h => sourceMembers e (mappedPerm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
  have groupedMembers : Members locatedCalc locatedBlock free bound
      (.collection .hashBag [encode relabel here (.apply "AAmb" [name, .collection .hashBag inner none]),
        encode relabel here (.apply "AAmb" [target, host])] none :: others.map (encode relabel here)) := fun e h =>
    (List.mem_cons.mp h).elim (fun eq => eq ▸ pairTyped) (othersMembers e)
  have groupedTyped := signature.bag_typed (rest := none) (elementsHaveType_iff.mpr groupedMembers)
  have groupedObjects : ∀ e ∈ .collection .hashBag [encode relabel here (.apply "AAmb" [name,
      .collection .hashBag inner none]), encode relabel here (.apply "AAmb" [target, host])] none ::
      others.map (encode relabel here), isObjectPattern e = true := fun e h => by
    rcases List.mem_cons.mp h with rfl | inOthers
    · simp only [isObjectPattern, Bool.and_eq_true, Option.isNone_none, true_and,
        Mettapedia.GSLT.LanguageDef.BagNormalForm.isObjectPatternList_iff, List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl)
      · exact encode_object' hereObject moverObject
      · exact encode_object' hereObject destinationObject
    · obtain ⟨orig, hOrig, rfl⟩ := List.mem_map.mp inOthers
      exact encode_object' hereObject (objects orig (List.mem_of_mem_eraseIdx (List.mem_of_mem_eraseIdx hOrig)))
  have lifted := ReactsAt.inBag 0 (by simp) (locatedReactions.result_members redex) groupedTyped groupedObjects core
  simp only [List.eraseIdx_cons_zero] at lifted
  have ungrouped := flatten_equivalent (pre := [])
    (inner := [encode relabel here (.apply "AAmb" [name, .collection .hashBag inner none]),
      encode relabel here (.apply "AAmb" [target, host])])
    (post := others.map (encode relabel here))
    (fun e h => sourceMembers e (mappedPerm.symm.subset (by simpa using h)))
  simp only [List.nil_append, List.cons_append] at ungrouped
  have reordered := bag_perm_equivalent (language := locatedCalc) (block := locatedRepBlock) sourceMembers mappedPerm
  exact ⟨count, redex, _, ReactsAt.congr lifted
    (.trans _ _ _ reordered.toEquationEquiv (.symm _ _ ungrouped.toEquationEquiv)) (.refl _)⟩

/-! ## Leaving: the redex as a block -/

/-- **The ambient that left, beside the ambient it left, is a block of their locations**, the redex's results in front
of the rest of the mover's content and of the parent's content, each as one bag. -/
theorem exit_target_block {bound : List TypeExpr} {relabel : Nat → Nat} {here name parent process : Pattern}
    {inner others : List Pattern}
    (pairTyped : HasType locatedCalc free bound (.collection .hashBag
      [encode relabel here (.apply "AAmb" [name, .collection .hashBag (process :: inner) none]),
        encode relabel here (.apply "AAmb" [parent, .collection .hashBag others none])] none) procType) :
    ProcEquiv locatedCalc locatedBlock free bound
      (.collection .hashBag [encode relabel here (.apply "AAmb" [name, .collection .hashBag (process :: inner) none]),
        encode relabel here (.apply "AAmb" [parent, .collection .hashBag others none])] none)
      (Prenex.restricts locatedBlock 2 (.collection .hashBag
        (LocRedex.result (.move false (liftBVars 0 1 (shiftName here)) (.bvar 0) (.bvar 1)
            (rename (Nat.succ ∘ Nat.succ ∘ relabel) name) (rename (Nat.succ ∘ Nat.succ ∘ relabel) parent)
            (encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 0) process)) ++
          [.collection .hashBag (inner.map (encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 0))) none,
            .collection .hashBag (others.map (encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 1))) none]) none)) := by
  have eqv := siblingAmbients_block (List.Perm.refl (process :: inner)) pairTyped
  rw [encode_bag] at eqv
  exact eqv

/-- **An ambient holding an ambient with an exit capability for it is a block of their locations**: the parent's
location outside, the mover's inside, the redex's parts in front of the rest of the mover's content and of the
parent's content, each as one bag. -/
theorem exit_source_block {bound : List TypeExpr} {relabel : Nat → Nat} {here name parent process : Pattern}
    {contents inner : List Pattern} {i k : Nat} (hi : i < contents.length)
    (mover : contents[i] = .apply "AAmb" [name, .collection .hashBag inner none])
    (hk : k < inner.length) (capability : inner[k] = .apply "AOut" [parent, process])
    (typed : HasType locatedCalc free bound
      (encode relabel here (.apply "AAmb" [parent, .collection .hashBag contents none])) procType) :
    ProcEquiv locatedCalc locatedBlock free bound
      (encode relabel here (.apply "AAmb" [parent, .collection .hashBag contents none]))
      (Prenex.restricts locatedBlock 2 (.collection .hashBag
        (LocRedex.parts (.move false (liftBVars 0 1 (shiftName here)) (.bvar 0) (.bvar 1)
            (rename (Nat.succ ∘ Nat.succ ∘ relabel) name) (rename (Nat.succ ∘ Nat.succ ∘ relabel) parent)
            (encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 0) process)) ++
          [.collection .hashBag ((inner.eraseIdx k).map (encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 0))) none,
            .collection .hashBag ((contents.eraseIdx i).map (encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 1)))
              none]) none)) := by
  have signature : BlockSignature locatedCalc locatedBlock := locatedLanguage.toBlockSignature
  set marker := Pattern.apply "LAmb" [shiftName here, .bvar 0, rename (Nat.succ ∘ relabel) parent]
  set restRead := Pattern.collection .hashBag
    ((contents.eraseIdx i).map (encode (Nat.succ ∘ relabel) (.bvar 0))) none
  set moverPat := (Prenex.mk 1 [.apply "LAmb" [.bvar 1, .bvar 0, rename (Nat.succ ∘ Nat.succ ∘ relabel) name],
    .collection .hashBag (inner.map (encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 0))) none]).toPattern locatedBlock
  have readIs : encode relabel here (.apply "AAmb" [parent, .collection .hashBag contents none]) =
      .apply "LNu" [.lambda none (.collection .hashBag [marker, .collection .hashBag
        (contents.map (encode (Nat.succ ∘ relabel) (.bvar 0))) none] none)] := by rw [encode_amb, encode_bag]
  have moverIs : encode (Nat.succ ∘ relabel) (.bvar 0) contents[i] = moverPat := by
    rw [mover, encode_amb, encode_bag, shiftName_bvar]; rfl
  rw [readIs] at typed ⊢
  obtain ⟨insideTyped, -, -⟩ := signature.restriction_typed typed
  have insideMembers := members_of_bag (language := locatedCalc) (block := locatedBlock) insideTyped
  have markerTyped := insideMembers marker (by simp)
  have contentMembers := members_of_bag (language := locatedCalc) (block := locatedBlock)
    (insideMembers (.collection .hashBag (contents.map (encode (Nat.succ ∘ relabel) (.bvar 0))) none) (by simp))
  have contentPerm : (contents.map (encode (Nat.succ ∘ relabel) (.bvar 0))).Perm
      ((contents.eraseIdx i).map (encode (Nat.succ ∘ relabel) (.bvar 0)) ++ [moverPat]) := by
    have found := List.getElem_cons_eraseIdx_perm (l := contents.map (encode (Nat.succ ∘ relabel) (.bvar 0)))
      (n := i) (by simpa using hi)
    simp only [List.getElem_map, List.eraseIdx_map] at found
    rw [moverIs] at found
    exact found.symm.trans (List.perm_append_singleton _ _).symm
  have flatMembers : Members locatedCalc locatedBlock free (nameType :: bound)
      ([marker] ++ contents.map (encode (Nat.succ ∘ relabel) (.bvar 0)) ++ []) := fun e h => by
    simp only [List.append_nil, List.singleton_append, List.mem_cons] at h
    exact h.elim (fun eq => eq ▸ markerTyped) (contentMembers e)
  have flattened := flatten_equivalent (pre := [marker]) (post := []) flatMembers
  simp only [List.append_nil, List.singleton_append] at flattened
  have permuted := bag_perm_equivalent (language := locatedCalc) (block := locatedRepBlock)
    (by simpa using flatMembers) (contentPerm.cons marker)
  have splitMembers : Members locatedCalc locatedBlock free (nameType :: bound)
      ([marker] ++ (contents.eraseIdx i).map (encode (Nat.succ ∘ relabel) (.bvar 0)) ++ [moverPat]) := fun e h => by
    simp only [List.cons_append, List.mem_cons] at h
    exact h.elim (fun eq => eq ▸ markerTyped) (fun h' => contentMembers e (contentPerm.symm.subset h'))
  have restGrouped := flatten_equivalent (pre := [marker]) (post := [moverPat]) splitMembers
  simp only [List.cons_append] at restGrouped
  have pre := restrict_fill (language := locatedCalc) (block := locatedBlock)
    (.trans _ _ _ flattened (.trans _ _ _ permuted (.symm _ _ restGrouped)))
  have joined := nestedJoin_block (relabel := relabel) (here := here) (name := name) (hostName := parent)
    (outerRest := restRead) (List.getElem_cons_eraseIdx_perm hk).symm ((SortedEquiv.typed_iff pre).mp typed)
  have othersIs : liftBVars 0 1 restRead =
      .collection .hashBag ((contents.eraseIdx i).map (encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 1))) none := by
    rw [liftBVars_bag, List.map_map]
    congr 1; exact List.map_congr_left fun e _ => lift_outer_encode relabel e
  rw [capability, encode_out, othersIs] at joined
  exact .trans _ _ _ pre joined

/-! ## Leaving as a reaction -/

/-- **An ambient leaving its parent reacts as located atoms** at the front of the block of their locations. -/
theorem reacts_exit {bound : List TypeExpr} {relabel : Nat → Nat} {here name parent process : Pattern}
    {contents inner : List Pattern} {i k : Nat} (hi : i < contents.length)
    (mover : contents[i] = .apply "AAmb" [name, .collection .hashBag inner none])
    (hk : k < inner.length) (capability : inner[k] = .apply "AOut" [parent, process])
    (hereObject : isObjectPattern here = true)
    (object : isObjectPattern (.apply "AAmb" [parent, .collection .hashBag contents none]) = true)
    (sourceTyped : HasType locatedCalc free bound
      (encode relabel here (.apply "AAmb" [parent, .collection .hashBag contents none])) procType)
    (contractumTyped : HasType locatedCalc free bound (encode relabel here (.collection .hashBag
      [.apply "AAmb" [name, .collection .hashBag (process :: inner.eraseIdx k) none],
        .apply "AAmb" [parent, .collection .hashBag (contents.eraseIdx i) none]] none)) procType) :
    ∃ count redex rest, ReplicationStepAt locatedReactions free bound
      (encode relabel here (.apply "AAmb" [parent, .collection .hashBag contents none]))
      (encode relabel here (.collection .hashBag
        [.apply "AAmb" [name, .collection .hashBag (process :: inner.eraseIdx k) none],
          .apply "AAmb" [parent, .collection .hashBag (contents.eraseIdx i) none]] none))
      count redex rest := by
  obtain ⟨parentObject, contentsBagObject⟩ := pair_objects object
  obtain ⟨-, contentsObjects⟩ := bag_objects contentsBagObject
  have moverObject := contentsObjects _ (List.getElem_mem hi)
  rw [mover] at moverObject
  obtain ⟨nameObject, innerBagObject⟩ := pair_objects moverObject
  obtain ⟨-, innerObjects⟩ := bag_objects innerBagObject
  have capabilityObject := innerObjects _ (List.getElem_mem hk)
  rw [capability] at capabilityObject
  obtain ⟨-, processObject⟩ := pair_objects capabilityObject
  have source := exit_source_block hi mover hk capability sourceTyped
  rw [encode_bag] at contractumTyped ⊢
  simp only [List.map_cons, List.map_nil] at contractumTyped ⊢
  have target' := exit_target_block (inner := inner.eraseIdx k) (others := contents.eraseIdx i) contractumTyped
  exact ⟨2, LocRedex.move false (liftBVars 0 1 (shiftName here)) (.bvar 0) (.bvar 1)
      (rename (Nat.succ ∘ Nat.succ ∘ relabel) name) (rename (Nat.succ ∘ Nat.succ ∘ relabel) parent)
      (encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 0) process),
    [.collection .hashBag ((inner.eraseIdx k).map (encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 0))) none,
      .collection .hashBag ((contents.eraseIdx i).map (encode (Nat.succ ∘ Nat.succ ∘ relabel) (.bvar 1))) none],
    ⟨members_of_restrict2 ((SortedEquiv.typed_iff source).mp sourceTyped),
     move_objects hereObject nameObject parentObject processObject
       (fun e h => innerObjects e (List.mem_of_mem_eraseIdx h))
       (isObject_encode_bag rfl fun e h => contentsObjects e (List.mem_of_mem_eraseIdx h)),
     source.toEquationEquiv, target'.toEquationEquiv⟩⟩

end Mettapedia.Languages.ProcessCalculi.Ambient.Steps
