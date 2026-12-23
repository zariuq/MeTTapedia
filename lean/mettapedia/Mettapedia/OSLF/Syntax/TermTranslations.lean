module

public import Mettapedia.OSLF.Syntax.SchemeSkeletons

/-!
# Translations of terms

A translation takes the terms over one binding signature to terms over another one. It is given by what it does to
trees: a variable stays where it is, and a substitution can be made before or after it. So it commutes with every
instance of a scheme (`Translation.tree_fill`).

`Translation.strict` changes every operation to another one. `Translation.partial` may also send an operation, with all
its arguments, to a closed term. It describes a way back from a larger vocabulary to a smaller one: an operation that
the smaller vocabulary does not have is replaced by a term that it has.
-/

@[expose] public section

set_option autoImplicit false

/-! ## Replacing the heads of a tree -/

namespace Mettapedia.GSLT.LanguageDef.SignatureIndexedABT

open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns

variable {A B : Type}

/-- The trees in a list of fields, each changed by one function. -/
def Fields.map (change : Term A → Term B) : Fields A → Fields B
  | .nil => .nil
  | .cons depth term rest => .cons depth (change term) (Fields.map change rest)

theorem mapFieldHeads_eq (change : A → B) : ∀ fields : Fields A,
    mapFieldHeads change fields = Fields.map (mapHeads change) fields
  | .nil => rfl
  | .cons depth term rest => congrArg (Fields.cons depth (mapHeads change term)) (mapFieldHeads_eq change rest)

mutual
/-- Every head becomes another head, or its whole tree becomes a given one. -/
def replace (image : A → B ⊕ Term B) : Term A → Term B
  | .idx i => .idx i
  | .node head fields => match image head with
    | .inl other => .node other (replaceFields image fields)
    | .inr given => given

def replaceFields (image : A → B ⊕ Term B) : Fields A → Fields B
  | .nil => .nil
  | .cons depth term rest => .cons depth (replace image term) (replaceFields image rest)
end

theorem replaceFields_eq (image : A → B ⊕ Term B) : ∀ fields : Fields A,
    replaceFields image fields = Fields.map (replace image) fields
  | .nil => rfl
  | .cons depth term rest => by simp only [replaceFields, Fields.map, replaceFields_eq image rest]

section Replace
variable {image : A → B ⊕ Term B}

theorem replace_node {head : A} {other : B} (found : image head = .inl other) (fields : Fields A) :
    replace image (.node head fields) = .node other (Fields.map (replace image) fields) := by
  simp only [replace, found, replaceFields_eq]

theorem replace_given {head : A} {given : Term B} (found : image head = .inr given) (fields : Fields A) :
    replace image (.node head fields) = given := by
  simp only [replace, found]

mutual
theorem replace_lift (closed : ∀ head given, image head = .inr given → Term.supportedAt 0 given = true)
    (cutoff amount : Nat) (term : Term A) :
    replace image (Term.lift cutoff amount term) = Term.lift cutoff amount (replace image term) := by
  match term with
  | .idx i => simp only [Term.lift, replace]; split <;> rfl
  | .node head fields =>
      cases found : image head with
      | inl other => simp only [Term.lift, replace, found, replaceFields_lift closed cutoff amount fields]
      | inr given =>
          simp only [Term.lift, replace, found]
          exact (Term.lift_of_supported cutoff amount given
            (Term.supportedAt_mono 0 cutoff (Nat.zero_le _) given (closed head given found))).symm

theorem replaceFields_lift (closed : ∀ head given, image head = .inr given → Term.supportedAt 0 given = true)
    (cutoff amount : Nat) (fields : Fields A) :
    replaceFields image (Term.Fields.lift cutoff amount fields) =
      Term.Fields.lift cutoff amount (replaceFields image fields) := by
  match fields with
  | .nil => rfl
  | .cons depth term rest =>
      simp only [Term.Fields.lift, replaceFields, replace_lift closed (cutoff + depth) amount term,
        replaceFields_lift closed cutoff amount rest]
end

theorem replace_underBinders (closed : ∀ head given, image head = .inr given → Term.supportedAt 0 given = true)
    (depth : Nat) (assignment : Nat → Term A) :
    (fun i => replace image (underBinders depth assignment i)) =
      underBinders depth fun i => replace image (assignment i) := by
  funext i
  simp only [underBinders_eq]
  split
  · rfl
  · exact replace_lift closed 0 depth (assignment (i - depth))

/-- A substitution leaves a closed tree as it is. -/
theorem substitute_closed (assignment : Nat → Term B) (given : Term B) (closed : Term.supportedAt 0 given = true) :
    Term.substituteMany assignment given = given := by
  conv_rhs => rw [← Term.substituteMany_ids given]
  exact Term.substituteMany_congr_scoped (depth := 0) (fun _ h => absurd h (Nat.not_lt_zero _)) given closed

mutual
/-- **Heads can be replaced before or after a substitution**, if the given trees are closed. -/
theorem replace_substitute (closed : ∀ head given, image head = .inr given → Term.supportedAt 0 given = true)
    (assignment : Nat → Term A) (term : Term A) :
    replace image (Term.substituteMany assignment term) =
      Term.substituteMany (fun i => replace image (assignment i)) (replace image term) := by
  match term with
  | .idx i => simp only [Term.substituteMany_idx, replace]
  | .node head fields =>
      cases found : image head with
      | inl other => simp only [substitute_node, replace, found, replaceFields_substitute closed assignment fields]
      | inr given =>
          simp only [substitute_node, replace, found]
          exact (substitute_closed _ given (closed head given found)).symm

theorem replaceFields_substitute (closed : ∀ head given, image head = .inr given → Term.supportedAt 0 given = true)
    (assignment : Nat → Term A) (fields : Fields A) :
    replaceFields image (substituteFields assignment fields) =
      substituteFields (fun i => replace image (assignment i)) (replaceFields image fields) := by
  match fields with
  | .nil => simp only [substitute_fields_nil, replaceFields]
  | .cons depth term rest =>
      simp only [substitute_fields_cons, replaceFields,
        replace_substitute closed (underBinders depth assignment) term, replace_underBinders closed,
        replaceFields_substitute closed assignment rest]
end

mutual
/-- Heads that are changed can be changed back. -/
theorem replace_mapHeads {change : B → A} (restores : ∀ head, image (change head) = .inl head) (term : Term B) :
    replace image (mapHeads change term) = term := by
  match term with
  | .idx i => rfl
  | .node head fields => simp only [mapHeads, replace, restores, replaceFields_mapHeads restores fields]

theorem replaceFields_mapHeads {change : B → A} (restores : ∀ head, image (change head) = .inl head)
    (fields : Fields B) : replaceFields image (mapFieldHeads change fields) = fields := by
  match fields with
  | .nil => rfl
  | .cons depth term rest =>
      simp only [mapFieldHeads, replaceFields, replace_mapHeads restores term, replaceFields_mapHeads restores rest]
end
end Replace

end Mettapedia.GSLT.LanguageDef.SignatureIndexedABT

namespace Mettapedia.OSLF.Binding.CommonABT

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields mapHeads mapHeads_substitute replace replace_node
  replace_given replace_substitute)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns

variable {S T : Signature}

/-! ## Translations -/

/-- The trees over a binding signature. -/
abbrev Trees (S : Signature) := SignatureIndexedABT.Term (Head S)

/-- A term is a term over any equal list of variables, with the same tree. -/
theorem exists_context {Γ Δ : Ctx S} (same : Γ = Δ) {s : S.Srt} (t : Term S Γ s) :
    ∃ t' : Term S Δ s, lower t' = lower t := by
  subst same
  exact ⟨t, rfl⟩

/-- A renaming of variables, as a substitution in trees. -/
theorem lowerArgs_rename {Γ Δ : Ctx S} (r : Ren S Γ Δ) (moves : Nat → Nat)
    (agrees : ∀ s (x : Var Γ s), index (r s x) = moves (index x)) {as : List (MetaArity S)} (xs : Args S as Γ) :
    lowerArgs (renameArgs r xs) = substituteFields (fun i => .idx (moves i)) (lowerArgs xs) := by
  rw [← bindArgs_var_eq_renameArgs]
  have moved := lowerSortedArgs_bindArgs (fun s x => Term.var (r s x)) (fun _ i => .idx () (moves i))
    (fun s x => congrArg (SortedSignatureIndexedABT.Term.idx ()) (agrees s x)) xs
  exact (SignatureIndexedABT.SingleSort.decode_encodeFields _).symm.trans
    (congrArg SignatureIndexedABT.SingleSort.decodeFields moved)

/-- **A translation of the terms over `S` into terms over `T`**, given by what it does to trees. -/
structure Translation (S T : Signature) where
  sort : S.Srt → T.Srt
  tree : Trees S → Trees T
  tree_idx : ∀ i, tree (.idx i) = .idx i
  tree_substitute : ∀ assignment t, tree (SignatureIndexedABT.Term.substituteMany assignment t) =
    SignatureIndexedABT.Term.substituteMany (fun i => tree (assignment i)) (tree t)
  /-- Every term has a translation of the sort that belongs to it. -/
  typed : ∀ {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s),
    ∃ t' : Term T (Γ.map sort) (sort s), lower t' = tree (lower t)

/-- Terms translated one by one give translated arguments. -/
theorem exists_args (sort : S.Srt → T.Srt) (tree : Trees S → Trees T)
    (typed : ∀ {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s), ∃ t' : Term T (Γ.map sort) (sort s), lower t' = tree (lower t))
    {Γ : Ctx S} : ∀ {as : List (MetaArity S)} (xs : Args S as Γ),
      ∃ xs' : Args T (mapArities sort as) (Γ.map sort), lowerArgs xs' = Fields.map tree (lowerArgs xs)
  | _, .nil => ⟨.nil, rfl⟩
  | _, .cons (bs := bs) x rest => by
      obtain ⟨x', first⟩ := typed x
      obtain ⟨rest', others⟩ := exists_args sort tree typed rest
      obtain ⟨x'', same⟩ := exists_context (List.map_append (f := sort) (l₁ := bs) (l₂ := Γ)) x'
      refine ⟨.cons x'' rest', ?_⟩
      change Fields.cons (bs.map sort).length (lower x'') (lowerArgs rest') =
        Fields.cons bs.length (tree (lower x)) (Fields.map tree (lowerArgs rest))
      rw [List.length_map, same, first, others]

namespace Translation
variable (φ : Translation S T)

/-- The translation of arguments. -/
theorem typedArgs {Γ : Ctx S} {as : List (MetaArity S)} (xs : Args S as Γ) :
    ∃ xs' : Args T (mapArities φ.sort as) (Γ.map φ.sort), lowerArgs xs' = Fields.map φ.tree (lowerArgs xs) :=
  exists_args φ.sort φ.tree φ.typed xs

theorem tree_underBinders (depth : Nat) (assignment : Nat → Trees S) :
    (fun i => φ.tree (underBinders depth assignment i)) = underBinders depth fun i => φ.tree (assignment i) := by
  funext i
  simp only [underBinders_eq]
  split
  · exact φ.tree_idx i
  · rw [lift_zero_eq_renameMany, lift_zero_eq_renameMany, ← SignatureIndexedABT.Term.substituteMany_renaming,
      ← SignatureIndexedABT.Term.substituteMany_renaming, φ.tree_substitute]
    simp only [φ.tree_idx]

/-- A substitution in a list of fields can be made before or after the translation. -/
theorem map_substituteFields (assignment : Nat → Trees S) : ∀ fields : Fields (Head S),
    Fields.map φ.tree (substituteFields assignment fields) =
      substituteFields (fun i => φ.tree (assignment i)) (Fields.map φ.tree fields)
  | .nil => by simp only [substitute_fields_nil, Fields.map]
  | .cons depth t rest => by
      simp only [substitute_fields_cons, Fields.map, φ.tree_substitute, φ.tree_underBinders,
        map_substituteFields assignment rest]

/-! ## Instances of schemes -/

theorem children_map {A B : Type} (change : SignatureIndexedABT.Term A → SignatureIndexedABT.Term B) :
    ∀ fields : Fields A, children (Fields.map change fields) = (children fields).map change
  | .nil => rfl
  | .cons _ _ rest => congrArg (List.cons _) (children_map change rest)

theorem tree_supplied (depth : Nat) (arguments : List (Trees S)) (i : Nat) :
    φ.tree (supplied depth arguments i) = supplied depth (arguments.map φ.tree) i := by
  simp only [supplied, List.getElem?_map, List.length_map]
  cases arguments[i]? with
  | none => exact φ.tree_idx _
  | some t => rfl

section Fill
variable {P N : Type} {operation : P → Head S} {operation' : P → Head T}

mutual
/-- **The translation of an instance is the instance with translated operations and values.** -/
theorem tree_fill
    (along : ∀ p fields, φ.tree (.node (operation p) fields) = .node (operation' p) (Fields.map φ.tree fields))
    (value : N → Trees S) (depth : Nat) (scheme : SignatureIndexedABT.Term (P ⊕ N)) :
    φ.tree (fill operation value depth scheme) = fill operation' (fun n => φ.tree (value n)) depth scheme := by
  match scheme with
  | .idx i => simp only [fill, φ.tree_idx]
  | .node (.inl p) fields => simp only [fill, along, map_fillFields along value depth fields]
  | .node (.inr n) fields =>
      simp only [fill, φ.tree_substitute, tree_supplied, ← map_fillFields along value depth fields, children_map]

theorem map_fillFields
    (along : ∀ p fields, φ.tree (.node (operation p) fields) = .node (operation' p) (Fields.map φ.tree fields))
    (value : N → Trees S) (depth : Nat) (fields : Fields (P ⊕ N)) :
    Fields.map φ.tree (fillFields operation value depth fields) =
      fillFields operation' (fun n => φ.tree (value n)) depth fields := by
  match fields with
  | .nil => rfl
  | .cons binders t rest =>
      simp only [fillFields, Fields.map, tree_fill along value (depth + binders) t,
        map_fillFields along value depth rest]
end
end Fill

/-! ## Two ways to give one -/

/-- A map of signatures is a translation: it changes every operation to another one. -/
def strict (F : SigMor S T) : Translation S T where
  sort := F.sortMap
  tree := mapHeads (changeHead F)
  tree_idx _ := rfl
  tree_substitute assignment t := mapHeads_substitute (changeHead F) assignment t
  typed t := ⟨F.onTerm t, lower_mapTerm F _ (fun s x => index_mapVar (A := T) F.sortMap s x) t⟩

theorem strict_node (F : SigMor S T) (head : Head S) (fields : Fields (Head S)) :
    (strict F).tree (.node head fields) = .node (changeHead F head) (Fields.map (strict F).tree fields) :=
  congrArg (SignatureIndexedABT.Term.node _) (SignatureIndexedABT.mapFieldHeads_eq _ fields)

/-- What an operation becomes: an operation with the mapped arguments, or a closed term. -/
abbrev Image (T : Signature) (sort : S.Srt → T.Srt) {s : S.Srt} (o : S.Op s) :=
  {o' : T.Op (sort s) // T.arity o' = mapArities sort (S.arity o)} ⊕ Term T [] (sort s)

section Partial
variable (sort : S.Srt → T.Srt) (op : {s : S.Srt} → (o : S.Op s) → Image T sort o)

/-- The same for the head of a tree. -/
def imageHead (head : Head S) : Head T ⊕ Trees T :=
  (op head.2).map (fun o' => ⟨sort head.1, o'.val⟩) lower

theorem imageHead_closed (head : Head S) (given : Trees T) (found : imageHead sort op head = .inr given) :
    SignatureIndexedABT.Term.supportedAt 0 given = true := by
  unfold imageHead at found
  cases image : op head.2 with
  | inl o' => simp [image] at found
  | inr t =>
      simp only [image, Sum.map_inr, Sum.inr.injEq] at found
      exact found ▸ lower_scoped t

mutual
theorem exists_partial {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s) :
    ∃ t' : Term T (Γ.map sort) (sort s), lower t' = replace (imageHead sort op) (lower t) := by
  match t with
  | .var x => exact ⟨.var (mapVar sort s x), by simp only [lower, replace, index_mapVar (A := T)]⟩
  | .op o xs =>
      cases image : op o with
      | inl o' =>
          obtain ⟨xs', same⟩ := exists_partialArgs xs
          refine ⟨.op o'.val (castArgsArity (T := T) o'.property.symm xs'), ?_⟩
          have found : imageHead sort op ⟨s, o⟩ = .inl ⟨sort s, o'.val⟩ := by simp [imageHead, image]
          simp only [lower, lowerArgs_cast, same]
          exact (replace_node found _).symm
      | inr t' =>
          refine ⟨bind (S := T) (fun _ (x : Var [] _) => nomatch x) t', ?_⟩
          have found : imageHead sort op ⟨s, o⟩ = .inr (lower t') := by simp [imageHead, image]
          refine Eq.trans ?_ (replace_given found _).symm
          rw [lower_bind _ SignatureIndexedABT.Term.idx (fun _ (x : Var [] _) => nomatch x) t']
          exact SignatureIndexedABT.Term.substituteMany_ids _

theorem exists_partialArgs {Γ : Ctx S} {as : List (MetaArity S)} (xs : Args S as Γ) :
    ∃ xs' : Args T (mapArities sort as) (Γ.map sort),
      lowerArgs xs' = Fields.map (replace (imageHead sort op)) (lowerArgs xs) := by
  match xs with
  | .nil => exact ⟨.nil, rfl⟩
  | .cons (bs := bs) (s := s) x rest =>
      obtain ⟨x', first⟩ := exists_partial x
      obtain ⟨rest', others⟩ := exists_partialArgs rest
      obtain ⟨x'', same⟩ := exists_context (List.map_append (f := sort) (l₁ := bs) (l₂ := Γ)) x'
      refine ⟨.cons x'' rest', ?_⟩
      change Fields.cons (bs.map sort).length (lower x'') (lowerArgs rest') =
        Fields.cons bs.length (replace (imageHead sort op) (lower x))
          (Fields.map (replace (imageHead sort op)) (lowerArgs rest))
      rw [List.length_map, same, first, others]
end

/-- **Every operation goes to an operation or, with its arguments, to a closed term.** -/
def «partial» : Translation S T where
  sort := sort
  tree := replace (imageHead sort op)
  tree_idx _ := rfl
  tree_substitute := replace_substitute (imageHead_closed sort op)
  typed := exists_partial sort op

variable {sort op}

theorem partial_node {s : S.Srt} {o : S.Op s} {o' : {o' : T.Op (sort s) // T.arity o' = mapArities sort (S.arity o)}}
    (image : op o = .inl o') (fields : Fields (Head S)) :
    («partial» sort op).tree (.node ⟨s, o⟩ fields) =
      .node ⟨sort s, o'.val⟩ (Fields.map («partial» sort op).tree fields) :=
  replace_node (by simp [imageHead, image]) fields

theorem partial_given {s : S.Srt} {o : S.Op s} {t : Term T [] (sort s)} (image : op o = .inr t)
    (fields : Fields (Head S)) : («partial» sort op).tree (.node ⟨s, o⟩ fields) = lower t :=
  replace_given (by simp [imageHead, image]) fields
end Partial

end Translation

end Mettapedia.OSLF.Binding.CommonABT
