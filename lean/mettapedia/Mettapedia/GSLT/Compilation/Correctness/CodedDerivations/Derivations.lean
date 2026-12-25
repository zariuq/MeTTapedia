module

public import Mettapedia.OSLF.Syntax.TermTranslations
public import Mettapedia.OSLF.Syntax.SchemeMatching
public import Mettapedia.OSLF.MeTTaIL.Syntax.Surface

/-!
# Derivations in numbers

A derivation can be checked on plain trees, whose sorts, operations and judgments are numbers. This file has the
program, and nothing in it depends on a particular definition.

* `Term.sorted` says whether a tree is a term of a given sort. The trees that pass are the trees of the terms
  (`Coding.exists_term`, `Coding.sorted_tree`).
* `Derivation` is a derivation as data. A step names an inference and gives the values of all its unknowns, or it names
  a premise of the clause that is to be derived and gives the values of its variables. So a premise that stands below
  variables, or has hypotheses, can be used at any terms. An inference that is a definition can also be used backwards:
  then the step gives one of its premises from its conclusion.
* `Derivation.derives` checks a derivation from its last sequent upwards. Every step is compared with the sequent that
  it has to give, and what it asks for is computed from its values.
* `Derivation.holds`: a set of sequents that is closed under these steps contains everything that is derived.
-/

@[expose] public section

set_option autoImplicit false

/-! ## Trees with sorts -/

namespace Mettapedia.GSLT.LanguageDef.SignatureIndexedABT

section Sorted
variable {Q K : Type} [DecidableEq Q] (arity : K → Option (List (List Q × Q) × Q))

mutual
/-- **Whether a tree is a term of the sort `q`** over variables of the sorts `Γ`, where `arity` gives the fields and the
result of every operation. -/
def Term.sorted : Term K → List Q → Q → Bool
  | .idx i, Γ, q => match Γ[i]? with
    | some q' => decide (q' = q)
    | none => false
  | .node k fields, Γ, q => match arity k with
    | some (as, q') => decide (q' = q) && fields.sorted Γ as
    | none => false
termination_by structural t => t

def Fields.sorted : Fields K → List Q → List (List Q × Q) → Bool
  | .nil, _, [] => true
  | .cons n t rest, Γ, (bs, q) :: as => decide (n = bs.length) && (t.sorted (bs ++ Γ) q && rest.sorted Γ as)
  | _, _, _ => false
termination_by structural fields => fields
end
end Sorted

end Mettapedia.GSLT.LanguageDef.SignatureIndexedABT

namespace Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme

variable {P P' K K' N N' : Type}

mutual
/-- Changing the heads of an instance is changing the operations and the values that are supplied. -/
theorem mapHeads_fill (change : K → K') (operation : P → K) (value : N → Term K) (depth : Nat)
    (scheme : Term (P ⊕ N)) : mapHeads change (fill operation value depth scheme) =
      fill (change ∘ operation) (fun n => mapHeads change (value n)) depth scheme := by
  match scheme with
  | .idx i => rfl
  | .node (.inl p) fields => simp only [fill, mapHeads, mapFieldHeads_fill change operation value depth fields]; rfl
  | .node (.inr n) fields =>
      simp only [fill, mapHeads_substitute, ← mapFieldHeads_fill change operation value depth fields]
      refine congrArg (fun f => Term.substituteMany f _) (funext fun i => ?_)
      rw [mapFieldHeads_eq, Mettapedia.OSLF.Binding.CommonABT.Translation.children_map]
      simp only [supplied, List.getElem?_map, List.length_map]
      cases (children (fillFields operation value depth fields))[i]? <;> rfl

theorem mapFieldHeads_fill (change : K → K') (operation : P → K) (value : N → Term K) (depth : Nat)
    (fields : Fields (P ⊕ N)) : mapFieldHeads change (fillFields operation value depth fields) =
      fillFields (change ∘ operation) (fun n => mapHeads change (value n)) depth fields := by
  match fields with
  | .nil => rfl
  | .cons binders tree rest =>
      simp only [fillFields, mapFieldHeads, mapHeads_fill change operation value (depth + binders) tree,
        mapFieldHeads_fill change operation value depth rest]
end

mutual
/-- Operations and unknowns can be renamed in the scheme. -/
theorem fill_renamed (change : P' → P) (name : N' → N) (operation : P → K) (value : N → Term K) (depth : Nat)
    (scheme : Term (P' ⊕ N')) : fill operation value depth (mapHeads (Sum.map change name) scheme) =
      fill (operation ∘ change) (value ∘ name) depth scheme := by
  match scheme with
  | .idx i => rfl
  | .node (.inl p) fields =>
      simp only [mapHeads, Sum.map_inl, fill, fillFields_renamed change name operation value depth fields,
        Function.comp_apply]
  | .node (.inr n) fields =>
      simp only [mapHeads, Sum.map_inr, fill, fillFields_renamed change name operation value depth fields,
        Function.comp_apply]

theorem fillFields_renamed (change : P' → P) (name : N' → N) (operation : P → K) (value : N → Term K) (depth : Nat)
    (fields : Fields (P' ⊕ N')) : fillFields operation value depth (mapFieldHeads (Sum.map change name) fields) =
      fillFields (operation ∘ change) (value ∘ name) depth fields := by
  match fields with
  | .nil => rfl
  | .cons binders tree rest =>
      simp only [mapFieldHeads, fillFields, fill_renamed change name operation value (depth + binders) tree,
        fillFields_renamed change name operation value depth rest]
end

end Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme

namespace Mettapedia.OSLF.Binding.CommonABT

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields mapHeads mapFieldHeads mapHeads_injective
  mapFieldHeads_injective)

/-- **Other names for the sorts and operations of a binding signature**, different ones for different ones. -/
structure Coding (S : Signature) (Q K : Type) where
  sort : S.Srt → Q
  head : Head S → K
  sort_injective : Function.Injective sort
  head_injective : Function.Injective head

namespace Coding
variable {S : Signature} {Q K : Type} (E : Coding S Q K)

/-- A field: the sorts of its binders and its own sort. -/
def field (a : MetaArity S) : List Q × Q := (a.1.map E.sort, E.sort a.2)

/-- The fields and the result of an operation. -/
def declared (h : Head S) : List (List Q × Q) × Q := ((S.arity h.2).map E.field, E.sort h.1)

/-- The tree of a term. -/
def tree {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s) : SignatureIndexedABT.Term K := mapHeads E.head (lower t)

def trees {Γ : Ctx S} {as : List (MetaArity S)} (xs : Args S as Γ) : Fields K := mapFieldHeads E.head (lowerArgs xs)

theorem tree_injective {Γ : Ctx S} {s : S.Srt} : Function.Injective (E.tree (Γ := Γ) (s := s)) := fun t u same =>
  lower_injective t u (mapHeads_injective E.head E.head_injective _ _ same)

theorem trees_injective {Γ : Ctx S} {as : List (MetaArity S)} :
    Function.Injective (E.trees (Γ := Γ) (as := as)) := fun xs ys same =>
  lowerArgs_injective xs ys (mapFieldHeads_injective E.head E.head_injective _ _ same)

theorem exists_variable {s : S.Srt} : ∀ {Γ : Ctx S} {i : Nat}, (Γ.map E.sort)[i]? = some (E.sort s) →
    ∃ x : Var Γ s, index x = i
  | [], _, found => by simp at found
  | b :: Γ, 0, found => by
      obtain rfl : b = s := E.sort_injective (by simpa using found)
      exact ⟨.zero, rfl⟩
  | b :: Γ, i + 1, found => by
      obtain ⟨x, same⟩ := exists_variable (Γ := Γ) (i := i) (by simpa using found)
      exact ⟨.succ x, congrArg (· + 1) same⟩

theorem variable_found : ∀ {Γ : Ctx S} {s : S.Srt} (x : Var Γ s), (Γ.map E.sort)[index x]? = some (E.sort s)
  | _, _, .zero => rfl
  | _, _, .succ x => variable_found x

variable [DecidableEq Q] {arity : K → Option (List (List Q × Q) × Q)}

mutual
/-- **A tree that passes is the tree of a term.** -/
theorem exists_term (right : ∀ k x, arity k = some x → ∃ h, E.head h = k ∧ E.declared h = x)
    (t : SignatureIndexedABT.Term K) (Γ : Ctx S) (s : S.Srt)
    (passes : t.sorted arity (Γ.map E.sort) (E.sort s) = true) : ∃ u : Term S Γ s, E.tree u = t := by
  match t with
  | .idx i =>
      unfold SignatureIndexedABT.Term.sorted at passes
      split at passes
      · rename_i q found
        obtain rfl := of_decide_eq_true passes
        obtain ⟨x, same⟩ := E.exists_variable found
        exact ⟨.var x, congrArg SignatureIndexedABT.Term.idx same⟩
      · cases passes
  | .node k fields =>
      unfold SignatureIndexedABT.Term.sorted at passes
      split at passes
      · rename_i as q found
        obtain ⟨⟨s', o⟩, rfl, same⟩ := right k _ found
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
        obtain ⟨sorts, inner⟩ := Bool.and_eq_true_iff.mp passes
        obtain rfl := E.sort_injective (of_decide_eq_true sorts)
        obtain ⟨xs, trees⟩ := exists_args right fields Γ _ inner
        exact ⟨.op o xs, congrArg (SignatureIndexedABT.Term.node _) trees⟩
      · cases passes
termination_by structural t

theorem exists_args (right : ∀ k x, arity k = some x → ∃ h, E.head h = k ∧ E.declared h = x)
    (fields : Fields K) (Γ : Ctx S) (as : List (MetaArity S))
    (passes : fields.sorted arity (Γ.map E.sort) (as.map E.field) = true) :
    ∃ xs : Args S as Γ, E.trees xs = fields := by
  match fields, as with
  | .nil, [] => exact ⟨.nil, rfl⟩
  | .cons n t rest, (bs, s) :: as =>
      obtain ⟨count, both⟩ := Bool.and_eq_true_iff.mp passes
      obtain ⟨first, others⟩ := Bool.and_eq_true_iff.mp both
      obtain rfl : n = bs.length := (of_decide_eq_true count).trans (List.length_map E.sort)
      obtain ⟨x, same⟩ := exists_term right t (bs ++ Γ) s (List.map_append (f := E.sort) ▸ first)
      obtain ⟨xs, sames⟩ := exists_args right rest Γ as others
      exact ⟨.cons x xs, congrArg₂ (Fields.cons bs.length) same sames⟩
  | .nil, _ :: _ => cases passes
  | .cons _ _ _, [] => cases passes
termination_by structural fields
end

mutual
/-- **The tree of a term passes.** -/
theorem sorted_tree (complete : ∀ h, arity (E.head h) = some (E.declared h)) {Γ : Ctx S} {s : S.Srt}
    (u : Term S Γ s) :
    (E.tree u).sorted arity (Γ.map E.sort) (E.sort s) = true := by
  match u with
  | .var x =>
      change (match (Γ.map E.sort)[index x]? with | some q' => decide (q' = E.sort s) | none => false) = true
      rw [E.variable_found x]
      exact decide_eq_true rfl
  | .op o xs =>
      change (match arity (E.head ⟨s, o⟩) with
        | some (as, q') => decide (q' = E.sort s) && (E.trees xs).sorted arity (Γ.map E.sort) as
        | none => false) = true
      rw [complete]
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, sorted_trees complete xs⟩
termination_by structural u

theorem sorted_trees (complete : ∀ h, arity (E.head h) = some (E.declared h)) {Γ : Ctx S}
    {as : List (MetaArity S)} (xs : Args S as Γ) :
    (E.trees xs).sorted arity (Γ.map E.sort) (as.map E.field) = true := by
  match xs with
  | .nil => rfl
  | .cons (bs := bs) x xs =>
      refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true (List.length_map E.sort).symm,
        Bool.and_eq_true_iff.mpr ⟨?_, sorted_trees complete xs⟩⟩
      exact List.map_append (f := E.sort) (l₁ := bs) (l₂ := Γ) ▸ sorted_tree complete x
termination_by structural xs
end
end Coding
end Mettapedia.OSLF.Binding.CommonABT

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields mapHeads)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (fill supplied)

/-! ## Sorts in numbers -/

/-- A sort whose names are numbers. -/
inductive SortCode where
  | variable (place : Nat)
  | former (place : Nat) (arguments : List SortCode)
  | arrow (domain codomain : SortCode)
  | binders (body : SortCode)
  | collection (kind : CollType) (element : SortCode)

namespace SortCode

mutual
/-- Whether two sorts are equal. -/
def same : SortCode → SortCode → Bool
  | .variable i, .variable j => Nat.beq i j
  | .former n as, .former m bs => Nat.beq n m && sameAll as bs
  | .arrow a b, .arrow c d => same a c && same b d
  | .binders a, .binders b => same a b
  | .collection k a, .collection l b => decide (k = l) && same a b
  | _, _ => false
termination_by structural a => a

def sameAll : List SortCode → List SortCode → Bool
  | [], [] => true
  | a :: as, b :: bs => same a b && sameAll as bs
  | _, _ => false
termination_by structural as => as
end

mutual
theorem same_iff : ∀ a b : SortCode, same a b = true ↔ a = b
  | .variable _, .variable _ => by simp [same]
  | .former _ as, .former _ bs => by simp [same, sameAll_iff as bs]
  | .arrow a b, .arrow c d => by simp [same, same_iff a c, same_iff b d]
  | .binders a, .binders b => by simp [same, same_iff a b]
  | .collection _ a, .collection _ b => by simp [same, same_iff a b]
  | .variable _, .former _ _ | .variable _, .arrow _ _ | .variable _, .binders _ | .variable _, .collection _ _ => by
      simp [same]
  | .former _ _, .variable _ | .former _ _, .arrow _ _ | .former _ _, .binders _ | .former _ _, .collection _ _ => by
      simp [same]
  | .arrow _ _, .variable _ | .arrow _ _, .former _ _ | .arrow _ _, .binders _ | .arrow _ _, .collection _ _ => by
      simp [same]
  | .binders _, .variable _ | .binders _, .former _ _ | .binders _, .arrow _ _ | .binders _, .collection _ _ => by
      simp [same]
  | .collection _ _, .variable _ | .collection _ _, .former _ _ | .collection _ _, .arrow _ _
  | .collection _ _, .binders _ => by simp [same]

theorem sameAll_iff : ∀ as bs : List SortCode, sameAll as bs = true ↔ as = bs
  | [], [] => by simp [sameAll]
  | a :: as, b :: bs => by simp [sameAll, same_iff a b, sameAll_iff as bs]
  | [], _ :: _ | _ :: _, [] => by simp [sameAll]
end

instance : DecidableEq SortCode := fun a b => decidable_of_iff _ (same_iff a b)

mutual
/-- Sorts for the variables. -/
def subst (values : List SortCode) : SortCode → SortCode
  | .variable i => values[i]?.getD (.variable i)
  | .former n as => .former n (substAll values as)
  | .arrow a b => .arrow (subst values a) (subst values b)
  | .binders a => .binders (subst values a)
  | .collection k a => .collection k (subst values a)
termination_by structural a => a

def substAll (values : List SortCode) : List SortCode → List SortCode
  | [] => []
  | a :: as => subst values a :: substAll values as
termination_by structural as => as
end

mutual
/-- Whether a sort uses its formers at their number of arguments, and only the first `count` variables. -/
def formed (formers : List Nat) (count : Nat) : SortCode → Bool
  | .variable i => Nat.blt i count
  | .former n as => (match formers[n]? with
      | some k => Nat.beq k as.length
      | none => false) && formedAll formers count as
  | .arrow a b => formed formers count a && formed formers count b
  | .binders a => formed formers count a
  | .collection _ a => formed formers count a
termination_by structural a => a

def formedAll (formers : List Nat) (count : Nat) : List SortCode → Bool
  | [] => true
  | a :: as => formed formers count a && formedAll formers count as
termination_by structural as => as
end

end SortCode

/-- The sorts of the binders of a field, and its own sort. -/
abbrev Arity := List SortCode × SortCode

/-- Sorts for the variables in a field. -/
def fieldAt (values : List SortCode) (a : Arity) : Arity := (SortCode.substAll values a.1, a.2.subst values)

/-! ## Operations and judgments in numbers -/

/-- An operation of the terms or a judgment, by its number, with its sort arguments. -/
inductive HeadCode where
  | operation (place : Nat) (sorts : List SortCode)
  | splice (kind : CollType) (length : Nat) (sorts : List SortCode)
  | lambda (domain codomain : SortCode)
  | multiLambda (domain codomain : SortCode) (count : Nat)
  | substitute (domain codomain : SortCode)
  | collection (kind : CollType) (element : SortCode) (count : Nat)
  /-- An unknown of the clause that is to be derived. -/
  | unknown (place : Nat)
  | judgment (place : Nat) (sorts : List SortCode)
  | test (place : Nat) (sorts : List SortCode)

namespace HeadCode

def same : HeadCode → HeadCode → Bool
  | .operation i as, .operation j bs => Nat.beq i j && SortCode.sameAll as bs
  | .splice k n as, .splice l m bs => decide (k = l) && (Nat.beq n m && SortCode.sameAll as bs)
  | .lambda a b, .lambda c d => a.same c && b.same d
  | .multiLambda a b n, .multiLambda c d m => a.same c && (b.same d && Nat.beq n m)
  | .substitute a b, .substitute c d => a.same c && b.same d
  | .collection k a n, .collection l b m => decide (k = l) && (a.same b && Nat.beq n m)
  | .unknown i, .unknown j => Nat.beq i j
  | .judgment i as, .judgment j bs => Nat.beq i j && SortCode.sameAll as bs
  | .test i as, .test j bs => Nat.beq i j && SortCode.sameAll as bs
  | _, _ => false

theorem same_iff (a b : HeadCode) : a.same b = true ↔ a = b := by
  cases a <;> cases b <;> simp [same, SortCode.same_iff, SortCode.sameAll_iff]

instance : DecidableEq HeadCode := fun a b => decidable_of_iff _ (same_iff a b)

/-- Sorts for the variables in the sort arguments. -/
def subst (values : List SortCode) : HeadCode → HeadCode
  | .operation i as => .operation i (SortCode.substAll values as)
  | .splice k n as => .splice k n (SortCode.substAll values as)
  | .lambda a b => .lambda (a.subst values) (b.subst values)
  | .multiLambda a b n => .multiLambda (a.subst values) (b.subst values) n
  | .substitute a b => .substitute (a.subst values) (b.subst values)
  | .collection k a n => .collection k (a.subst values) n
  | .unknown i => .unknown i
  | .judgment i as => .judgment i (SortCode.substAll values as)
  | .test i as => .test i (SortCode.substAll values as)

end HeadCode

/-! ## Definitions in numbers -/

/-- A term or a judgment over the unknowns of the clause that is to be derived. -/
abbrev Tree := SignatureIndexedABT.Term HeadCode

/-- A term or a judgment of an inference, over the unknowns of the inference. -/
abbrev SchemeTree := SignatureIndexedABT.Term (HeadCode ⊕ Nat)

/-- An operation: the number of its sort parameters, its fields and its result. -/
structure OperationCode where
  parameters : Nat
  fields : List Arity
  result : SortCode

/-- A premise: the sorts of its variables, its hypotheses and its judgment. -/
structure PremiseCode where
  binders : List SortCode
  hypotheses : List SchemeTree
  judgment : SchemeTree

/-- An inference: the number of its sort parameters, its unknowns, its premises and its conclusion. -/
structure InferenceCode where
  parameters : Nat
  unknowns : List Arity
  premises : List PremiseCode
  conclusion : SchemeTree

/-- A text: the number of arguments of every sort former, the operations and the inferences. The inferences from the
place `definitions` on are definitions: such an inference can also be used backwards. -/
structure DefinitionCode where
  formers : List Nat
  operations : List OperationCode
  inferences : List InferenceCode
  definitions : Nat

/-- A sequent: the sorts of its variables, its hypotheses and its conclusion. -/
structure SequentCode where
  context : List SortCode
  hypotheses : List Tree
  conclusion : Tree

/-- A tree of the clause that is to be derived. Its unknowns are operations of the terms there. -/
def own : SchemeTree → Tree := mapHeads (Sum.elim id HeadCode.unknown)

/-- The fields and the result of an operation, over the unknowns of the clause `c`. -/
def arityOf (T : DefinitionCode) (c : InferenceCode) : HeadCode → Option (List Arity × SortCode)
  | .operation i sorts => match T.operations[i]? with
    | some o => bif Nat.beq sorts.length o.parameters && SortCode.formedAll T.formers c.parameters sorts then
        some (o.fields.map (fieldAt sorts), o.result.subst sorts) else none
    | none => none
  | .unknown i => match c.unknowns[i]? with
    | some a => some (a.1.map fun b => ([], b), a.2)
    | none => none
  | .splice k n [a] => bif a.formed T.formers c.parameters then
      some (List.replicate n ([], a) ++ [([], .collection k a)], .collection k a) else none
  | .lambda a b => bif a.formed T.formers c.parameters && b.formed T.formers c.parameters then
      some ([([a], b)], .arrow a b) else none
  | .multiLambda a b n => bif a.formed T.formers c.parameters && b.formed T.formers c.parameters then
      some ([(List.replicate n a, b)], .arrow (.binders a) b) else none
  | .substitute a b => bif a.formed T.formers c.parameters && b.formed T.formers c.parameters then
      some ([([a], b), ([], a)], b) else none
  | .collection k a n => bif a.formed T.formers c.parameters then
      some (List.replicate n ([], a), .collection k a) else none
  | _ => none

/-- Whether trees are values of the given sorts in a context. -/
def allSorted (arity : HeadCode → Option (List Arity × SortCode)) (Γ : List SortCode) : List Tree → List Arity → Bool
  | [], [] => true
  | t :: ts, (bs, q) :: us => t.sorted arity (bs ++ Γ) q && allSorted arity Γ ts us
  | _, _ => false

/-! ## Derivations -/

/-- A step of a derivation. -/
inductive Step where
  /-- The premise of the clause at this place, with values for its variables. -/
  | given (place : Nat) (values : List Tree)
  /-- The inference of the text at this place, with sorts for its parameters and values for its unknowns. -/
  | inference (place : Nat) (sorts : List SortCode) (values : List Tree)
  /-- One premise of a definition, from the conclusion of the definition: the place of the definition, the place of the
  premise, sorts for the parameters and values for the unknowns of the definition, and values for the variables of the
  premise. -/
  | unfold (place premise : Nat) (sorts : List SortCode) (values terms : List Tree)

mutual
/-- **A derivation**: a hypothesis, or a step with a derivation for everything that it asks. -/
inductive Derivation where
  | hypothesis (place : Nat)
  | step (step : Step) (parts : Derivations)

inductive Derivations where
  | nil
  | cons (first : Derivation) (rest : Derivations)
end

/-- **What a step gives and what it asks for**, in a context and under hypotheses, if its values have the right
sorts. -/
def asked (T : DefinitionCode) (c : InferenceCode) (Γ : List SortCode) (hs : List Tree) :
    Step → Option (Tree × List SequentCode)
  | .given k values => match c.premises[k]? with
    | some a => bif allSorted (arityOf T c) Γ values (a.binders.map fun b => ([], b)) then
        some ((own a.judgment).substituteMany (supplied 0 values),
          a.hypotheses.map fun h => ⟨Γ, hs, (own h).substituteMany (supplied 0 values)⟩) else none
    | none => none
  | .inference i sorts values => match T.inferences[i]? with
    | some r => bif Nat.beq sorts.length r.parameters && (SortCode.formedAll T.formers c.parameters sorts &&
          allSorted (arityOf T c) Γ values (r.unknowns.map (fieldAt sorts))) then
        some (fill (HeadCode.subst sorts) (fun n => values[n]?.getD (.idx 0)) 0 r.conclusion,
          r.premises.map fun a => ⟨SortCode.substAll sorts a.binders ++ Γ,
            a.hypotheses.map (fill (HeadCode.subst sorts) (fun n => values[n]?.getD (.idx 0)) a.binders.length) ++
              hs.map (·.lift 0 a.binders.length),
            fill (HeadCode.subst sorts) (fun n => values[n]?.getD (.idx 0)) a.binders.length a.judgment⟩) else none
    | none => none
  | .unfold i k sorts values terms => match T.inferences[i]? with
    | some r => match r.premises[k]? with
      | some a => bif Nat.ble T.definitions i && (Nat.beq sorts.length r.parameters &&
            (SortCode.formedAll T.formers c.parameters sorts &&
              (allSorted (arityOf T c) Γ values (r.unknowns.map (fieldAt sorts)) &&
                allSorted (arityOf T c) Γ terms ((SortCode.substAll sorts a.binders).map fun b => ([], b))))) then
          some (((fill (HeadCode.subst sorts) (fun n => values[n]?.getD (.idx 0)) a.binders.length
              a.judgment).substituteMany (supplied 0 (terms ++ (List.range Γ.length).map .idx))),
            ⟨Γ, hs, fill (HeadCode.subst sorts) (fun n => values[n]?.getD (.idx 0)) 0 r.conclusion⟩ ::
              a.hypotheses.map fun h => ⟨Γ, hs, (fill (HeadCode.subst sorts) (fun n => values[n]?.getD (.idx 0))
                a.binders.length h).substituteMany (supplied 0 (terms ++ (List.range Γ.length).map .idx))⟩) else none
      | none => none
    | none => none

mutual
/-- **Whether a derivation derives a sequent.** -/
def Derivation.derives (T : DefinitionCode) (c : InferenceCode) : Derivation → SequentCode → Bool
  | .hypothesis i, q => match q.hypotheses[i]? with
    | some h => h.equal q.conclusion
    | none => false
  | .step s parts, q => match asked T c q.context q.hypotheses s with
    | some (j, qs) => j.equal q.conclusion && parts.derive T c qs
    | none => false
termination_by structural p => p

def Derivations.derive (T : DefinitionCode) (c : InferenceCode) : Derivations → List SequentCode → Bool
  | .nil, [] => true
  | .cons p ps, q :: qs => p.derives T c q && ps.derive T c qs
  | _, _ => false
termination_by structural ps => ps
end

/-- **Whether a derivation derives the clause `c`**: its conclusion, over its unknowns, from its premises. -/
def derivesClause (T : DefinitionCode) (c : InferenceCode) (p : Derivation) : Bool :=
  p.derives T c ⟨[], [], own c.conclusion⟩

section Closed
variable {T : DefinitionCode} {c : InferenceCode} {R : SequentCode → Prop}

mutual
/-- **What is derived is in every set of sequents that contains the hypotheses and is closed under the steps.** -/
theorem Derivation.holds (hypothesis : ∀ Γ hs j, j ∈ hs → R ⟨Γ, hs, j⟩)
    (step : ∀ Γ hs s j qs, asked T c Γ hs s = some (j, qs) → (∀ q ∈ qs, R q) → R ⟨Γ, hs, j⟩)
    (p : Derivation) (q : SequentCode) (derived : p.derives T c q = true) : R q := by
  obtain ⟨Γ, hs, j⟩ := q
  match p with
  | .hypothesis i =>
      unfold Derivation.derives at derived
      split at derived
      · rename_i h found
        obtain rfl := (SignatureIndexedABT.Term.equal_iff _ _).mp derived
        exact hypothesis Γ hs h (List.mem_of_getElem? found)
      · cases derived
  | .step s parts =>
      unfold Derivation.derives at derived
      split at derived
      · rename_i j' qs found
        obtain ⟨same, others⟩ := Bool.and_eq_true_iff.mp derived
        obtain rfl := (SignatureIndexedABT.Term.equal_iff _ _).mp same
        exact step Γ hs s j' qs found (Derivations.hold hypothesis step parts qs others)
      · cases derived
termination_by structural p

theorem Derivations.hold (hypothesis : ∀ Γ hs j, j ∈ hs → R ⟨Γ, hs, j⟩)
    (step : ∀ Γ hs s j qs, asked T c Γ hs s = some (j, qs) → (∀ q ∈ qs, R q) → R ⟨Γ, hs, j⟩)
    (ps : Derivations) (qs : List SequentCode) (derived : ps.derive T c qs = true) : ∀ q ∈ qs, R q := by
  match ps, qs with
  | .nil, [] => exact fun _ no => (List.not_mem_nil no).elim
  | .cons p ps, q :: qs =>
      obtain ⟨first, others⟩ := Bool.and_eq_true_iff.mp derived
      intro q' mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact Derivation.holds hypothesis step p _ first
      · exact Derivations.hold hypothesis step ps qs others q' mem
  | .nil, _ :: _ => cases derived
  | .cons _ _, [] => cases derived
termination_by structural ps
end
end Closed

/-- Whether every clause is derived by the derivation at its place. -/
def allDerived (T : DefinitionCode) : List InferenceCode → List Derivation → Bool
  | [], [] => true
  | c :: cs, p :: ps => derivesClause T c p && allDerived T cs ps
  | _, _ => false

theorem derived_of_allDerived {T : DefinitionCode} : ∀ {cs : List InferenceCode} {ps : List Derivation},
    allDerived T cs ps = true → ∀ c ∈ cs, ∃ p, derivesClause T c p = true
  | [], [], _, _, no => (List.not_mem_nil no).elim
  | _ :: _, p :: _, passes, c, mem => by
      obtain ⟨first, others⟩ := Bool.and_eq_true_iff.mp passes
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨p, first⟩
      · exact derived_of_allDerived others c mem
  | [], _ :: _, passes, _, _ => nomatch passes
  | _ :: _, [], passes, _, _ => nomatch passes

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
