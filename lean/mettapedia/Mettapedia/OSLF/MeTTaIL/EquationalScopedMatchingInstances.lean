module

public import Mettapedia.OSLF.MeTTaIL.EquationalScopedMatchingNormalization
public import Mettapedia.OSLF.MeTTaIL.Complete.Inversion

/-!
# Matches are instances

The left side of a rule is matched with the table of its occurrences (`RuleBindingSpec`). Every bag, set and vector of
the pattern may have a rest, at any depth and below any binders, and the table says on which binders a rest depends.

- `matches_instance`: the captures of a match, put into the pattern, give the matched term again, up to the names of
  binders and the order of bags;
- `runAt_instance`: the same for the matcher that also forgets the repetitions of sets;
- `runAt_of_instance`: conversely, this matcher finds every instance if the arguments of each variable and each rest
  are distinct binders in increasing order.

For the matcher that takes a set as it is written, `Complete.Inversion` has both directions; there the binders can be in
any order. Patterns with explicit substitution are not covered in either file.

The examples run three rules from their tables: a process leaves the scope of a private name, a private name is itself
sent, and one ambient enters another, with three rests at two depths below one binder.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.EquationalScopedMatching

open Syntax RuleBinding ScopedRuleMatching CanonicalBags Substitution
open GeneralScopedMatch (Matches Arguments Bag Extends capture_interpretation)

/-- Two patterns that differ only in the names of binders, the order of bags and the repetitions of sets. -/
def Alike (left right : Pattern) : Prop := Same left.eraseBinderMetadata right.eraseBinderMetadata

theorem Alike.refl (pattern : Pattern) : Alike pattern pattern := rfl

private theorem same_replaced {a b : Pattern} (same : Same a b) (before after : List Pattern) :
    List.Forall₂ Same (before ++ a :: after) (before ++ b :: after) := by
  induction before with
  | nil => exact .cons same (List.forall₂_same.mpr fun _ _ => rfl)
  | cons _ _ ih => exact .cons rfl ih

theorem alike_of_same {a b : Pattern} (same : Same a b) : Alike a b := by
  refine same_map (f := Pattern.eraseBinderMetadata) (fun {a b} step => ?_) same
  induction step with
  | permute unordered permutation =>
    simp only [Pattern.eraseBinderMetadata, Pattern.eraseBinderMetadataList_eq_map]
    exact same_of_bagStep (.permute unordered (permutation.map _))
  | members same =>
    simp only [Pattern.eraseBinderMetadata, Pattern.eraseBinderMetadataList_eq_map]
    exact same_of_bagStep (.members (members_map same _))
  | apply _ ih =>
    simp only [Pattern.eraseBinderMetadata, Pattern.eraseBinderMetadataList_eq_map, List.map_append, List.map_cons]
    exact same_apply_congr _ (same_replaced ih _ _)
  | lambda _ ih => simp only [Pattern.eraseBinderMetadata]; exact same_lambda_congr none ih
  | multiLambda _ ih => simp only [Pattern.eraseBinderMetadata]; exact same_multiLambda_congr _ [] ih
  | substBody _ ih => simp only [Pattern.eraseBinderMetadata]; exact same_subst_congr ih rfl
  | substReplacement _ ih => simp only [Pattern.eraseBinderMetadata]; exact same_subst_congr rfl ih
  | element _ ih =>
    simp only [Pattern.eraseBinderMetadata, Pattern.eraseBinderMetadataList_eq_map, List.map_append, List.map_cons]
    exact same_collection_congr _ _ (same_replaced ih _ _)

private theorem alike_map {left right : List Pattern} (pointwise : List.Forall₂ Alike left right) :
    List.Forall₂ Same (left.map Pattern.eraseBinderMetadata) (right.map Pattern.eraseBinderMetadata) :=
  List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr pointwise)

section

variable {rule : RewriteRule} {spec : RuleBindingSpec} {ambient : Nat} {site : RulePatternSite}

mutual
/-- **A match is an instance.** The captures put into the pattern give the matched term again, up to the names of
binders and the order of bags. Every collection of the pattern may have a rest, below any binders. -/
theorem matches_instance {path : List Nat} {depth : Nat} {initial final completed : Assignment}
    {pattern target : Pattern} (matched : Matches rule spec ambient site path depth initial pattern target final)
    (plain : noExplicitSubst pattern = true) (extension : Extends final completed) :
    ∃ result, instantiateAt? rule spec ambient site path depth completed pattern = some result ∧
      Alike result target := by
  cases matched with
  | capture captured =>
    obtain ⟨_, arguments, value, _, occurrence, _, looked, instantiated, _⟩ := capture_interpretation captured
    exact ⟨_, by
      simp only [instantiateAt?, instantiateWith?, extension _ _ looked, occurrence]; exact instantiated, rfl⟩
  | bound => exact ⟨_, by simp only [instantiateAt?, instantiateWith?], rfl⟩
  | constructor arguments =>
    rename_i label patterns targets
    obtain ⟨results, instantiated, alike⟩ := arguments_instance arguments plain extension
    refine ⟨.apply label results, ?_, ?_⟩
    · simp only [instantiateAt?, instantiateArgsAt?, instantiateWith?] at instantiated ⊢
      rw [instantiated]; rfl
    · simp only [Alike, Pattern.eraseBinderMetadata, Pattern.eraseBinderMetadataList_eq_map]
      exact same_apply_congr _ (alike_map alike)
  | binder body =>
    rename_i display actualDisplay pattern target
    obtain ⟨result, instantiated, alike⟩ := matches_instance body plain extension
    refine ⟨.lambda display result, ?_, ?_⟩
    · simp only [instantiateAt?, instantiateWith?] at instantiated ⊢
      rw [instantiated]; rfl
    · simp only [Alike, Pattern.eraseBinderMetadata]
      exact same_lambda_congr none alike
  | binders body =>
    rename_i arity display actualDisplay pattern target
    obtain ⟨result, instantiated, alike⟩ := matches_instance body plain extension
    refine ⟨.multiLambda arity display result, ?_, ?_⟩
    · simp only [instantiateAt?, instantiateWith?] at instantiated ⊢
      rw [instantiated]; rfl
    · simp only [Alike, Pattern.eraseBinderMetadata]
      exact same_multiLambda_congr arity [] alike
  | substitution => simp [noExplicitSubst] at plain
  | bag notVector bag =>
    rename_i kind patterns rest targets
    obtain ⟨results, residual, instantiated, tail, order, permuted, alike⟩ := bag_instance bag plain extension
    have unordered : Unordered kind = true := unordered_of_ne_vec notVector
    refine ⟨.collection kind (results ++ residual) none, ?_, ?_⟩
    · simp only [instantiateAt?, instantiateArgsAt?, instantiateWith?] at instantiated ⊢
      cases rest with
      | none =>
        obtain rfl : residual = [] := tail
        rw [instantiated]; simp
      | some name =>
        obtain ⟨value, arguments, looked, occurrence, inst⟩ := tail
        simp only [Nat.zero_add] at occurrence
        simp only [instantiated, looked, occurrence, inst, Option.bind_eq_bind, Option.bind_some,
          beq_self_eq_true, ite_true]
    · simp only [Alike, Pattern.eraseBinderMetadata, Pattern.eraseBinderMetadataList_eq_map]
      exact (same_collection_congr kind none (alike_map alike)).trans
        (same_of_bagStep (.permute unordered (permuted.map _)))
  | vector arguments =>
    rename_i patterns targets
    obtain ⟨results, instantiated, alike⟩ := arguments_instance arguments plain extension
    refine ⟨.collection .vec results none, ?_, ?_⟩
    · simp only [instantiateAt?, instantiateArgsAt?, instantiateWith?] at instantiated ⊢
      rw [instantiated]; rfl
    · simp only [Alike, Pattern.eraseBinderMetadata, Pattern.eraseBinderMetadataList_eq_map]
      exact same_collection_congr .vec none (alike_map alike)
  | vectorRest arguments captured =>
    rename_i patterns name targets middle
    obtain ⟨_, restArguments, value, _, occurrence, _, looked, inst, grows⟩ := capture_interpretation captured
    obtain ⟨results, instantiated, alike⟩ := arguments_instance arguments plain (grows.trans extension)
    refine ⟨.collection .vec (results ++ targets.drop patterns.length) none, ?_, ?_⟩
    · simp only [instantiateAt?, instantiateArgsAt?, instantiateWith?] at instantiated ⊢
      simp only [instantiated, extension _ _ looked, occurrence, inst, Option.bind_eq_bind, Option.bind_some,
        beq_self_eq_true, ite_true]
    · have all : List.Forall₂ Alike (results ++ targets.drop patterns.length) targets := by
        have joined : List.Forall₂ Alike (results ++ targets.drop patterns.length)
            (targets.take patterns.length ++ targets.drop patterns.length) :=
          List.rel_append alike (List.forall₂_same.mpr fun p _ => Alike.refl p)
        rwa [List.take_append_drop] at joined
      simp only [Alike, Pattern.eraseBinderMetadata, Pattern.eraseBinderMetadataList_eq_map]
      exact same_collection_congr .vec none (alike_map all)
termination_by sizeOf pattern

theorem arguments_instance {path : List Nat} {depth index : Nat} {initial final completed : Assignment}
    {patterns targets : List Pattern}
    (matched : Arguments rule spec ambient site path depth initial index patterns targets final)
    (plain : allNoExplicitSubst patterns = true) (extension : Extends final completed) :
    ∃ results, instantiateArgsAt? rule spec ambient site path depth completed index patterns = some results ∧
      List.Forall₂ Alike results targets := by
  cases matched with
  | nil => exact ⟨[], by simp only [instantiateArgsAt?, instantiateArgsWith?], .nil⟩
  | cons head tail =>
    simp only [allNoExplicitSubst, Bool.and_eq_true] at plain
    obtain ⟨result, first, alike⟩ := matches_instance head plain.1 (tail.extends.trans extension)
    obtain ⟨results, later, others⟩ := arguments_instance tail plain.2 extension
    refine ⟨result :: results, ?_, .cons alike others⟩
    simp only [instantiateAt?, instantiateArgsAt?, instantiateArgsWith?] at first later ⊢
    rw [first, later]; rfl
termination_by sizeOf patterns

/-- The elements of a bag come back in the order in which they were chosen, and the rest after them. -/
theorem bag_instance {path : List Nat} {depth index : Nat} {initial final completed : Assignment}
    {patterns targets : List Pattern} {rest : Option String} {kind : CollType}
    (matched : Bag rule spec ambient site path depth initial index patterns rest kind targets final)
    (plain : allNoExplicitSubst patterns = true) (extension : Extends final completed) :
    ∃ results residual,
      instantiateArgsAt? rule spec ambient site path depth completed index patterns = some results ∧
      (match rest with
        | none => residual = []
        | some name => ∃ value arguments, lookup completed name = some value ∧
            arguments? rule spec name site (path ++ [index + patterns.length]) = some arguments ∧
            instantiateValue? value ambient depth arguments = some (.collection kind residual none)) ∧
      ∃ order : List Pattern, order.Perm targets ∧ List.Forall₂ Alike (results ++ residual) order := by
  cases matched with
  | nil => exact ⟨[], [], by simp only [instantiateArgsAt?, instantiateArgsWith?], rfl, [], .refl _, .nil⟩
  | rest captured =>
    obtain ⟨_, arguments, value, _, occurrence, _, looked, instantiated, _⟩ := capture_interpretation captured
    exact ⟨[], targets, by simp only [instantiateArgsAt?, instantiateArgsWith?],
      ⟨value, arguments, extension _ _ looked, by simpa using occurrence, instantiated⟩, targets, .refl _,
      List.forall₂_same.mpr fun p _ => Alike.refl p⟩
  | cons selected within head tail =>
    rename_i pattern patterns middle
    simp only [allNoExplicitSubst, Bool.and_eq_true] at plain
    obtain ⟨result, first, alike⟩ := matches_instance head plain.1 (tail.extends.trans extension)
    obtain ⟨results, residual, later, left, order, permuted, others⟩ := bag_instance tail plain.2 extension
    refine ⟨result :: results, residual, ?_, ?_, targets[selected] :: order, ?_, .cons alike others⟩
    · simp only [instantiateAt?, instantiateArgsAt?, instantiateArgsWith?] at first later ⊢
      rw [first, later]; rfl
    · cases rest with
      | none => exact left
      | some name =>
        obtain ⟨value, arguments, looked, occurrence, inst⟩ := left
        refine ⟨value, arguments, looked, ?_, inst⟩
        rw [← occurrence]
        congr 2
        simp
        omega
    · exact (permuted.cons _).trans (List.getElem_cons_eraseIdx_perm within)
termination_by sizeOf patterns
end

/-- **Every answer of the matcher for bags and sets is an instance**, also when a set's rest keeps a copy of a
member that the pattern uses. -/
theorem runAt_instance {path : List Nat} {depth : Nat} {initial final completed : Assignment}
    {pattern target : Pattern}
    (found : final ∈ runAt literalBodyComparison rule spec ambient site path depth initial pattern target)
    (plain : noExplicitSubst pattern = true) (extension : Extends final completed) :
    ∃ result, instantiateAt? rule spec ambient site path depth completed pattern = some result ∧
      Alike result target := by
  obtain ⟨presented, _, same, traced⟩ := runAt_has_ordinary_presentation found
  obtain ⟨result, instantiated, alike⟩ := matches_instance traced.matching plain extension
  exact ⟨result, instantiated, alike.trans (alike_of_same same).symm⟩

/-- **Every instance is found.** If the values `θ` put into the pattern give the target, up to the order of bags and
the repetitions of sets, the matcher finds them at the canonical form of the target. -/
theorem runAt_of_instance (increasing : IncreasingSpines rule spec) {path : List Nat} {depth : Nat}
    {θ : Assignment} {pattern target result : Pattern}
    (supported : GeneralEquationAdmission.checkSide rule spec site path depth pattern = true)
    (instantiated : instantiateAt? rule spec ambient site path depth θ pattern = some result)
    (fits : Complete.Inversion.Fits spec θ pattern.freeFvarNames)
    (same : Same target result.eraseBinderMetadata) :
    ∃ final, (∀ name ∈ pattern.freeFvarNames, lookup final name = lookup θ name) ∧
      canonAssignment final ∈
        runAt literalBodyComparison rule spec ambient site path depth [] pattern (canon target) := by
  obtain ⟨_, final, traced, _, agree⟩ := Complete.Inversion.traced_of_instantiate rule spec ambient site path depth
    θ [] pattern result supported instantiated fits (fun _ _ impossible => by simp [lookup] at impossible)
  exact ⟨final, agree, by simpa [canonAssignment] using runAt_covers_presentation increasing same traced.matching⟩

end

/-! ## Examples -/

namespace InstanceControls

abbrev new (body : Pattern) : Pattern := .apply "New" [.lambda none body]
abbrev par (items : List Pattern) (rest : Option String := none) : Pattern := .collection .hashBag items rest
abbrev use (n : Pattern) : Pattern := .apply "Use" [n]
abbrev log : Pattern := .apply "Log" []
abbrev send (n m : Pattern) : Pattern := .apply "Send" [n, m]
abbrev receive (n p : Pattern) : Pattern := .apply "Receive" [n, .lambda none p]
abbrev amb (n p : Pattern) : Pattern := .apply "Ambient" [n, p]
abbrev enter (n p : Pattern) : Pattern := .apply "Enter" [n, p]
abbrev k : Pattern := .bvar 0
abbrev name : TypeExpr := .base "Name"
abbrev proc : TypeExpr := .base "Proc"

/-- Every result of a rule at a term without ambient variables. -/
def results (rule : RewriteRule) (spec : RuleBindingSpec) (target : Pattern) : List (Option Pattern) :=
  (matchRuleAt rule spec 0 target).map (reduct? rule spec 0)

/-- `New(k. {p, ...rest[k]})  ~>  {p, New(k. {...rest[k]})}` -/
def extrusion : RewriteRule where
  name := "extrusion"
  typeContext := [("p", proc), ("rest", proc)]
  premises := []
  left := new (par [.fvar "p"] (some "rest"))
  right := par [.fvar "p", new (par [] (some "rest"))]

/-- The rest depends on the private name, and `p` does not. -/
def extrusionOpen : RuleBindingSpec where
  dependencies := [("p", []), ("rest", [name])]
  occurrences := [⟨"rest", .left, [0, 0, 1], [k]⟩, ⟨"rest", .right, [1, 0, 0, 0], [k]⟩]

/-- Here the rest depends on nothing either. -/
def extrusionClosed : RuleBindingSpec where
  dependencies := [("p", []), ("rest", [])]

/-- Only the member without the private name leaves its scope. -/
theorem extrusion_open : admittedFor extrusion extrusionOpen = true ∧
    results extrusion extrusionOpen (new (par [use k, log])) = [some (par [log, new (par [use k])])] := by
  decide +kernel

/-- A closed rest refuses a member with the private name. -/
theorem extrusion_closed : admittedFor extrusion extrusionClosed = true ∧
    results extrusion extrusionClosed (new (par [use k, log])) = [] := by
  decide +kernel

/-- `New(k. {k!m[k], k?(y. p[y, k]), ...rest[k]})  ~>  New(k. {p[m[k], k], ...rest[k]})` -/
def communication : RewriteRule where
  name := "communication"
  typeContext := [("m", name), ("p", proc), ("rest", proc)]
  premises := []
  left := new (par [send k (.fvar "m"), receive k (.fvar "p")] (some "rest"))
  right := new (par [.subst (.fvar "p") (.fvar "m")] (some "rest"))

def communicationTable : RuleBindingSpec where
  dependencies := [("m", [name]), ("p", [name, name]), ("rest", [name])]
  occurrences := [⟨"m", .left, [0, 0, 0, 1], [k]⟩, ⟨"p", .left, [0, 0, 1, 1, 0], [.bvar 0, .bvar 1]⟩,
    ⟨"rest", .left, [0, 0, 2], [k]⟩, ⟨"p", .right, [0, 0, 0, 0], [.bvar 0, .bvar 1]⟩,
    ⟨"m", .right, [0, 0, 0, 1], [k]⟩, ⟨"rest", .right, [0, 0, 1], [k]⟩]

/-- The private name itself is sent, and the receiver uses it as well. -/
theorem communication_private : admittedFor communication communicationTable = true ∧
    results communication communicationTable
        (new (par [send k k, receive k (send (.bvar 1) (.bvar 0)), use k])) =
      [some (new (par [send k k, use k]))] := by
  decide +kernel

/-- `New(k. {k[Enter m[k] p[k], ...q[k]], m[k][...r[k]], ...s[k]})  ~>
New(k. {m[k][k[p[k], ...q[k]], ...r[k]], ...s[k]})` -/
def entry : RewriteRule where
  name := "entry"
  typeContext := [("m", name), ("p", proc), ("q", proc), ("r", proc), ("s", proc)]
  premises := []
  left := new (par [amb k (par [enter (.fvar "m") (.fvar "p")] (some "q")),
    amb (.fvar "m") (par [] (some "r"))] (some "s"))
  right := new (par [amb (.fvar "m") (par [amb k (par [.fvar "p"] (some "q"))] (some "r"))] (some "s"))

def entryTable : RuleBindingSpec where
  dependencies := [("m", [name]), ("p", [name]), ("q", [name]), ("r", [name]), ("s", [name])]
  occurrences := [⟨"m", .left, [0, 0, 0, 1, 0, 0], [k]⟩, ⟨"p", .left, [0, 0, 0, 1, 0, 1], [k]⟩,
    ⟨"q", .left, [0, 0, 0, 1, 1], [k]⟩, ⟨"m", .left, [0, 0, 1, 0], [k]⟩, ⟨"r", .left, [0, 0, 1, 1, 0], [k]⟩,
    ⟨"s", .left, [0, 0, 2], [k]⟩,
    ⟨"m", .right, [0, 0, 0, 0], [k]⟩, ⟨"p", .right, [0, 0, 0, 1, 0, 1, 0], [k]⟩,
    ⟨"q", .right, [0, 0, 0, 1, 0, 1, 1], [k]⟩, ⟨"r", .right, [0, 0, 0, 1, 1], [k]⟩,
    ⟨"s", .right, [0, 0, 1], [k]⟩]

/-- Three rests at two depths, and every one of them holds the private name. -/
theorem entry_three_rests : admittedFor entry entryTable = true ∧
    results entry entryTable (new (par [amb k (par [enter (.fvar "b") (use k), send k k]),
        amb (.fvar "b") (par [use k]), use k])) =
      [some (new (par [amb (.fvar "b") (par [amb k (par [use k, send k k]), use k]), use k]))] := by
  decide +kernel

end InstanceControls

end Mettapedia.OSLF.MeTTaIL.EquationalScopedMatching
