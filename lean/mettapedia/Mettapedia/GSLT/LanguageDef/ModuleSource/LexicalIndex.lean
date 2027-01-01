module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.DeclarationBinding
public import Std.Data.HashMap.Lemmas

/-!
# Resolving constructor names by declaration lookup

One lookup returns every overload in source order. A bare name needs
only the existence of a visible nullary overload. The precise dependency
of a term on its grammar is that Boolean at its unbound variable sites.
A change of meaning on those sites changes the term even if all the
other declarations, including its binders, remain the same.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Lexical.Index

open Mettapedia.OSLF.MeTTaIL
open Syntax (GrammarRule LanguageDef.Source Pattern)
open Substitution (freeVars)
open CoreReduction (bindNames)

abbrev Table := Std.HashMap String (List GrammarRule)

def build (rules : List GrammarRule) : Table :=
  rules.foldr (fun r t => t.insert r.label (r :: t.getD r.label [])) {}

/-- No declaration is invented or dropped. Overloads, duplicates and
their relative order are observable by clients of the same table. -/
theorem lookup (rules : List GrammarRule) (n : String) :
    (build rules).getD n [] = rules.filter (fun r => r.label == n) := by
  induction rules with
  | nil => simp [build]
  | cons r rs ih =>
    change ((build rs).insert r.label (r :: (build rs).getD r.label [])).getD n [] = _
    rw [Std.HashMap.getD_insert, List.filter_cons]
    by_cases h : r.label = n <;> simp [h, ih]

def visibleAt (t : Table) (n : String) : Bool :=
  Pattern.literalHead n == n && (t.getD n []).any (fun r => r.params.isEmpty)

/-- A quoted operator cannot capture a bare variable. A non-nullary
first declaration cannot conceal a later nullary one. -/
theorem visibleAt_build (g : LanguageDef.Source) (n : String) :
    visibleAt (build g.terms) n = g.nullaryLabels.contains n := by
  apply Bool.eq_iff_iff.mpr
  simp only [visibleAt, lookup, Bool.and_eq_true, beq_iff_eq,
    List.any_eq_true, List.mem_filter, List.contains_iff_mem,
    LanguageDef.Source.nullaryLabels, List.mem_filterMap]
  constructor
  · rintro ⟨hl, r, ⟨hr, hn⟩, hp⟩
    exact ⟨r, hr, by simp [hn, hl, hp]⟩
  · rintro ⟨r, hr, ok⟩
    split at ok
    · rename_i h
      have hn := Option.some.inj ok
      exact ⟨hn ▸ h.2, r, ⟨hr, hn⟩, h.1⟩
    · contradiction

variable (ask : String → Bool) (bound labels : List String)

mutual
def resolve : Pattern → Pattern
  | .bvar i => .bvar i
  | .fvar n =>
    if bound.contains n then .fvar n
    else if ask n then .apply n [] else .fvar n
  | .apply op args => .apply op (resolveList args)
  | .lambda name p => .lambda name (resolve p)
  | .multiLambda k ns p => .multiLambda k ns (resolve p)
  | .subst p q => .subst (resolve p) (resolve q)
  | .collection k xs rest => .collection k (resolveList xs) rest
termination_by structural p => p

def resolveList : List Pattern → List Pattern
  | [] => []
  | p :: ps => resolve p :: resolveList ps
termination_by structural ps => ps
end

/-- Only variable sites can read the vocabulary. The tail label of a
collection and the display names of binders have their own roles. -/
def agrees (xs : List String) : Prop :=
  ∀ n ∈ xs, n ∉ bound → ask n = labels.contains n

private theorem agrees_append (xs ys : List String) :
    agrees ask bound labels (xs ++ ys) ↔
      agrees ask bound labels xs ∧ agrees ask bound labels ys := by
  simp only [agrees, List.mem_append]
  exact ⟨fun h => ⟨fun n a => h n (.inl a), fun n b => h n (.inr b)⟩,
    fun ⟨a,b⟩ n m => m.elim (a n) (b n)⟩

mutual
theorem resolve_iff : ∀ p : Pattern,
    resolve ask bound p = p.resolveNullary labels bound ↔
      agrees ask bound labels (freeVars p)
  | .bvar _ => by simp [resolve, Pattern.resolveNullary, agrees, freeVars]
  | .fvar n => by
    by_cases h : n ∈ bound
    · simp [resolve, Pattern.resolveNullary, agrees, freeVars, h]
    · cases h₁ : ask n <;>
        simp [resolve, Pattern.resolveNullary, agrees, freeVars, h, h₁]
  | .apply op args => by
    simp [resolve, Pattern.resolveNullary, freeVars, resolveList_iff args]
  | .lambda name p => by
    simp [resolve, Pattern.resolveNullary, freeVars, resolve_iff p]
  | .multiLambda k ns p => by
    simp [resolve, Pattern.resolveNullary, freeVars, resolve_iff p]
  | .subst p q => by
    simp [resolve, Pattern.resolveNullary, freeVars, agrees_append,
      resolve_iff p, resolve_iff q]
  | .collection k xs rest => by
    simp [resolve, Pattern.resolveNullary, freeVars, resolveList_iff xs]
termination_by structural p => p

theorem resolveList_iff : ∀ ps : List Pattern,
    resolveList ask bound ps = Pattern.resolveNullaryList labels bound ps ↔
      agrees ask bound labels (ps.flatMap freeVars)
  | [] => by simp [resolveList, Pattern.resolveNullaryList, agrees]
  | p :: ps => by
    simp [resolveList, Pattern.resolveNullaryList, agrees_append,
      resolve_iff p, resolveList_iff ps]
termination_by structural ps => ps
end

theorem read (g : LanguageDef.Source) (p : Pattern) :
    resolve (visibleAt (build g.terms)) bound (bindNames [] p) =
      term g.nullaryLabels bound p := by
  rw [term_eq, resolve_iff]
  exact fun n _ _ => visibleAt_build g n

/-- Exact dependency for reusing a lexical reading across grammar edits.
Further checks such as formation may depend on more declarations. -/
theorem reuse_iff (before after : LanguageDef.Source) (p : Pattern) :
    term before.nullaryLabels bound p = term after.nullaryLabels bound p ↔
      ∀ n ∈ freeVars (bindNames [] p), n ∉ bound →
        before.nullaryLabels.contains n = after.nullaryLabels.contains n := by
  rw [← read bound before p, term_eq, resolve_iff]
  simp only [agrees, visibleAt_build]

/-! ## Reading a block of judgments after a change of signature -/

open Judgments (Call Premise Inference Blocks)

def needs (p : Pattern) : List String :=
  (freeVars (bindNames [] p)).filter fun n => !bound.contains n

def callNeeds (c : Call) : List String := c.args.flatMap (needs bound)

def premiseNeeds (locals : List String) : Premise → List String
  | .call c => callNeeds locals c
  | .fresh x _ ps => ps.flatMap (premiseNeeds (x :: locals))
  | .assuming h ps => callNeeds locals h ++ ps.flatMap (premiseNeeds locals)
  | .proving _ _ _ a b => needs locals a ++ needs locals b

def inferenceNeeds (i : Inference) : List String :=
  let locals := i.context.map Prod.fst
  i.premises.flatMap (premiseNeeds locals) ++ callNeeds locals i.conclusion

variable (g h : LanguageDef.Source)

def sameLookups (xs : List String) : Prop :=
  ∀ n ∈ xs, visibleAt (build g.terms) n = visibleAt (build h.terms) n

private theorem need_term (p : Pattern) :
    term g.nullaryLabels bound p = term h.nullaryLabels bound p ↔
      sameLookups g h (needs bound p) := by
  simp [reuse_iff, needs, sameLookups, visibleAt_build]

private theorem need_call (c : Call) :
    call g.nullaryLabels bound c = call h.nullaryLabels bound c ↔
      sameLookups g h (callNeeds bound c) := by
  simp only [call, Call.mk.injEq, true_and, List.map_inj_left, need_term,
    callNeeds, sameLookups, List.forall_mem_flatMap]

private theorem need_premise (p : Premise) :
    premise g.nullaryLabels bound p = premise h.nullaryLabels bound p ↔
      sameLookups g h (premiseNeeds bound p) := by
  induction p using Change.premise.induct generalizing bound with
  | case1 => simp only [premise, premiseNeeds, Premise.call.injEq, need_call]
  | case2 x a ps ih =>
    simp only [premise, premiseNeeds, Premise.fresh.injEq, true_and, List.map_inj_left,
      sameLookups, List.forall_mem_flatMap]
    exact forall_congr' fun p => forall_congr' fun m => ih p m _
  | case3 c ps ih =>
    simp only [premise, premiseNeeds, Premise.assuming.injEq, need_call, List.map_inj_left,
      sameLookups, List.forall_mem_append, List.forall_mem_flatMap]
    exact and_congr_right' (forall_congr' fun p => forall_congr' fun m => ih p m _)
  | case4 =>
    simp only [premise, premiseNeeds, Premise.proving.injEq, true_and, need_term,
      sameLookups, List.forall_mem_append]

theorem inference_iff (i : Inference) :
    inference g.nullaryLabels i = inference h.nullaryLabels i ↔
      sameLookups g h (inferenceNeeds i) := by
  simp only [inference, Inference.mk.injEq, true_and, List.map_inj_left, need_call, need_premise,
    inferenceNeeds, sameLookups, List.forall_mem_append, List.forall_mem_flatMap]

theorem statements_iff (b : Blocks) :
    statements g.nullaryLabels b = statements h.nullaryLabels b ↔
      sameLookups g h (b.inferences.flatMap inferenceNeeds) := by
  simp only [statements, Blocks.mk.injEq, true_and, List.map_inj_left, inference_iff,
    sameLookups, List.forall_mem_flatMap]

theorem labels_flattenRaw (v : Value) (tag : String) :
    (flattenRaw tag v).nullaryLabels = nullaries v := by
  simp only [flattenRaw, LanguageDef.Source.nullaryLabels, nullaries, List.filterMap_filterMap]
  apply List.filterMap_congr
  intro i _
  cases i.body <;> rfl

/-- The selected declarations of the module supply both vocabularies.
Local variables in a premise stay local to it. -/
theorem declarations_iff (v w : Value) (b : Blocks) :
    statements (nullaries v) b = statements (nullaries w) b ↔
      sameLookups (flattenRaw "" v) (flattenRaw "" w) (b.inferences.flatMap inferenceNeeds) := by
  rw [← statements_iff, labels_flattenRaw, labels_flattenRaw]
section
private def unary : GrammarRule :=
  { label := "K", category := "T", params := [.simple "t" (.base "T")],
    syntaxPattern := [.terminal "k", .nonTerminal "t"] }

private def constant : GrammarRule :=
  { unary with params := [], syntaxPattern := [.terminal "k0"] }

private def old : LanguageDef.Source := { LanguageDef.Source.empty "G" with terms := [unary] }
private def extended : LanguageDef.Source := { old with terms := [unary, constant, unary] }

example : (build extended.terms).getD "K" [] = [unary, constant, unary] := by
  rw [lookup]
  decide +kernel

example : visibleAt (build extended.terms) "K" = true := by
  rw [visibleAt_build]
  decide +kernel

example : term old.nullaryLabels [] (.lambda (some "K") (.fvar "K")) =
    term extended.nullaryLabels [] (.lambda (some "K") (.fvar "K")) := by
  rw [reuse_iff]
  simp [bindNames, freeVars]

example : term old.nullaryLabels [] (.lambda (some "x") (.fvar "K")) ≠
    term extended.nullaryLabels [] (.lambda (some "x") (.fvar "K")) := by
  intro h
  have different : old.nullaryLabels.contains "K" ≠ extended.nullaryLabels.contains "K" :=
    by decide +kernel
  exact different ((reuse_iff [] old extended _).mp h "K" (by simp [bindNames, freeVars]) (by simp))

-- A fresh premise shields K in its hypothesis and both endpoints.
-- Its scope stops before the conclusion.
private def guarded (out : String) : Inference :=
  { name := "guarded", context := [("x", .base "T")],
    premises := [.fresh "K" (.base "T")
      [.assuming ⟨"ok", [.fvar "K"]⟩
        [.proving (.holds .equation) (.base "T") (.base "T") (.fvar "x") (.fvar "K")]]],
    conclusion := ⟨"ok", [.fvar out]⟩ }

private theorem guarded_needs (out : String) :
    inferenceNeeds (guarded out) = if out = "x" then [] else [out] := by
  by_cases hx : out = "x" <;>
    simp [inferenceNeeds, guarded, premiseNeeds, callNeeds, needs, bindNames, freeVars, hx]

example : inference old.nullaryLabels (guarded "x") =
    inference extended.nullaryLabels (guarded "x") := by
  simp [inference_iff, guarded_needs, sameLookups]

example : inference old.nullaryLabels (guarded "K") ≠
    inference extended.nullaryLabels (guarded "K") := by
  intro same
  have hit := (inference_iff old extended _).mp same "K" (by simp [guarded_needs])
  rw [visibleAt_build, visibleAt_build] at hit
  exact (by decide +kernel : old.nullaryLabels.contains "K" ≠ extended.nullaryLabels.contains "K") hit
end

end Mettapedia.GSLT.LanguageDef.ModuleSource.Lexical.Index

#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.Lexical.Index.lookup
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.Lexical.Index.read
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.Lexical.Index.reuse_iff
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.Lexical.Index.declarations_iff
