module

public import Mettapedia.OSLF.MeTTaIL.CoreLanguageDef

/-!
# Local names and nullary constructors in unelaborated declarations

The raw reader preserves the spelling of bound occurrences. A bare
name becomes a nullary application exactly when it is visible as a
constructor and neither an enclosing binder nor a declared parameter
binds it. Reading the binders afterwards gives exactly the existing
nullary interpretation of the bound term.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Lexical

open Mettapedia.OSLF.MeTTaIL
open Syntax (Pattern RewriteRule Premise)
open CoreReduction (bindNames bindNamesList opened)

variable (visible bound : List String)

mutual
def raw (scope : List (Option String)) : Pattern → Pattern
  | .bvar i => .bvar i
  | .fvar x =>
    match scope.findIdx? (· == some x) with
    | some _ => .fvar x
    | none => Pattern.resolveNullary visible bound (.fvar x)
  | .apply op args => .apply op (rawList scope args)
  | .lambda name t => .lambda name (raw (name :: scope) t)
  | .multiLambda n ns t => .multiLambda n ns (raw (opened (.multiLambda n ns t) ++ scope) t)
  | .subst t u => .subst (raw (none :: scope) t) (raw scope u)
  | .collection k xs rest => .collection k (rawList scope xs) rest
termination_by structural p => p

def rawList (scope : List (Option String)) : List Pattern → List Pattern
  | [] => []
  | x :: xs => raw scope x :: rawList scope xs
termination_by structural xs => xs
end

mutual
theorem commute (scope : List (Option String)) : ∀ p : Pattern,
    bindNames scope (raw visible bound scope p) =
      Pattern.resolveNullary visible bound (bindNames scope p)
  | .bvar _ => rfl
  | .fvar x => by
    cases named : scope.findIdx? (· == some x) with
    | some i => simp [raw,bindNames,named,Pattern.resolveNullary]
    | none =>
      simp only [raw,bindNames,named,Pattern.resolveNullary]
      split
      · rfl
      · simp [bindNames,named]
  | .apply op args => by
    simp only [raw,bindNames,Pattern.resolveNullary,commuteList scope args]
  | .lambda name t => by
    simp only [raw,bindNames,Pattern.resolveNullary,commute (name :: scope) t]
  | .multiLambda n ns t => by
    simp only [raw,bindNames,Pattern.resolveNullary,opened]
    exact congrArg (Pattern.multiLambda n ns) (commute (opened (.multiLambda n ns t) ++ scope) t)
  | .subst t u => by
    simp only [raw,bindNames,Pattern.resolveNullary,commute (none :: scope) t,commute scope u]
  | .collection k xs rest => by
    simp only [raw,bindNames,Pattern.resolveNullary,commuteList scope xs]
termination_by structural p => p

theorem commuteList (scope : List (Option String)) : ∀ xs : List Pattern,
    bindNamesList scope (rawList visible bound scope xs) =
      Pattern.resolveNullaryList visible bound (bindNamesList scope xs)
  | [] => rfl
  | t :: ts => by
    simp only [rawList,bindNamesList,Pattern.resolveNullaryList,commute scope t,commuteList scope ts]
termination_by structural xs => xs
end

mutual
theorem raw_fixed (scope : List (Option String)) : ∀ p : Pattern,
    Pattern.resolveNullary visible bound p = p → raw visible bound scope p = p
  | .bvar _,_ => rfl
  | .fvar x,h => by
    rw [raw]
    split <;> first | rfl | exact h
  | .apply op args,h => by
    rw [Pattern.resolveNullary] at h
    exact congrArg (Pattern.apply op) (rawList_fixed scope args (Pattern.apply.inj h).2)
  | .lambda name t,h => by
    rw [Pattern.resolveNullary] at h
    exact congrArg (Pattern.lambda name) (raw_fixed (name :: scope) t (Pattern.lambda.inj h).2)
  | .multiLambda n ns t,h => by
    rw [Pattern.resolveNullary] at h
    exact congrArg (Pattern.multiLambda n ns)
      (raw_fixed (opened (.multiLambda n ns t) ++ scope) t (Pattern.multiLambda.inj h).2.2)
  | .subst t u,h => by
    rw [Pattern.resolveNullary] at h
    exact congrArg₂ Pattern.subst (raw_fixed (none :: scope) t (Pattern.subst.inj h).1)
      (raw_fixed scope u (Pattern.subst.inj h).2)
  | .collection k xs rest,h => by
    rw [Pattern.resolveNullary] at h
    exact congrArg (fun ys => Pattern.collection k ys rest)
      (rawList_fixed scope xs (Pattern.collection.inj h).2.1)
termination_by structural p _ => p

theorem rawList_fixed (scope : List (Option String)) : ∀ xs : List Pattern,
    Pattern.resolveNullaryList visible bound xs = xs → rawList visible bound scope xs = xs
  | [],_ => rfl
  | t :: ts,h => by
    rw [Pattern.resolveNullaryList] at h
    exact congrArg₂ List.cons (raw_fixed scope t (List.cons.inj h).1)
      (rawList_fixed scope ts (List.cons.inj h).2)
termination_by structural xs _ => xs
end

def form (bound : List String) : Premise → Premise
  | .freshness c => .freshness {c with term := raw visible bound [] c.term}
  | .congruence a b => .congruence (raw visible bound [] a) (raw visible bound [] b)
  | .scopedStep p => .scopedStep {p with
      source := raw visible bound [] p.source
      target := raw visible bound [] p.target}
  | .relationQuery head xs => .relationQuery head (rawList visible bound [] xs)
  | .forAll xs x p => .forAll xs x (form (x :: bound) p)

theorem form_fixed (p : Premise) (fixed : Premise.resolveNullary visible bound p = p) :
    form visible bound p = p := by
  induction p generalizing bound with
  | freshness fc =>
    obtain ⟨x,t⟩ := fc
    simp [Premise.resolveNullary] at fixed
    simp [form,raw_fixed visible bound [] _ fixed]
  | congruence l r =>
    simp [Premise.resolveNullary] at fixed
    simp [form,raw_fixed visible bound [] _ fixed.1,raw_fixed visible bound [] _ fixed.2]
  | scopedStep p =>
    obtain ⟨binders,t,l,r⟩ := p
    simp [Premise.resolveNullary] at fixed
    simp [form,raw_fixed visible bound [] _ fixed.1,raw_fixed visible bound [] _ fixed.2]
  | relationQuery op args =>
    simp [Premise.resolveNullary] at fixed
    simp [form,rawList_fixed visible bound [] _ fixed]
  | forAll xs x p ih =>
    simp [Premise.resolveNullary] at fixed
    simp [form,ih _ fixed]

/-- A local guard introduces its own lexical reference in the subject.
A quoted constructor already has an application node and cannot be
captured here. Ordinary guards continue to use their outer context. -/
def readPremise (labels : CoreReduction.Anchors) : Premise → Premise
  | .freshness c =>
    let scope := if CoreReduction.localGuard labels c then [some c.varName] else []
    .freshness {c with term := raw visible bound scope c.term}
  | p => form visible bound p

theorem readPremise_fixed (labels : CoreReduction.Anchors) (p : Premise)
    (fixed : Premise.resolveNullary visible bound p = p) :
    readPremise visible bound labels p = p := by
  cases p with
  | freshness fc =>
    obtain ⟨x,t⟩ := fc
    simp [Premise.resolveNullary] at fixed
    simp [readPremise,raw_fixed visible bound _ _ fixed]
  | _ => exact form_fixed visible bound _ fixed

def readRuleAt (dir : CoreReduction.Direction) (r : RewriteRule) : RewriteRule :=
  let locals := r.typeContext.map Prod.fst
  let names := CoreReduction.guardAnchors dir r.typeContext r.premises r.left r.right
  {r with
    premises := r.premises.map (readPremise visible locals names)
    left := raw visible locals [] r.left
    right := raw visible locals [] r.right}

def readRule := readRuleAt visible .rewrite

theorem read_fixed (r : RewriteRule) (ok : r.resolveNullary visible = r) :
    readRule visible r = r := by
  let locals := r.typeContext.map Prod.fst
  let names := CoreReduction.guardAnchors .rewrite r.typeContext r.premises r.left r.right
  have ps : r.premises.map (Premise.resolveNullary visible locals) = r.premises :=
    congrArg RewriteRule.premises ok
  have lhs := raw_fixed visible locals [] r.left (congrArg RewriteRule.left ok)
  have rhs := raw_fixed visible locals [] r.right (congrArg RewriteRule.right ok)
  have same : r.premises.map (readPremise visible locals names) = r.premises :=
    List.map_eq_self_iff.mpr (fun x mem =>
      readPremise_fixed visible locals names x (List.map_eq_self_iff.mp ps x mem))
  change {r with
    premises := r.premises.map (readPremise visible locals names)
    left := raw visible locals [] r.left
    right := raw visible locals [] r.right} = r
  rw [same,lhs,rhs]

theorem read_fixed_list (rs : List RewriteRule) (ok : rs.map (RewriteRule.resolveNullary visible) = rs) :
    rs.map (readRule visible) = rs :=
  List.map_eq_self_iff.mpr fun r h =>
    read_fixed visible r (List.map_eq_self_iff.mp ok r h)

/-- A typed judgment reads the lexical form immediately. The module
algebra can keep the raw term until its ordinary binding pass. -/
def term (p : Pattern) := bindNames [] (raw visible bound [] p)

theorem term_eq (p : Pattern) :
    term visible bound p = Pattern.resolveNullary visible bound (bindNames [] p) :=
  commute visible bound [] p

end Mettapedia.GSLT.LanguageDef.ModuleSource.Lexical

#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.Lexical.commute
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.Lexical.read_fixed_list
