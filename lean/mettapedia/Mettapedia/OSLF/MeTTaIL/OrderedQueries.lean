module

public import Mettapedia.OSLF.MeTTaIL.NamedResolution

/-!
# Eliminating residual tests in core declarations

A local dependency has already been resolved by the ordinary core
reader. Every remaining test becomes a unary relation at the same
site. Its sole argument is the subject, so the existing occurrence
declarations keep their exact paths. Its name records the operand
spelling in a namespace disjoint from all authored relation calls.

These relations require an input-only interpretation. A match against
an ordinary returned copy of an open term can bind a variable or
duplicate an answer. ResidualQueryExecution supplies the interpretation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.OrderedQueries

open Syntax RuleBinding CoreReduction

/-- Check inside quantified premises too. Local elaboration cannot
silently consume a guard beneath a quantifier. -/
def guardFree : Premise → Bool
  | .freshness _ => false
  | .forAll _ _ body => guardFree body
  | .relationQuery .. | .congruence .. | .scopedStep _ => true

def noPrimitive (l : LanguageDef) : Bool :=
  l.rewrites.all (fun r => r.premises.all guardFree) &&
    l.equations.all (fun e => e.premises.all guardFree)

def prefixChars (width : Nat) : List Char := List.replicate width '#'

def key (width : Nat) (x : String) : String := String.ofList (prefixChars width ++ x.toList)

def read? (width : Nat) (label : String) : Option String :=
  if label.toList.take width = prefixChars width then
    some (String.ofList (label.toList.drop width))
  else none

theorem read_key (width : Nat) (x : String) : read? width (key width x) = some x := by
  have n : (prefixChars width).length = width := by simp [prefixChars]
  have first : (prefixChars width ++ x.toList).take width = prefixChars width := by
    simpa only [n] using (@List.take_left Char (prefixChars width) x.toList)
  have rest : (prefixChars width ++ x.toList).drop width = x.toList := by
    simpa only [n] using (@List.drop_left Char (prefixChars width) x.toList)
  simp [read?,key,first,rest]

theorem read_other {width : Nat} {s : String} (short : s.toList.length < width) :
    read? width s = none := by
  unfold read?
  apply ite_eq_right
  intro eq
  have equal := congrArg List.length eq
  simp only [prefixChars,List.length_replicate,List.length_take] at equal
  omega

theorem key_injective (width : Nat) : Function.Injective (key width) := by
  intro a b h
  have eq := congrArg (read? width) h
  simpa only [read_key, Option.some.injEq] using eq

def inUse (l : LanguageDef) : List String :=
  "eq" :: ((l.rewrites.flatMap (·.premises) ++ l.equations.flatMap (·.premises)).flatMap
    (fun p => p.relationCalls.map Prod.fst))

def width (l : LanguageDef) : Nat :=
  ((inUse l).map (fun n => n.toList.length)).foldr max 0 + 1

private theorem below {m : Nat} {xs : List Nat} (h : m ∈ xs) :
    m ≤ xs.foldr max 0 := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | mem
    · exact le_max_left _ _
    · exact (ih mem).trans (le_max_right _ _)

theorem reserved {l : LanguageDef} {s : String} (h : s ∈ inUse l) :
    read? (width l) s = none :=
  read_other (Nat.lt_succ_of_le (below
    (List.mem_map_of_mem (f := fun n : String => n.toList.length) h)))

def avoids (k : Nat) (p : Premise) : Prop :=
  ∀ c ∈ p.relationCalls, read? k c.1 = none

theorem separated {l : LanguageDef} {p : Premise}
    (used : p ∈ l.rewrites.flatMap (·.premises) ++ l.equations.flatMap (·.premises)) :
    avoids (width l) p := fun _ h =>
  reserved (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p, used, List.mem_map_of_mem h⟩))

variable (k : Nat)

def lower : Premise → Premise
  | .freshness c => .relationQuery (key k c.varName) [c.term]
  | .forAll xs x p => .forAll xs x (lower p)
  | other => other

def rule (r : RewriteRule) : RewriteRule := {r with premises := r.premises.map (lower k)}
def law (e : Equation) : Equation := {e with premises := e.premises.map (lower k)}
def language (l : LanguageDef) : LanguageDef :=
  {l with «rewrites» := l.rewrites.map (rule k), equations := l.equations.map (law k)}

theorem free (p : Premise) : guardFree (lower k p) = true := by
  induction p <;> simp only [lower, guardFree, *]

theorem no_primitive (l : LanguageDef) : noPrimitive (language k l) := by
  simp [noPrimitive, language, rule, law, free]

theorem under_quantifiers (d : Nat) (p : Premise) :
    quantifiedBody? d (lower k p) = (quantifiedBody? d p).map (lower k) := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih =>
    cases p <;> first | rfl | exact ih _

theorem operand (r : RewriteRule) (s : RulePatternSite) :
    sitePattern? (rule k r) s = sitePattern? r s := by
  cases s with
  | left | right => rfl
  | premise i d a =>
    simp only [sitePattern?, rule, List.getElem?_map]
    cases r.premises[i]? with
    | none => rfl
    | some p =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, under_quantifiers]
      cases quantifiedBody? d p with
      | none => rfl
      | some q => cases q <;> cases a <;> rfl

theorem depth (r : RewriteRule) (s : RulePatternSite) :
    siteBinderDepth? (rule k r) s = siteBinderDepth? r s := by
  cases s with
  | left | right => rfl
  | premise i d a =>
    simp only [siteBinderDepth?, rule, List.getElem?_map]
    cases r.premises[i]? with
    | none => rfl
    | some p =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, under_quantifiers]
      cases quantifiedBody? d p with
      | none => rfl
      | some q => cases q <;> cases a <;> rfl

theorem declaration (r : RewriteRule) (b : RuleBindingSpec) :
    admittedFor (rule k r) b = admittedFor r b := by
  simp only [admittedFor, occurrenceDeclared, occurrenceDepthAtSite?, operand, depth]
  rfl

theorem arguments (r : RewriteRule) (b : RuleBindingSpec) (x : String)
    (s : RulePatternSite) (path : List Nat) :
    arguments? (rule k r) b x s path = arguments? r b x s path := by
  simp only [arguments?, occurrenceDeclared, operand]
  rfl

theorem erased (p : Premise) :
    (lower k p).eraseBinderMetadata = lower k p.eraseBinderMetadata := by
  induction p <;> simp only [lower, Premise.eraseBinderMetadata, List.map_cons, List.map_nil, *]

open LanguageDef (premisePatterns premiseLocallyScoped premiseStepTypeExprs
  premiseFvarNames premiseProducedFvarNames premiseForAllParams)

private theorem patterns (p : Premise) : premisePatterns (lower k p) = premisePatterns p := by
  induction p <;> first | rfl | assumption

private theorem scopes (p : Premise) : premiseLocallyScoped (lower k p) = premiseLocallyScoped p := by
  induction p <;> simp [lower,premiseLocallyScoped, *]

private theorem types (p : Premise) : premiseStepTypeExprs (lower k p) = premiseStepTypeExprs p := by
  induction p <;> first | rfl | assumption

private theorem names (xs : List String) (p : Premise) :
    premiseFvarNames xs (lower k p) = premiseFvarNames xs p := by
  induction p generalizing xs <;> simp [lower,premiseFvarNames, *]

private theorem parameters (p : Premise) :
    premiseForAllParams (lower k p) = premiseForAllParams p := by
  induction p <;> simp [lower,premiseForAllParams, *]

private theorem produced (p : Premise) :
    premiseProducedFvarNames [] p ⊆ premiseProducedFvarNames [] (lower k p) := by
  cases p <;> first | exact List.Subset.refl _ | exact List.nil_subset _

private theorem valid_patterns {ctx : String} {labels : List String}
    {types' : List (String × TypeExpr)} {ps : List Premise} {lhs rhs : Pattern}
    (h : LanguageDef.validateRulePatterns ctx labels types' ps lhs rhs = []) :
    LanguageDef.validateRulePatterns ctx labels types' (ps.map (lower k)) lhs rhs = [] := by
  have extra : ps.flatMap (premiseProducedFvarNames []) ⊆
      (ps.map (lower k)).flatMap (premiseProducedFvarNames []) := by
    intro x h
    obtain ⟨p, member, used⟩ := List.mem_flatMap.mp h
    exact List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem member,produced k p used⟩
  have supplied := @LanguageDef.right_supplied _ _ _ _ _ _ h
  simp only [LanguageDef.validateRulePatterns, List.append_eq_nil_iff] at h ⊢
  refine ⟨?_,List.flatMap_eq_nil_iff.mpr ?_⟩
  · simpa only [List.flatMap_map, List.all_map, Function.comp_def, patterns,
      names, parameters, scopes] using h.1
  · intro x member
    have old := supplied (List.mem_eraseDups.mp member)
    rw [List.contains_iff_mem.mpr (List.mem_append.mpr
      ((List.mem_append.mp old).imp id (fun e => extra e)))]
    rfl

private theorem valid_rewrite {l : LanguageDef} {r : RewriteRule}
    (h : l.validateRewrite r = []) : (language k l).validateRewrite (rule k r) = [] := by
  simp only [LanguageDef.validateRewrite,List.append_eq_nil_iff] at h ⊢
  refine ⟨?_, valid_patterns k h.2⟩
  simpa only [language,rule,List.flatMap_map,Function.comp_def,patterns,types,LanguageDef.typeNames] using h.1

private theorem valid_equation {l : LanguageDef} {e : Equation}
    (h : l.validateEquation e = []) : (language k l).validateEquation (law k e) = [] := by
  simp only [LanguageDef.validateEquation,List.append_eq_nil_iff] at h ⊢
  refine ⟨?_, valid_patterns k h.2⟩
  simpa only [language,law,List.flatMap_map,Function.comp_def,patterns,types,LanguageDef.typeNames] using h.1

theorem valid {l : LanguageDef} (h : l.validate = []) : (language k l).validate = [] := by
  simp only [LanguageDef.validate,List.append_eq_nil_iff] at h ⊢
  refine ⟨⟨?_,List.flatMap_eq_nil_iff.mpr ?_⟩,List.flatMap_eq_nil_iff.mpr ?_⟩
  · have untouched : (language k l).validateTerm = l.validateTerm := rfl
    rw [untouched]
    simpa only [language,LanguageDef.typeNames,List.map_map,Function.comp_def,rule,law] using h.1.1
  · intro e member
    obtain ⟨x, hit, rfl⟩ := List.mem_map.mp member
    exact valid_equation k (List.flatMap_eq_nil_iff.mp h.1.2 x hit)
  · intro r member
    obtain ⟨x, hit, rfl⟩ := List.mem_map.mp member
    exact valid_rewrite k (List.flatMap_eq_nil_iff.mp h.2 x hit)

theorem core_rule {l : LanguageDef} {r : RewriteRule} (h : coreRule l r) :
    coreRule (language k l) (rule k r) := by
  cases b : r.bindings with
  | none => simp [coreRule,b] at h
  | some spec =>
    simp only [coreRule,b,Bool.and_eq_true,decide_eq_true_eq] at h
    unfold coreRule
    rw [show (rule k r).bindings = some spec from b]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    rw [declaration]
    refine ⟨h.1, ?_⟩
    change (r.premises.map (lower k)).map Premise.eraseBinderMetadata = r.premises.map (lower k)
    rw [List.map_map]
    simpa only [List.map_map,Function.comp_def,erased] using congrArg (List.map (lower k)) h.2


/-- Recover a presentation for naming or occurrence lookup. No authored
relation is decoded as a test because its name is shorter than the
private namespace reserved for this particular presentation. -/
def presentPremise : Premise → Premise
  | .relationQuery label [t] =>
    match read? k label with
    | some name => .freshness ⟨name,t⟩
    | none => .relationQuery label [t]
  | .forAll xs x p => .forAll xs x (presentPremise p)
  | other => other

def presentRule (r : RewriteRule) : RewriteRule :=
  {r with premises := r.premises.map (presentPremise k)}

def presentLaw (e : Equation) : Equation :=
  {e with premises := e.premises.map (presentPremise k)}

def presentation (l : LanguageDef) : LanguageDef :=
  {l with «rewrites» := l.rewrites.map (presentRule k), equations := l.equations.map (presentLaw k)}

theorem restored (p : Premise) (safe : avoids k p) : presentPremise k (lower k p) = p := by
  induction p with
  | freshness c => simp [lower,presentPremise,read_key]
  | relationQuery label args =>
    have plain : read? k label = none := safe (label,args.length) List.mem_cons_self
    rcases args with _ | ⟨_,_ | _⟩ <;> simp [lower,presentPremise,plain]
  | forAll xs x body ih => exact congrArg (Premise.forAll xs x) (ih safe)
  | _ => rfl

theorem restored_rule (r : RewriteRule) (safe : ∀ p ∈ r.premises, avoids k p) :
    presentRule k (rule k r) = r := by
  have ps : r.premises.map (presentPremise k ∘ lower k) = r.premises :=
    List.map_eq_self_iff.mpr (fun p hp => restored k p (safe p hp))
  simp only [presentRule,rule,List.map_map,ps]

theorem restored_law (e : Equation) (safe : ∀ p ∈ e.premises, avoids k p) :
    presentLaw k (law k e) = e := by
  have ps : e.premises.map (presentPremise k ∘ lower k) = e.premises :=
    List.map_eq_self_iff.mpr (fun p hp => restored k p (safe p hp))
  simp only [presentLaw,law,List.map_map,ps]

theorem readback (l : LanguageDef) :
    presentation (width l) (language (width l) l) = l := by
  have rs : l.rewrites.map (presentRule (width l) ∘ rule (width l)) = l.rewrites :=
    List.map_eq_self_iff.mpr (fun r hr => restored_rule _ r (fun _ hp =>
      separated (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,hr,hp⟩))))
  have es : l.equations.map (presentLaw (width l) ∘ law (width l)) = l.equations :=
    List.map_eq_self_iff.mpr (fun e he => restored_law _ e (fun _ hp =>
      separated (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,he,hp⟩))))
  simp only [presentation,language,List.map_map,rs,es]

theorem canonical (r : RewriteRule) :
    CaptureBindingSpec.canonicalDeclaration (rule k r) = CaptureBindingSpec.canonicalDeclaration r := by
  simp only [CaptureBindingSpec.canonicalDeclaration,CaptureBindingSpec.isCaptureConvention,arguments]
  rfl

#print axioms readback
#print axioms canonical
#print axioms no_primitive
#print axioms declaration
#print axioms valid

end Mettapedia.OSLF.MeTTaIL.OrderedQueries
