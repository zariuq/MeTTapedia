module

public import Mettapedia.OSLF.MeTTaIL.FixedInputAgreement
public import Mettapedia.OSLF.MeTTaIL.MatchSpec

/-!
# Coverage of the variables of a successful match

A match gives a value for every occurrence in its pattern. A rest
occurrence receives a closed collection of its own kind, even when
the other side is open. Merging preserves both facts. Thus a syntactic
test on the two sides suffices for reading a premise-free declaration
by capture, including declarations with nonempty remainders.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep

open Syntax Match MatchSpec CaptureBindingSpec

namespace MatchedOccurrences

def Supplied (bs : Bindings) (name : String) (rest : Option CollType) : Prop :=
  ∃ t, bs.find? (·.1 == name) = some (name,t) ∧
    ∀ k, rest = some k → ∃ xs, t = .collection k xs none

def Covers (bs : Bindings) (os : List SpineOccurrence) : Prop :=
  ∀ o ∈ os, Supplied bs o.occurrence.name o.restKind

variable {bs xs ys : Bindings}

theorem Supplied.left {x k} (h : Supplied xs x k) (m : mergeBindings xs ys = some bs) :
    Supplied bs x k := by
  obtain ⟨t, found, spliced⟩ := h
  exact ⟨t, mergeBindings_subsumed_left m found, spliced⟩

theorem Supplied.right {x k} (h : Supplied ys x k) (m : mergeBindings xs ys = some bs) :
    Supplied bs x k := by
  obtain ⟨t, found, spliced⟩ := h
  exact ⟨t, mergeBindings_subsumed_right m found, spliced⟩

theorem Covers.merge {ps qs} (a : Covers xs ps) (b : Covers ys qs)
    (m : mergeBindings xs ys = some bs) : Covers bs (ps ++ qs) := by
  intro o member
  exact (List.mem_append.mp member).elim (fun h => (a o h).left m) (fun h => (b o h).right m)

private theorem rest (x : String) (k : CollType) (ts : List Pattern) :
    Supplied [(x,.collection k ts none)] x (some k) := by
  refine ⟨.collection k ts none, by simp, ?_⟩
  intro j eq
  cases eq
  exact ⟨ts, rfl⟩

theorem match_covers {p v} (h : MatchRel p v bs) (cap : String → Nat)
    (site : RulePatternSite) (path : List Nat) (d : Nat) :
    Covers bs (spineOccurrences cap site path d p) := by
  induction h using MatchRel.rec
      (motive_2 := fun ps _ b _ =>
        ∀ path d i, Covers b (spineOccurrencesList cap site path d i ps))
      (motive_3 := fun ps r k _ b _ =>
        (∀ path d i, Covers b (spineOccurrencesList cap site path d i ps)) ∧
        ∀ x, r = some x → Supplied b x (some k))
      generalizing path d with
  | @fvar x t =>
    intro o member
    simp only [spineOccurrences, List.mem_singleton] at member
    subst o
    exact ⟨t, by simp, by simp⟩
  | bvar => simp [Covers, spineOccurrences]
  | apply _ _ ih => simpa only [spineOccurrences] using ih path d 0
  | lambda _ ih | multiLambda _ ih => rw [spineOccurrences]; apply ih
  | collection _ _ ih =>
    rw [spineOccurrences]
    intro o member
    rcases List.mem_append.mp member with occ | occ
    · exact ih.1 path d 0 o occ
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp occ
      exact ih.2 x (by simpa using hx)
  | vector _ ih => simpa [spineOccurrences] using ih path d 0
  | vectorRest _ m ih =>
    rw [spineOccurrences]
    apply (ih path d 0).merge _ m
    intro o member
    simp at member
    subst o
    exact rest _ _ _
  | subst _ _ m first second =>
    rw [spineOccurrences]
    exact (first _ _).merge (second _ _) m
  | nil => simp [Covers, spineOccurrencesList]
  | cons _ _ m first tail path d i =>
    rw [spineOccurrencesList]
    exact (first _ _).merge (tail _ _ _) m
  | nilNoRest => simp [Covers, spineOccurrencesList]
  | nilRest =>
    refine ⟨by simp [Covers, spineOccurrencesList], ?_⟩
    intro x h
    cases h
    exact rest _ _ _
  | _ =>
    rename_i m first tail
    refine ⟨?_, fun x r => (tail.2 x r).right m⟩
    intro path d i
    rw [spineOccurrencesList]
    exact (first _ _).merge (tail.1 _ _ _) m

/-- The order and multiplicity of the *uses* need not match the pattern.
An occurrence used as a rest requires a rest of the same kind. -/
def supports (lhs rhs : Pattern) : Bool :=
  let cap := fun x => (captureDepth x 0 (.apply "" [lhs])).getD 0
  let keys := (spineOccurrences cap .left [] 0 lhs).map
    fun o => (o.occurrence.name, o.restKind)
  (spineOccurrences cap .right [] 0 rhs).all fun o =>
    keys.contains (o.occurrence.name, o.restKind)

theorem match_covers_right {r : RewriteRule} {s : Pattern} (empty : r.premises = [])
    (hit : bs ∈ matchPattern r.left s) (enough : supports r.left r.right = true) :
    CoverRight r bs := by
  let cap := fun x => (captureDepth x 0 (.apply "" [r.left])).getD 0
  have cap_eq : captureOf r = cap := by
    funext x
    simp [captureOf, captureSites, captureSitesOf, empty, cap]
  intro o member
  rw [cap_eq] at member
  have known := List.all_eq_true.mp enough o member
  obtain ⟨prior, present, key⟩ := List.mem_map.mp (List.contains_iff_mem.mp known)
  obtain ⟨name, kind⟩ := Prod.mk.inj key
  obtain ⟨value, found, spliced⟩ := match_covers (matchPattern_sound hit) cap .left [] 0 prior present
  refine ⟨value, ?_, ?_⟩
  · simp [Bindings.lookup, ← name, found]
  · simpa only [← kind] using spliced

/-- A match supplies all the variables used in the contractum. Thus
an explicit spine declaration satisfying the capture discipline
produces the same value as scoped substitution for this match. -/
theorem schematic_reduct {r : RewriteRule} {s : Pattern} (empty : r.premises = [])
    (hit : bs ∈ matchPattern r.left s) (enough : supports r.left r.right = true)
    (reads : readsByCapture r = true) :
    ruleReduct? r bs .schematic = some (applyBindingsScoped (captureSites r) bs 0 r.right) := by
  have same : Fixed.SameDepths (captureSites r) (Inputs.schematic.sites r) := by
    intro x
    simp [captureSites, captureSitesOf, Inputs.sites, Inputs.sitesOf, dependencySites, empty]
  rw [← Fixed.reduct same (fun _ _ => ⟨by simp [computedResult,reads],
    fun _ => match_covers_right empty hit enough⟩)]
  exact ruleReduct?_of_readsByCapture reads bs

example : supports (.collection .hashBag [] (some "r"))
    (.collection .hashBag [.apply "head" []] (some "r")) = true := by decide
example : supports (.fvar "r") (.collection .hashBag [] (some "r")) = false := by decide
example : supports (.collection .hashBag [] (some "r"))
    (.collection .hashSet [] (some "r")) = false := by decide

/-- A class of declarations for which a successful witness itself
gives the agreement of the fixed-input matcher. This includes rules
that move open terms, provided their declared spines are retained. -/
def Direct (l : LanguageDef.Source) : Prop :=
  ∀ r ∈ l.rewrites, r.premises = [] ∧
    ((r.bindings = none ∧ keepsCaptures r.left r.left = true) ∨ (leftByCapture r = true ∧ supports r.left r.right = true ∧
      ∀ spec, r.bindings = some spec → computedResult r spec = false))

theorem direct_aligned {l : LanguageDef.Source} {env : Engine.RelationEnv} {s t : Pattern}
    {w : Witness} {input : Inputs} (direct : Direct l)
    (clean : s.hasCanonicalBinderMetadata) (ok : input.StepValid env l s w t) : Fixed.Aligned l w := by
  cases ok with
  | @rule _ _ i r initial final ws found matched ps out =>
    obtain ⟨empty,decl⟩ := direct r (List.mem_of_getElem? found)
    rw [empty] at ps
    cases ps
    have simple : Fixed.Simple r := decl.imp_right And.left
    have raw : initial ∈ matchRule r s := by
      cases input with
      | literal => exact matched
      | schematic => rw [← Fixed.left simple clean]; exact matched
    apply Fixed.Aligned.rule found
    · cases h : r.bindings <;> simp [Address.start, h, empty]
    · exact simple
    · intro x
      simp [captureSites, captureSitesOf, Inputs.sites, Inputs.sitesOf, dependencySites, empty]
    · rw [empty]
      exact .nil
    · intro spec has
      rcases decl with ⟨none,_⟩ | ⟨plain, support, static⟩
      · rw [none] at has
        cases has
      · refine ⟨static _ has,fun _ => ?_⟩
        rw [matchRule_eq_matchPattern plain] at raw
        exact match_covers_right empty raw support

theorem direct_iff {l : LanguageDef.Source} (env : Engine.RelationEnv) {s t : Pattern}
    (direct : Direct l) (clean : s.hasCanonicalBinderMetadata) : Fixed.Step env l s t ↔ Step env l s t := by
  constructor
  · rintro ⟨w,ok⟩
    exact ⟨w,(Fixed.valid_iff env (direct_aligned direct clean ok) clean).mp ok⟩
  · rintro ⟨w,ok⟩
    exact ⟨w,(Fixed.valid_iff env (direct_aligned direct clean ok) clean).mpr ok⟩

#print axioms direct_iff

#print axioms match_covers
#print axioms schematic_reduct

end MatchedOccurrences

end Mettapedia.OSLF.MeTTaIL.ReferenceStep
