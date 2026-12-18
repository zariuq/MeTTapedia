module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementTransport

/-!
# One interpretation for all occurrences of an authored operation

Every arity-well-formed pattern, premise, binding specification, and rule
agrees between the operator-template action `term r.action` / `r.clause`
and the `DerivedSigMor` specification `specPattern` / `specPremise` /
`specBindingSpec` / `specRewriteRule`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations

open Mettapedia.OSLF.MeTTaIL Syntax
open LanguageDef.ModuleSource
open LanguageDef.ModuleSource.SignatureInterpretation
open LanguageDef.ModuleSource.InterpretationAgreement
open Control.OperatorTemplates (term args)

namespace Image

variable {old new : GrammarRule} (r : Image old new)

private theorem allAppliesList_mem (x : Pattern) :
    ∀ (xs : List Pattern), x ∈ xs → ∀ {p}, p ∈ allApplies x → p ∈ allAppliesList xs
  | [], h, _, _ => nomatch h
  | y :: ys, h, _, hp => by
      simp only [allAppliesList, List.mem_append]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact Or.inl hp
      · exact Or.inr (allAppliesList_mem x ys hmem hp)

theorem written {declared : List (String × Nat)} (p : Pattern)
    (hOld : (old.label, old.params.length) ∈ declared)
    (ok : ArityWellFormed declared p) :
    term r.action p = r.sourceTerm p := by
  induction p using Pattern.inductionOn with
  | hbvar | hfvar => simp only [sourceTerm, term, specPattern]
  | hlambda _ _ ih | hmultiLambda _ _ _ ih =>
    rw [term, ih (by simpa [ArityWellFormed, allApplies] using ok), sourceTerm, specPattern]
  | hsubst body repl left right =>
    have hL : ArityWellFormed declared body := fun c a e hm hd => ok c a e (by simp [allApplies, hm]) hd
    have hR : ArityWellFormed declared repl := fun c a e hm hd => ok c a e (by simp [allApplies, hm]) hd
    rw [term, left hL, right hR, sourceTerm, specPattern]
  | happly c xs ih =>
    refine r.node (fun eq => ok c xs.length old.params.length (by simp [allApplies]) (eq ▸ hOld))
      (List.map_congr_left fun x h => ih x h fun d a e hm hd =>
        ok d a e (by simp [allApplies, allAppliesList_mem x xs h hm]) hd)
  | hcollection k xs rest ih =>
    rw [term, args, List.map_congr_left fun x h => ih x h fun d a e hm hd =>
      ok d a e (by simp [allApplies, allAppliesList_mem x xs h hm]) hd, sourceTerm, specPattern]

theorem fields {declared : List (String × Nat)} (xs : List Pattern)
    (hOld : (old.label, old.params.length) ∈ declared)
    (ok : ∀ x ∈ xs, ArityWellFormed declared x) :
    xs.map (term r.action) = xs.map r.sourceTerm :=
  List.map_congr_left fun x h => r.written x hOld (ok x h)

def premise : Premise → Premise
  | .freshness c => .freshness {c with term := term r.action c.term}
  | .congruence a b => .congruence (term r.action a) (term r.action b)
  | .scopedStep p => .scopedStep {p with source := term r.action p.source, target := term r.action p.target}
  | .relationQuery label xs => .relationQuery label (xs.map (term r.action))
  | .forAll i x p => .forAll i x (premise p)

theorem premise_eq {declared : List (String × Nat)} (p : Premise)
    (hOld : (old.label, old.params.length) ∈ declared)
    (ok : PremiseArityWF declared p) :
    r.premise p = specPremise r p := by
  induction p with
  | freshness c => rw [premise, specPremise, r.written _ hOld ok]
  | congruence | scopedStep =>
    rw [premise, specPremise, r.written _ hOld ok.1, r.written _ hOld ok.2]
  | relationQuery => rw [premise, specPremise, r.fields _ hOld ok]
  | forAll _ _ _ ih => rw [premise, specPremise, ih ok]

def relocateOcc (f : Pattern → Pattern) (before after : RewriteRule)
    (o : MetavariableOccurrence) : Option MetavariableOccurrence := do
  let x ← RuleBinding.sitePattern? before o.site
  guard (RuleBinding.occurrenceAt? x o.path = some o.name)
  let y ← RuleBinding.sitePattern? after o.site
  let path ← SourceInterpretation.movePathWith
    (fun op i => if op = old.label then r.childPath i else some [i]) x o.path
  guard (RuleBinding.occurrenceAt? y path = some o.name)
  let level ← RuleBinding.occurrenceDepthAtSite? before o.site o.path
  guard (RuleBinding.occurrenceDepthAtSite? after o.site path = some level)
  return { o with path, arguments := o.arguments.map f }

def moveBindingSpec (f : Pattern → Pattern) (before after : RewriteRule)
    (b : RuleBindingSpec) : Option RuleBindingSpec :=
  (b.occurrences.mapM (r.relocateOcc f before after)).map fun os =>
    { b with occurrences := os }

theorem sites {declared : List (String × Nat)} (a b : RewriteRule) (spec : RuleBindingSpec)
    (hOld : (old.label, old.params.length) ∈ declared)
    (hOcc : ∀ o ∈ spec.occurrences, ∀ x ∈ o.arguments, ArityWellFormed declared x) :
    r.moveBindingSpec (term r.action) a b spec = specBindingSpec r a b spec := by
  have go : ∀ (xs : List MetavariableOccurrence),
      (∀ o ∈ xs, ∀ x ∈ o.arguments, ArityWellFormed declared x) →
      xs.mapM (r.relocateOcc (term r.action) a b) = xs.mapM (r.relocateOcc (specPattern r) a b) := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons o os ih =>
        intro hxs
        have hHead : r.relocateOcc (term r.action) a b o = r.relocateOcc (specPattern r) a b o := by
          unfold relocateOcc
          rw [r.fields o.arguments hOld (hxs o List.mem_cons_self)]
        rw [List.mapM_cons, List.mapM_cons, hHead, ih fun o' ho' => hxs o' (List.mem_cons_of_mem _ ho')]
  exact congrArg (Option.map fun os => { spec with occurrences := os }) (go spec.occurrences hOcc)

def clause (before : RewriteRule) : RewriteRule :=
  let next := {before with
    premises := before.premises.map r.premise
    left := term r.action before.left
    right := term r.action before.right}
  { next with bindings := before.bindings.bind (r.moveBindingSpec (term r.action) before next) }

theorem clause_eq {declared : List (String × Nat)} (t t' : RewriteRule)
    (hOld : (old.label, old.params.length) ∈ declared)
    (ok : RuleArityWF declared t)
    (hSpec : specRewriteRule r t = some t') :
    r.clause t = t' ∧ t'.bindings.isSome = t.bindings.isSome := by
  have ps : t.premises.map r.premise = t.premises.map (specPremise r) :=
    List.map_congr_left fun p mem => r.premise_eq p hOld (ok.1 p mem)
  have hL := r.written t.left hOld ok.2.1
  have hR := r.written t.right hOld ok.2.2.1
  unfold specRewriteRule at hSpec
  unfold clause
  simp only [ps, hL, hR] at hSpec ⊢
  cases hb : t.bindings with
  | none =>
      simp only [hb] at hSpec
      cases hSpec
      exact ⟨rfl, rfl⟩
  | some spec =>
      simp only [hb] at hSpec
      simp only [Option.bind_some, r.sites t _ spec hOld (ok.2.2.2 spec hb)]
      cases hBS : specBindingSpec r t _ spec with
      | none => simp [hBS] at hSpec
      | some b' =>
          simp only [hBS, Option.map_some, Option.some.injEq] at hSpec
          subst hSpec
          exact ⟨rfl, rfl⟩

end Image

#print axioms Image.written
#print axioms Image.clause_eq

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations
