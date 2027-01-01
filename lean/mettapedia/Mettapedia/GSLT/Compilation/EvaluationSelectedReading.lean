module

public import Mettapedia.GSLT.Compilation.EvaluationContractionSelection
public import Mettapedia.GSLT.Compilation.Uniform.DirectLeftMatching
public import Mettapedia.OSLF.MeTTaIL.LinearReading
public import Mettapedia.OSLF.MeTTaIL.RootQueries
import all Mettapedia.GSLT.Compilation.Uniform.DirectLeftMatching
import all Mettapedia.GSLT.Compilation.EvaluationControlSelection

/-!
# Agreement at a selected constructor

Only the rules that could match this constructor need an agreement
argument. Direct left spines include permutations at a declared binding
site. They recover the metaterm itself. With no repeated formal, the
comparison operation is immaterial. A canonical subject also suffices.

On the right, a capture must be supplied by the left pattern. Other
declared occurrences use static arguments. These conditions concern
the source syntax and survive inference of the variables' sorts.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.Administration.Selected

open Mettapedia.OSLF.MeTTaIL
open Syntax Match ReferenceStep CaptureBindingSpec
open RuleBinding (arguments? dependencies? arguments?_length implicitCapture)
open Uniform.DirectLeftMatching (admits directAt)
open private read_direct from Mettapedia.GSLT.Compilation.Uniform.DirectLeftMatching
open private possible_of_match from Mettapedia.GSLT.Compilation.EvaluationControlSelection

private theorem explicit {r : RewriteRule} {b : RuleBindingSpec} {o : SpineOccurrence}
    (h : directAt r b o) : implicitCapture r b o.occurrence.name = false := by
  cases a : arguments? r b o.occurrence.name .left o.occurrence.path with
  | none => simp [directAt,a] at h
  | some xs =>
    obtain ⟨ds,dep,_⟩ := arguments?_length a
    have occurs : b.dependencies.any (fun v => v.1 == o.occurrence.name) := by
      by_contra absent
      have empty := List.filter_eq_nil_iff.mpr (List.any_eq_false.mp (Bool.eq_false_iff.mpr absent))
      simp [dependencies?,empty] at dep
    simp [implicitCapture,occurs]

theorem direct {r : RewriteRule} (h : admits r) (s : Pattern) (i : Inputs) :
    i.matchLeft r s = matchPatternReading i.equality identityReading [] 0 r.left s := by
  cases declared : r.bindings with
  | none => exact Fixed.at_capture (by simpa [admits,declared] using h) _ _
  | some b =>
    simp only [admits,declared,List.all_eq_true] at h
    apply matchPatternReading_congr _ (leftCapture r) .left
    intro o here value
    have x := h o here
    cases i <;>
      simp only [Inputs.leftValue,declared,explicit x,Bool.false_eq_true,↓reduceIte,
        ruleReading,identityReading,read_direct x value]

def static (r : RewriteRule) (b : RuleBindingSpec) : Bool :=
  if readsByCapture r then MatchedOccurrences.supports r.left r.right
  else (r.right.freeFvarNames.all (fun x => b.dependencies.any (fun d => d.1 == x))) &&
    !(b.occurrences.any fun u =>
      u.site == .right && u.arguments.any fun p => !p.freeFvarNames.isEmpty)

def eligible (r : RewriteRule) : Bool :=
  r.premises.isEmpty && admits r && r.bindings.all (static r)

theorem eligible_fields (r : RewriteRule) : eligible (operationalRow r) = eligible r := by
  rfl

theorem matched {r : RewriteRule} {s : Pattern} (h : admits r)
    (test : s.hasCanonicalBinderMetadata ∨ r.left.freeFvarNames.Nodup) (i : Inputs) :
    i.matchLeft r s = matchRule r s := by
  rw [←Inputs.left_literal,direct h,direct h]
  cases i with
  | literal => rfl
  | schematic =>
    rcases test with clean | linear
    · exact (Canonical.matching Canonical.identity [] 0 r.left s clean).agree
    · exact (LinearReading.term Frame.agrees (· == ·) identityReading [] 0 r.left s linear).agree

theorem value {r : RewriteRule} {bs : Bindings} {s : Pattern}
    (h : eligible r) (hit : bs ∈ matchRule r s) (i : Inputs) :
    ruleReduct? r bs i = ruleReduct? r bs := by
  cases i with
  | literal => rfl
  | schematic =>
    obtain ⟨⟨quiet,ok⟩,ready⟩ := (by simpa only [eligible,Bool.and_eq_true,List.isEmpty_iff] using h :
      (r.premises = [] ∧ _) ∧ _)
    apply Eq.symm
    apply Fixed.reduct
    · intro x
      simp [captureSites, captureSitesOf, Inputs.sites, Inputs.sitesOf, dependencySites, quiet]
    intro b entered
    rw [entered,Option.all_some] at ready
    cases capture : readsByCapture r with
    | true =>
      simp only [static,capture,↓reduceIte] at ready
      refine ⟨by simp [computedResult,capture],fun _ => ?_⟩
      rw [Uniform.DirectLeftMatching.matchRule_eq_matchPattern ok] at hit
      exact MatchedOccurrences.match_covers_right quiet hit ready
    | false =>
      simp only [static,capture,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,
        Bool.not_eq_true',List.all_eq_true] at ready
      refine ⟨?_,fun read => by contradiction⟩
      have no : r.right.freeFvarNames.any (implicitCapture r b) = false := by
        apply List.any_eq_false.mpr
        intro x inside
        simp [implicitCapture,ready.1 x inside]
      simp [computedResult,capture,no,ready.2]

/-- A direct pattern can be compared on arbitrary inputs when it has
no repeated name. Canonical subjects admit a larger class. -/
def accepts (canonical : Bool) (r : RewriteRule) : Bool :=
  eligible r && (canonical || decide r.left.freeFvarNames.Nodup)

def check (n : Layout) (guest : LanguageDef.Source) (sort head : String) (canonical := false) : Bool :=
  (guestRows guest head).all fun p =>
    accepts canonical p.1 && accepts canonical (liftRow n sort p)

theorem local_reading {env : Engine.RelationEnv} {l : LanguageDef.Source} {s : Pattern} {canonical : Bool}
    (clean : canonical → s.hasCanonicalBinderMetadata)
    (where_ : ∀ r ∈ l.rewrites, ∀ i : Inputs, ∀ bs ∈ i.matchLeft r s, accepts canonical r) :
    LocalReading env l s := by
  intro r here i j initial final ws hit ps
  have ok := where_ r here i initial hit
  simp only [accepts,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  have q := ok.1
  simp only [eligible,Bool.and_eq_true,List.isEmpty_iff] at q
  have empty := q.1.1
  rw [empty] at ps
  cases ps
  have same := matched q.1.2 (ok.2.imp_left clean)
  rw [same] at hit
  exact ⟨by rwa [same],by rw [empty]; exact .nil _,(value ok.1 hit i).trans (value ok.1 hit j).symm⟩

theorem guest {n : Layout} {l : LanguageDef.Source} {sort head : String} {canonical : Bool}
    (ok : check n l sort head canonical)
    (env : Engine.RelationEnv) (xs : List Pattern)
    (clean : canonical → (Pattern.apply head xs).hasCanonicalBinderMetadata) :
    LocalReading env l (.apply head xs) := by
  apply local_reading clean
  intro r here i bs hit
  obtain ⟨j,atRule⟩ := List.getElem?_of_mem here
  have inside : (r,j) ∈ guestRows l head :=
    List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr atRule, possible_of_match hit⟩
  exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok (r,j) inside)).1

theorem target {n : Layout} {l image : LanguageDef.Source} {sort head : String} {canonical : Bool}
    {test : RewriteRule → Nat → Bool} (table : checkedTable n l image sort head test)
    (ok : check n l sort head canonical)
    (env : Engine.RelationEnv) (xs : List Pattern) (k : Pattern)
    (clean : canonical → (Pattern.apply (n.reduce sort) [.apply head xs,k]).hasCanonicalBinderMetadata) :
    LocalReading env image (.apply (n.reduce sort) [.apply head xs,k]) := by
  apply local_reading clean
  intro r here i bs hit
  have shape := (ControlShape.first (n.reduce sort) head).admits_of_reading r xs k (i := i) hit
  have selected : r ∈ targetRows image n sort head := List.mem_filter.mpr ⟨here,shape⟩
  have inside := List.mem_map_of_mem (f := operationalRow) selected
  rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp table).2] at inside
  obtain ⟨p,h,same⟩ := List.mem_map.mp inside
  change accepts canonical (operationalRow r)
  rw [←same]
  exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok p h)).2

/-- Agreement uses the selected records of the source and the actual
ordered table. No unrelated head needs a scope or linearity condition. -/
theorem contracts {n : Layout} {l image : LanguageDef.Source} {sort head : String} {canonical : Bool}
    {test : RewriteRule → Nat → Bool} (table : checkedTable n l image sort head test)
    (law : ∀ r i, test r i = true → r.premises = [] ∧ ∀ s k out,
      Fires (contractionRule n r i sort (n.wrapperName r)) (.apply (n.reduce sort) [s,k]) out ↔
      ∃ t, Fires r s t ∧ out = .apply (n.eval sort) [t,k])
    (ok : check n l sort head canonical)
    (dst src : Engine.RelationEnv) (xs : List Pattern) (k out : Pattern)
    (clean : canonical → (Pattern.apply head xs).hasCanonicalBinderMetadata)
    (wrapper : canonical → (Pattern.apply (n.reduce sort) [.apply head xs,k]).hasCanonicalBinderMetadata) :
    Step dst image (.apply (n.reduce sort) [.apply head xs,k]) out ↔
      ∃ t, Step src l (.apply head xs) t ∧ out = .apply (n.eval sort) [t,k] := by
  have align : Fixed.Step dst image (.apply (n.reduce sort) [.apply head xs,k]) out ↔
      Step dst image (.apply (n.reduce sort) [.apply head xs,k]) out :=
    exists_congr fun _ => (target table ok dst xs k wrapper).iff
  rw [←align,checkedTable_step_iff table law]
  exact exists_congr fun _ => and_congr_left' <| exists_congr fun _ => (guest ok src xs clean).iff

#print axioms contracts

#print axioms direct
#print axioms value

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.Administration.Selected
