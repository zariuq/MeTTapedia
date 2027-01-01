module

public import Mettapedia.OSLF.MeTTaIL.LinearReading
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepAgreement

/-!
# Congruence on a captured subterm

In a linear context rule the selected variable is already supplied by
the match. Its reply is a new binding at the same depth. Thus even a
step underneath a binder, with an open result and arbitrary display
names, has the same witness in the fixed and schematic readings.
An unknown request or a reply used at a different binding site
requires the general scoped judgment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep.LinearCongruence

open Syntax Match Substitution MatchedOccurrences

def leaf (r : RewriteRule) : Bool :=
  match r.bindings with
  | none => true
  | some spec => supports r.left r.right && !computedResult r spec

def place (r : RewriteRule) (x y : String) : Bool :=
  r.bindings.isNone && r.left.freeFvarNames.contains x && !r.left.freeFvarNames.contains y &&
  (captureDepth x 0 r.left).isSome && (captureDepth y 0 r.left).isNone

def accepts (r : RewriteRule) : Bool :=
  decide r.left.freeFvarNames.Nodup &&
    match r.premises with
    | [] => leaf r
    | [.congruence (.fvar x) (.fvar y)] => place r x y
    | _ => false

def checked (l : LanguageDef.Source) : Bool := l.rewrites.all accepts

variable {r : RewriteRule} {x y : String} {s : Pattern} {bs : Bindings}

abbrev subterm (x y : String) := Premise.congruence (.fvar x) (.fvar y)

theorem form (a : accepts r) :
    r.left.freeFvarNames.Nodup ∧ ((r.premises = [] ∧ leaf r) ∨
      ∃ x y, r.premises = [subterm x y] ∧ place r x y) := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at a
  refine ⟨a.1, ?_⟩
  have h := a.2
  split at h
  · exact .inl ⟨by assumption,h⟩
  · exact .inr ⟨_,_,by assumption,h⟩
  · contradiction

theorem leaf_complete (plain : leftByCapture r) (empty : r.premises = [])
    (valid : leaf r) (hit : bs ∈ matchRule r s) : Fixed.CompleteRight r bs := by
  intro spec has
  simp [leaf, has] at valid
  rw [matchRule_eq_matchPattern plain] at hit
  exact ⟨valid.2, fun _ => match_covers_right empty hit valid.1⟩

theorem bindings (plain : leftByCapture r) (linear : r.left.freeFvarNames.Nodup)
    (hit : bs ∈ matchRule r s) :
    (bs.map Prod.fst).Perm r.left.freeFvarNames := by
  rw [← Inputs.left_literal, Fixed.at_capture plain] at hit
  exact (LinearReading.term Frame.agrees Inputs.literal.equality identityReading
    [] 0 _ s linear).keys bs hit

theorem supplied (pos : place r x y) (names : (bs.map Prod.fst).Perm r.left.freeFvarNames) :
    Inputs.missing bs (.fvar x) = [] ∧ bs.find? (·.1 == y) = none := by
  simp [place] at pos
  have mem := names.mem_iff.mpr pos.1.1.1.2
  have miss : y ∉ bs.map Prod.fst := fun present => pos.1.1.2 (names.mem_iff.mp present)
  constructor
  · cases h : bs.find? (·.1 == x) with
    | some v => simp [Inputs.missing,Pattern.freeFvarNames,Bindings.lookup,h]
    | none =>
      obtain ⟨t,m,eq⟩ := List.mem_map.mp mem
      exact False.elim (by simpa [eq] using List.find?_eq_none.mp h t m)
  · apply List.find?_eq_none.mpr
    intro e m
    simp only [beq_iff_eq]
    exact fun eq => miss (List.mem_map.mpr ⟨e,m,eq⟩)

theorem depths (one : r.premises = [subterm x y]) (pos : place r x y) :
    r.bindings = none ∧
    Fixed.SameDepths (captureSites r) (Inputs.schematic.sites r) ∧
    captureDepth y 0 (captureSites r) = some (stepDepth (captureSites r) (subterm x y)) := by
  simp only [place, Bool.and_eq_true, Option.isNone_iff_eq_none, Option.isSome_iff_exists] at pos
  obtain ⟨⟨⟨⟨bare, _⟩, _⟩,d,hx⟩,hy⟩ := pos
  refine ⟨bare, ?_, ?_⟩
  · intro z
    rw [Inputs.sites]
    simp [Inputs.sitesOf,captureSites,captureSitesOf,dependencySites,one,bare,subterm,
      Inputs.inputSites,stepEndpoints,Pattern.freeFvarNames,captureDepth,captureDepthList,premiseSites]
    by_cases h : x = z
    · subst z; simp [hx]
    · simp [h]
  · simp [captureSites,captureSitesOf,one,subterm,premiseSites,stepDepth,inPlaceDepth,
      captureDepth,captureDepthList,hx,hy]

def known (r : RewriteRule) (x : String) (bs : Bindings) :=
  applyBindingsMoved? (captureSites r) bs (inPlaceDepth (captureSites r) (.fvar x)) (.fvar x)

theorem read (one : r.premises = [subterm x y]) (pos : place r x y)
    (names : (bs.map Prod.fst).Perm r.left.freeFvarNames)
    (i : Inputs) (t : Pattern) (result : Bindings) :
    let f := i.start r
    let d := i.level f (subterm x y)
    i.request? f bs d (.fvar x) result = known r x bs ∧
    i.outputs f d (.fvar y) t (i.enter? bs (.fvar x) result) = [[(y,t)]] ∧
    i.resolve? bs (.fvar x) [(y,t)] result = some ((y,t) :: bs) := by
  obtain ⟨bare, same, placed⟩ := depths one pos
  obtain ⟨fill, fresh⟩ := supplied pos names
  cases i with
  | literal =>
    refine ⟨rfl,?_,?_⟩
    · simp [Inputs.outputs, matchPattern]
    · simp [Inputs.resolve?,mergeBindings,fresh]
  | schematic =>
    have sent := Fixed.supplied fill result
    let d := stepDepth (captureSites r) (subterm x y)
    have level : Inputs.schematic.level (Inputs.schematic.start r) (subterm x y) = d := by
      simpa [Inputs.level,Inputs.start,Address.start,bare] using (same.call (subterm x y)).symm
    have target : captureDepth y 0 (Inputs.schematic.sites r) = some d :=
      (same y).symm.trans placed
    dsimp only
    rw [level]
    refine ⟨?_,?_,?_⟩
    · rw [Inputs.request?,sent]
      simp only [Inputs.send,Inputs.start,Address.start,bare,Option.bind_eq_bind,Option.bind_some]
      exact (same.instantiate bs d (.fvar x)).symm
    · simp [Inputs.outputs, Inputs.start, Address.start,bare, matchPatternReading,
        readBinding, Inputs.atBinding, target, moveBVars, liftBVars_zero]
    · rw [Inputs.resolve?]
      simp [sent,Inputs.combine,mergeBindingsWith,fresh]

/-- Agreement of a local rule instance at a subject. The initial and
final assignments and the ordered premise witnesses are retained. -/
def LocalAgreement (env : Engine.RelationEnv) (l : LanguageDef.Source)
    (r : RewriteRule) (s : Pattern) (input output : Inputs) : Prop :=
  ∀ {initial final : Bindings} {ws : List Witness},
    initial ∈ input.matchLeft r s →
    input.PremisesValid env l (input.start r) initial r.premises ws final →
    initial ∈ output.matchLeft r s ∧
    output.PremisesValid env l (output.start r) initial r.premises ws final ∧
    ruleReduct? r final input = ruleReduct? r final output

theorem leaf_agreement {env : Engine.RelationEnv} {l : LanguageDef.Source}
    (plain : leftByCapture r) (empty : r.premises = []) (decl : leaf r)
    {input output : Inputs}
    (read : (input.matchLeft r s).Sublist (matchRule r s))
    (keep : (matchRule r s).Sublist (output.matchLeft r s)) :
    LocalAgreement env l r s input output := by
  intro initial final ws matched ps
  have hit := read.subset matched
  rw [empty] at ps
  cases ps
  have eq : ruleReduct? r initial .literal = ruleReduct? r initial .schematic := by
    refine Fixed.reduct ?_ (leaf_complete plain empty decl hit)
    intro z
    simp [captureSites,captureSitesOf,Inputs.sites,Inputs.sitesOf,dependencySites,empty]
  refine ⟨keep.subset hit,by rw [empty]; exact .nil _,?_⟩
  cases input <;> cases output <;> simp only [eq]

/-- Every context selects an actual subterm in the same class. -/
def SubtermClosed (domain : Pattern → Prop) (r : RewriteRule) : Prop :=
  ∃ x y, r.premises = [subterm x y] ∧ place r x y ∧ r.left.freeFvarNames.Nodup ∧
    ∀ s, domain s → ∀ bs ∈ matchRule r s, ∀ u, known r x bs = some u → domain u

/-- Local comparison suffices on any class closed under the selected
context transitions, even if some redexes repeat arguments. -/
theorem moveWithin {l : LanguageDef.Source} {env : Engine.RelationEnv} {input : Inputs} (output : Inputs)
    {domain : Pattern → Prop} (profile : ReferenceProfile l)
    (covered : ∀ r ∈ l.rewrites, (∀ s, domain s → LocalAgreement env l r s input output) ∨ SubtermClosed domain r)
    {w : Witness} {a b : Pattern} (inside : domain a)
    (valid : input.StepValid env l a w b) : output.StepValid env l a w b := by
  cases valid with
  | @rule _ _ i r initial final ws found matched ps out =>
    have here := List.mem_of_getElem? found
    rcases covered r here with stationary | ⟨x,y,one,pos,linear,closed⟩
    · obtain ⟨hit,guards,reduct⟩ := stationary a inside matched ps
      exact .rule found hit guards (reduct.symm.trans out)
    have plain := ruleAligned_leftByCapture (profile r here)
    have same := identical (s := a) (r := r) (.inr plain) (.inr linear)
    rw [same] at matched
    refine .rule (final := final) found (by rwa [same]) ?_ ?_
    · rw [one] at ps ⊢
      cases ps with
      | cons h tail =>
        cases tail
        refine .cons ?_ (.nil _)
        cases h with
        | base h => cases h
        | @step _ _ m _ _ _ _ _ t _ ends send child got merged =>
          change some (Pattern.fvar x,Pattern.fvar y) = some _ at ends
          cases ends
          have keys := bindings plain linear matched
          obtain ⟨h1,h2,h3⟩ := read one pos keys input t final
          obtain ⟨g1,g2,g3⟩ := read one pos keys output t final
          rw [h2, List.mem_singleton] at got
          subst m
          have actual := h1.symm.trans send
          exact .step rfl (g1.trans actual)
            (moveWithin output profile covered (closed a inside _ matched _ actual) child)
            (by rw [g2]; exact List.mem_singleton_self _) (g3.trans (h3.symm.trans merged))
    · obtain ⟨bare,sites,_⟩ := depths one pos
      have eq := Fixed.reduct (bs := final) sites fun _ h => by rw [bare] at h; contradiction
      cases input <;> cases output <;> simpa only [eq] using out
termination_by structural w

theorem move {l : LanguageDef.Source} {env : Engine.RelationEnv} {input : Inputs} (output : Inputs)
    (profile : ReferenceProfile l) (ok : checked l) {w : Witness} {a b : Pattern}
    (valid : input.StepValid env l a w b) : output.StepValid env l a w b := by
  refine moveWithin (domain := fun s => s ∈ (Set.univ : Set Pattern)) output profile ?_ (Set.mem_univ _) valid
  intro r here
  obtain ⟨linear,shape⟩ := form (List.all_eq_true.mp ok r here)
  rcases shape with ⟨empty,decl⟩ | ⟨x,y,one,pos⟩
  · have plain := ruleAligned_leftByCapture (profile r here)
    refine .inl fun s _ => leaf_agreement plain empty decl ?_ ?_ <;>
      rw [identical (s := s) (r := r) (.inr plain) (.inr linear)]
  · exact .inr ⟨x,y,one,pos,linear,fun _ _ _ _ _ _ => Set.mem_univ _⟩

theorem witness_iff (env : Engine.RelationEnv) {l : LanguageDef.Source} {w : Witness} {s t : Pattern}
    (profile : ReferenceProfile l) (ok : checked l) :
    Fixed.StepValid env l s w t ↔ StepValid env l s w t :=
  ⟨move .schematic profile ok, move .literal profile ok⟩

/-- Linear heads and in-place congruence replies allow every
subject, including open terms with arbitrary binder labels. -/
theorem contextual_iff (env : Engine.RelationEnv) {l : LanguageDef.Source} {s t : Pattern}
    (profile : ReferenceProfile l) (ok : checked l) :
    ContextualStep.Step (ContextualStep.engineBasePremises env) l s t ↔ Step env l s t :=
  (contextualStep_iff_step env l profile).trans
    (exists_congr fun _ => witness_iff env profile ok)

/-- A declaration-only test for using the fixed-input matcher on
arbitrary subjects. No test of a particular term or witness is needed. -/
def enabled (l : LanguageDef.Source) : Bool := l.rewrites.all ruleAligned && checked l

theorem enabled_iff {l : LanguageDef.Source} : enabled l ↔ ReferenceProfile l ∧ checked l := by
  simp only [enabled, ReferenceProfile, Bool.and_eq_true, List.all_eq_true]

theorem profile {l : LanguageDef.Source} (ok : enabled l) : ReferenceProfile l :=
  (enabled_iff.mp ok).1

theorem steps_eq (env : Engine.RelationEnv) {l : LanguageDef.Source} (ok : enabled l) :
    Fixed.Step env l = Step env l := by
  funext s t
  exact propext (exists_congr fun _ => witness_iff env (profile ok) (enabled_iff.mp ok).2)

#print axioms steps_eq
#print axioms witness_iff
#print axioms contextual_iff

end Mettapedia.OSLF.MeTTaIL.ReferenceStep.LinearCongruence
