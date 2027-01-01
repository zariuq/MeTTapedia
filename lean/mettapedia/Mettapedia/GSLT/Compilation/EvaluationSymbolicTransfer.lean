module

public import Mettapedia.GSLT.Compilation.EvaluationRootFallbackExecution
public import Mettapedia.GSLT.Compilation.EvaluationSelectedReading
public import Mettapedia.OSLF.Framework.PredFiniteSufficient

/-! # Checking a forced transfer on a whole family of configurations

Matching the expected open template alone can miss an extra physical rule
that specializes it. The checker reads the full table and requires every
other candidate to have a provably disjoint constructor shape.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.SymbolicTransfer
open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Mettapedia.OSLF.Framework.PredFiniteSufficient
open Control (Shape TermView)
open LinearRootPatterns (shape fits outcomes)
abbrev Mask := Shape String

def possible (head : String) (domain : Mask) (r : RewriteRule) : Bool :=
  Control.LocalStrategy.candidateAt head r && match shape r.left with
    | none => true
    | some mask => if leftByCapture r && r.left.freeFvarNames.Nodup then
        (Shape.meet (V := TermView.ofPattern) domain mask).isSome else true

private theorem fits_of_match {r : RewriteRule} {s : Mask} {t b}
    (read : shape r.left = some s) (linear : r.left.freeFvarNames.Nodup)
    (capture : leftByCapture r = true) (hit : b ∈ matchRule r t) : fits s t = true := by
  rw [matchRule_eq_matchPattern capture] at hit
  have result := LinearRootPatterns.pattern_read r.left t s read linear
  generalize fits s t = flag at result ⊢
  generalize matchPattern r.left t = rows at result hit
  cases result <;> simp_all

private theorem matched_candidate_reading {mode : Inputs} {r : RewriteRule} {h : String} {args initial}
    (used : initial ∈ mode.matchLeft r (.apply h args)) : Control.LocalStrategy.candidateAt h r = true := by
  change initial ∈ matchPatternReading _ _ [] 0 r.left (.apply h args) at used
  cases form : r.left <;> simp only [Control.LocalStrategy.candidateAt,form]
  rename_i c xs
  by_contra neq
  have different : (c == h) = false := Bool.eq_false_iff.mpr neq
  simp [form,matchPatternReading,different] at used

theorem possible_of_reading {mode : Inputs} {r : RewriteRule} {c : String} {xs b} {mask : Mask}
    (inside : fits mask (.apply c xs) = true) (matched : b ∈ mode.matchLeft r (.apply c xs)) :
    possible c mask r = true := by
  have candidate := matched_candidate_reading matched
  simp only [possible,candidate,Bool.true_and]
  cases h : shape r.left with
  | none => rfl
  | some other =>
    change (if leftByCapture r && decide r.left.freeFvarNames.Nodup then (Shape.meet (V := TermView.ofPattern) mask other).isSome else true) = true
    split <;> try rfl
    rename_i ok
    obtain ⟨reading,unique⟩ := Bool.and_eq_true_iff.mp ok
    have literalMatched : b ∈ matchRule r (.apply c xs) := by
      rw [← Inputs.left_literal, Fixed.at_capture reading _ .literal]
      rw [Fixed.at_capture reading _ mode] at matched
      cases mode with
      | literal => exact matched
      | schematic =>
        have same := (LinearReading.term Frame.agrees (· == ·) identityReading [] 0 r.left (.apply c xs)
          (of_decide_eq_true unique)).agree
        exact same ▸ matched
    have right := fits_of_match h (of_decide_eq_true unique) reading literalMatched
    cases meet : Shape.meet (V := TermView.ofPattern) mask other with
    | some m => rfl
    | none => exact (Shape.apart_of_meet (V := TermView.ofPattern) mask other meet _ ⟨inside,right⟩).elim

theorem possible_of_match {r : RewriteRule} {c : String} {xs b} {mask : Mask}
    (inside : fits mask (.apply c xs) = true) (matched : b ∈ matchRule r (.apply c xs)) :
    possible c mask r = true :=
  possible_of_reading (mode := .literal) inside matched

structure Certified (l : LanguageDef.Source) (head : String) (args : List Pattern) (rhs : Pattern) where
  row : RewriteRule
  mask : Mask
  outputMask : Mask
  original : row.left = .apply head args
  result : row.right = rhs
  inputShape : shape row.left = some mask
  outputShape : shape row.right = some outputMask
  linear : row.left.freeFvarNames.Nodup
  inputCorrect : isMatchCorrectAux row.left = true
  outputCorrect : isMatchCorrectAux row.right = true
  captured : Substitution.freeVars row.right ⊆ Substitution.freeVars row.left
  ordinary : row.bindings = none
  capture : leftByCapture row = true
  unconditional : row.premises = []
  inventory : l.rewrites.filter (possible head mask) = [row]

def check (l : LanguageDef.Source) (head : String) (args : List Pattern) (rhs : Pattern) : Option (Certified l head args rhs) := do
  let ⟨mask,inputShape⟩ ← (shape (.apply head args)).attach
  match inventory : l.rewrites.filter (possible head mask) with
  | [r] =>
    let ⟨out,read⟩ ← (shape r.right).attach
    if ok : r.left = .apply head args ∧ r.right = rhs ∧ r.left.freeFvarNames.Nodup ∧
        isMatchCorrectAux r.left = true ∧ isMatchCorrectAux r.right = true ∧
        Substitution.freeVars r.right ⊆ Substitution.freeVars r.left ∧
        r.bindings = none ∧ leftByCapture r = true ∧ r.premises = [] then
      let ⟨lhs,result,linear,ic,oc,bound,ordinary,capture,quiet⟩ := ok
      return ⟨r,mask,out,lhs,result,lhs ▸ inputShape,read,linear,ic,oc,bound,ordinary,capture,quiet,inventory⟩
    else none
  | _ => none

private theorem Certified.fires {l h xs out} (cert : Certified l h xs out) (env : Bindings) :
    outcomes cert.row (applyBindings env cert.row.left) = [applyBindings env cert.row.right] := by
  have kept := LinearRootPatterns.keepsCaptures_of_shape cert.inputShape cert.unconditional
  rw [LinearRootPatterns.outcomes_plain _ _ cert.ordinary cert.capture kept cert.outputShape]
  obtain ⟨b,matched,_⟩ := matchPattern_applyBindings_complete (bs := env) cert.inputCorrect
  have restore := MatchSpec.matchPattern_correct matched cert.inputCorrect
  have same := applyBindings_eq_of_agree_isMatchCorrect cert.outputCorrect
    (fun x mem => applyBindings_injective_isMatchCorrect cert.inputCorrect restore x (cert.captured mem))
  have read := LinearRootPatterns.pattern_read cert.row.left (applyBindings env cert.row.left) cert.mask cert.inputShape cert.linear
  generalize fits cert.mask (applyBindings env cert.row.left) = flag at read
  generalize matchPattern cert.row.left (applyBindings env cert.row.left) = rows at read matched ⊢
  cases read with
  | miss => contradiction
  | hit keys restores => obtain rfl := List.mem_singleton.mp matched; simp [same]

theorem Certified.realize {l h xs out} (cert : Certified l h xs out) (t : Pattern)
    (fitted : fits cert.mask t = true) : ∃ env, applyBindings env (.apply h xs) = t := by
  have read := LinearRootPatterns.pattern_read cert.row.left t cert.mask cert.inputShape cert.linear
  rw [fitted] at read
  generalize matchPattern cert.row.left t = rows at read
  cases read with
  | @hit b keys restore =>
    exact ⟨b,cert.original ▸ restore b (List.Subset.refl _) (keys.nodup_iff.mpr cert.linear)⟩

/-- Every instance of the open template has one reference successor,
including instances in which distinct symbolic fields happen to be equal. -/
theorem Certified.step_iff {l h xs out} (cert : Certified l h xs out) (env : Bindings)
    (rel : Engine.RelationEnv) (t : Pattern) :
    Step rel l (applyBindings env (.apply h xs)) t ↔ t = applyBindings env out := by
  have fires := cert.fires env
  rw [cert.original] at fires
  have read : ∃ b, b ∈ matchRule cert.row (applyBindings env (.apply h xs)) := by
    obtain ⟨b,hit,_⟩ := matchPattern_applyBindings_complete (bs := env) cert.inputCorrect
    rw [←cert.original,matchRule_eq_matchPattern cert.capture]; exact ⟨b,hit⟩
  obtain ⟨b,hit⟩ := read
  have inside := fits_of_match cert.inputShape cert.linear cert.capture hit
  have current : applyBindings env (.apply h xs) = .apply h (xs.map (applyBindings env)) := by rw [applyBindings.eq_def]
  have exactAt : LocalReading rel l (applyBindings env (.apply h xs)) := by
    apply EvaluationMachineLowering.Administration.Selected.local_reading (canonical := false) (by simp)
    intro r present mode bs matched
    have permitted := possible_of_reading (mode := mode) (current ▸ inside) (current ▸ matched)
    have selected := List.mem_filter.mpr ⟨present,permitted⟩
    rw [cert.inventory,List.mem_singleton] at selected
    subst r
    simp [EvaluationMachineLowering.Administration.Selected.accepts,
      EvaluationMachineLowering.Administration.Selected.eligible,cert.unconditional,
      Uniform.DirectLeftMatching.admits,cert.ordinary,cert.capture,cert.linear]
  rw [show Step rel l (applyBindings env (.apply h xs)) t ↔ Fixed.Step rel l (applyBindings env (.apply h xs)) t from
    (exists_congr fun _ => exactAt.iff).symm]
  constructor
  · rintro ⟨w,step_⟩
    cases step_ with
    | @rule _ _ i r initial final _ listed matched prems reduct =>
      have permitted := possible_of_match (current ▸ inside) (current ▸ matched)
      have selected := List.mem_filter.mpr ⟨List.mem_of_getElem? listed,permitted⟩
      rw [cert.inventory,List.mem_singleton] at selected
      subst r
      rw [cert.unconditional] at prems
      cases prems
      have atRow : t ∈ outcomes cert.row (applyBindings env (.apply h xs)) :=
        List.mem_filterMap.mpr ⟨_,matched,reduct⟩
      rw [fires,List.mem_singleton] at atRow
      simpa [cert.result] using atRow
  · rintro rfl
    have listed : cert.row ∈ l.rewrites := (List.mem_filter.mp (cert.inventory ▸ List.mem_cons_self)).1
    obtain ⟨i,atRow⟩ := List.mem_iff_getElem?.mp listed
    have present : applyBindings env out ∈ outcomes cert.row (applyBindings env (.apply h xs)) := by simp [fires,cert.result]
    obtain ⟨bs,matched,target⟩ := List.mem_filterMap.mp present
    exact ⟨_,.rule atRow matched (by rw [cert.unconditional]; exact .nil bs) target⟩

def guestTag (source : LanguageDef.Source) (r : RewriteRule) : Option String :=
  if (source.rewrites.map RewriteRule.name).contains r.name then some r.name else none

/-- A conservative guest observation on the physical state. A source-named
row with a matching left side is already visible, prior to checking any
premises. Absence of such a match rules out every guest firing. -/
def guestEnabled (source target : LanguageDef.Source) (t : Pattern) : Bool :=
  target.rewrites.any fun r => (source.rewrites.map RewriteRule.name).contains r.name && !(matchRule r t).isEmpty

theorem quiet_of_matched {source target : LanguageDef.Source} {t : Pattern}
    (private_ : ∀ r ∈ target.rewrites, ∀ b ∈ matchRule r t, r.name ∉ source.rewrites.map RewriteRule.name) :
    guestEnabled source target t = false := by
  apply List.any_eq_false.mpr
  intro r member yes
  obtain ⟨guest,live⟩ := Bool.and_eq_true_iff.mp yes
  have nonempty : matchRule r t ≠ [] := by simpa using live
  obtain ⟨b,hit⟩ := List.exists_mem_of_ne_nil _ nonempty
  exact private_ r member b hit (List.contains_iff_mem.mp guest)

theorem Certified.quiet {source target h xs out} (cert : Certified target h xs out) (env : Bindings)
    (private_ : cert.row.name ∉ source.rewrites.map RewriteRule.name) :
    guestEnabled source target (applyBindings env (.apply h xs)) = false := by
  apply quiet_of_matched
  intro r member b matched
  have seeded := matchPattern_applyBindings_complete (bs := env) cert.inputCorrect
  obtain ⟨read,hit,_⟩ := seeded
  rw [←matchRule_eq_matchPattern cert.capture,cert.original] at hit
  have fits_ := fits_of_match cert.inputShape cert.linear cert.capture hit
  have form : applyBindings env (.apply h xs) = .apply h (xs.map (applyBindings env)) := by rw [applyBindings.eq_def]
  have allowed := possible_of_match (form ▸ fits_) (form ▸ matched)
  have singleton := List.mem_filter.mpr ⟨member,allowed⟩
  rw [cert.inventory,List.mem_singleton] at singleton
  exact singleton ▸ private_


end Mettapedia.GSLT.Compilation.SymbolicTransfer
