module

public import Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogMembership
public import Mettapedia.OSLF.MeTTaIL.RootCalls

/-! Ground inference uses the authored quantified child-step premise. Its
premises are kept facts: repeated uses need no duplicate resource occurrence. -/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalog.Kernel

open Mettapedia.OSLF.MeTTaIL Syntax Match

def applicationRule : RewriteRule := language.rewrites[1]'(by decide +kernel)

def membershipSource : Pattern :=
  .apply "HasFact" [.apply "FactStore" [.fvar "known"], .fvar "element"]

def membershipPremise : Premise := .congruence membershipSource (.apply "FactPresent" [])

def groundApplication (identifier grounding conclusion : Pattern) (premises known : List Pattern) : Pattern :=
  .apply "ApplyGround"
    [.apply "GroundRule" [identifier, grounding, conclusion, body premises], factStore known]

def groundResult (identifier grounding conclusion : Pattern) (premises known : List Pattern) : Pattern :=
  .apply "GroundApplied"
    [.apply "GroundKey" [identifier, grounding, body premises], factStore (conclusion :: known)]

def applicationBindings (identifier grounding conclusion : Pattern)
    (premises known : List Pattern) : Bindings :=
  [("known", .collection .hashSet known none), ("grounding", grounding),
    ("B", .collection .vec premises none), ("conclusion", conclusion), ("identifier", identifier)]

theorem application_rule_left : applicationRule.left =
    .apply "ApplyGround"
      [.apply "GroundRule" [.fvar "identifier", .fvar "grounding", .fvar "conclusion",
        .apply "GroundBody" [.fvar "B"]], .apply "FactStore" [.fvar "known"]] := by decide +kernel

theorem application_rule_right : applicationRule.right =
    .apply "GroundApplied"
      [.apply "GroundKey" [.fvar "identifier", .fvar "grounding", .apply "GroundBody" [.fvar "B"]],
        .apply "FactStore" [.collection .hashSet [.fvar "conclusion"] (some "known")]] := by decide +kernel

theorem application_rule_premises : applicationRule.premises =
    [.forAll "B" "element" membershipPremise] := by decide +kernel

theorem application_rule_at : language.rewrites[1]? = some applicationRule := by simp [applicationRule]

theorem application_byCapture : ReferenceStep.readsByCapture applicationRule = true := by decide +kernel

theorem application_match (identifier grounding conclusion : Pattern) (premises known : List Pattern) :
    matchPattern applicationRule.left (groundApplication identifier grounding conclusion premises known) =
      [applicationBindings identifier grounding conclusion premises known] := by
  rw [application_rule_left]
  simp [groundApplication, body, factStore, matchPattern, matchArgs, mergeBindings, applicationBindings]

theorem application_rhs_instantiated (sites identifier grounding conclusion : Pattern)
    (premises known : List Pattern) :
    applyBindingsScoped sites (applicationBindings identifier grounding conclusion premises known)
      0 applicationRule.right = groundResult identifier grounding conclusion premises known := by
  rw [applyBindingsScoped_zero_of_binderFree sites _ applicationRule.right
    (by rw [application_rule_right]; decide +kernel), application_rule_right]
  simp [groundResult, applicationBindings, body, factStore, applyBindings]

open ReferenceStep

/-- The selected operation and its result stay unchanged when
membership is replaced by a query in the local premise. -/
theorem application_readback (env : Engine.RelationEnv) {l : LanguageDef.Source}
    {r : RewriteRule} {k : Nat} {guard : Premise}
    (found : l.rewrites[k]? = some r)
    (left : r.left = applicationRule.left)
    (right : r.right = applicationRule.right)
    (checked : leftByCapture r)
    (raw : r.bindings = none)
    (reads : keepsCaptures (Inputs.schematic.sites r) r.right)
    (requirements : r.premises = [.forAll "B" "element" guard])
    (identifier grounding conclusion : Pattern) (premises known : List Pattern)
    (only : ∀ (i : Nat) q, l.rewrites[i]? = some q →
      ∀ b ∈ Inputs.schematic.matchLeft q (groundApplication identifier grounding conclusion premises known), q = r)
    (target : Pattern) :
    Step env l (groundApplication identifier grounding conclusion premises known) target ↔
      target = groundResult identifier grounding conclusion premises known ∧
        ∀ x ∈ premises, ∃ d result, PremiseValid env l
          (Inputs.schematic.localSites (Inputs.schematic.start r) "B" "element" guard)
          (bindParameter (applicationBindings identifier grounding conclusion premises known) "element" x)
          guard d result := by
  let bs := applicationBindings identifier grounding conclusion premises known
  have linear : r.left.freeFvarNames.Nodup := by rw [left];decide +kernel
  have hit : Inputs.schematic.matchLeft r (groundApplication identifier grounding conclusion premises known) =
      [bs] := by
    rw [MatchedOccurrences.identical (.inr checked) (.inr linear),matchRule_eq_matchPattern checked,
      left,application_match]
  have result : ruleReduct? r bs .schematic = some (groundResult identifier grounding conclusion premises known) := by
    rw [ruleReduct?,raw]
    dsimp only [bs]
    rw [applyBindingsMoved?_of_keepsCaptures reads,right,application_rhs_instantiated]
  exact RootCalls.selected env found only hit requirements
    (show bs.lookup "B" = some (.collection .vec premises none) by rfl) result target

def memberFrame :=
  Inputs.schematic.localSites (Inputs.schematic.start applicationRule) "B" "element" membershipPremise

theorem member_request (identifier grounding conclusion : Pattern) (premises known : List Pattern)
    (x : Pattern) :
    applyBindingsMoved? memberFrame.sites
      (bindParameter (applicationBindings identifier grounding conclusion premises known) "element" x)
      0 membershipSource = some (.apply "HasFact" [factStore known,x]) := by
  have seed : captureDepth "known" 0 memberFrame.sites = some 0 := by decide +kernel
  have element : captureDepth "element" 0 memberFrame.sites = some 0 := by decide +kernel
  simp [membershipSource,applyBindingsMoved?_apply,applyBindingsMovedList?_cons,
    applyBindingsMovedList?_nil,applyBindingsMoved?,bindParameter,applicationBindings,
    moveBVars,Substitution.liftBVars_zero,seed,element,factStore]

theorem member_call (environment : Engine.RelationEnv)
    (identifier grounding conclusion : Pattern) (premises known : List Pattern) (x : Pattern) :
    (∃ d result, PremiseValid environment language memberFrame
      (bindParameter (applicationBindings identifier grounding conclusion premises known) "element" x)
      membershipPremise d result) ↔ Member x known := by
  let bs := bindParameter (applicationBindings identifier grounding conclusion premises known) "element" x
  let yes := Pattern.apply "FactPresent" []
  have ready : Inputs.missing bs membershipSource = [] := by rfl
  have fresh : NewReplies.Unbound bs yes := by simp [NewReplies.Unbound,yes,Pattern.freeFvarNames,
    Pattern.freeFvarNamesList]
  have depth : Inputs.schematic.level memberFrame membershipPremise = 0 := by decide +kernel
  have call := NewReplies.call (d := 0) memberFrame ready (by decide +kernel) (by decide +kernel) fresh
  constructor
  · rintro ⟨d,out,valid⟩
    have question := (congruence_iff environment language memberFrame bs out membershipSource yes).mp
      ⟨d,valid⟩
    obtain ⟨u,v,b,ask,child,_⟩ := question
    rw [show Inputs.schematic.level memberFrame (.congruence membershipSource yes) = 0 from depth] at ask
    have sent := (call out).1.trans (member_request identifier grounding conclusion premises known x)
    obtain rfl := Option.some.inj (ask.symm.trans sent)
    exact (membership_step_shape environment child).1
  · intro member
    have selected : [] ∈ matchPattern yes yes := by decide +kernel
    obtain ⟨send,reply,done⟩ := call bs
    have used := membership_step_of_member environment member
    obtain ⟨w,ok⟩ := (congruence_iff environment language memberFrame bs bs membershipSource yes).mpr
      ⟨_,yes,[],by rw [show Inputs.schematic.level memberFrame (.congruence membershipSource yes) = 0
         from depth,send];exact member_request _ _ _ _ _ _,used,
       by rw [show Inputs.schematic.level memberFrame (.congruence membershipSource yes) = 0
         from depth,reply];exact selected,done _ _ selected⟩
    exact ⟨w,bs,ok⟩

theorem application_step_exact (environment : Engine.RelationEnv)
    (identifier grounding conclusion : Pattern) (premises known : List Pattern) (target : Pattern) :
    Step environment language (groundApplication identifier grounding conclusion premises known) target ↔
      target = groundResult identifier grounding conclusion premises known ∧
        ∀ premise ∈ premises, Member premise known := by
  have select : ∀ (i : Nat) r, language.rewrites[i]? = some r →
      ∀ bs ∈ Inputs.schematic.matchLeft r (groundApplication identifier grounding conclusion premises known),
        r = applicationRule := by
    intro i r atRule bs matched
    have bound := (List.getElem?_eq_some_iff.mp atRule).1
    rw [authored_kernel_nonempty] at bound
    have options : i = 0 ∨ i = 1 := by omega
    rcases options with rfl | rfl
    · obtain ⟨_,bad⟩ := (matchAt atRule _).mp ⟨bs,matched⟩
      obtain rfl := Option.some.inj (atRule.symm.trans membership_rule_at)
      rw [membership_rule_left,groundApplication,Pattern.eraseBinderMetadata,matchPattern] at bad
      contradiction
    · exact Option.some.inj (atRule.symm.trans application_rule_at)
  refine (application_readback environment application_rule_at rfl rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel) application_rule_premises identifier grounding conclusion
    premises known select target).trans ?_
  exact and_congr_right (fun _ => forall_congr' (fun x => imp_congr_right
    (fun _ => member_call environment identifier grounding conclusion premises known x)))

theorem application_step_iff (environment : Engine.RelationEnv)
    (identifier grounding conclusion : Pattern) (premises known : List Pattern) :
    Step environment language (groundApplication identifier grounding conclusion premises known)
      (groundResult identifier grounding conclusion premises known) ↔
      ∀ premise ∈ premises, Member premise known :=
  (application_step_exact ..).trans (and_iff_right rfl)

theorem application_step_of_all (environment : Engine.RelationEnv)
    (identifier grounding conclusion : Pattern) (premises known : List Pattern)
    (present : ∀ premise ∈ premises, premise ∈ known) :
    Step environment language (groundApplication identifier grounding conclusion premises known)
      (groundResult identifier grounding conclusion premises known) :=
  (application_step_iff ..).mpr (fun p h => Member.of_mem (present p h))

theorem application_step_congr_known (environment : Engine.RelationEnv)
    (identifier grounding conclusion : Pattern) (premises first second : List Pattern)
    (sameFacts : ∀ fact, fact ∈ first ↔ fact ∈ second) :
    Step environment language (groundApplication identifier grounding conclusion premises first)
        (groundResult identifier grounding conclusion premises first) ↔
      Step environment language (groundApplication identifier grounding conclusion premises second)
        (groundResult identifier grounding conclusion premises second) := by
  rw [application_step_iff, application_step_iff]
  exact forall_congr' fun p => imp_congr_right (fun _ => exists_congr fun t =>
    and_congr (sameFacts t) Iff.rfl)

#print axioms application_readback
#print axioms member_call
#print axioms application_step_iff
#print axioms application_step_exact
#print axioms application_step_congr_known

end Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalog.Kernel
