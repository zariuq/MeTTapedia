module

public import Mettapedia.GSLT.Compilation.Correctness.ScopedInputs
public import Mettapedia.GSLT.Compilation.Correctness.ScopedComputability
public import Mettapedia.GSLT.Compilation.Correctness.ConditionalInputAgreement
public import Mettapedia.GSLT.Compilation.Correctness.ListedExecution

/-!
# Shared parameters and binding depth in a returned term

A call under a binder can return an abstraction that mentions the
outer variable. Returning the identity abstraction instead must fail,
even though index zero denotes the outer variable at the call site.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.RequestInputControls

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep

def under (p : Pattern) := Pattern.apply "Box" [.lambda none p]
def ask (p : Pattern) := Pattern.apply "Ask" [p]
def echo (p : Pattern) := Pattern.apply "Echo" [p]
def yes := Pattern.apply "Yes" []

def outer : RewriteRule :=
  ⟨"Body", [], [.congruence (.fvar "p") (.fvar "q")], under (.fvar "p"), under (.fvar "q"), none⟩

def consume : RewriteRule :=
  ⟨"Receive", [], [.congruence (echo (.fvar "x")) (under (.fvar "x"))],
    ask (.fvar "x"), yes, none⟩

def produce (privateName : Bool) : RewriteRule :=
  ⟨"Echo", [], [], echo (.fvar "z"),
    under (if privateName then .bvar 0 else .fvar "z"), none⟩

def exampleLanguage (privateName : Bool) : LanguageDef.Source :=
  LanguageDef.Source.ofRows "ScopedReply" [] [] [] [outer, consume, produce privateName]

def subject := under (ask (.bvar 0))

def proof (privateName : Bool) : Witness :=
  let env : Bindings := [("x", .bvar 0)]
  let emitted := under (.bvar (if privateName then 0 else 1))
  let child := Witness.rule 2 [("z", .bvar 0)] []
  let inner := Witness.rule 1 env [.premiseStep child emitted env env]
  let start : Bindings := [("p", ask (.bvar 0))]
  Witness.rule 0 start [.premiseStep inner yes [("q", yes)] (("q", yes) :: start)]

theorem outer_recovered :
    checkStep Engine.RelationEnv.empty (exampleLanguage false) subject (proof false) =
      some (under yes) := by decide +kernel

theorem private_declined :
    checkStep Engine.RelationEnv.empty (exampleLanguage true) subject (proof true) =
      none := by decide +kernel

/-- Raw equality of the two indices would reverse both answers. -/
theorem equal_indices_do_not_identify_binders :
    Inputs.literal.checkStep Engine.RelationEnv.empty (exampleLanguage false) subject (proof false) = none ∧
    Inputs.literal.checkStep Engine.RelationEnv.empty (exampleLanguage true) subject (proof true) =
      some (under yes) := by decide +kernel

def held : Bindings := [("x", .bvar 0)]
def request := Pattern.apply "Read" [.fvar "x",.fvar "y",.fvar "y"]
def sites := Inputs.schematic.sitesOf (.fvar "x") [.congruence request yes]

theorem proposals_project :
    Inputs.schematic.enter? held request [("extra",yes),("x",yes),("y",under yes)] =
      some (("y",under yes) :: held) := by decide +kernel

theorem missing_declined :
    Inputs.schematic.enter? held request [("extra",yes)] = none := by decide +kernel

theorem conflicting_declined :
    Inputs.schematic.resolve? held request [("y",yes)] (("y",under yes) :: held) = none := by
  decide +kernel

theorem shared_below_binder :
    Inputs.schematic.request? ⟨sites,none,0⟩ held 1 request (("y", .bvar 1) :: held) =
      some (.apply "Read" [.bvar 1,.bvar 2,.bvar 2]) := by decide +kernel

#print axioms outer_recovered
#print axioms private_declined
#print axioms equal_indices_do_not_identify_binders
#print axioms shared_below_binder

/-! ## Recursive agreement and failure under capture -/

def identityBody := Pattern.lambda none (.bvar 0)

def iterate : RewriteRule :=
  ⟨"Again",[],[.congruence (ask (.fvar "x")) identityBody],ask (.fvar "x"),identityBody,none⟩

def done : RewriteRule := {iterate with name := "Stop", premises := []}

def repeated := LanguageDef.Source.ofRows "Repeated" [] [] [] [iterate,done]
def binding : Bindings := [("x",yes)]

private theorem reply (i : Inputs) (t : Pattern) (bs out : Bindings) :
    i.Reply (i.start iterate) binding (.congruence (ask (.fvar "x")) identityBody)
      (ask (.fvar "x")) identityBody t bs out ↔
      bs ∈ matchPattern identityBody t ∧ out = binding := by
  have outputs : i.outputs (i.start iterate)
      (i.level (i.start iterate) (.congruence (ask (.fvar "x")) identityBody)) identityBody t
      (i.enter? binding (ask (.fvar "x")) out) = matchPattern identityBody t := by
    cases i with
    | literal => rfl
    | schematic =>
      cases t with
      | lambda name body => cases body <;> simp [Inputs.outputs,identityBody,
          matchPattern,matchPatternReading,Inputs.start,iterate,Address.start]
      | _ => simp [Inputs.outputs,identityBody,matchPattern,matchPatternReading,
          Inputs.start,iterate,Address.start]
  have empty (found : bs ∈ matchPattern identityBody t) : bs = [] := by
    cases t with
    | lambda name body =>
      cases body <;> simp [identityBody,matchPattern] at found
      exact found.2
    | _ => simp [identityBody,matchPattern] at found
  rw [Inputs.Reply,outputs]
  apply and_congr_right
  intro found
  rw [empty found]
  have entered : Inputs.schematic.enter? binding (ask (.fvar "x")) out = some binding := by
    have supplied : Inputs.missing binding (ask (.fvar "x")) = [] := by decide +kernel
    simp [Inputs.enter?,supplied,Inputs.additions,mergeBindings]
  cases i with
  | literal => exact ⟨fun h => (Option.some.inj h).symm,fun h => congrArg some h.symm⟩
  | schematic =>
    simp only [Inputs.resolve?,entered,Option.bind_eq_bind,Option.bind_some]
    exact ⟨fun h => (Option.some.inj h).symm,fun h => congrArg some h.symm⟩

theorem supplied_repeats_at (i j : Inputs) (policy : InternalBoundaryPolicy)
    (ready : Inputs.AtInput policy (· = ask yes) (ask yes)) :
    Inputs.CompatibleOn (· = ask yes) Engine.RelationEnv.empty repeated i j policy := by
  rintro _ rfl r hr bs matched
  have roots : ∀ (mode : Inputs) (rule : RewriteRule), rule ∈ repeated.rewrites →
      mode.matchLeft rule (ask yes) = [binding] := by
    intro mode rule mem
    change rule ∈ [iterate,done] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl <;> cases mode <;> decide +kernel
  rw [roots i r hr,List.mem_singleton] at matched
  subst bs
  refine ⟨by rw [roots j r hr]; simp,?_⟩
  have emits (mode : Inputs) : ruleReduct? r binding mode = some identityBody := by
    have mem : r ∈ [iterate,done] := hr
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl <;> cases mode <;> decide +kernel
  have same := (emits i).trans (emits j).symm
  change r ∈ [iterate,done] at hr
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl | rfl
  · apply Inputs.Ports.cons (mid := fun m => m = binding)
    · apply Inputs.Port.intro
      · intro base; cases base
      · intro s t e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e.symm)
        have send (mode : Inputs) :
            mode.send (mode.start iterate) binding
              (mode.level (mode.start iterate) (.congruence (ask (.fvar "x")) identityBody))
              (ask (.fvar "x")) = some (ask yes) := by cases mode <;> decide +kernel
        refine ⟨by decide +kernel,fun x read => ?_⟩
        obtain rfl := Option.some.inj (read.symm.trans (send i))
        exact ⟨ready,send j,fun y bs out h => ⟨(reply ..).mpr ((reply ..).mp h),((reply ..).mp h).2⟩⟩
      · intro _ _ _ e; cases e
      · intro _ _ _ e; cases e
    · rintro _ rfl; exact .nil same
  · exact .nil same

theorem supplied_repeats (i j : Inputs) :
    Inputs.CompatibleOn (· = ask yes) Engine.RelationEnv.empty repeated i j :=
  supplied_repeats_at i j .presentation rfl

theorem repeated_menu (w : Witness) (y : Pattern) :
    let mode := InternalBoundaryPolicy.presented (fun x => [x])
    Inputs.literal.StepValid Engine.RelationEnv.empty repeated (ask yes) w y mode ↔
      Inputs.schematic.StepValid Engine.RelationEnv.empty repeated (ask yes) w y mode := by
  have ready : Inputs.AtInput (.presented fun x => [x]) (· = ask yes) (ask yes) := by
    exact fun _ mem => List.mem_singleton.mp mem
  exact Inputs.valid_on (supplied_repeats_at _ _ _ ready) (supplied_repeats_at _ _ _ ready) rfl w

open ConditionalExecution (contraction)
open ConditionalClosure (compile)
open ConditionalExecution.Agreement (contract laws_of_empty equality_of_free)

theorem repeated_compiled (select : ℕ → Bool) (w : Witness) (y : Pattern) :
    contraction (compile .literal Engine.RelationEnv.empty repeated) select (ask yes) w y ↔
      contraction (compile .schematic Engine.RelationEnv.empty repeated) select (ask yes) w y := by
  have ready : Inputs.AtInput
      (.equational (EquationClosure.equality .schematic Engine.RelationEnv.empty repeated))
      (· = ask yes) (ask yes) :=
    fun _ h => ((equality_of_free (by decide +kernel)).mp h).symm
  exact contract ⟨laws_of_empty rfl,laws_of_empty rfl⟩ (supplied_repeats_at _ _ _ ready)
    (supplied_repeats_at _ _ _ ready) select rfl w y

/-- The two compilers really disagree on the wrongly captured reply.
Opening the conversion relation cannot repair this invalid witness. -/
theorem private_compiled (select : ℕ → Bool) :
    let lib := fun i => compile i Engine.RelationEnv.empty (exampleLanguage true)
    contraction (lib .literal) select subject (proof true) (under yes) ∧
      ¬ contraction (lib .schematic) select subject (proof true) (under yes) := by
  dsimp only
  rw [ConditionalExecution.contraction_iff,ConditionalExecution.contraction_iff]
  constructor
  · exact stepValid_equational_of_presentation _ _
      ((Inputs.checkStep_eq_some_iff ..).mp equal_indices_do_not_identify_binders.2)
  · intro step
    have old := stepValid_presentation_of_equational
      (fun _ _ => equality_of_free (by decide +kernel)) _ step
    have rejected := (Inputs.checkStep_eq_some_iff ..).mpr old
    change checkStep _ _ _ _ = _ at rejected
    rw [private_declined] at rejected
    contradiction

#print axioms repeated_menu
#print axioms repeated_compiled
#print axioms private_compiled

/-- An unlimited number of recursive calls can pass the criterion. -/
theorem repeats_agree (w : Witness) :
    Inputs.literal.checkStep Engine.RelationEnv.empty repeated (ask yes) w =
      checkStep Engine.RelationEnv.empty repeated (ask yes) w :=
  Inputs.agree_on (supplied_repeats _ _) (supplied_repeats _ _) rfl w

def repeatedProof : ℕ → Witness
  | 0 => .rule 1 binding []
  | n+1 => .rule 0 binding [.premiseStep (repeatedProof n) identityBody [] binding]

theorem each_depth (n : ℕ) :
    StepValid Engine.RelationEnv.empty repeated (ask yes) (repeatedProof n) identityBody := by
  apply (supplied_repeats .literal .schematic).step _ rfl
  induction n with
  | zero =>
    exact .rule (rule := done) (final := binding) (by decide +kernel) (by decide +kernel)
      (.nil binding) (by decide +kernel)
  | succ n ih =>
    refine .rule (rule := iterate) (final := binding) (by decide +kernel) (by decide +kernel)
      (.cons (middle := binding) ?_ (.nil binding)) (by decide +kernel)
    exact .step (source := ask (.fvar "x")) (target := identityBody)
      rfl (by decide +kernel) ih (by decide +kernel) (by decide +kernel)

#print axioms each_depth

open Mettapedia.Computability PatternCode

/-- All the recursive proofs, including every depth displayed above,
are covered by the same enumeration on codes. -/
theorem enumerable_family :
    EnumerableOnCodes (fun s (p : Witness × Pattern) =>
      s = ask yes ∧ StepValid Engine.RelationEnv.empty repeated s p.1 p.2) := by
  have domain : CodeComputable (fun x : Pattern => decide (x = ask yes)) :=
    CodeComputable'.patternEq.comp (CodeComputable.id.pair (CodeComputable.const _))
  exact (ScopedSearch.enumerable_on domain (Q := (· = ask yes)) (fun _ => decide_eq_true_iff)
    ((CodeComputable.const []).of_eq fun _ => rfl) (supplied_repeats _ _) (supplied_repeats _ _)).1

#print axioms enumerable_family

theorem escaping_incompatible :
    ¬ Inputs.CompatibleOn (· = subject) Engine.RelationEnv.empty (exampleLanguage true)
      .literal .schematic := by
  intro h
  have moved := h.step (proof true) rfl
    ((Inputs.checkStep_eq_some_iff ..).mp equal_indices_do_not_identify_binders.2)
  have rejected := (Inputs.checkStep_eq_some_iff ..).mpr moved
  change checkStep _ _ _ _ = _ at rejected
  rw [private_declined] at rejected
  contradiction

#print axioms repeats_agree
#print axioms escaping_incompatible

/-! ## One shared middle point across two child calls -/

namespace Join

open ScopedPremiseCorrespondence.Controls (atom)
open PresentedCalls (code unchanged)
open ListedExecution (focus)

def path := Pattern.apply "Path" [atom "A",atom "C"]
def edge (x y : Pattern) := Pattern.apply "Edge" [x,y]
def point := Pattern.fvar "middle"
def link (x y : Pattern) := Premise.congruence (edge x y) yes

def compose : RewriteRule :=
  ⟨"Compose",[],[link (atom "A") point,link point (atom "C")],path,yes,none⟩

def fact (name x y : String) : RewriteRule := ⟨name,[],[],edge (atom x) (atom y),yes,none⟩

def language (start : String) :=
  LanguageDef.Source.ofRows "Reach" [] [] [] [compose,fact "First" "A" "B",fact "Second" start "C"]

def legs (start : String) : Witness :=
  .rule 0 [] [.premiseStep (.rule 1 [] []) yes [] [("middle",atom "B")],
              .premiseStep (.rule 2 [] []) yes [] [("middle",atom start)]]

theorem connected :
    checkStep .empty (language "B") path (legs "B") = some yes ∧
    Fixed.checkStep .empty (language "B") path (legs "B") = none := by decide +kernel

theorem separate :
    checkStep .empty (language "D") (edge (atom "A") (atom "B")) (.rule 1 [] []) = some yes ∧
    checkStep .empty (language "D") (edge (atom "D") (atom "C")) (.rule 2 [] []) = some yes ∧
    checkStep .empty (language "D") path (legs "D") = none ∧
    checkStep .empty (language "D") path (legs "B") = none := by decide +kernel

theorem fires (select : ℕ → Bool) :
    focus unchanged (code .empty (language "B")) select path (legs "B") yes ∧
    ¬ focus unchanged (code .empty (language "D")) select path (legs "D") yes ∧
    ¬ focus unchanged (code .empty (language "D")) select path (legs "B") yes := by
  simp only [ListedExecution.unchanged,← checkStep_eq_some_iff,connected.1,separate.2.2.1,separate.2.2.2]
  simp

/-- Neither a proposal nor a bound is supplied to the program. -/
theorem generated :
    ∃ k, ∀ n ≥ k, (legs "B",yes) ∈ PresentedCalls.explore (code .empty (language "B")) unchanged [] n path := by
  have valid := (checkStep_eq_some_iff .empty (language "B") _).mp connected.1
  refine ⟨PresentedCalls.depth (legs "B")+1,fun n le => ?_⟩
  exact PresentedCalls.explore_from _ _ _ _ (PresentedCalls.unchanged_iff.mpr valid) le

theorem frame (select : ℕ → Bool) :
    focus unchanged (code .empty (exampleLanguage false)) select subject (proof false) (under yes) ∧
    ¬ focus unchanged (code .empty (exampleLanguage true)) select subject (proof true) (under yes) := by
  rw [ListedExecution.unchanged,ListedExecution.unchanged,← checkStep_eq_some_iff,
    ← checkStep_eq_some_iff,outer_recovered,private_declined]
  simp

#print axioms fires
#print axioms generated
#print axioms frame

private theorem atom_match {cmp : Pattern → Pattern → Bool} {read : OccurrenceReading}
    {p : List ℕ} {a : String} {x : Pattern} {bs : Bindings}
    (m : bs ∈ matchPatternReading cmp read p 0 (atom a) x) : x = atom a := by
  cases x <;> simp only [atom,matchPatternReading,List.not_mem_nil] at m
  split at m
  · rename_i h
    obtain ⟨eq,len⟩ := Bool.and_eq_true_iff.mp h
    simp [atom,beq_iff_eq.mp eq,List.length_eq_zero_iff.mp (beq_iff_eq.mp len).symm]
  · contradiction

private theorem fact_match {name a b : String} {x y : Pattern} {bs : Bindings}
    (h : bs ∈ Inputs.schematic.matchLeft (fact name a b) (edge x y)) :
    x = atom a ∧ y = atom b := by
  change bs ∈ matchArgsReading _ _ [] 0 0 [atom a,atom b] [x,y] at h
  rw [matchArgsReading] at h
  obtain ⟨_,first,last⟩ := List.mem_flatMap.mp h
  obtain ⟨_,rest,_⟩ := List.mem_filterMap.mp last
  rw [matchArgsReading] at rest
  obtain ⟨_,second,_⟩ := List.mem_flatMap.mp rest
  exact ⟨atom_match first,atom_match second⟩

private theorem known_edge {label : String} {x y z : Pattern} {w : Witness}
    (h : StepValid .empty (language label) (edge x y) w z) :
    (x = atom "A" ∧ y = atom "B") ∨ (x = atom label ∧ y = atom "C") := by
  cases h with
  | @rule _ _ k r bs final ws found matched ps out =>
    have member := List.mem_of_getElem? found
    change r ∈ [compose,fact "First" "A" "B",fact "Second" label "C"] at member
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
    rcases member with rfl|rfl|rfl
    · change bs ∈ ([] : List Bindings) at matched
      contradiction
    · exact .inl (fact_match matched)
    · exact .inr (fact_match matched)

private theorem ask_first {label : String} {w : Witness} {out : Bindings}
    (h : PremiseValid .empty (language label) (Inputs.schematic.start compose) []
      (link (atom "A") point) w out) :
    ∃ middle, out.lookup "middle" = some middle ∧
      (middle = atom "B" ∨ atom "A" = atom label ∧ middle = atom "C") := by
  cases h with
  | base test => cases test
  | step ends sent child matched merge =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ends.symm)
    obtain ⟨known,entered,req⟩ := Option.bind_eq_some_iff.mp sent
    obtain ⟨extra,sel,merged⟩ := Option.bind_eq_some_iff.mp entered
    obtain ⟨middle,inResult,assigned⟩ := ScopedInputs.additions_lookup sel
      (x := "middle") (by decide +kernel)
    have got := ScopedInputs.lookup_iff.mp (ScopedInputs.take merged assigned)
    have lookup : applyBindingsMoved? (Inputs.schematic.sites compose) known 0 point = some middle := by
      rw [point,applyBindingsMoved?,got]
      change some (Substitution.liftBVars 0 0 middle) = _
      rw [Substitution.liftBVars_zero]
    change applyBindingsMoved? (Inputs.schematic.sites compose) known 0
      (edge (atom "A") point) = _ at req
    rw [edge,applyBindingsMoved?_apply,applyBindingsMovedList?_cons] at req
    simp only [applyBindingsMovedList?_cons,applyBindingsMovedList?_nil,lookup] at req
    obtain rfl := Option.some.inj req
    exact ⟨_,inResult,(known_edge (x := atom "A") (y := middle) child).imp And.right id⟩

private theorem ask_second {label : String} {w : Witness} {bs out : Bindings} {m : Pattern}
    (shared : bs.lookup "middle" = some m)
    (h : PremiseValid .empty (language label) (Inputs.schematic.next (Inputs.schematic.start compose)) bs
      (link point (atom "C")) w out) : m = atom label := by
  cases h with
  | base test => cases test
  | step ends sent child matched merge =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ends.symm)
    have noneLeft : Inputs.missing bs (edge point (atom "C")) = [] := by
      change (["middle"].filter fun x => (bs.lookup x).isNone).eraseDups = []
      simp [shared]
    rw [Inputs.supplied noneLeft] at sent
    have lookup : applyBindingsMoved? (Inputs.schematic.sites compose) bs 0 point = some m := by
      rw [point,applyBindingsMoved?,ScopedInputs.lookup_iff.mp shared]
      change some (Substitution.liftBVars 0 0 m) = _
      rw [Substitution.liftBVars_zero]
    change applyBindingsMoved? (Inputs.schematic.sites compose) bs 0
      (edge point (atom "C")) = _ at sent
    rw [edge,applyBindingsMoved?_apply,applyBindingsMovedList?_cons,lookup] at sent
    obtain rfl := Option.some.inj sent
    rcases known_edge (x := m) (y := atom "C") child with ⟨_,bad⟩|⟨good,_⟩
    · contradiction
    · exact good

/-- Characterize all proofs, without guessing a depth or an intermediate
assignment. The two facts always hold separately. -/
theorem middle_iff (label : String) :
    (∃ w t, StepValid .empty (language label) path w t) ↔ label = "B" := by
  constructor
  · rintro ⟨w,t,ok⟩
    cases ok with
    | @rule _ _ k r bs final ws found matched ps out =>
      have mem := List.mem_of_getElem? found
      change r ∈ [compose,fact "First" "A" "B",fact "Second" label "C"] at mem
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
      rcases mem with rfl|rfl|rfl
      · change bs ∈ ([[]] : List Bindings) at matched
        obtain rfl := List.mem_singleton.mp matched
        change PremisesValid _ _ _ _ [link (atom "A") point,link point (atom "C")] _ _ at ps
        cases ps with
        | cons one tail =>
          cases tail with
          | cons two _ =>
            obtain ⟨m,lookup,left⟩ := ask_first one
            obtain rfl := ask_second lookup two
            rcases left with eq|⟨eq,bad⟩
            · exact (Pattern.apply.inj eq).1
            · exact absurd (eq.trans bad) (by decide +kernel)
      · change bs ∈ ([] : List Bindings) at matched
        contradiction
      · change bs ∈ ([] : List Bindings) at matched
        contradiction
  · rintro rfl
    exact ⟨_,_,(checkStep_eq_some_iff .empty (language "B") _).mp connected.1⟩

theorem compiled_iff (label : String) (select : ℕ → Bool) :
    (∃ w t, focus unchanged (code .empty (language label)) select path w t) ↔ label = "B" := by
  simp only [ListedExecution.unchanged,middle_iff]

theorem search_iff (label : String) (hints : List Pattern) :
    (∃ n w t, (w,t) ∈ PresentedCalls.explore (code .empty (language label)) unchanged hints n path)
      ↔ label = "B" := by
  rw [← middle_iff]
  constructor
  · rintro ⟨n,w,t,m⟩
    exact ⟨w,t,(PresentedCalls.discovered hints path t w).mp ⟨_,m⟩⟩
  · rintro ⟨w,t,h⟩
    obtain ⟨n,seen⟩ := (PresentedCalls.discovered hints path t w).mpr h
    exact ⟨n,w,t,seen⟩

#print axioms compiled_iff
#print axioms search_iff

end Join

end Mettapedia.GSLT.Compilation.Correctness.RequestInputControls
