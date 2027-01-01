module

public import Mettapedia.GSLT.Compilation.Correctness.RelationalHosting
public import Mettapedia.GSLT.Compilation.Correctness.ScopedOccurrenceMenus
public import Mettapedia.GSLT.Core.EnumerablePaths
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepInputAgreement

/-!
# Effective contextual search with native higher-order terms

An enumerable relation on codes supplies the ordinary Transform read
at every context. Only the finite check on an offered pair uses the
code. The matched subject and the produced answer retain their binders.

For guided authored stages it suffices to track conversion and rewriting
on codes. For schematic requests, a bounded list of proofs computable on
codes supplies both the evidence and finite reachability. Agreement of
the two input readings provides such a list on suitable domains.

A one-rule language shows why even a bound on the number of tuples
in each answer cannot replace effective access to its provider.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep PatternCode
open Mettapedia.Computability
open Nat.Partrec (Code)

namespace RelationalHosting.Effective

variable {α β Q : Type} [Coded α] [Coded β]

/-- On arbitrary codes, generate actual syntax first. Only the finite
computation check uses the codes. Supply, matching and publication
still use the original higher-order objects. -/
def batch (c : Code) (propose : ℕ → List (α × β)) (n : ℕ) : List (α × β) :=
  (propose n).filter fun r => (c.evaln n (Encodable.encode (code r.1,code r.2))).isSome

def Produced (c : Code) (propose : ℕ → List (α × β)) (key : Q → α) (q : Q) (y : β) :=
  ∃ n k, Observed key q (batch c propose n) k y

theorem produced_iff (c : Code) {propose : ℕ → List (α × β)}
    (cover : ∀ p, ∃ n, ∀ b ≥ n, p ∈ propose b) (key : Q → α) (q : Q) (y : β) :
    Produced c propose key q y ↔ (c.eval (Encodable.encode (code (key q),code y))).Dom := by
  simp only [Produced,observed_iff,List.mem_iff_getElem?.symm,batch,List.mem_filter]
  constructor
  · rintro ⟨_,_,seen⟩
    obtain ⟨z,h⟩ := Option.isSome_iff_exists.mp seen
    exact (Code.evaln_sound (x := z) h).1
  · intro yes
    obtain ⟨val,h⟩ := Part.dom_iff_mem.mp yes
    obtain ⟨k,ready⟩ := Code.evaln_complete.mp h
    obtain ⟨n,occurs⟩ := cover (key q,y)
    exact ⟨max n k,occurs _ (le_max_left ..),
      Option.isSome_iff_exists.mpr ⟨val,Code.evaln_mono (le_max_right ..) ready⟩⟩

/-- No `Primcodable` instance for the full dependent term family, nor
a decoder inverting its numerical codes, is required. -/
theorem coded_iff (R : α → β → Prop) {propose : ℕ → List (α × β)}
    (cover : ∀ p, ∃ n, ∀ b ≥ n, p ∈ propose b) :
    EnumerableOnCodes R ↔ ∃ c : Code, ∀ x y, R x y ↔ Produced c propose id x y := by
  constructor
  · rintro ⟨pred_,effective,agrees⟩
    obtain ⟨c,compiled⟩ := implement effective
    exact ⟨c,fun x y => (agrees x y).symm.trans ((compiled (code x,code y)).trans
      ((available ..).trans (produced_iff c cover id x y).symm))⟩
  · rintro ⟨c,hit⟩
    refine ⟨_,enumerable (α := ℕ) c,fun x y => ?_⟩
    exact (available c (code x,code y)).trans
      ((produced_iff c cover id x y).symm.trans (hit x y).symm)

open scoped PatternEnumeration

def pairs := PatternEnumeration.initial (Pattern × Pattern)

theorem pairs_cover (p : Pattern × Pattern) : ∃ n, ∀ b ≥ n, p ∈ pairs b :=
  ⟨Encodable.encode p,fun _ le => PatternEnumeration.covered p le⟩

#print axioms coded_iff

end RelationalHosting.Effective

namespace AuthoredStages.Stage.Guide

open CodeComputable
open RelationalHosting.Effective (Produced pairs)
open AuthoredStages.Contextual (Operand)
open LanguageDef.Contexts (Interface)

variable {A : Stage} (g : A.Guide)

/-- The before and after conversions use the same search level as
the contraction. Both operations preserve computability on codes. -/
theorem coded_steps (conversions : CodeComputable₂ g.convert) (rewrites : CodeComputable₂ g.rewrites) :
    CodeComputable₂ g.steps :=
  list_flatMap conversions (list_flatMap (rewrites.comp ((fst.comp fst).pair snd))
    (conversions.comp ((fst.comp (fst.comp fst)).pair snd)))

theorem enumerable (conversions : CodeComputable₂ g.convert) (rewrites : CodeComputable₂ g.rewrites) :
    EnumerableOnCodes (fun x y : Pattern => A.source.Step x y) := by
  apply enumerableOnCodes_of_bounded patternCode_injective' (g.coded_steps conversions rewrites)
  intro x y
  have law := g.steps_exact x
  constructor
  · intro h
    obtain ⟨b,seen⟩ := law.complete y h
    exact ⟨b,seen b le_rfl⟩
  · rintro ⟨n,h⟩
    exact law.sound n y h

/-- The same program suffices for all public interfaces, even when the
types of the operand and result differ. The rows contain patterns. -/
theorem contextual_supply (conversions : CodeComputable₂ g.convert)
    (rewrites : CodeComputable₂ g.rewrites) :
    ∃ c : Code, ∀ (i j : Interface) (label : Contextual.Context A (fun _ : Unit => i) j)
        (x : Operand A i) (y : Operand A j),
      Nonempty (A.Edge A.result (Contextual.fill label (fun _ => x)).val y.val) ↔
        Produced c pairs (fun u : Operand A i => (Contextual.fill label (fun _ => u)).val) x y.val := by
  obtain ⟨c,correct⟩ := (RelationalHosting.Effective.coded_iff (fun x y : Pattern => A.source.Step x y)
    RelationalHosting.Effective.pairs_cover).mp (g.enumerable conversions rewrites)
  refine ⟨c,fun i j label x y => (Contextual.transition_iff A label x y).symm.trans ?_⟩
  apply (correct (Contextual.fill label (fun _ => x)).val y.val).trans
  simp only [Produced,RelationalHosting.observed_iff,id_eq]

#print axioms coded_steps
#print axioms enumerable
#print axioms contextual_supply

end AuthoredStages.Stage.Guide

namespace ScopedSearch

open CodeComputable
open EnumerableSteps (paths_enumerable witness_injective)

variable {E : Engine.RelationEnv} {L : LanguageDef.Source}

/-- A single enumeration with evidence also presents its projection
to successors and the finite paths of this projection. -/
theorem witnessed_and_reachable (valid : Pattern → Witness → Pattern → Prop)
    {next : ℕ → Pattern → List (Witness × Pattern)}
    (computes : CodeComputable₂ next)
    (lists : ∀ s w t, valid s w t ↔ ∃ n, (w,t) ∈ next n s) :
    EnumerableOnCodes (fun s (p : Witness × Pattern) => valid s p.1 p.2) ∧
    EnumerableOnCodes (fun s t => ∃ w, valid s w t) ∧
    EnumerableOnCodes (Relation.ReflTransGen (fun s t => ∃ w, valid s w t)) := by
  have inj : Function.Injective (code : Witness × Pattern → ℕ) := by
    rintro ⟨w,a⟩ ⟨v,b⟩ h
    obtain ⟨hw,ha⟩ := Nat.pair_eq_pair.mp h
    exact Prod.ext (witness_injective w v hw) (patternCode_injective' ha)
  have terms : CodeComputable₂ (fun n s => (next n s).map Prod.snd) :=
    list_map computes (snd.comp snd)
  have steps (s t : Pattern) : (∃ w, valid s w t) ↔ ∃ n, t ∈ (next n s).map Prod.snd := by
    constructor
    · rintro ⟨w,h⟩
      obtain ⟨n,occurs⟩ := (lists s w t).mp h
      exact ⟨n,List.mem_map.mpr ⟨_,occurs,rfl⟩⟩
    · rintro ⟨n,mem⟩
      obtain ⟨⟨w,y⟩,occurs,rfl⟩ := List.mem_map.mp mem
      exact ⟨w,(lists _ _ _).mpr ⟨n,occurs⟩⟩
  exact ⟨enumerableOnCodes_of_bounded inj computes (fun s p => lists s p.1 p.2),
    enumerableOnCodes_of_bounded patternCode_injective' terms steps,
    paths_enumerable patternCode_injective' terms steps⟩

theorem public_enumerable (hints : List Pattern)
    (computes : CodeComputable₂ (fun n x => steps E L n x hints)) :
    EnumerableOnCodes (fun s (p : Witness × Pattern) => StepValid E L s p.1 p.2) ∧
    EnumerableOnCodes (Step E L) ∧ EnumerableOnCodes (Relation.ReflTransGen (Step E L)) :=
  witnessed_and_reachable (fun x w y => StepValid E L x w y) computes (fun _ _ _ => step_iff E L hints)

/-- A computable domain of requests on which both readings agree.
All three conclusions concern the schematic semantics. The path result
requires the domain check at each departure, including after a rewrite. -/
theorem enumerable_on {accept : Pattern → Bool} {Q : Pattern → Prop}
    (domain : CodeComputable accept) (recognizes : ∀ x, accept x = true ↔ Q x)
    (relations : CodeComputable₂ E.tuples)
    (forward : Inputs.CompatibleOn Q E L .literal .schematic)
    (backward : Inputs.CompatibleOn Q E L .schematic .literal) :
    EnumerableOnCodes (fun s (p : Witness × Pattern) => Q s ∧ StepValid E L s p.1 p.2) ∧
    EnumerableOnCodes (fun s t => ∃ w, Q s ∧ StepValid E L s w t) ∧
    EnumerableOnCodes (Relation.ReflTransGen (fun s t => ∃ w, Q s ∧ StepValid E L s w t)) := by
  let next := fun (n : ℕ) (s : Pattern) => if accept s then stepsAt E L n s else []
  have tracked : CodeComputable₂ next :=
    CodeComputable.ite (domain.comp snd) (EngineCoded.stepsAt_computable E L relations) list_nil
  apply witnessed_and_reachable (fun s w t => Q s ∧ StepValid E L s w t) tracked
  intro x w y
  by_cases inside : Q x
  · have yes := (recognizes x).mpr inside
    simp only [inside,true_and,next,yes,↓reduceIte]
    exact ⟨fun h => ⟨w.depth,mem_stepsAt_of_stepValid E L (backward.step w inside h) le_rfl⟩,
      fun ⟨_,h⟩ => forward.step w inside (stepValid_of_mem_stepsAt E L h)⟩
  · have no := mt (recognizes x).mp inside
    simp [inside,next,no]

#print axioms witnessed_and_reachable
#print axioms public_enumerable
#print axioms enumerable_on

end ScopedSearch

namespace ScopedSearch.Parameter

/-- A single rule with an already supplied argument and no recursion.
The provider can answer a lookup with zero or one matching tuple. -/
def asks : RewriteRule :=
  ⟨"Ask",[],[.relationQuery "known" [.fvar "x"]],.fvar "x",.apply "Yes" [],none⟩

def language := LanguageDef.Source.ofRows "Ask" [] [] [] [asks]
def answer := Pattern.apply "Yes" []
def records (p : Pattern) : Match.Bindings := [("x",p)]
def accept (test : Pattern → Bool) : Engine.RelationEnv where
  tuples _ xs := match xs with
    | [p] => if test p then [[p]] else []
    | _ => []

variable (test : Pattern → Bool)

private theorem left (p : Pattern) :
    Inputs.schematic.matchLeft asks p = [records p] := by
  change (moveBVars 0 0 p).toList.map (fun v => [("x",v)]) = _
  rw [moveBVars,ite_eq_left le_rfl,Nat.sub_self,Substitution.liftBVars_zero]
  rfl

private theorem queried (p : Pattern) :
    Guard.observe (Inputs.schematic.scope (Inputs.schematic.start asks)) (accept test) language
      (records p) (.relationQuery "known" [.fvar "x"]) =
    if test p then [records p] else [] := by
  let f := Inputs.schematic.start asks
  have act : (f.sending (records p) 0 "x" [] f.depth).act p = some p := by
    change moveBVars 0 0 p = some p
    rw [moveBVars,ite_eq_left le_rfl,Nat.sub_self,Substitution.liftBVars_zero]
  have supplied : Guard.offer (some f) (records p) [.fvar "x"] = some [p] := by
    change (do
      let v ← (f.sending (records p) 0 "x" [] f.depth).act p
      let tail ← (some [] : Option (List Pattern))
      pure (v :: tail)) = _
    rw [act]
    rfl
  change Guard.query (some f) (accept test) language (records p) "known" [.fvar "x"] = _
  unfold Guard.query Guard.provided
  rw [supplied]
  have read : Guard.accept (some f) (records p) [.fvar "x"] [p] = [[]] := by
    have same : f.receive (records p) 0 (.fvar "x") p = [[]] := by
      change (if ((f.sending (records p) 0 "x" [] f.depth).act p).any (Frame.agrees p)
        then ([[]] : List Match.Bindings) else []) = _
      rw [act]
      simp [Frame.agrees]
    simp only [Guard.accept,Frame.readFields,same]
    rfl
  change (([] ++ (if test p then [[p]] else []) : List (List Pattern)).flatMap fun tuple =>
    (Guard.accept (some f) (records p) [.fvar "x"] tuple).filterMap (Match.mergeBindings (records p))) = _
  cases test p <;> simp only [Bool.false_eq_true,↓reduceIte,List.nil_append,List.flatMap_cons,
    List.flatMap_nil,read]
  rfl

def proof (p : Pattern) : Witness := .rule 0 (records p) [.base (records p)]

theorem controls (x y : Pattern) (w : Witness) :
    StepValid (accept test) language x w y ↔ test x ∧ y = answer ∧ w = proof x := by
  constructor
  · intro step
    cases step with
    | @rule _ _ k r bs final ws found matched ps out =>
      change [asks][k]? = some r at found
      cases k with
      | zero =>
        cases found
        rw [left] at matched
        obtain rfl := List.mem_singleton.mp matched
        change Inputs.PremisesValid _ _ _ _ _ [.relationQuery "known" [.fvar "x"]] _ _ at ps
        cases ps with
        | cons one tail =>
          cases tail
          cases one with
          | step endpoints _ _ _ _ => cases endpoints
          | base _ read =>
            rw [queried] at read
            split at read
            · rename_i h
              obtain rfl := List.mem_singleton.mp read
              change some answer = some y at out
              exact ⟨h,(Option.some.inj out).symm,rfl⟩
            · contradiction
      | succ k => simp at found
  · rintro ⟨ok,rfl,rfl⟩
    refine .rule (rule := asks) (final := records x) rfl (by rw [left]; simp)
      (.cons (.base rfl ?_) (.nil (records x))) rfl
    rw [queried]
    simp [ok]

theorem steps (x y : Pattern) : Step (accept test) language x y ↔ test x ∧ y = answer :=
  ⟨fun ⟨w,h⟩ => ⟨((controls test x y w).mp h).1,((controls test x y w).mp h).2.1⟩,
   fun ⟨a,b⟩ => ⟨_,(controls test x y _).mpr ⟨a,b,rfl⟩⟩⟩

/-- A computable test supplies a finite code for the public step of
this language, even though its provider is a function parameter. -/
theorem effective (computes : CodeComputable test) :
    EnumerableOnCodes (Step (accept test) language) := by
  let next := fun (_ : ℕ) (x : Pattern) => if test x then [answer] else []
  have coded : CodeComputable₂ next :=
    CodeComputable.ite (computes.comp CodeComputable.snd) (CodeComputable.const [answer])
      CodeComputable.list_nil
  apply enumerableOnCodes_of_bounded patternCode_injective' coded
  intro x y
  rw [steps]
  cases h : test x <;> simp [next,h]

def packet (n : ℕ) : Pattern := .multiLambda (n+1) [] (.bvar 0)

theorem packet_computable : CodeComputable packet :=
  PatternCode.CodeComputable'.multiLambda
    (CodeComputable.nat_add CodeComputable.id (CodeComputable.const 1))
    (CodeComputable.const []) (CodeComputable.const (Pattern.bvar 0))

/-- A mathematical counterexample. There is no algorithm implementing
this provider. Each of its answers individually has a finite size. -/
noncomputable def oracle : Pattern → Bool := by
  classical
  exact fun p => match p with
    | .multiLambda (n+1) _ _ => decide (ComputabilityExamples.doesNotHalt (Denumerable.ofNat Code n))
    | _ => false

theorem no_effective_step : ¬ EnumerableOnCodes (Step (accept oracle) language) := by
  classical
  rintro ⟨pred_,effective,eq⟩
  obtain ⟨track,comp,tracks⟩ := packet_computable
  have re : REPred (fun c : Code => pred_ (track (Encodable.encode c), code answer)) :=
    Partrec.comp effective ((comp.comp Computable.encode).pair (Computable.const _))
  apply ComputablePred.halting_problem_not_re 0
  apply re.of_eq
  intro c
  rw [show track (Encodable.encode c) = code (packet (Encodable.encode c))
    from tracks (Encodable.encode c), eq, steps]
  simp only [packet,oracle,and_true]
  rw [Denumerable.ofNat_encode,decide_eq_true_iff]
  rfl

theorem oracle_not_computable : ¬ CodeComputable oracle :=
  fun h => no_effective_step (effective oracle h)

#print axioms controls
#print axioms effective
#print axioms no_effective_step
end ScopedSearch.Parameter

end Mettapedia.GSLT.Compilation.Correctness
