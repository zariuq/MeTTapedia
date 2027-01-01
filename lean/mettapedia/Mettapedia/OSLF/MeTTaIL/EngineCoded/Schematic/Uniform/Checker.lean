module

public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.Reduct

/-!
# The public checker computed on codes, uniformly in the language

The public checker of a step witness (`ReferenceStep.checkStep`) is the local trace of the witness with the claims it
makes, checked within a fuel bounded by the code of the witness (`Schematic.checkWithin_code`). Here the frame, the
premise and the rule are inputs: the local trace of a premise is a recursion within a fuel on the code of the premise
(`traceRun_eq`), the trace of a list of premises a fold (`premisesTrace_eq`), and the trace of a step witness reads
its rule from the language's list of rules.

So for a family of environments whose tuples are computable on codes and a family of languages whose rules are,
the public checker is computable on codes in the index, the source and the witness (`checkStep_uniform`), and in
the rules, the index, the source and the witness (`checkStep_rules`). Languages with the same rules have the same
checker (`checkStep_language`), so one program checks every step witness of every language, read from its rules
(`one_program_every_language`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform

open Mettapedia.Computability
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (Bindings mergeBindings)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.PatternCode
open Mettapedia.OSLF.MeTTaIL.PatternCode.CodeComputable'
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Witness Frame Inputs isBase stepEndpoints checkStep bindParameter)
open Mettapedia.OSLF.MeTTaIL.EngineCoded (witnessCode lookup_computable stringBEq)
open CodeComputable

/-! ## The code of a premise bounds its bodies -/

theorem premiseCode_body (collection parameter : String) (body : Premise) :
    premiseCode body < premiseCode (.forAll collection parameter body) :=
  ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _)).trans_lt (lt_pair_of_pos (tag := 4) (by omega) _)

/-! ## The local trace of a premise within a fuel -/

section Trace

variable {ι : Type} [Coded ι] (env : ι → RelationEnv) (language : ι → LanguageDef.Source)

/-- What the local trace of a premise reads: the index of the environment, the frame, the bindings, the premise and
the witness. -/
abbrev TraceInput (ι : Type) := ι × Frame × Bindings × Premise × Witness

/-- The local trace at a base premise. -/
def baseTrace (x : TraceInput ι) (result : Bindings) : Option (Bindings × List Claim) :=
  if (isBase x.2.2.2.1 && decide (result ∈ ReferenceStep.Guard.observe (some x.2.1) (env x.1) (language x.1) x.2.2.1
      x.2.2.2.1)) = true then some (result, []) else none

/-- The local trace at a step premise. -/
def stepTraceAt (x : TraceInput ι) (step : Witness) (candidate : Pattern) (matched result : Bindings) :
    Option (Bindings × List Claim) :=
  (stepEndpoints x.2.2.2.1).bind fun ends =>
    (Inputs.schematic.request? x.2.1 x.2.2.1 (Inputs.schematic.level x.2.1 x.2.2.2.1) ends.1 result).bind
      fun instantiated =>
        if (decide (matched ∈ Inputs.schematic.outputs x.2.1 (Inputs.schematic.level x.2.1 x.2.2.2.1) ends.2 candidate
              (Inputs.schematic.enter? x.2.2.1 ends.1 result)) &&
            decide (Inputs.schematic.resolve? x.2.2.1 ends.1 matched result = some result)) = true then
          some (result, [(instantiated, step, candidate)])
        else none

/-- The traces a quantified premise asks for: one per element of its collection. -/
def forAllCalls (x : TraceInput ι) (collection parameter : String) (body : Premise) (bodies : List Witness) :
    List (TraceInput ι) :=
  Option.casesOn (motive := fun _ => List (TraceInput ι)) (elementsOf (x.2.2.1.lookup collection)) [] fun elements =>
    if elements.length = bodies.length then
      List.zipWith (fun element witness => (x.1, Inputs.schematic.localSites x.2.1 collection parameter body,
        bindParameter x.2.2.1 parameter element, body, witness)) elements bodies
    else []

/-- The trace of a quantified premise from the traces of its bodies. -/
def forAllCombine (x : TraceInput ι) (collection : String) (bodies : List Witness)
    (values : List (Option (Bindings × List Claim))) : Option (Bindings × List Claim) :=
  Option.casesOn (motive := fun _ => Option (Bindings × List Claim)) (elementsOf (x.2.2.1.lookup collection)) none
    fun elements => if elements.length = bodies.length then (collect values).map fun claims => (x.2.2.1, claims)
      else none

/-- The calls of the local trace of a premise. -/
def traceCalls (x : TraceInput ι) : List (TraceInput ι) :=
  caseWitness (fun _ => []) (fun _ _ _ _ => []) (fun _ _ _ => []) (fun bodies =>
    casePremise (fun _ => []) (fun _ _ => []) (fun _ => []) (fun _ _ => [])
      (fun collection parameter body => forAllCalls x collection parameter body bodies) x.2.2.2.1) x.2.2.2.2

/-- The local trace of a premise from the traces of its calls. -/
def traceCombine (x : TraceInput ι) (values : List (Option (Bindings × List Claim))) :
    Option (Bindings × List Claim) :=
  caseWitness (fun result => baseTrace env language x result)
    (fun step candidate matched result => stepTraceAt x step candidate matched result) (fun _ _ _ => none)
    (fun bodies => casePremise (fun _ => none) (fun _ _ => none) (fun _ => none) (fun _ _ => none)
      (fun collection _ _ => forAllCombine x collection bodies values) x.2.2.2.1) x.2.2.2.2

/-- The local trace of a premise within a fuel. -/
def traceRun : ℕ → TraceInput ι → Option (Bindings × List Claim)
  | 0, x => traceCombine env language x []
  | n + 1, x => traceCombine env language x ((traceCalls x).map (traceRun n))

omit [Coded ι] in
theorem baseTrace_eq (x : TraceInput ι) (result : Bindings) :
    baseTrace env language x result =
      premiseTrace (env x.1) (language x.1) x.2.1 x.2.2.1 x.2.2.2.1 (.base result) := by
  unfold baseTrace
  simp only [premiseTrace, Bool.and_eq_true, decide_eq_true_eq]

omit [Coded ι] in
theorem stepTraceAt_eq (x : TraceInput ι) (step : Witness) (candidate : Pattern) (matched result : Bindings) :
    stepTraceAt x step candidate matched result =
      premiseTrace (env x.1) (language x.1) x.2.1 x.2.2.1 x.2.2.2.1 (.premiseStep step candidate matched result) := by
  unfold stepTraceAt
  simp only [premiseTrace]
  cases stepEndpoints x.2.2.2.1 with
  | none => rfl
  | some ends =>
      obtain ⟨source, target⟩ := ends
      simp only [Option.bind_some]
      cases Inputs.schematic.request? x.2.1 x.2.2.1 (Inputs.schematic.level x.2.1 x.2.2.2.1) source result with
      | none => rfl
      | some instantiated => simp only [Option.bind_some, Bool.and_eq_true, decide_eq_true_eq]

omit [Coded ι] in
/-- **Within a fuel beyond the code of the premise, the run is the local trace.** -/
theorem traceRun_eq : ∀ (n : ℕ) (x : TraceInput ι), premiseCode x.2.2.2.1 < n →
    traceRun env language n x = premiseTrace (env x.1) (language x.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  | 0, _, impossible => absurd impossible (Nat.not_lt_zero _)
  | n + 1, x, bounded => by
      rcases x with ⟨i, f, bs, premise, witness⟩
      simp only [traceRun]
      cases witness with
      | base result => exact baseTrace_eq env language (i, f, bs, premise, .base result) result
      | premiseStep step candidate matched result =>
          exact stepTraceAt_eq env language (i, f, bs, premise, .premiseStep step candidate matched result) step
            candidate matched result
      | rule index initial witnesses => cases premise <;> rfl
      | forAll bodies =>
          cases premise with
          | forAll collection parameter body =>
              simp only [traceCombine, traceCalls, caseWitness, casePremise, forAllCalls, forAllCombine, premiseTrace]
              cases elementsOf (bs.lookup collection) with
              | none => rfl
              | some elements =>
                  simp only []
                  by_cases same : elements.length = bodies.length
                  · simp only [same, ↓reduceIte, List.map_zipWith]
                    congr 2
                    congr 1
                    funext element witness
                    exact traceRun_eq n _ (Nat.lt_of_lt_of_le (premiseCode_body collection parameter body)
                      (Nat.lt_succ_iff.mp bounded))
                  · simp only [same, ↓reduceIte]
          | _ => rfl

theorem bindParameter_computable' :
    CodeComputable fun x : Bindings × String × Pattern => bindParameter x.1 x.2.1 x.2.2 :=
  (list_cons (pair (fst.comp snd) (snd.comp snd))
    (list_filter (test := fun (x : Bindings × String × Pattern) (entry : String × Pattern) => entry.1 != x.2.1) fst
      (CodeComputable.not (stringBEq.comp (pair (fst.comp snd) (fst.comp (snd.comp fst))))))).of_eq fun _ => rfl

/-- What a quantified premise reads: the trace input, the collection, the parameter, the body and the bodies. -/
abbrev ForAllInput (ι : Type) := TraceInput ι × String × String × Premise × List Witness

/-- The trace input of one body of a quantified premise, at one element of its collection. -/
def bodyInput (y : ForAllInput ι) (element : Pattern) (witness : Witness) : TraceInput ι :=
  (y.1.1, Inputs.schematic.localSites y.1.2.1 y.2.1 y.2.2.1 y.2.2.2.1, bindParameter y.1.2.2.1 y.2.2.1 element,
    y.2.2.2.1, witness)

/-- The trace inputs of the bodies of a quantified premise, from the elements of its collection. -/
def bodyInputs (y : ForAllInput ι) (elements : List Pattern) : List (TraceInput ι) :=
  if elements.length = y.2.2.2.2.length then List.zipWith (bodyInput y) elements y.2.2.2.2 else []

theorem bodyInput_computable :
    CodeComputable fun w : ForAllInput ι × Pattern × Witness => bodyInput w.1 w.2.1 w.2.2 :=
  (pair (fst.comp (fst.comp fst)) (pair (localSites_computable.comp (pair (fst.comp (snd.comp (fst.comp fst)))
      (pair (fst.comp (snd.comp fst)) (pair (fst.comp (snd.comp (snd.comp fst)))
        (fst.comp (snd.comp (snd.comp (snd.comp fst))))))))
    (pair (bindParameter_computable'.comp (pair (fst.comp (snd.comp (snd.comp (fst.comp fst))))
        (pair (fst.comp (snd.comp (snd.comp fst))) (fst.comp snd))))
      (pair (fst.comp (snd.comp (snd.comp (snd.comp fst)))) (snd.comp snd))))).of_eq fun _ => rfl

theorem bodyInputs_computable : CodeComputable₂ (bodyInputs (ι := ι)) :=
  (CodeComputable.ite (nat_eq (list_length snd) (list_length (snd.comp (snd.comp (snd.comp (snd.comp fst))))))
    (list_zipWith (combine := fun (z : ForAllInput ι × List Pattern) (element : Pattern) (witness : Witness) =>
        bodyInput z.1 element witness) (.bvar 0) (.base []) snd (snd.comp (snd.comp (snd.comp (snd.comp fst))))
      (bodyInput_computable.comp (pair (fst.comp fst) snd)))
    (const [])).of_eq fun z => by
    unfold bodyInputs
    by_cases same : z.2.length = z.1.2.2.2.2.length <;> simp [same]

theorem forAllCalls_computable :
    CodeComputable fun y : ForAllInput ι => forAllCalls y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2 :=
  (option_casesOn (onNone := fun _ => ([] : List (TraceInput ι))) (onSome := bodyInputs)
    (elementsOf_computable.comp (lookup_computable.comp (pair (fst.comp (snd.comp (snd.comp fst))) (fst.comp snd))))
    (const []) bodyInputs_computable).of_eq fun _ => rfl

theorem forAllCombine_computable :
    CodeComputable fun y : (TraceInput ι × String × List Witness) × List (Option (Bindings × List Claim)) =>
      forAllCombine y.1.1 y.1.2.1 y.1.2.2 y.2 :=
  option_casesOn (onNone := fun _ => (none : Option (Bindings × List Claim)))
    (onSome := fun (y : (TraceInput ι × String × List Witness) × List (Option (Bindings × List Claim)))
      (elements : List Pattern) => if elements.length = y.1.2.2.length then
        (collect y.2).map fun claims => (y.1.1.2.2.1, claims) else none)
    (elementsOf_computable.comp (lookup_computable.comp (pair (fst.comp (snd.comp (snd.comp (fst.comp fst))))
      (fst.comp (snd.comp fst)))))
    (const none)
    ((CodeComputable.ite (nat_eq (list_length snd) (list_length (snd.comp (snd.comp (fst.comp fst)))))
      (option_map (image := fun (z : ((TraceInput ι × String × List Witness) × List (Option (Bindings × List Claim))) ×
          List Pattern) (claims : List Claim) => (z.1.1.1.2.2.1, claims))
        (collect_computable.comp (snd.comp fst))
        (pair (fst.comp (snd.comp (snd.comp (fst.comp (fst.comp (fst.comp fst)))))) snd))
      (const none)).of_eq fun z => by
        by_cases same : z.2.length = z.1.1.2.2.length <;> simp [same])

theorem traceCalls_computable : CodeComputable (traceCalls (ι := ι)) :=
  witness_cases (witness := fun x : TraceInput ι => x.2.2.2.2) (snd.comp (snd.comp (snd.comp snd))) (const [])
    (const []) (const [])
    (premise_cases (premise := fun y : TraceInput ι × List Witness => y.1.2.2.2.1)
      (fst.comp (snd.comp (snd.comp (snd.comp fst)))) (const []) (const []) (const []) (const [])
      (forAllCalls_computable.comp (pair (fst.comp fst) (pair (fst.comp snd) (pair (fst.comp (snd.comp snd))
        (pair (snd.comp (snd.comp snd)) (snd.comp fst)))))))

/-- What the trace of a step premise reads: the trace input, then the step witness, the candidate, the matched and
the resulting bindings. -/
abbrev StepTraceInput (ι : Type) := TraceInput ι × Witness × Pattern × Bindings × Bindings

/-- Whether the reply of a step premise at its endpoints is the one claimed. -/
def repliedAt (z : StepTraceInput ι × (Pattern × Pattern)) : Bool :=
  decide (z.1.2.2.2.1 ∈ Inputs.schematic.outputs z.1.1.2.1 (Inputs.schematic.level z.1.1.2.1 z.1.1.2.2.2.1) z.2.2
      z.1.2.2.1 (Inputs.schematic.enter? z.1.1.2.2.1 z.2.1 z.1.2.2.2.2)) &&
    decide (Inputs.schematic.resolve? z.1.1.2.2.1 z.2.1 z.1.2.2.2.1 z.1.2.2.2.2 = some z.1.2.2.2.2)

/-- The trace of a step premise at its endpoints and its instantiated request. -/
def answeredAt (z : StepTraceInput ι × (Pattern × Pattern)) (instantiated : Pattern) :
    Option (Bindings × List Claim) :=
  if repliedAt z = true then some (z.1.2.2.2.2, [(instantiated, z.1.2.1, z.1.2.2.1)]) else none

/-- The trace of a step premise at its endpoints. -/
def requestedAt (z : StepTraceInput ι × (Pattern × Pattern)) : Option (Bindings × List Claim) :=
  (Inputs.schematic.request? z.1.1.2.1 z.1.1.2.2.1 (Inputs.schematic.level z.1.1.2.1 z.1.1.2.2.2.1) z.2.1
    z.1.2.2.2.2).bind (answeredAt z)

theorem repliedAt_computable : CodeComputable (repliedAt (ι := ι)) := by
  have frame : CodeComputable fun z : StepTraceInput ι × (Pattern × Pattern) => z.1.1.2.1 :=
    fst.comp (snd.comp (fst.comp fst))
  have bs : CodeComputable fun z : StepTraceInput ι × (Pattern × Pattern) => z.1.1.2.2.1 :=
    fst.comp (snd.comp (snd.comp (fst.comp fst)))
  have premise : CodeComputable fun z : StepTraceInput ι × (Pattern × Pattern) => z.1.1.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp (fst.comp fst))))
  have matched : CodeComputable fun z : StepTraceInput ι × (Pattern × Pattern) => z.1.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp fst)))
  have result : CodeComputable fun z : StepTraceInput ι × (Pattern × Pattern) => z.1.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp fst)))
  exact (CodeComputable.and (mem_computable bindings_injective (outputs_computable'.comp (pair frame
      (pair (level_computable.comp (pair frame premise)) (pair (snd.comp snd) (pair (fst.comp (snd.comp (snd.comp fst)))
        (enter_computable'.comp (pair bs (pair (fst.comp snd) result)))))))) matched)
    ((beq_of_injective (option_code_injective bindings_injective)).comp (pair (resolve_computable'.comp
      (pair bs (pair (fst.comp snd) (pair matched result)))) (option_some result)))).of_eq fun _ => rfl

theorem answeredAt_computable : CodeComputable₂ (answeredAt (ι := ι)) :=
  (CodeComputable.ite (repliedAt_computable.comp fst)
    (option_some (pair (snd.comp (snd.comp (snd.comp (snd.comp (fst.comp fst))))) (list_cons (pair snd
      (pair (fst.comp (snd.comp (fst.comp fst))) (fst.comp (snd.comp (snd.comp (fst.comp fst)))))) (const []))))
    (const none)).of_eq fun _ => rfl

theorem requestedAt_computable : CodeComputable (requestedAt (ι := ι)) :=
  (bindOf (fun (z : StepTraceInput ι × (Pattern × Pattern)) (instantiated : Pattern) => answeredAt z instantiated)
    (request_computable'.comp (pair (fst.comp (snd.comp (fst.comp fst))) (pair
      (fst.comp (snd.comp (snd.comp (fst.comp fst))))
      (pair (level_computable.comp (pair (fst.comp (snd.comp (fst.comp fst)))
        (fst.comp (snd.comp (snd.comp (snd.comp (fst.comp fst)))))))
        (pair (fst.comp snd) (snd.comp (snd.comp (snd.comp (snd.comp fst)))))))))
    answeredAt_computable).of_eq fun _ => rfl

theorem stepTraceAt_computable :
    CodeComputable fun y : StepTraceInput ι => stepTraceAt y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2 :=
  (bindOf (fun (y : StepTraceInput ι) (ends : Pattern × Pattern) => requestedAt (y, ends))
    (stepEndpoints_computable.comp (fst.comp (snd.comp (snd.comp (snd.comp fst)))))
    (requestedAt_computable.comp (pair fst snd))).of_eq fun _ => rfl

variable (relations : TuplesComputable env)
include relations

theorem baseTrace_computable :
    CodeComputable fun y : TraceInput ι × Bindings => baseTrace env language y.1 y.2 :=
  CodeComputable.ite (CodeComputable.and (isBase_computable.comp (fst.comp (snd.comp (snd.comp (snd.comp fst)))))
      (mem_computable bindings_injective ((observe_computable' relations language).comp (pair (fst.comp fst)
        (pair (fst.comp (snd.comp fst)) (pair (fst.comp (snd.comp (snd.comp fst)))
          (fst.comp (snd.comp (snd.comp (snd.comp fst)))))))) snd))
    (option_some (pair snd (const []))) (const none)

theorem traceCombine_computable :
    CodeComputable fun y : TraceInput ι × List (Option (Bindings × List Claim)) => traceCombine env language y.1 y.2 :=
  witness_cases (witness := fun y : TraceInput ι × List (Option (Bindings × List Claim)) => y.1.2.2.2.2)
    (onBase := fun y result => baseTrace env language y.1 result)
    (onStep := fun y step candidate matched result => stepTraceAt y.1 step candidate matched result)
    (onRule := fun _ _ _ _ => none)
    (onForAll := fun y bodies => casePremise (fun _ => none) (fun _ _ => none) (fun _ => none) (fun _ _ => none)
      (fun collection _ _ => forAllCombine y.1 collection bodies y.2) y.1.2.2.2.1)
    (snd.comp (snd.comp (snd.comp (snd.comp fst))))
    ((baseTrace_computable env language relations).comp (pair (fst.comp fst) snd))
    (stepTraceAt_computable.comp (pair (fst.comp fst) snd)) (const none)
    (premise_cases (premise := fun z : (TraceInput ι × List (Option (Bindings × List Claim))) × List Witness =>
        z.1.1.2.2.2.1)
      (fst.comp (snd.comp (snd.comp (snd.comp (fst.comp fst))))) (const none) (const none) (const none) (const none)
      (forAllCombine_computable.comp (pair (pair (fst.comp (fst.comp fst)) (pair (fst.comp snd) (snd.comp fst)))
        (snd.comp (fst.comp fst)))))

/-- **The local trace of a premise is computable on codes** in the index of the environment, the frame, the
bindings, the premise and the witness. -/
theorem premiseTrace_uniform :
    CodeComputable fun x : TraceInput ι => premiseTrace (env x.1) (language x.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 :=
  ((fuel (run := traceRun env language) (base := fun (x : TraceInput ι) => traceCombine env language x [])
    (calls := fun (_ : ℕ) (x : TraceInput ι) => traceCalls x)
    (combine := fun (_ : ℕ) (x : TraceInput ι) values => traceCombine env language x values)
    (fun _ => rfl) (fun _ _ => rfl)
    ((traceCombine_computable env language relations).comp (pair CodeComputable.id (const [])))
    (traceCalls_computable.comp snd) ((traceCombine_computable env language relations).comp snd)).comp
    (pair (nat_add (code'.comp (fst.comp (snd.comp (snd.comp snd)))) (const 1)) CodeComputable.id)).of_eq fun x =>
    traceRun_eq env language _ x (Nat.lt_succ_self _)

end Trace

/-! ## The trace of a list of premises -/

section Premises

variable {ι : Type} [Coded ι] (env : ι → RelationEnv) (language : ι → LanguageDef.Source)

/-- One step of the trace of a list of premises: the trace of the next premise at the current frame. -/
def premisesStep (i : ι) (state : Option (Frame × Bindings × List Claim)) (item : Premise × Witness) :
    Option (Frame × Bindings × List Claim) :=
  state.bind fun s => (premiseTrace (env i) (language i) s.1 s.2.1 item.1 item.2).map fun first =>
    (Inputs.schematic.next s.1, first.1, s.2.2 ++ first.2)

omit [Coded ι] in
theorem premisesStep_none (i : ι) : ∀ items : List (Premise × Witness),
    items.foldl (premisesStep env language i) none = none
  | [] => rfl
  | _ :: items => premisesStep_none i items

omit [Coded ι] in
theorem premisesTrace_fold (i : ι) : ∀ (premises : List Premise) (witnesses : List Witness) (f : Frame)
    (bs : Bindings) (claims : List Claim), premises.length = witnesses.length →
      ((premises.zip witnesses).foldl (premisesStep env language i) (some (f, bs, claims))).map
          (fun s => (s.2.1, s.2.2)) =
        (premisesTrace (env i) (language i) f bs premises witnesses).map fun r => (r.1, claims ++ r.2)
  | [], [], f, bs, claims, _ => by simp [premisesTrace]
  | [], _ :: _, _, _, _, same => absurd same (by simp)
  | _ :: _, [], _, _, _, same => absurd same (by simp)
  | premise :: premises, witness :: witnesses, f, bs, claims, same => by
      simp only [List.zip_cons_cons, List.foldl_cons, premisesStep, Option.bind_some, premisesTrace]
      cases first : premiseTrace (env i) (language i) f bs premise witness with
      | none => simp only [Option.map_none, premisesStep_none, Option.bind_none]
      | some found =>
          simp only [Option.map_some, Option.bind_some]
          rw [premisesTrace_fold i premises witnesses _ found.1 (claims ++ found.2) (by simpa using same)]
          cases premisesTrace (env i) (language i) (Inputs.schematic.next f) found.1 premises witnesses with
          | none => rfl
          | some r => simp [List.append_assoc]

omit [Coded ι] in
theorem premisesTrace_mismatch (i : ι) : ∀ (premises : List Premise) (witnesses : List Witness) (f : Frame)
    (bs : Bindings), premises.length ≠ witnesses.length → premisesTrace (env i) (language i) f bs premises witnesses = none
  | [], [], _, _, differ => absurd rfl differ
  | [], _ :: _, _, _, _ => by simp [premisesTrace]
  | _ :: _, [], _, _, _ => by simp [premisesTrace]
  | premise :: premises, witness :: witnesses, f, bs, differ => by
      simp only [premisesTrace]
      cases premiseTrace (env i) (language i) f bs premise witness with
      | none => rfl
      | some found =>
          simp only [Option.bind_some]
          rw [premisesTrace_mismatch i premises witnesses _ _ (by simpa using differ)]
          rfl

omit [Coded ι] in
theorem premisesTrace_eq (i : ι) (f : Frame) (bs : Bindings) (premises : List Premise) (witnesses : List Witness) :
    premisesTrace (env i) (language i) f bs premises witnesses =
      if premises.length = witnesses.length then
        ((premises.zip witnesses).foldl (premisesStep env language i) (some (f, bs, []))).map fun s => (s.2.1, s.2.2)
      else none := by
  by_cases same : premises.length = witnesses.length
  · rw [ite_eq_left same, premisesTrace_fold env language i premises witnesses f bs [] same]
    cases premisesTrace (env i) (language i) f bs premises witnesses <;> simp
  · rw [ite_eq_right same, premisesTrace_mismatch env language i premises witnesses f bs same]

variable (relations : TuplesComputable env)
include relations

theorem premisesStep_computable :
    CodeComputable fun x : ι × Option (Frame × Bindings × List Claim) × (Premise × Witness) =>
      premisesStep env language x.1 x.2.1 x.2.2 :=
  bindOf (fun (x : ι × Option (Frame × Bindings × List Claim) × (Premise × Witness)) s =>
      (premiseTrace (env x.1) (language x.1) s.1 s.2.1 x.2.2.1 x.2.2.2).map fun first =>
        (Inputs.schematic.next s.1, first.1, s.2.2 ++ first.2))
    (fst.comp snd)
    (option_map (image := fun (y : (ι × Option (Frame × Bindings × List Claim) × (Premise × Witness)) ×
        (Frame × Bindings × List Claim)) (first : Bindings × List Claim) =>
        (Inputs.schematic.next y.2.1, first.1, y.2.2.2 ++ first.2))
      ((premiseTrace_uniform env language relations).comp (pair (fst.comp fst) (pair (fst.comp snd) (pair
        (fst.comp (snd.comp snd)) (pair (fst.comp (snd.comp (snd.comp fst))) (snd.comp (snd.comp (snd.comp fst))))))))
      (pair (next_computable'.comp (fst.comp (snd.comp fst))) (pair (fst.comp snd)
        (list_append (snd.comp (snd.comp (snd.comp fst))) (snd.comp snd)))))

/-- **The local trace of a list of premises is computable on codes** in the index, the frame, the bindings, the
premises and the witnesses. -/
theorem premisesTrace_uniform :
    CodeComputable fun x : ι × Frame × Bindings × List Premise × List Witness =>
      premisesTrace (env x.1) (language x.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have zipped : CodeComputable fun x : ι × Frame × Bindings × List Premise × List Witness => x.2.2.2.1.zip x.2.2.2.2 :=
    (list_zipWith (combine := fun (_ : ι × Frame × Bindings × List Premise × List Witness) (premise : Premise)
        (witness : Witness) => (premise, witness)) (Premise.freshness ⟨"", .bvar 0⟩) (.base [])
      (fst.comp (snd.comp (snd.comp snd))) (snd.comp (snd.comp (snd.comp snd))) (pair (fst.comp snd) (snd.comp snd))).of_eq
      fun _ => rfl
  refine (CodeComputable.ite (nat_eq (list_length (fst.comp (snd.comp (snd.comp snd))))
      (list_length (snd.comp (snd.comp (snd.comp snd)))))
    (option_map (image := fun (_ : ι × Frame × Bindings × List Premise × List Witness)
        (s : Frame × Bindings × List Claim) => (s.2.1, s.2.2))
      (list_foldl (start := fun (x : ι × Frame × Bindings × List Premise × List Witness) =>
          some (x.2.1, x.2.2.1, ([] : List Claim)))
        (step := fun (x : ι × Frame × Bindings × List Premise × List Witness)
          (state : Option (Frame × Bindings × List Claim)) (item : Premise × Witness) =>
            premisesStep env language x.1 state item) zipped
        (option_some (pair (fst.comp snd) (pair (fst.comp (snd.comp snd)) (const []))))
        ((premisesStep_computable env language relations).comp (pair (fst.comp fst) snd) |>.of_eq fun _ => rfl))
      (pair (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))))
    (const none)).of_eq fun x => ?_
  rw [premisesTrace_eq env language]
  by_cases same : x.2.2.2.1.length = x.2.2.2.2.length <;> simp [same]

end Premises

/-! ## The trace of a rule and of a step witness -/

section Steps

variable {ι : Type} [Coded ι] {env : ι → RelationEnv} {language : ι → LanguageDef.Source}
variable (relations : TuplesComputable env)
include relations

/-- **The local trace of a rule instance is computable on codes** in the index, the rule, the source, the initial
bindings and the witnesses. -/
theorem ruleTrace_uniform :
    CodeComputable fun x : ι × RewriteRule × Pattern × Bindings × List Witness =>
      ruleTrace (env x.1) (language x.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have rule : CodeComputable fun x : ι × RewriteRule × Pattern × Bindings × List Witness => x.2.1 := fst.comp snd
  have traced : CodeComputable fun x : ι × RewriteRule × Pattern × Bindings × List Witness =>
      premisesTrace (env x.1) (language x.1) (Inputs.schematic.start x.2.1) x.2.2.2.1 x.2.1.premises x.2.2.2.2 :=
    (premisesTrace_uniform env language relations).comp (pair fst (pair (start_computable'.comp rule) (pair
      (fst.comp (snd.comp (snd.comp snd))) (pair (rule_premises.comp rule) (snd.comp (snd.comp (snd.comp snd)))))))
  refine (CodeComputable.ite (list_contains bindings_injective (matchLeft_computable'.comp (pair rule
      (fst.comp (snd.comp snd)))) (fst.comp (snd.comp (snd.comp snd))))
    (bindOf (fun (x : ι × RewriteRule × Pattern × Bindings × List Witness) final =>
        (ReferenceStep.ruleReduct? x.2.1 final.1 .schematic).map fun target => (target, final.2)) traced
      (option_map (image := fun (y : (ι × RewriteRule × Pattern × Bindings × List Witness) × (Bindings × List Claim))
          (target : Pattern) => (target, y.2.2))
        (ruleReduct_computable'.comp (pair (rule.comp fst) (fst.comp snd)))
        (pair snd (snd.comp (snd.comp fst)))))
    (const none)).of_eq fun x => ?_
  simp [ruleTrace]

/-- What a step trace reads: the index, the rules, the source and the witness. -/
abbrev StepInput (ι : Type) := ι × Pattern × Witness

/-- **The local trace of a step witness is computable on codes** in the index, the source and the witness, for a
family of languages whose rules are. -/
theorem stepTrace_uniform (rewrites : CodeComputable fun i => (language i).rewrites) :
    CodeComputable fun x : StepInput ι => stepTrace (env x.1) (language x.1) x.2.1 x.2.2 := by
  have ruled : CodeComputable fun y : (StepInput ι × ℕ × Bindings × List Witness) × RewriteRule =>
      ruleTrace (env y.1.1.1) (language y.1.1.1) y.2 y.1.1.2.1 y.1.2.2.1 y.1.2.2.2 :=
    (ruleTrace_uniform relations).comp (pair (fst.comp (fst.comp fst)) (pair snd (pair (fst.comp (snd.comp (fst.comp fst)))
      (pair (fst.comp (snd.comp (snd.comp fst))) (snd.comp (snd.comp (snd.comp fst)))))))
  refine (witness_cases (witness := fun x : StepInput ι => x.2.2)
    (onBase := fun _ _ => (none : Option (Pattern × List Claim))) (onStep := fun _ _ _ _ _ => none)
    (onRule := fun x index initial witnesses => Option.casesOn (motive := fun _ => Option (Pattern × List Claim))
      ((language x.1).rewrites[index]?) none fun rule =>
        ruleTrace (env x.1) (language x.1) rule x.2.1 initial witnesses)
    (onForAll := fun _ _ => none) (snd.comp snd) (const none) (const none)
    (option_casesOn (getElem?_computable (rewrites.comp (fst.comp fst)) (fst.comp snd)) (const none) ruled)
    (const none)).of_eq fun x => ?_
  rcases x with ⟨i, source, witness⟩
  cases witness with
  | rule index initial witnesses =>
      simp only [caseWitness, stepTrace]
      cases (language i).rewrites[index]? <;> rfl
  | _ => rfl

/-- **The public checker within a fuel is computable on codes, uniformly in the language.** -/
theorem checkWithin_uniform (rewrites : CodeComputable fun i => (language i).rewrites) :
    CodeComputable fun x : ℕ × StepInput ι => checkWithin (env x.2.1) (language x.2.1) x.1 (x.2.2.1, x.2.2.2) := by
  have traced := stepTrace_uniform relations rewrites
  have calls : CodeComputable fun x : StepInput ι =>
      (claimCalls (env x.1) (language x.1) (x.2.1, x.2.2)).map fun call => (x.1, call.1, call.2) :=
    (option_casesOn (onNone := fun _ => ([] : List (StepInput ι)))
      (onSome := fun (x : StepInput ι) (found : Pattern × List Claim) => found.2.map fun claim => (x.1, claim.1, claim.2.1))
      traced (const [])
      (list_map (image := fun (y : StepInput ι × (Pattern × List Claim)) (claim : Claim) =>
          (y.1.1, claim.1, claim.2.1)) (snd.comp snd)
        (pair (fst.comp (fst.comp fst)) (pair (fst.comp snd) (fst.comp (snd.comp snd)))))).of_eq fun x => by
      simp only [claimCalls]
      cases stepTrace (env x.1) (language x.1) x.2.1 x.2.2 with
      | none => rfl
      | some found => simp [List.map_map, Function.comp_def]
  have judged : CodeComputable fun x : ℕ × StepInput ι × List (Option Pattern) =>
      verdict (env x.2.1.1) (language x.2.1.1) (x.2.1.2.1, x.2.1.2.2) x.2.2 :=
    (option_casesOn (onNone := fun _ => (none : Option Pattern))
      (onSome := fun (x : ℕ × StepInput ι × List (Option Pattern)) (found : Pattern × List Claim) =>
        if x.2.2 = found.2.map (fun claim => some claim.2.2) then some found.1 else none)
      (traced.comp (fst.comp snd)) (const none)
      ((CodeComputable.ite ((beq_of_injective (list_code_injective (option_code_injective patternCode_injective'))).comp
          (pair (snd.comp (snd.comp fst)) (list_map (image := fun _ (claim : Claim) => some claim.2.2) (snd.comp snd)
            (option_some (snd.comp (snd.comp snd))))))
        (option_some (fst.comp snd)) (const none)).of_eq fun _ => by simp only [decide_eq_true_eq])).of_eq fun x => by
      simp only [verdict]
      cases stepTrace (env x.2.1.1) (language x.2.1.1) x.2.1.2.1 x.2.1.2.2 <;> rfl
  exact (CodeComputable.fuel (run := fun fuel (x : StepInput ι) => checkWithin (env x.1) (language x.1) fuel
      (x.2.1, x.2.2)) (base := fun (_ : StepInput ι) => none)
    (calls := fun (_ : ℕ) (x : StepInput ι) =>
      (claimCalls (env x.1) (language x.1) (x.2.1, x.2.2)).map fun call => (x.1, call.1, call.2))
    (combine := fun (_ : ℕ) (x : StepInput ι) answers => verdict (env x.1) (language x.1) (x.2.1, x.2.2) answers)
    (fun _ => rfl)
    (fun fuel x => by simp only [checkWithin, List.map_map]; rfl)
    (const none) (calls.comp snd) judged).of_eq fun _ => rfl

/-- **The public checker is computable on codes, uniformly in the language**: for a family of environments whose
tuples are computable on codes and a family of languages whose rules are, in the index, the source and the
witness. -/
theorem checkStep_uniform (rewrites : CodeComputable fun i => (language i).rewrites) :
    CodeComputable fun x : StepInput ι => checkStep (env x.1) (language x.1) x.2.1 x.2.2 :=
  ((checkWithin_uniform relations rewrites).comp (pair (nat_add (code'.comp (snd.comp snd)) (const 1))
    CodeComputable.id)).of_eq fun x =>
    checkWithin_code (env x.1) (language x.1) _ x.2.1 x.2.2 (Nat.lt_succ_self _)

end Steps

/-- **One program checks every step witness of every language**: for any language and a family of environments whose
tuples are computable on codes, the public checker of the language with the given rules is computable on codes in the
rules, the index, the source and the witness. -/
theorem checkStep_rules {ι : Type} [Coded ι] {env : ι → RelationEnv} (relations : TuplesComputable env)
    (base : LanguageDef.Source) :
    CodeComputable fun x : List RewriteRule × ι × Pattern × Witness =>
      checkStep (env x.2.1) { base with rewrites := x.1 } x.2.2.1 x.2.2.2 :=
  ((checkStep_uniform (ι := List RewriteRule × ι) (env := fun p => env p.2)
    (language := fun p => { base with rewrites := p.1 }) (relations.comp (pair (snd.comp fst) snd))
    (fst : CodeComputable fun p : List RewriteRule × ι => p.1)).comp
    (pair (pair fst (fst.comp snd)) (snd.comp snd))).of_eq fun _ => rfl

/-- **The public checker of one language is computable on codes**, in the index of the environment, the source and
the witness, when the tuples of the environments are: the constant family of languages in `checkStep_uniform`. -/
theorem _root_.Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.checkStep_computable {ι : Type} [Coded ι]
    {env : ι → RelationEnv} (language : LanguageDef.Source) (relations : TuplesComputable env) :
    CodeComputable fun x : ι × Pattern × Witness => checkStep (env x.1) language x.2.1 x.2.2 :=
  checkStep_uniform (language := fun _ => language) relations (const language.rewrites)

/-! ## The checker reads a language only through its rules -/

-- `observe_language` through `checkStep_language` and `one_program_every_language` adapt the proofs of a review
-- probe of this module.

section Rules

variable (E : RelationEnv) {L L' : LanguageDef.Source}

theorem observe_language (f : Frame) (bs : Bindings) (p : Premise) :
    ReferenceStep.Guard.observe (some f) E L bs p = ReferenceStep.Guard.observe (some f) E L' bs p := by
  cases p <;> rfl

theorem premiseTrace_language : ∀ (p : Premise) (f : Frame) (bs : Bindings) (w : Witness),
    premiseTrace E L f bs p w = premiseTrace E L' f bs p w := by
  intro p
  induction p with
  | forAll collection parameter body ih =>
      intro f bs w
      cases w with
      | base result => simp only [premiseTrace, observe_language E (L := L) (L' := L')]
      | premiseStep step candidate matched result => simp only [premiseTrace]
      | rule index initial witnesses => simp only [premiseTrace]
      | forAll bodies => simp only [premiseTrace, ih]
  | _ =>
      intro f bs w
      cases w <;> simp only [premiseTrace, observe_language E (L := L) (L' := L')]

theorem premisesTrace_language : ∀ (ps : List Premise) (f : Frame) (bs : Bindings) (ws : List Witness),
    premisesTrace E L f bs ps ws = premisesTrace E L' f bs ps ws
  | [], _, _, [] => rfl
  | [], _, _, _ :: _ => rfl
  | _ :: _, _, _, [] => rfl
  | p :: ps, f, bs, w :: ws => by
      simp only [premisesTrace, premiseTrace_language E (L := L) (L' := L') p f bs w, premisesTrace_language ps]

theorem stepTrace_language (same : L.rewrites = L'.rewrites) (s : Pattern) (w : Witness) :
    stepTrace E L s w = stepTrace E L' s w := by
  cases w with
  | rule index initial witnesses =>
      simp only [stepTrace, same]
      cases L'.rewrites[index]? with
      | none => rfl
      | some rule => simp only [ruleTrace, premisesTrace_language E (L := L) (L' := L')]
  | _ => rfl

theorem checkWithin_language (same : L.rewrites = L'.rewrites) :
    ∀ n : ℕ, checkWithin E L n = checkWithin E L' n
  | 0 => rfl
  | n + 1 => by
      funext x
      simp only [checkWithin, verdict, claimCalls, stepTrace_language E same x.1 x.2, checkWithin_language same n]
      rfl

/-- **The public checker depends on a language only through its rules**: languages with the same rules have the same
checker. -/
theorem checkStep_language (same : L.rewrites = L'.rewrites) (s : Pattern) (w : Witness) :
    checkStep E L s w = checkStep E L' s w := by
  rw [← checkWithin_code E L _ s w (Nat.lt_succ_self _), ← checkWithin_code E L' _ s w (Nat.lt_succ_self _),
    checkWithin_language E same]

end Rules

/-- **One program checks every witness of every language**, reading the language from its rules: a single computable
function on codes takes the code of the rules, the index, the source and the witness to the code of the verdict. -/
theorem one_program_every_language {ι : Type} [Coded ι] {env : ι → RelationEnv} (relations : TuplesComputable env) :
    ∃ track : ℕ → ℕ, Computable track ∧ ∀ (L : LanguageDef.Source) (i : ι) (s : Pattern) (w : Witness),
      track (code (L.rewrites, i, s, w)) = code (checkStep (env i) L s w) := by
  obtain ⟨track, computable, tracks⟩ := checkStep_rules relations (LanguageDef.Source.empty "")
  refine ⟨track, computable, fun L i s w => ?_⟩
  rw [tracks (L.rewrites, i, s, w)]
  exact congrArg Coded.code
    (checkStep_language (env i) (L := { LanguageDef.Source.empty "" with rewrites := L.rewrites }) (L' := L) rfl s w)

#print axioms premiseTrace_uniform
#print axioms premisesTrace_uniform
#print axioms checkStep_uniform
#print axioms checkStep_rules
#print axioms checkStep_language
#print axioms one_program_every_language

end Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform
