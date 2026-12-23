module

public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.OptionalCallExtraction
public import Mettapedia.Languages.MeTTa.PeTTa.StdLibCalls

/-!
# Scalar admission for partial PeTTa calls

An operation may determine that an operand has no answers. That is
enough to finish the surrounding strict application, but does not supply
a value for its next argument slot. This distinction survives equality,
branching and collection. All statements concern completed source runs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Bridges.PartialCallAdmission

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Eval SpaceSemantics
open OptionalCallExtraction (Certified Alternatives)
open Mettapedia.GSLT.Dynamics.RegionObservations (Family)
open Mettapedia.GSLT.Dynamics.ObservationQualified.Applicability (available)

variable {p : Program} {b : Subst} {x y c yes no : Atom}

/-- A scalar continuation must be able to receive one actual answer.
Even a marker whose spelling happens to agree with some user value
would invent an occurrence on a miss. -/
theorem one_iff (e : Certified p b x) (s : Effects.State) (v : Atom) :
    (∃ n, run p n {state := s, control := .evaluate b x} = .complete s [v] [] []) ↔
      e.value = some v := by
  rw [OptionalCallExtraction.completed_iff e]
  cases e.value <;> simp [eq_comm]

def scalarObserver : Family (List Atom) where
  Question := Nat
  Answer _ := Option Atom
  read i a := a[i]?

/-- A plan returning a value unconditionally is admissible on a set
of contexts precisely when every context supplies a singleton. -/
theorem fill_iff {I : Type} (sources : I → Atom) (events : ∀ i, Certified p b (sources i))
    (states : Set I) (marker : Atom) :
    marker ∈ available (fun other i => [(events i).value.getD other])
        (fun i => (events i).value.toList) scalarObserver states ↔
      ∀ i ∈ states, (events i).value.isSome := by
  constructor
  · intro admits i hi
    have read := admits hi (0 : Nat)
    change ([(events i).value.getD marker] : List Atom)[0]? = (events i).value.toList[0]? at read
    cases eq : (events i).value <;> simp [eq] at read ⊢
  · intro present i hi
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (present i hi)
    intro q
    simp [scalarObserver,hv]

def lookup (items : List Atom) (i : Int) : Option Atom :=
  if i < 0 then none else items[i.toNat]?

/-- The list and the index may themselves be computed by pure calls. -/
def index (first : PureCallExtraction.Certified p b x)
    (second : PureCallExtraction.Certified p b y) (items : List Atom) (i : Int)
    (list : first.value = .expression items) (key : second.value = .grounded (.int i)) :
    Certified p b (.expression [.symbol "index-atom",x,y]) where
  value := lookup items i
  returns state := by
    apply application_answers p b state state "index-atom" [x,y] _ rfl _ rfl
    apply evaluated_argument_answers p b state state state (.function "index-atom") x
      first.value _ [y] [] 0 rfl (first.returns state)
    apply evaluated_argument_answers p b state state state (.function "index-atom") y
      second.value _ [] [first.value] 1 rfl (second.returns state)
    apply native_function_arguments_answers p b state state "index-atom"
      [first.value,second.value] 2 _ rfl rfl
    rw [list,key,StdLib.index_of_expression,lookup]
    split <;> rfl

private theorem append {a d e : (theory p).Term} (first : (theory p).MultiStep a d)
    (last : (theory p).MultiStep d e) : (theory p).MultiStep a e := by
  induction first with
  | refl _ => exact last
  | step step _ ih => exact .step step (ih last)

/-- An evaluated argument with no answers supplies no continuations.
No claim about raw argument positions is needed. -/
theorem empty_argument (head : String) (pending prior : List Atom) (i : Nat)
    (demanded : argumentIsRaw p head i = false) (state : Effects.State)
    (miss : Returns p b state x state []) :
    (theory p).MultiStep
      { state, control := .arguments b (.function head) (x::pending) prior i }
      (finished state [] [] []) := by
  refine .step ?_ (append
    (path_with_caller_frames p [.argument b (.function head) pending prior i] miss) ?_)
  · apply step_transition
    simp [step,withFrames,demanded]
  · exact .step (step_transition rfl) (.step (step_transition rfl) (.refl _))

def equalTo (first : PureCallExtraction.Certified p b x) (second : Certified p b y) :
    Certified p b (.expression [.symbol "==",x,y]) where
  value := second.value.map (fun v => Effects.boolean (first.value == v))
  returns state := by
    have arg := second.returns state
    cases shape : second.value with
    | none =>
      rw [shape] at arg
      apply application_answers p b state state "==" [x,y] _ rfl _ rfl
      apply evaluated_argument_answers p b state state state (.function "==") x
        first.value _ [y] [] 0 rfl (first.returns state)
      exact empty_argument "==" [] [first.value] 1 rfl state arg
    | some v =>
      rw [shape] at arg
      exact native_binary_call_returns p b state state state state "==" x y _ v _
        rfl rfl rfl rfl (first.returns state) arg (StdLib.structural_equality _ _ _) (by decide)

def branch (condition : Certified p b c)
    (left : Certified p b yes) (right : Certified p b no) :
    Certified p b (.expression [.symbol "if",c,yes,no]) where
  value := condition.value.bind fun v =>
    if v == Effects.boolean true then left.value else right.value
  returns state := by
    have tested := condition.returns state
    refine .step (step_transition rfl)
      (append (path_with_caller_frames p [.branch b yes no] tested) ?_)
    cases result : condition.value with
    | none => exact .step (step_transition rfl) (.step (step_transition rfl) (.refl _))
    | some v =>
      refine .step (step_transition rfl) (single_sequence_answers p state state _ _ ?_)
      change Returns p b state (if v == Effects.boolean true then yes else no) state
        (if v == Effects.boolean true then left.value else right.value).toList
      split
      · exact left.returns state
      · exact right.returns state

theorem repeated (first : Certified p b x) (gap : Certified p b y)
    (v : Atom) (hit : first.value = some v) (miss : gap.value = none) (s : Effects.State) :
    Returns p b s (.expression [.symbol "superpose",.expression [x,y,x]]) s [v,v] := by
  let batch := Alternatives.cons first (Alternatives.cons gap
    (Alternatives.cons first (Alternatives.nil p)))
  apply superpose_returns
  have seq := batch.returns s []
  simpa [batch,Alternatives.cons,Alternatives.nil,hit,miss] using seq

/-- If the test has no answers, neither arm runs. Its arms need no purity,
termination or I/O hypotheses in this case. -/
theorem no_branch (condition : Certified p b c) (absent : condition.value = none)
    (yes no : Atom) (s : Effects.State) :
    Returns p b s (.expression [.symbol "if",c,yes,no]) s [] := by
  have noneSeen := condition.returns s
  rw [absent] at noneSeen
  refine .step (step_transition rfl)
    (append (path_with_caller_frames p [.branch b yes no] noneSeen) ?_)
  exact .step (step_transition rfl) (.step (step_transition rfl) (.refl _))

theorem refusal_iff (e : Certified p b x) :
    (OptionalCallExtraction.singleton e).isSome ↔ e.value.isSome := by
  rcases e with ⟨_|v,returns⟩ <;> rfl

namespace Controls

def quoted (p : Program) (a : Atom) :
    PureCallExtraction.Certified p [] (.expression [.symbol "quote",a]) where
  value := a
  returns state := by
    simpa only [Mettapedia.Languages.ProcessCalculi.MORK.applySubst_nil] using
      quote_returns p [] state a

def readAt (items : List Atom) (i : Int) : Atom :=
  .expression [.symbol "index-atom",.expression [.symbol "quote",.expression items],.grounded (.int i)]

def access (p : Program) (items : List Atom) (i : Int) : Certified p [] (readAt items i) :=
  index (quoted p (.expression items))
    ⟨.grounded (.int i),fun state => grounded_returns p [] state (.int i)⟩ items i rfl rfl

def check (items : List Atom) (i : Int) (v : Atom) :=
  Atom.expression [.symbol "==",.expression [.symbol "quote",v],readAt items i]

def select (items : List Atom) (i : Int) (v : Atom) :=
  Atom.expression [.symbol "if",check items i v,.symbol "found",.symbol "different"]

def guarded (p : Program) (items : List Atom) (i : Int) (v : Atom) :
    Certified p [] (select items i v) :=
  branch (equalTo (quoted p v) (access p items i))
    ⟨some (.symbol "found"),fun s => symbol_returns p [] s "found"⟩
    ⟨some (.symbol "different"),fun s => symbol_returns p [] s "different"⟩

def row : List Atom := [.expression [],Effects.boolean false,.grounded (.int 41)]

/-- A missing index gives no answer. A present unequal value gives a
negative branch. The distinction survives an enclosing consumer. -/
theorem executions (p : Program) (s : Effects.State) :
    Returns p [] s (select row (-1) (.grounded (.int 41))) s [] ∧
    Returns p [] s (select row 3 (.grounded (.int 41))) s [] ∧
    Returns p [] s (select row 1 (.grounded (.int 41))) s [.symbol "different"] ∧
    Returns p [] s (select row 2 (.grounded (.int 41))) s [.symbol "found"] ∧
    Returns p [] s (readAt row 0) s [.expression []] ∧
    Returns p [] s (readAt row 1) s [Effects.boolean false] := by
  exact ⟨(guarded p row (-1) _).returns s,(guarded p row 3 _).returns s,
    (guarded p row 1 _).returns s,(guarded p row 2 _).returns s,
    (access p row 0).returns s,(access p row 1).returns s⟩

theorem cannot_deliver_marker (p : Program) (s : Effects.State) (marker : Atom) :
    ¬ ∃ n, run p n {state := s, control := .evaluate [] (readAt row 3)} =
      .complete s [marker] [] [] := by
  rw [one_iff (access p row 3)]
  exact nofun

theorem duplicates (p : Program) (s : Effects.State) :
    Returns p [] s (.expression [.symbol "superpose",
      .expression [readAt row 2,readAt row 3,readAt row 2]]) s
      [.grounded (.int 41),.grounded (.int 41)] :=
  repeated (access p row 2) (access p row 3) _ rfl rfl s

end Controls

end Mettapedia.Languages.MeTTa.PeTTa.Bridges.PartialCallAdmission
