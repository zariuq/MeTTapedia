module

/-!
# Calls with private return frames

A rule body may use a returned value, including its evidence, in a later
premise. The frame carries that dependency. A result resumes only the frame
at the top of the current stack. This machine is independent of the term
representation, the choice of admitted rule instances and the guard language.

Finite completed runs read back as structured evaluations with their exact
ordered events. The existential answer relation forgets the event history.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn

universe u
variable {Request Value Test RuleId : Type u}

inductive Body (Request Value Test : Type u) where
  | refuse
  | yield (value : Value)
  | check (test : Test) (rest : Body Request Value Test)
  | invoke (request : Request) (resume : Value → Body Request Value Test)
  | fresh (branch : Nat → Body Request Value Test) (rest : Body Request Value Test)

/-- Restrict a body to a presentation that disallows fresh-name premises. -/
def withoutFresh : Body Request Value Test → Body Request Value Test
  | .refuse | .fresh _ _ => .refuse
  | .yield value => .yield value
  | .check guard tail => .check guard (withoutFresh tail)
  | .invoke request resume => .invoke request fun value => withoutFresh (resume value)

structure Program (Request Value Test RuleId : Type u) where
  entry : Request → RuleId → Body Request Value Test → Prop
  holds : Test → Prop
  opensNames : Bool := false

inductive Control (Request Value Test : Type u) where
  | call (request : Request)
  | run (body : Body Request Value Test)
  | returned (value : Value)

inductive Event (Request Value Test RuleId : Type u) where
  | enter (rule : RuleId)
  | checked (test : Test)
  | push (request : Request)
  | yield (value : Value)
  | pop (value : Value)
  | fresh (name : Nat) (events : List (Event Request Value Test RuleId))

abbrev Frame (Request Value Test : Type u) := Value → Body Request Value Test

structure State (Request Value Test : Type u) where
  control : Control Request Value Test
  stack : List (Frame Request Value Test)

variable (P : Program Request Value Test RuleId)

/-- Sequential evaluation with a scoped subproof for a fresh name.
    The trace records one branch. Its derivation checks the same body
    at every name outside a finite set. -/
inductive Evaluation : Control Request Value Test → Value →
    List (Event Request Value Test RuleId) → Prop where
  | enter {q r b v trace} : P.entry q r b → Evaluation (.run b) v trace →
      Evaluation (.call q) v (.enter r :: trace)
  | check {g b v trace} : P.holds g → Evaluation (.run b) v trace →
      Evaluation (.run (.check g b)) v (.checked g :: trace)
  | invoke {q resume v result first rest} : Evaluation (.call q) v first →
      Evaluation (.run (resume v)) result rest →
      Evaluation (.run (.invoke q resume)) result (.push q :: first ++ .pop v :: rest)
  | fresh {branch rest v trace name} {avoid : List Nat} {values : Nat → Value}
      {logs : Nat → List (Event Request Value Test RuleId)} :
      P.opensNames = true → name ∉ avoid →
      (∀ x, x ∉ avoid → Evaluation (.run (branch x)) (values x) (logs x)) →
      Evaluation (.run rest) v trace →
      Evaluation (.run (.fresh branch rest)) v (.fresh name (logs name) :: trace)
  | yield (v) : Evaluation (.run (.yield v)) v [.yield v]
  | returned (v) : Evaluation (.returned v) v []

inductive Step : State Request Value Test → Event Request Value Test RuleId →
    State Request Value Test → Prop where
  | enter {q r b k} : P.entry q r b → Step ⟨.call q, k⟩ (.enter r) ⟨.run b, k⟩
  | check {g b k} : P.holds g → Step ⟨.run (.check g b), k⟩ (.checked g) ⟨.run b, k⟩
  | push {q resume k} : Step ⟨.run (.invoke q resume), k⟩ (.push q) ⟨.call q, resume :: k⟩
  | yield {v k} : Step ⟨.run (.yield v), k⟩ (.yield v) ⟨.returned v, k⟩
  | pop {v resume k} : Step ⟨.returned v, resume :: k⟩ (.pop v) ⟨.run (resume v), k⟩
  | fresh {branch rest k name} {avoid : List Nat} {values : Nat → Value}
      {logs : Nat → List (Event Request Value Test RuleId)} : P.opensNames = true → name ∉ avoid →
      (∀ x, x ∉ avoid → Evaluation P (.run (branch x)) (values x) (logs x)) →
      Step ⟨.run (.fresh branch rest), k⟩ (.fresh name (logs name)) ⟨.run rest, k⟩

inductive Walk : State Request Value Test → List (Event Request Value Test RuleId) →
    State Request Value Test → Prop where
  | refl (s) : Walk s [] s
  | step {a b c event rest} : Step P a event b → Walk b rest c → Walk a (event :: rest) c

theorem Walk.append {a b c : State Request Value Test} {xs ys}
    (first : Walk P a xs b) (second : Walk P b ys c) : Walk P a (xs ++ ys) c := by
  induction first with
  | refl => exact second
  | step edge _ ih => exact .step edge (ih second)

theorem Evaluation.walk {focus : Control Request Value Test} {v trace}
    (eval : Evaluation P focus v trace) (k : List (Frame Request Value Test)) :
    Walk P ⟨focus, k⟩ trace ⟨.returned v, k⟩ := by
  induction eval generalizing k with
  | enter entry _ ih => exact .step (.enter entry) (ih k)
  | check holds _ ih => exact .step (.check holds) (ih k)
  | invoke _ _ child rest => exact .step .push ((child (_ :: k)).append P (.step .pop (rest k)))
  | fresh enabled outside branch _ _ rest => exact .step (.fresh enabled outside branch) (rest k)
  | yield => exact .step .yield (.refl _)
  | returned => exact .refl _

/-- A stack consumes one value in its top frame and runs the resumed body
    before another frame can receive anything. -/
inductive Resumes : List (Frame Request Value Test) → Value → Value →
    List (Event Request Value Test RuleId) → Prop where
  | empty (v) : Resumes [] v v []
  | top {k ks v w result first rest} : Evaluation P (.run (k v)) w first →
      Resumes ks w result rest → Resumes (k :: ks) v result (.pop v :: first ++ rest)

private def ReturnsFrom (s : State Request Value Test) (v : Value)
    (trace : List (Event Request Value Test RuleId)) : Prop :=
  ∃ localValue before after, Evaluation P s.control localValue before ∧
    Resumes P s.stack localValue v after ∧ trace = before ++ after

private theorem before_step {a b : State Request Value Test} {event tr v}
    (edge : Step P a event b) (future : ReturnsFrom P b v tr) :
    ReturnsFrom P a v (event :: tr) := by
  obtain ⟨w, first, rest, evaluated, resumed, rfl⟩ := future
  cases edge with
  | enter found => exact ⟨w, _, rest, .enter found evaluated, resumed, rfl⟩
  | check holds => exact ⟨w, _, rest, .check holds evaluated, resumed, rfl⟩
  | fresh enabled outside branch => exact ⟨w, _, rest, .fresh enabled outside branch evaluated, resumed, rfl⟩
  | push =>
    cases resumed with
    | top middle tail =>
      exact ⟨_, _, _, .invoke evaluated middle, tail, by simp [List.append_assoc]⟩
  | yield =>
    cases evaluated
    exact ⟨_, _, _, .yield _, resumed, rfl⟩
  | pop => exact ⟨_, [], _, .returned _, .top evaluated resumed, rfl⟩

private theorem returns_before {a b : State Request Value Test} {trace tr v}
    (walk : Walk P a trace b) (future : ReturnsFrom P b v tr) :
    ReturnsFrom P a v (trace ++ tr) := by
  induction walk with
  | refl => exact future
  | step edge _ ih => exact before_step P edge (ih future)

theorem walk_iff {focus : Control Request Value Test} {v trace} :
    Walk P ⟨focus, []⟩ trace ⟨.returned v, []⟩ ↔ Evaluation P focus v trace := by
  constructor
  · intro walk
    have final : ReturnsFrom P ⟨.returned v, []⟩ v [] :=
      ⟨v, [], [], .returned v, .empty v, rfl⟩
    obtain ⟨w, first, _, evaluated, resumed, traceEq⟩ := returns_before P walk final
    cases resumed
    simp only [List.append_nil] at traceEq
    rw [traceEq]
    exact evaluated
  · intro evaluated
    exact evaluated.walk P []

/-- A separate interpretation using a proposed meaning of calls. An admitted
    rule must justify its conclusion when its body holds in that meaning. -/
def Body.holdsIn (tests : Test → Prop) (answers : Request → Value → Prop)
    (body : Body Request Value Test) (result : Value) : Prop :=
  match body with
  | .refuse => False
  | .yield v => v = result
  | .check g rest => tests g ∧ rest.holdsIn tests answers result
  | .invoke q resume => ∃ v, answers q v ∧ (resume v).holdsIn tests answers result
  | .fresh branch rest =>
      (∃ avoid : List Nat, ∀ x, x ∉ avoid → ∃ v, (branch x).holdsIn tests answers v) ∧
      rest.holdsIn tests answers result

def Control.holdsIn (tests : Test → Prop) (answers : Request → Value → Prop)
    (focus : Control Request Value Test) (result : Value) : Prop :=
  match focus with
  | .call q => answers q result
  | .run b => b.holdsIn tests answers result
  | .returned v => v = result

theorem Evaluation.sound {answers : Request → Value → Prop}
    (sound : ∀ q r b v, P.entry q r b → b.holdsIn P.holds answers v → answers q v)
    {focus v trace} (eval : Evaluation P focus v trace) : focus.holdsIn P.holds answers v := by
  induction eval with
  | enter entry _ ih => exact sound _ _ _ _ entry ih
  | check holds _ ih => exact ⟨holds, ih⟩
  | invoke _ _ child rest => exact ⟨_, child, rest⟩
  | fresh _ _ _ _ branches rest => exact ⟨⟨_, fun x hx => ⟨_, branches x hx⟩⟩, rest⟩
  | yield => rfl
  | returned => rfl

/-- A body evaluated over already justified premise answers has a source
evaluation. The trace of each premise is kept at its own call port. -/
theorem evaluation_of_withoutFresh (evidence : Request → Value → Prop)
    (sound : ∀ q v, evidence q v → ∃ trace, Evaluation P (.call q) v trace)
    {body : Body Request Value Test} {value : Value}
    (rule : (withoutFresh body).holdsIn P.holds evidence value) : ∃ trace, Evaluation P (.run body) value trace := by
  induction body with
  | refuse | fresh => cases rule
  | yield received => obtain rfl : received = value := rule; exact ⟨_, .yield _⟩
  | check test rest ih =>
    obtain ⟨holds, remaining⟩ := rule
    obtain ⟨_, ran⟩ := ih remaining
    exact ⟨_, .check holds ran⟩
  | invoke request resume ih =>
    obtain ⟨answer, known, remaining⟩ := rule
    obtain ⟨_, returned⟩ := sound request answer known
    obtain ⟨_, next⟩ := ih answer remaining
    exact ⟨_, .invoke returned next⟩

/-- A premise whose ports have been fixed by an instance of a rule. The
    front end supplies the request, including its scope, and expected reply. -/
inductive Premise (Request Value Test : Type u) where
  | reply (request : Request) (expected : Value)
  | test (test : Test)
  | all (acknowledged : Value) (body : Nat → Premise Request Value Test)

def Premise.holdsIn (tests : Test → Prop) (answers : Request → Value → Prop) :
    Premise Request Value Test → Prop
  | .reply q expected => answers q expected
  | .test g => tests g
  | .all _ body => ∃ avoid : List Nat, ∀ x, x ∉ avoid → (body x).holdsIn tests answers

def Premise.enabled (opensNames : Bool) : Premise Request Value Test → Prop
  | .all _ _ => opensNames = true
  | _ => True

def requireOne [DecidableEq Value] (tail : Body Request Value Test) :
    Premise Request Value Test → Body Request Value Test
  | .test g => .check g tail
  | .reply q expected => .invoke q fun received => if received = expected then tail else .refuse
  | .all ack body => .fresh (fun x => requireOne (.yield ack) (body x)) tail

def require [DecidableEq Value] (tail : Body Request Value Test) :
    List (Premise Request Value Test) → Body Request Value Test
  | [] => tail
  | p :: rest => requireOne (require tail rest) p

theorem requireOne_holds [DecidableEq Value] (tests : Test → Prop) (answers : Request → Value → Prop)
    (p : Premise Request Value Test) (tail : Body Request Value Test) (v : Value) :
    (requireOne tail p).holdsIn tests answers v ↔ p.holdsIn tests answers ∧ tail.holdsIn tests answers v := by
  induction p generalizing tail v with
  | test g => rfl
  | reply q expected =>
      constructor
      · rintro ⟨returned, answer, next⟩
        by_cases same : returned = expected
        · subst returned
          exact ⟨answer, by simpa using next⟩
        · simp [same, Body.holdsIn] at next
      · rintro ⟨answer, later⟩
        exact ⟨expected, answer, by simpa using later⟩
  | all ack body ih =>
      simp only [requireOne, Body.holdsIn, Premise.holdsIn, ih]
      constructor
      · rintro ⟨⟨avoid, proofs⟩, later⟩
        exact ⟨⟨avoid, fun x hx => ((proofs x hx).choose_spec).1⟩, later⟩
      · rintro ⟨⟨avoid, proofs⟩, later⟩
        exact ⟨⟨avoid, fun x hx => ⟨ack, proofs x hx, rfl⟩⟩, later⟩

theorem require_holds [DecidableEq Value] (tests : Test → Prop) (answers : Request → Value → Prop)
    (tail : Body Request Value Test) (v : Value) (premises : List (Premise Request Value Test)) :
    (require tail premises).holdsIn tests answers v ↔
      (∀ p ∈ premises, p.holdsIn tests answers) ∧ tail.holdsIn tests answers v := by
  induction premises with
  | nil => simp [require]
  | cons p rest ih =>
      simp only [require, requireOne_holds, List.forall_mem_cons, ih, and_assoc]

private theorem mem_le_foldr_max (avoid : List Nat) :
    ∀ x ∈ avoid, x ≤ avoid.foldr max 0 := by
  induction avoid with
  | nil => simp
  | cons n rest ih =>
      intro x member
      rcases List.mem_cons.mp member with rfl | inside
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih x inside) (Nat.le_max_right _ _)

theorem evaluation_requireOne [DecidableEq Value] (p : Premise Request Value Test)
    (tail : Body Request Value Test) (v : Value)
    (enabled : p.enabled P.opensNames)
    (endRun : ∃ log, Evaluation P (.run tail) v log)
    (proof : p.holdsIn P.holds (fun q w => ∃ log, Evaluation P (.call q) w log)) :
    ∃ log, Evaluation P (.run (requireOne tail p)) v log := by
  induction p generalizing tail v with
  | test g =>
      obtain ⟨_, later⟩ := endRun
      exact ⟨_, .check proof later⟩
  | reply q expected =>
      obtain ⟨_, later⟩ := endRun
      obtain ⟨_, first⟩ := proof
      exact ⟨_, .invoke first (by simpa using later)⟩
  | all ack body ih =>
      obtain ⟨_, later⟩ := endRun
      obtain ⟨avoid, proof⟩ := proof
      have branch : ∀ x, x ∉ avoid → ∃ log, Evaluation P
          (.run (requireOne (.yield ack) (body x))) ack log := by
        intro x outside
        apply ih x _ _ _ ⟨_, .yield _⟩ (proof x outside)
        cases body x <;> first | exact True.intro | exact enabled
      classical
      let logs := fun x => if h : x ∉ avoid then (branch x h).choose else []
      have executes : ∀ x (hx : x ∉ avoid),
           Evaluation P (.run (requireOne (.yield ack) (body x))) ack (logs x) := by
        intro x hx
        simpa [logs, hx] using (branch x hx).choose_spec
      have outside : avoid.foldr max 0 + 1 ∉ avoid := fun member =>
        Nat.not_succ_le_self _ (mem_le_foldr_max avoid _ member)
      exact ⟨_, .fresh (values := fun _ => ack) enabled outside executes later⟩

/-- A fixed premise succeeds precisely when its logical obligation holds
and its continuation has an evaluation. -/
theorem evaluation_requireOne_iff [DecidableEq Value] (p : Premise Request Value Test)
    (tail : Body Request Value Test) (v : Value) :
    (∃ log, Evaluation P (.run (requireOne tail p)) v log) ↔
      p.enabled P.opensNames ∧
      p.holdsIn P.holds (fun q w => ∃ log, Evaluation P (.call q) w log) ∧
      ∃ log, Evaluation P (.run tail) v log := by
  refine ⟨?_, fun ⟨enabled, proof, later⟩ => evaluation_requireOne P p tail v enabled later proof⟩
  induction p generalizing tail v with
  | test g =>
      rintro ⟨_, run⟩
      cases run with
      | check holds later => exact ⟨trivial, holds, ⟨_, later⟩⟩
  | reply q expected =>
      rintro ⟨_, run⟩
      cases run with
      | @invoke _ _ received _ _ _ first later =>
          by_cases same : received = expected
          · subst received
            exact ⟨trivial, ⟨_, first⟩, ⟨_, by simpa using later⟩⟩
          · simp only [ite_eq_right same] at later
            cases later
  | all ack body ih =>
      rintro ⟨_, run⟩
      cases run with
      | @fresh _ _ _ _ _ avoid values logs enabled _ branches later =>
        exact ⟨enabled, ⟨avoid, fun x outside => (ih x _ _ ⟨logs x, branches x outside⟩).2.1⟩,
          ⟨_, later⟩⟩

/-- Conjoining instantiated premises preserves enabledness and the
existential answer relation of the continuation. -/
theorem evaluation_require_iff [DecidableEq Value] (tail : Body Request Value Test) (v : Value)
    (premises : List (Premise Request Value Test)) :
    (∃ log, Evaluation P (.run (require tail premises)) v log) ↔
      (∀ p ∈ premises, p.enabled P.opensNames ∧
        p.holdsIn P.holds (fun q w => ∃ log, Evaluation P (.call q) w log)) ∧
      ∃ log, Evaluation P (.run tail) v log := by
  induction premises with
  | nil => simp [require]
  | cons p rest ih =>
    rw [require, evaluation_requireOne_iff, ih]
    simp only [List.forall_mem_cons, and_assoc]

/-- A scoped reply opens a single abstracted value at every fresh name.
The continuation uses the abstracted value selected by the instance. -/
def abstractedPremise {Abstract : Type u} (request : Nat → Request) (openValue : Abstract → Nat → Value)
    (closed : Abstract) (acknowledged : Value) : Premise Request Value Test :=
  .all acknowledged (fun name => .reply (request name) (openValue closed name))

theorem abstracted_reply_iff [DecidableEq Value] {Abstract : Type u}
    (enabled : P.opensNames = true) (request : Nat → Request) (openValue : Abstract → Nat → Value)
    (resume : Abstract → Body Request Value Test) (acknowledged result : Value) :
    (∃ closed trace, Evaluation P
        (.run (requireOne (resume closed) (abstractedPremise request openValue closed acknowledged)))
        result trace) ↔
      ∃ closed, (∃ avoid : List Nat, ∀ name ∉ avoid,
        ∃ trace, Evaluation P (.call (request name)) (openValue closed name) trace) ∧
        ∃ trace, Evaluation P (.run (resume closed)) result trace := by
  apply exists_congr
  intro closed
  rw [evaluation_requireOne_iff]
  simp only [abstractedPremise, Premise.enabled, Premise.holdsIn, enabled, true_and]

/-- Reordering fixed premises preserves existential answers. A premise
whose input depends on an earlier reply is expressed by `Body.invoke`. -/
theorem evaluation_require_perm [DecidableEq Value] (tail : Body Request Value Test) (v : Value)
    {before after : List (Premise Request Value Test)} (permutation : before.Perm after) :
    (∃ log, Evaluation P (.run (require tail before)) v log) ↔
    ∃ log, Evaluation P (.run (require tail after)) v log := by
  rw [evaluation_require_iff, evaluation_require_iff]
  constructor
  · rintro ⟨holds, later⟩
    exact ⟨fun p present => holds p (permutation.mem_iff.mpr present), later⟩
  · rintro ⟨holds, later⟩
    exact ⟨fun p present => holds p (permutation.mem_iff.mp present), later⟩

theorem evaluation_require [DecidableEq Value] (tail : Body Request Value Test) (v : Value)
    (premises : List (Premise Request Value Test))
    (enabled : ∀ p ∈ premises, p.enabled P.opensNames)
    (endRun : ∃ log, Evaluation P (.run tail) v log)
    (proofs : ∀ p ∈ premises, p.holdsIn P.holds (fun q w => ∃ log, Evaluation P (.call q) w log)) :
    ∃ log, Evaluation P (.run (require tail premises)) v log := by
  exact (evaluation_require_iff P tail v premises).mpr
    ⟨fun p member => ⟨enabled p member, proofs p member⟩, endRun⟩

private def twoTests : Program Unit Unit Bool Unit where
  entry := fun _ _ _ => False
  holds := fun _ => True

example : Evaluation twoTests
    (.run (require (.yield ()) [.test false, .test true])) ()
    [.checked false, .checked true, .yield ()] :=
  .check trivial (.check trivial (.yield ()))

example : ¬Evaluation twoTests
    (.run (require (.yield ()) [.test true, .test false])) ()
    [.checked false, .checked true, .yield ()] := by
  intro evaluation
  cases evaluation

end Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn
