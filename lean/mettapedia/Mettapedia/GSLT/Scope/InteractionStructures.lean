module

public import Mettapedia.GSLT.Scope.UpdateSquares
public import Mettapedia.GSLT.Dynamics.ServiceResumption

/-!
# Interaction structures, simulations and descent

An interaction structure on a state set `W` (Hancock and Hyvernat, *Programming
interfaces and basic topology*, APAL 2006; Petersson and Synek 1989; Hancock
and Setzer, CSL 2000) gives the commands available in each state, the
responses each command can receive, and the next state (`InteractionStructure`).
It is the same data as an indexed container `W ▷ W` (Altenkirch, Ghani,
Hancock, McBride and Morris, JFP 2015).  Programs over it, the free monad of
the structure, issue only commands available in the current state
(`Program`).

* **A command–response service is an interaction structure on one state**
  (`ofService`).  A program becomes a request-indexed resumption of
  `GSLT.Dynamics.ServiceResumption` whose requests carry their state; on that
  evaluator it runs in one world, and its reply history is its interaction
  path (`Program.runWorldsAt_toResumption`).  Conversely, on one state every
  request-only resumption is a program (`ofService_programs`).
* **Simulations.**  Given an abstraction function `m : W → V`, a simulation
  implements each command of an interaction structure on `V` by a command in
  the corresponding concrete state and reads each concrete response back as an
  abstract one, so that the abstraction of the next state is the abstract next
  state (`Simulation`).  This is Hancock and Hyvernat's linear simulation, a
  forward simulation in the refinement-calculus sense.
  - Running a program written against the abstract structure on the concrete
    one is the Kleisli extension of the simulation (`Simulation.lift`).
  - When the environment's responses, read abstractly, depend only on the
    abstract state, running the translated program and then abstracting equals
    running the abstract program (`Simulation.run_lift`): representation
    independence for this setting.  The same holds after any update that the
    abstraction function respects (`Simulation.run_lift_revised`).
* **Descent to the quotient**: a simulation by bijections on commands and
  responses (`Descends`).  Labelled deterministic updates descend along an
  abstraction function whose kernel is a congruence for each of them
  (`descends_ofActions`).
* **Control: availability that varies within an abstraction class.**  If a
  command is available in one state and not in another with the same
  abstraction, the structure does not descend, and no simulation offers that
  command (`Controls.availability_varies`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Scope.InteractionStructures

open Mettapedia.GSLT.Scope
open Mettapedia.GSLT.Dynamics

universe uW uA uR uV uA' uR' uAns uState uIntent

/-- **An interaction structure**: the commands available in each state, the
responses each command can receive, and the next state. -/
structure InteractionStructure (W : Type uW) where
  Action : W → Type uA
  Response : (w : W) → Action w → Type uR
  next : (w : W) → (a : Action w) → Response w a → W

/-- **A command–response service is an interaction structure on one
state.** -/
def ofService {Request : Type uA} (Reply : Request → Type uR) : InteractionStructure.{0, uA, uR} Unit where
  Action _ := Request
  Response _ := Reply
  next _ _ _ := ()

/-- **Labelled deterministic updates** as an interaction structure with the
same commands in every state and a single response. -/
def ofActions {W : Type uW} {U : Type uA} (act : U → W → W) : InteractionStructure.{uW, uA, 0} W where
  Action _ := U
  Response _ _ := Unit
  next w u _ := act u w

/-- **Programs over an interaction structure** (its free monad) return, or
issue a command available in the current state and continue in the next
state. -/
inductive Program {W : Type uW} (I : InteractionStructure.{uW, uA, uR} W) (Answer : Type uAns) :
    W → Type (max uW uA uR uAns) where
  | done {w : W} (answer : Answer) : Program I Answer w
  | act {w : W} (action : I.Action w)
      (rest : (response : I.Response w action) → Program I Answer (I.next w action response)) :
      Program I Answer w

namespace Program

variable {W : Type uW} {I : InteractionStructure.{uW, uA, uR} W} {Answer : Type uAns}

/-- Run against an environment that responds in every state: the answer and
the final state. -/
def run (respond : ∀ w a, I.Response w a) : (w : W) → Program I Answer w → Answer × W
  | w, .done answer => (answer, w)
  | w, .act action rest => run respond _ (rest (respond w action))

/-- The interaction path of the run: each state with its command and response. -/
def path (respond : ∀ w a, I.Response w a) :
    (w : W) → Program I Answer w → List (Σ request : Σ w, I.Action w, I.Response request.1 request.2)
  | _, .done _ => []
  | w, .act action rest => ⟨⟨w, action⟩, respond w action⟩ :: path respond _ (rest (respond w action))

/-- The program as a request-indexed resumption whose requests carry their
state. -/
def toResumption {State : Type uState} {Intent : Type uIntent} : (w : W) → Program I Answer w →
    ServiceResumption.Resumption (Σ w, I.Action w) (fun request => I.Response request.1 request.2)
      State Answer Intent
  | _, .done answer => .pure answer
  | w, .act action rest => .request ⟨w, action⟩ fun response => toResumption _ (rest response)

/-- **On the service evaluator a program runs in one world, and its reply
history is its interaction path.** -/
theorem runWorldsAt_toResumption {State : Type uState} {Intent : Type uIntent}
    (respond : ∀ w a, I.Response w a) (w : W) (program : Program I Answer w) (state : State)
    (branch : ContextualEffectHandlers.BranchTrace) :
    ServiceResumption.runWorldsAt (fun request : (Σ w, I.Action w) => respond request.1 request.2)
        (program.toResumption (Intent := Intent) w) state branch =
      [{ world := { branch := branch, answer := (program.run respond w).1, state := state, intents := [] }
         replies := program.path respond w }] := by
  induction program with
  | done answer => rfl
  | act action rest ih =>
      simp only [toResumption, ServiceResumption.runWorldsAt_request, ih]
      rfl

end Program

/-- Resumptions that only request and return. -/
inductive RequestOnly {Request : Type uA} {Reply : Request → Type uR} {State : Type uState}
    {Answer : Type uAns} {Intent : Type uIntent} :
    ServiceResumption.Resumption Request Reply State Answer Intent → Prop
  | pure (answer : Answer) : RequestOnly (.pure answer)
  | request (input : Request) (next : Reply input → ServiceResumption.Resumption Request Reply State Answer Intent)
      (rest : ∀ reply, RequestOnly (next reply)) : RequestOnly (.request input next)

/-- A program's resumption only requests and returns. -/
theorem Program.toResumption_requestOnly {W : Type uW} {I : InteractionStructure.{uW, uA, uR} W}
    {Answer : Type uAns} {State : Type uState} {Intent : Type uIntent} (w : W)
    (program : Program I Answer w) :
    RequestOnly (program.toResumption (State := State) (Intent := Intent) w) := by
  induction program with
  | done answer => exact .pure answer
  | act action rest ih => exact .request _ _ ih

/-- **On one state the dependence disappears**: every request-only
resumption of a service is the resumption of a program over its interaction
structure. -/
theorem ofService_programs {Request : Type uA} {Reply : Request → Type uR} {State : Type uState}
    {Answer : Type uAns} {Intent : Type uIntent}
    (resumption : ServiceResumption.Resumption (Σ _ : Unit, Request)
      (fun request => (ofService Reply).Response request.1 request.2) State Answer Intent)
    (requestOnly : RequestOnly resumption) :
    ∃ program : Program (ofService Reply) Answer (), program.toResumption () = resumption := by
  induction requestOnly with
  | pure answer => exact ⟨.done answer, rfl⟩
  | request input next _ ih =>
      obtain ⟨⟨⟩, request⟩ := input
      refine ⟨.act request fun reply => (ih reply).choose, ?_⟩
      simp only [Program.toResumption]
      congr 1
      funext reply
      exact (ih reply).choose_spec

/-- **A simulation along an abstraction function** (a linear simulation in
the sense of Hancock and Hyvernat): each abstract command is implemented by a
concrete command, each concrete response is read back abstractly, and the
abstraction of the next state is the abstract next state. -/
structure Simulation {W : Type uW} {V : Type uV} (m : W → V) (I : InteractionStructure.{uW, uA, uR} W)
    (Q : InteractionStructure.{uV, uA', uR'} V) where
  realize : ∀ w, Q.Action (m w) → I.Action w
  observe : ∀ w a, I.Response w (realize w a) → Q.Response (m w) a
  next_view : ∀ w a r, m (I.next w (realize w a) r) = Q.next (m w) a (observe w a r)

namespace Simulation

variable {W : Type uW} {V : Type uV} {m : W → V} {I : InteractionStructure.{uW, uA, uR} W}
  {Q : InteractionStructure.{uV, uA', uR'} V} {Answer : Type uAns}

/-- **The Kleisli extension of the simulation**: a program written against
the abstract structure runs on the concrete one. -/
noncomputable def lift (S : Simulation m I Q) {v : V} (program : Program Q Answer v) :
    (w : W) → m w = v → Program I Answer w :=
  @Program.rec V Q Answer (fun v _ => (w : W) → m w = v → Program I Answer w)
    (fun answer _ _ => .done answer)
    (fun action _ ih w viewed => by
      subst viewed
      exact .act (S.realize w action) fun response =>
        ih (S.observe w action response) _ (S.next_view w action response))
    v program

theorem lift_act (S : Simulation m I Q) (w : W) (action : Q.Action (m w))
    (rest : (response : Q.Response (m w) action) → Program Q Answer (Q.next (m w) action response)) :
    S.lift (v := m w) (.act action rest) w rfl =
      .act (S.realize w action) fun response =>
        S.lift (rest (S.observe w action response)) _ (S.next_view w action response) := rfl

/-- **Representation independence**: running the translated program and then
abstracting equals running the abstract program, when the responses read
abstractly depend only on the abstract state. -/
theorem run_lift (S : Simulation m I Q) (respond : ∀ w a, I.Response w a)
    (viewed : ∀ v a, Q.Response v a)
    (consistent : ∀ w a, S.observe w a (respond w (S.realize w a)) = viewed (m w) a)
    (v : V) (program : Program Q Answer v) (w : W) (atView : m w = v) :
    Prod.map id m ((S.lift program w atView).run respond w) = program.run viewed v := by
  induction program generalizing w with
  | done answer =>
      subst atView
      rfl
  | act action rest ih =>
      subst atView
      rw [lift_act]
      change Prod.map id m ((S.lift (rest (S.observe w action (respond w (S.realize w action)))) _
          (S.next_view w action _)).run respond _) = (rest (viewed (m w) action)).run viewed _
      rw [ih, consistent]

/-- **Programs transport across an update the abstraction respects**: when
the abstraction of an updated state is computed from the abstraction, every
program written against the updated abstract state runs on the updated
concrete state. -/
theorem run_lift_revised (S : Simulation m I Q) (respond : ∀ w a, I.Response w a)
    (viewed : ∀ v a, Q.Response v a)
    (consistent : ∀ w a, S.observe w a (respond w (S.realize w a)) = viewed (m w) a)
    (revise : W → W) (revise' : V → V) (supported : ∀ w, m (revise w) = revise' (m w))
    (w : W) (program : Program Q Answer (revise' (m w))) :
    Prod.map id m ((S.lift program (revise w) (supported w)).run respond (revise w)) =
      program.run viewed (revise' (m w)) :=
  S.run_lift respond viewed consistent _ program _ (supported w)

end Simulation

/-- **The interaction structure descends to the quotient by the abstraction
function**: a simulation by bijections on commands and responses. -/
structure Descends {W : Type uW} {V : Type uV} (m : W → V) (I : InteractionStructure.{uW, uA, uR} W) where
  quotient : InteractionStructure.{uV, uA, uR} V
  actions : ∀ w, quotient.Action (m w) ≃ I.Action w
  responses : ∀ w a, I.Response w (actions w a) ≃ quotient.Response (m w) a
  next_view : ∀ w a r, m (I.next w (actions w a) r) = quotient.next (m w) a (responses w a r)

/-- Descent is a simulation. -/
def Descends.simulation {W : Type uW} {V : Type uV} {m : W → V} {I : InteractionStructure.{uW, uA, uR} W}
    (D : Descends m I) : Simulation m I D.quotient where
  realize w := D.actions w
  observe w a := D.responses w a
  next_view := D.next_view

/-- **Labelled updates descend along an abstraction function whose kernel is
a congruence for each of them**, keeping the commands literally. -/
noncomputable def descends_ofActions {W : Type uW} {V : Type uV} {U : Type uA}
    {m : W → V} {act : U → W → W} (supports : ∀ u, Supports m (act u)) :
    Descends m (ofActions act) where
  quotient :=
    { Action := fun _ => U
      Response := fun _ _ => Unit
      next := fun v u _ => (supports u).choose v }
  actions _ := Equiv.refl U
  responses _ _ := Equiv.refl Unit
  next_view w u _ := ((supports u).choose_spec w).symm

/-- For labelled updates, the induced abstract updates compute the
abstraction of the final state. -/
theorem run_lift_ofActions {W : Type uW} {V : Type uV} {U : Type uA} {Answer : Type uAns}
    {m : W → V} {act : U → W → W} (supports : ∀ u, Supports m (act u))
    (w : W) (program : Program (descends_ofActions supports).quotient Answer (m w)) :
    Prod.map id m (((descends_ofActions supports).simulation.lift program w rfl).run
        (fun _ _ => ()) w) = program.run (fun _ _ => ()) (m w) :=
  Simulation.run_lift _ _ _ (fun _ _ => rfl) _ program w rfl

namespace Controls

/-- One command, available in state `true` only. -/
def onlyAtTrue : InteractionStructure.{0, 0, 0} Bool where
  Action
    | true => Unit
    | false => Empty
  Response _ _ := Unit
  next w _ _ := w

/-- **Availability that varies within an abstraction class**: under the
constant abstraction the structure does not descend, and no simulation offers
a command. -/
theorem availability_varies :
    IsEmpty (Descends (fun _ : Bool => ()) onlyAtTrue) ∧
      ∀ (Q : InteractionStructure.{0, 0, 0} Unit), Simulation (fun _ : Bool => ()) onlyAtTrue Q →
        IsEmpty (Q.Action ()) := by
  refine ⟨⟨fun D => ?_⟩, fun Q S => ⟨fun action => ?_⟩⟩
  · exact Empty.elim (D.actions false ((D.actions true).symm ()))
  · exact Empty.elim (S.realize false action)

end Controls

end Mettapedia.GSLT.Scope.InteractionStructures
