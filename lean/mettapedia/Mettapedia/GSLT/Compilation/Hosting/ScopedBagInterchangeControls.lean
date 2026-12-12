module

public import Mettapedia.GSLT.Compilation.Hosting.ScopedBagSymbolic
public import Mettapedia.GSLT.Compilation.Hosting.Soup.RhoInstance

/-!
# Two selected ρ communications, not one receiver twice

Both receivers have the same continuation, open in its twin binders.
It sends the received process on its received name. Two distinct original receivers and
senders commute with their two different messages. Using the first
receiver again is still a valid initial choice but cannot be replayed
after the first communication.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.ScopedBagInterchange.Controls

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus
open ByInstantiation (sig G zeroT quoteT inputT outputT commInput commOutput commMade
  instantiate_commInput instantiate_commOutput made_instantiation_ground)
open Soup

def name0 : G [] .nm := quoteT zeroT
def body : G [.nm,.pr] .pr := outputT (.var .zero) (.var (.succ .zero))
def echo (v : G [] .pr) : G [] .pr := outputT (quoteT v) v
def message : G [] .pr := outputT name0 zeroT
def receive0 : G [] .pr := inputT name0 body
def send (value : G [] .pr) : G [] .pr := outputT name0 value

def arguments (payload : G [] .pr) : ByInstantiation.Grounding ByInstantiation.commFrame
  | .channel => name0
  | .body => body
  | .payload => payload

def valueAt (o : Nat) : G [] .pr :=
  match o with
  | 0 | 2 => receive0
  | 1 => send message
  | _ => send zeroT

def entry : SoupState sig :=
  ⟨groundFrame sig,[],{0,1,2,3},fun o => rhoFormer.obs (valueAt o)⟩

def seed : Grounding sig (groundFrame sig) := fun e => nomatch e

private theorem solves : rhoTyped.similarity.Solves seed entry.knowledge := by
  intro eq member
  cases member

def selected (i j k : Nat) (payload : G [] .pr) (different : i ≠ j) : Plan rhoTyped :=
  ⟨rhoComm,0,rfl,arguments payload,[i,j],[k],by simp [different],by simp,rfl⟩

private theorem equal_observation {x y : Observation sig (noUnknowns sig)} (same : x = y) :
    rhoTyped.similarity.similar x y := by
  subst y
  exact rhoTyped.similarity.equivalence.refl x

private theorem chosen {i j k : Nat} {payload : G [] .pr} (different : i ≠ j)
    (hasI : i ∈ entry.present) (hasJ : j ∈ entry.present) (fresh : k ∉ entry.present)
    (input : valueAt i = receive0) (output : valueAt j = send payload) :
    (selected i j k payload different).Enabled entry seed := by
  refine ⟨?_,?_,.cons ?_ (.cons ?_ .nil)⟩
  · intro o chosen
    simp only [selected,List.mem_cons,List.mem_nil_iff,or_false] at chosen
    rcases chosen with rfl | rfl
    · exact hasI
    · exact hasJ
  · intro o chosen
    obtain rfl : o = k := List.mem_singleton.mp chosen
    exact fresh
  · change rhoTyped.similarity.similar (rhoFormer.obs (instantiate (arguments payload) commInput))
      (instantiateObservation seed (rhoFormer.obs (valueAt i)))
    rw [instantiateObservation_closed]
    exact equal_observation (congrArg (fun t : G [] .pr => rhoFormer.obs t)
      ((instantiate_commInput (arguments payload)).trans input.symm))
  · change rhoTyped.similarity.similar (rhoFormer.obs (instantiate (arguments payload) commOutput))
      (instantiateObservation seed (rhoFormer.obs (valueAt j)))
    rw [instantiateObservation_closed]
    exact equal_observation (congrArg (fun t : G [] .pr => rhoFormer.obs t)
      ((instantiate_commOutput (arguments payload)).trans output.symm))

def left := selected 0 1 4 message (by decide)
def right := selected 2 3 5 zeroT (by decide)
def competing := selected 0 3 5 zeroT (by decide)

private theorem openLeft : left.Enabled entry seed :=
  chosen _ (by decide) (by decide) (by decide) rfl rfl

private theorem openRight : right.Enabled entry seed :=
  chosen _ (by decide) (by decide) (by decide) rfl rfl

private theorem openCompeting : competing.Enabled entry seed :=
  chosen _ (by decide) (by decide) (by decide) rfl rfl

private theorem disjoint : Apart left right := by unfold Apart; decide

private theorem delivered {s : SoupState sig} {g : Grounding sig s.frame} {i j k : Nat}
    {arg : G [] .pr} (different : i ≠ j)
    (known : rhoTyped.similarity.Solves g s.knowledge) (ok : (selected i j k arg different).Enabled s g) :
    let p := selected i j k arg different
    instantiateObservation (p.extended g) ((p.result s).label k) = rhoFormer.obs (echo arg) := by
  intro p
  have made := (p.labels known ok).2
  change [instantiateObservation (p.extended g) ((p.result s).label k)] =
    [rhoFormer.obs (instantiate (arguments arg) commMade)] at made
  have contractum : instantiate (arguments arg) commMade = echo arg := made_instantiation_ground (arguments arg)
  exact (List.cons.inj made).1.trans (congrArg (fun t : G [] .pr => rhoFormer.obs t) contractum)

/-- Two honest higher-order reaction instances interchange while keeping
their chosen partners and their distinct instantiated continuations. -/
theorem rho_two_selected_deliveries :
    let l := left.result entry
    let r := right.result entry
    let lr := right.result l
    let rl := left.result r
    (soupTarget rhoTyped).Step entry l ∧ (soupTarget rhoTyped).Step entry r ∧
    (soupTarget rhoTyped).Step l lr ∧ (soupTarget rhoTyped).Step r rl ∧
    lr.present = {4,5} ∧ rl.present = {4,5} ∧
    instantiateObservation (right.extended (left.extended seed)) (lr.label 4) = rhoFormer.obs (echo message) ∧
    instantiateObservation (right.extended (left.extended seed)) (lr.label 5) = rhoFormer.obs (echo zeroT) := by
  intro l r lr rl
  obtain ⟨a,b,c,d,present,_⟩ := square solves openLeft openRight disjoint
  have live : lr.present = {4,5} := by
    change (right.result (left.result entry)).present = _
    rw [Plan.present_eq,Plan.present_eq]
    decide
  have firstMade := delivered (i:=0) (j:=1) (k:=4) (arg:=message) (by decide) solves openLeft
  have after := residual solves openLeft openRight disjoint
  have keep := (right.labels (left.solves solves openLeft) after).1 4 (by decide)
  refine ⟨a,b,c,d,live,present.symm.trans live,keep.trans firstMade,?_⟩
  exact delivered (i:=2) (j:=3) (k:=5) (arg:=(zeroT : G [] .pr)) (by decide)
    (left.solves solves openLeft) after

/-- Changing only the receiver identity changes residual admission.
Both initial instances fire, but they cannot consume that same receiver. -/
theorem rho_same_receiver_refuses :
    (soupTarget rhoTyped).Step entry (left.result entry) ∧
    (soupTarget rhoTyped).Step entry (competing.result entry) ∧
    ¬ Apart left competing ∧ ¬ competing.Enabled (left.result entry) (left.extended seed) := by
  refine ⟨left.steps solves openLeft,competing.steps solves openCompeting,?_,?_⟩
  · intro apart
    exact Finset.disjoint_left.mp apart.1 (by decide : 0 ∈ left.take.toFinset)
      (by decide : 0 ∈ competing.take.toFinset)
  · intro ok
    have consumed : 0 ∉ (left.result entry).present := by rw [Plan.present_eq]; decide
    exact consumed (ok.present 0 (by decide))

def twoInputs : ClosedTerm sig rhoTyped.former.proc := rhoTyped.former.bagOf
  (rhoComm.take.map (instantiate (arguments message)) ++ rhoComm.take.map (instantiate (arguments zeroT)))

def cold := initialState rhoTyped.former twoInputs

private theorem cold_holds : rhoTyped.Holds cold
    (rhoTyped.takenClasses rhoComm (arguments message) + rhoTyped.takenClasses rhoComm (arguments zeroT) + 0) := by
  have member : rhoComm ∈ rhoTyped.reactions := List.mem_cons_self
  let a : Grounding sig rhoComm.frame := arguments message
  let b : Grounding sig rhoComm.frame := arguments zeroT
  let xs : List (ClosedTerm sig rhoTyped.former.proc) := rhoComm.take.map (instantiate a)
  let ys : List (ClosedTerm sig rhoTyped.former.proc) := rhoComm.take.map (instantiate b)
  have pieces : rhoTyped.soup twoInputs = (((xs ++ ys).map rhoTyped.soup).sum) :=
    rhoTyped.soup_bagOf (xs ++ ys)
  have first : (xs.map rhoTyped.soup).sum = rhoTyped.takenClasses rhoComm a :=
    rhoTyped_admissible.taken_soup member a
  have second : (ys.map rhoTyped.soup).sum = rhoTyped.takenClasses rhoComm b :=
    rhoTyped_admissible.taken_soup member b
  rw [List.map_append,List.sum_append,first,second] at pieces
  exact ⟨_,(rhoTyped.initial_reads twoInputs),by
    simp only [cold,initialState,Finset.sum_singleton,add_zero]
    exact pieces⟩

private theorem no_cold_plan (p : Plan rhoTyped) (g : Grounding sig cold.frame) (ok : p.Enabled cold g) :
    False := by
  have reaction : p.reaction = rhoComm := List.mem_singleton.mp p.member
  have both : p.take.length = 2 := by
    have length := (List.forall₂_iff_zip.mp ok.matchAt).1
    rw [reaction] at length
    exact length.symm
  have sub : p.take.toFinset ⊆ cold.present := fun o mem => ok.present o (List.mem_toFinset.mp mem)
  have size := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup p.take_distinct,both] at size
  exact (by decide : ¬ (2 : Nat) ≤ 1) size

/-- Two source reactions in an initially packed bag have one genuinely
nonempty common silent preparation, then four real compiled edges. -/
theorem rho_shared_heating :
    ∃ ready : SoupState sig, ready ≠ cold ∧
      Relation.ReflTransGen (rhoTyped.Silent
        (rhoTyped.takenClasses rhoComm (arguments message) + rhoTyped.takenClasses rhoComm (arguments zeroT) + 0)) cold ready ∧
      ∃ (l r : Plan rhoTyped), Apart l r ∧
        (soupTarget rhoTyped).Step ready (l.result ready) ∧ (soupTarget rhoTyped).Step ready (r.result ready) ∧
        (soupTarget rhoTyped).Step (l.result ready) (r.result (l.result ready)) ∧
        (soupTarget rhoTyped).Step (r.result ready) (l.result (r.result ready)) ∧
        rhoTyped.Holds (r.result (l.result ready))
          (rhoTyped.madeSoup rhoComm (arguments message) + rhoTyped.madeSoup rhoComm (arguments zeroT) + 0) ∧
        rhoTyped.Holds (l.result (r.result ready))
          (rhoTyped.madeSoup rhoComm (arguments message) + rhoTyped.madeSoup rhoComm (arguments zeroT) + 0) := by
  have inside : rhoComm ∈ rhoTyped.reactions := List.mem_cons_self
  obtain ⟨ready,pre,g,l,r,k,a,b,apart,_,_,_,_,_,_,leftEnd,rightEnd⟩ :=
    independent_reactions rhoTyped_admissible rhoComm rhoComm inside inside
      (arguments message) (arguments zeroT) 0 cold_holds
  obtain ⟨al,ar,bl,br,_,_⟩ := square k a b apart
  refine ⟨ready,?_,pre,l,r,apart,al,ar,bl,br,leftEnd,rightEnd⟩
  intro same
  subst ready
  exact no_cold_plan l g a

/-- The order exchange really is necessary: interpreting both unrenamed
labels with the same assignment gives different payloads at occurrence 4.
That assignment is not required to solve both unrenamed ledgers. -/
theorem rho_identity_confuses_fresh_bindings :
    let lr := right.result (left.result entry)
    let rl := left.result (right.result entry)
    instantiateObservation (exchangeAt entry left right) (lr.label 4) = rl.label 4 ∧
      lr.label 4 ≠ rl.label 4 := by
  intro lr rl
  refine ⟨square_symbolic_labels solves openLeft openRight disjoint 4,?_⟩
  let fixed : Grounding sig rl.frame := right.extended (left.extended seed)
  obtain ⟨_,_,_,_,_,_,leftValue,_⟩ := rho_two_selected_deliveries
  have residualL := residual solves openRight openLeft disjoint.symm
  have opposite := (reactionFiring_labels rhoTyped.similarity rhoTyped.former rhoComm
    left.site (s := right.result entry) (left.extended seed) (arguments zeroT)
    (left.admits (right.solves solves openRight) residualL).1).2
  change [instantiateObservation fixed (rl.label 4)] =
    [rhoFormer.obs (instantiate (arguments zeroT) commMade)] at opposite
  have rightValue : instantiateObservation fixed (rl.label 4) = rhoFormer.obs (echo zeroT) :=
    (List.cons.inj opposite).1.trans (congrArg (fun t : G [] .pr => rhoFormer.obs t)
      (made_instantiation_ground (arguments zeroT)))
  intro identity
  have equal := leftValue.symm.trans ((congrArg (instantiateObservation fixed) identity).trans rightValue)
  have different : ByInstantiation.read (echo message) ≠ ByInstantiation.read (echo zeroT) := by
    decide +kernel
  exact different (congrArg (fun t : G [] .pr => ByInstantiation.read t) (observe_injective equal))

def withRepeatedEquation : SoupState sig :=
  {entry with knowledge := [(rhoFormer.obs message,rhoFormer.obs message),
    (rhoFormer.obs message,rhoFormer.obs message)]}

private theorem repeatedEnabled (p : Plan rhoTyped) (ok : p.Enabled entry seed) :
    p.Enabled withRepeatedEquation seed :=
  ⟨ok.present,ok.fresh,ok.matchAt⟩

/-- Keeping exactly the equations, rather than a set of equations,
retains two copies of the old equation alongside both match blocks. -/
theorem rho_repeated_equations_survive :
    let lr := right.result (left.result withRepeatedEquation)
    let rl := left.result (right.result withRepeatedEquation)
    (Interface.Frames.applyStore (knowledgeOf rhoTyped.similarity) (exchangeAt withRepeatedEquation left right)
      lr.knowledge).Perm rl.knowledge ∧ lr.knowledge.length = 6 ∧ rl.knowledge.length = 6 := by
  intro lr rl
  refine ⟨square_equations (repeatedEnabled left openLeft) (repeatedEnabled right openRight),?_,?_⟩
  · change (right.result (left.result withRepeatedEquation)).knowledge.length = _
    rw [Plan.result_knowledge right,Plan.result_knowledge left]; rfl
  · change (left.result (right.result withRepeatedEquation)).knowledge.length = _
    rw [Plan.result_knowledge left,Plan.result_knowledge right]; rfl

end Mettapedia.GSLT.Compilation.Hosting.ScopedBagInterchange.Controls
