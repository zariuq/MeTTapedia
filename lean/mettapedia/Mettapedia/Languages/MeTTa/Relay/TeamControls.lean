module

public import Mettapedia.Languages.MeTTa.Relay.TeamReplay

/-!
# Shared and private contextual functions at a live commit

Two roles have the same local spelling for a private function. Their
public function must agree under both binders, not merely when applied
on the diagonal. The functions have no assumptions on the base signature.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.TeamControls

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.JointFirings Ports
open Mettapedia.Machines.VersionedValidation.DeferredStep
open TeamPublication

variable {S : Signature} (s : S.Srt)

def layout : Ports S where
  Role := Bool
  Name := Unit
  Private _ := Unit
  exports _ p := p = ()
  origin p := ⟨false, by cases p; rfl⟩
  publicArity _ := ([s,s],s)
  privateArity _ _ := ([s,s],s)

def proj (right : Bool) : Term (signature S (Closed S)) [s,s] s :=
  if right then .var (.succ .zero) else .var .zero

def shared (i : Bool) : Observation S ((layout s).declaration i) :=
  observe (generator ((layout s).declaration i) (.inl ⟨(),rfl⟩))

def own (i : Bool) : Observation S ((layout s).declaration i) :=
  observe (generator ((layout s).declaration i) (.inr ()))

def part (i : Bool) : Pick ((layout s).declaration i) ℕ :=
  ⟨[(if i then 1 else 0, shared s i)], [(if i then 3 else 2, own s i)],
    [observe (.var .zero : Term (signature S ((layout s).declaration i)) [s] s)],
    [(if i then 5 else 4, own s i)]⟩

def job : Ports.Plan (layout s) ℕ where
  order := [false,true]
  all := by change ∀ i : Bool, i ∈ [false,true]; decide
  unique := by change ([false,true] : List Bool).Nodup; decide
  picks := part s

def room (disagree : Bool) : Store S ℕ :=
  ⟨{0,1,2,3}, fun n => observe (proj s (decide (n = 3) || (disagree && decide (n = 1))))⟩

def assignments (disagree : Bool) : (layout s).Family (Closed S) :=
  fun i x => match x with
  | .inl _ => proj s (disagree && i)
  | .inr _ => proj s i

theorem individual (bad : Bool) (i : Bool) :
    (part s i).Matches (room s bad) (assignments s bad i) ∧
    (part s i).guarded (room s bad) (assignments s bad i) := by
  constructor
  · cases i <;> cases bad <;>
      simp [Pick.Matches,part,room,shared,own,instantiateObservation_observe,instantiate_generator]
        <;> exact ⟨rfl,rfl⟩
  · intro test present o _ eq
    obtain rfl := List.mem_singleton.mp present
    have same := congrArg Sigma.fst eq
    change ([s] : List S.Srt) = [s,s] at same
    simp at same

def view : Plan.Effect (layout s) ℕ :=
  ⟨{2,3,4,5}, [(false,[(4,observe (proj s false))]), (true,[(5,observe (proj s true))])]⟩

def takeOK (i : ℕ) := decide (i < 2)
def makeOK (i : ℕ) := decide (4 ≤ i)

theorem agree : (job s).Source (room s false) takeOK makeOK (view s) := by
  refine ⟨?_,?_,assignments s false,?_,individual s false,?_⟩
  · change ([0,1] : List ℕ).Nodup ∧ ([4,5] : List ℕ).Nodup ∧
      (∀ o ∈ [0,1], o ∈ ({0,1,2,3} : Finset ℕ) ∧ takeOK o) ∧
      (∀ o ∈ [2,3], o ∈ ({0,1,2,3} : Finset ℕ) ∧ o ∉ ([0,1] : List ℕ)) ∧
      (∀ o ∈ [4,5], o ∉ ({0,1,2,3} : Finset ℕ) ∧ makeOK o)
    decide
  · change ({2,3,4,5} : Finset ℕ) = ({0,1,2,3} \ [0,1].toFinset) ∪ [4,5].toFinset
    decide
  · intro i j p a b
    rfl
  · simp [view,job,Plan.output,Pick.outputs,part,own,instantiateObservation_observe,
      instantiate_generator]
    rfl

/-- Each role has a solution. No amount of search can make their
public functions agree. Their private functions are not the obstruction. -/
theorem incompatible (out : Plan.Effect (layout s) ℕ) :
    ¬ (job s).Source (room s true) takeOK makeOK out := by
  rintro ⟨_,_,f,compatible,ok,_⟩
  have one := (ok false).1.1 _ (List.mem_singleton_self _)
  have two := (ok true).1.1 _ (List.mem_singleton_self _)
  change instantiateObservation (f false) (shared s false) = observe (proj s false) at one
  change instantiateObservation (f true) (shared s true) = observe (proj s true) at two
  rw [shared,instantiateObservation_observe,instantiate_generator] at one two
  rw [compatible false true () rfl rfl] at one
  have clash : proj s false = proj s true := observe_injective (one.symm.trans two)
  cases clash

def seats : Roster (layout s) where
  grant := ⟨fun (i : Bool) => if i then 8 else 7, by
    change Function.Injective (fun i : Bool => if i then (8 : ℕ) else 7)
    intro i j
    cases i <;> cases j <;> decide⟩
  basis := fun (i : Bool) => if i then some 4 else none

def original : State (Store S ℕ) := ⟨room s false,0,∅,∅⟩

def reserved := save (original s) (seats s) (job s) 9 (view s)

theorem permission_checks :
    (commit (original s) 4 [7,8] (reserved s)).isSome = true ∧
    commit (original s) 5 [7,8] (reserved s) = none ∧
    commit (original s) 4 [8,7] (reserved s) = none ∧
    commit {original s with revoked := {8}} 4 [7,8] (reserved s) = none ∧
    commit {original s with clock := 2} 4 [7,8] (reserved s) = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- A new unary observation can defeat the negative premise while
every positive reading and every allocated name survives. -/
def extra (block : Bool) : Store S ℕ :=
  ⟨insert 6 (room s false).live, fun o =>
    if o = 6 ∧ block then observe (.var .zero : Term (signature S (Closed S)) [s] s)
    else (room s false).label o⟩

theorem prior :
    (job s).presentAt (assignments s false) (room s false) takeOK makeOK :=
  ⟨(agree s).1,fun _ _ _ _ _ => rfl,individual s false⟩

theorem retain_unrelated :
    (job s).Source (extra s false) takeOK makeOK
      ⟨{2,3,4,5,6},(job s).output (assignments s false)⟩ := by
  have now : (job s).presentAt (assignments s false) (extra s false) takeOK makeOK := by
    constructor
    · have good := (agree s).1
      refine ⟨good.1,good.2.1,?_,?_,?_⟩
      · exact fun o h => ⟨Finset.mem_insert_of_mem (good.2.2.1 o h).1, (good.2.2.1 o h).2⟩
      · exact fun o h => ⟨Finset.mem_insert_of_mem (good.2.2.2.1 o h).1, (good.2.2.2.1 o h).2⟩
      · change ∀ o ∈ [4,5], o ∉ insert 6 ({0,1,2,3} : Finset ℕ) ∧ makeOK o
        decide
    refine ⟨(prior s).2.1, fun i => ⟨?_,?_⟩⟩
    · simpa [Pick.Matches,extra,job] using (individual s false i).1
    · intro test present o _ eq
      obtain rfl := List.mem_singleton.mp present
      have same := congrArg Sigma.fst eq
      simp [extra,room,observe,instantiateObservation] at same
  have survives := ((job s).replay_iff _ _ _ (prior s) takeOK makeOK).mp now
  have result := (job s).retarget _ _ _ (prior s) survives
  have ids : ((extra s false).live \ (job s).selection.taken.toFinset) ∪
      (job s).selection.made.toFinset = {2,3,4,5,6} := by
    change (insert 6 ({0,1,2,3} : Finset ℕ) \ [0,1].toFinset) ∪ [4,5].toFinset = _
    decide
  rwa [ids] at result

theorem new_blocker (out : Plan.Effect (layout s) ℕ) :
    ¬ (job s).Source (extra s true) takeOK makeOK out := by
  rintro ⟨_,_,f,_,ok,_⟩
  exact (ok false).2 _ (List.mem_singleton_self _) 6 (Finset.mem_insert_self ..) rfl

def start : Ports.Cut S := ⟨room s false,4,by
  change ∀ o ∈ ({0,1,2,3} : Finset ℕ), o < 4
  decide⟩

/-- Another transaction makes just what the old team was going to
make, even using its prospective identifiers. It does not take inputs. -/
def writer : Ports.Plan (layout s) ℕ :=
  {job s with picks := fun i => {part s i with take := []}}

def inserted : Plan.Effect (layout s) ℕ :=
  ⟨{0,1,2,3,4,5}, (writer s).output (assignments s false)⟩

def middle : Ports.Cut S :=
  ⟨(inserted s).apply (room s false),6,by
    change ∀ o ∈ ({0,1,2,3,4,5} : Finset ℕ), o < 6
    decide⟩

theorem writer_step : (start s).Step (middle s) := by
  refine .fire (writer s) (take := takeOK) (make := makeOK) (effect := inserted s) ?_ ?_
    (by change 4 ≤ 6; decide) rfl
  · refine ⟨?_,?_,assignments s false,(prior s).2.1,fun i => ⟨?_,(individual s false i).2⟩,rfl⟩
    · change ([] : List ℕ).Nodup ∧ ([4,5] : List ℕ).Nodup ∧
        (∀ o ∈ ([] : List ℕ), o ∈ ({0,1,2,3} : Finset ℕ) ∧ takeOK o) ∧
        (∀ o ∈ [2,3], o ∈ ({0,1,2,3} : Finset ℕ) ∧ o ∉ ([] : List ℕ)) ∧
        (∀ o ∈ [4,5], o ∉ ({0,1,2,3} : Finset ℕ) ∧ makeOK o)
      decide
    · change ({0,1,2,3,4,5} : Finset ℕ) =
        ({0,1,2,3} \ ([] : List ℕ).toFinset) ∪ [4,5].toFinset
      decide
    · exact ⟨(fun _ h => nomatch h),(individual s false i).1.2⟩
  · change ∀ o ∈ ([4,5] : List ℕ), 4 ≤ o
    decide

theorem reserved_names_clash :
    ¬ (job s).Room (middle s).store takeOK makeOK := by
  intro fits
  exact (fits.2.2.2.2 4 (List.mem_cons_self ..)).1
    (show 4 ∈ ({0,1,2,3,4,5} : Finset ℕ) by decide)

theorem allocate_instead :
    ((job s).allocate 6).Source (middle s).store takeOK (fun o => decide (6 ≤ o))
      ((job s).publishAt (assignments s false) (middle s)) ∧
    ((job s).publishAt (assignments s false) (middle s)).live = {2,3,4,5,10,11} := by
  constructor
  · apply (job s).intact_source (assignments s false) (a := start s) (b := middle s)
      (prior s) (Relation.ReflTransGen.single (writer_step s))
    constructor
    · change ∀ o ∈ [0,1], o ∈ ({0,1,2,3,4,5} : Finset ℕ) ∧ takeOK o
      decide
    refine ⟨?_,?_⟩
    · change ∀ o ∈ [2,3], o ∈ ({0,1,2,3,4,5} : Finset ℕ)
      decide
    · intro i x mem o here fresh equal
      obtain rfl := List.mem_singleton.mp mem
      change o ∈ ({0,1,2,3,4,5} : Finset ℕ) at here
      change 4 ≤ o at fresh
      have cases : o = 4 ∨ o = 5 := by simp at here; omega
      rcases cases with rfl | rfl <;> cases congrArg Sigma.fst equal
  · change ({0,1,2,3,4,5} \ [0,1].toFinset : Finset ℕ) ∪
      [10,11].toFinset = {2,3,4,5,10,11}
    decide

end Mettapedia.Languages.MeTTa.Relay.TeamControls
