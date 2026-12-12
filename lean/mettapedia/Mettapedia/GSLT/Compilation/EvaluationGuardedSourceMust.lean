module

public import Mettapedia.GSLT.Compilation.EvaluationGuardedMust

/-! # Projecting a checked physical graph to authored root attempts

A successful source value has two additional physical publications in
the CEK graph. A root contraction preserves its input's continuation.
The comparison covers each root menu reached from the selected input,
including an avoiding cycle, and follows the independent Offers judgment.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ClosedPremises.Reference
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Control.LocalStrategy (Language Offer Offers inspect_iff)
open EvaluationMachineLowering
open EvaluationStructuralValues
open Mettapedia.GSLT.InevitableObservation

abbrev Authored := Language Pattern String String Witness

def authoredStep (l : Authored) (mode : String) (s t : Pattern) :=
  ∃ e more w, Offers l mode s (l.word mode s) (.root e more) ∧ (w,t) ∈ e :: more

def Goal.accepts (goal : Goal) (v : Pattern) : Bool :=
  match goal with
  | .anyValue => true
  | .exactValue t => v == t

def authoredGoal (l : Authored) (mode : String) (goal : Goal) (t : Pattern) :=
  Offers l mode t (l.word mode t) .value ∧ goal.accepts t = true

def returning (sort : String) (t : Pattern) :=
  Pattern.apply (NativeTable.layout.ret sort) [t,.apply (NativeTable.layout.halt sort) []]

def entry (sort : String) : Pattern → Option Pattern
  | .apply h [t,.apply k []] => if h == NativeTable.layout.eval sort && k == NativeTable.layout.halt sort then some t else none
  | _ => none

private theorem entry_load (sort : String) (t : Pattern) : entry sort (load NativeTable.layout sort t) = some t := by simp [entry,load]

def localMatch (l : Authored) (mode sort : String) (g : Graph) (t : Pattern) :=
  match Control.LocalStrategy.inspect l mode t (l.word mode t) with
  | .value =>
    g.next (load NativeTable.layout sort t) == {returning sort t} &&
      g.next (returning sort t) == {value NativeTable.layout sort t} && g.next (value NativeTable.layout sort t) == ∅
  | .root e es => g.next (load NativeTable.layout sort t) == ((e::es).map (fun (v : Witness × Pattern) => load NativeTable.layout sort v.2)).toFinset
  | .stuck => g.next (load NativeTable.layout sort t) == ∅
  | .pending | .child .. => false

def agreesAtLoads (l : Authored) (mode sort : String) (g : Graph) :=
  g.states.all (fun s => match entry sort s with
    | some t => localMatch l mode sort g t
    | none => true)

private theorem checked_at {l : Authored} {mode sort g} (qualified : agreesAtLoads l mode sort g = true)
    {t : Pattern} (seen : load NativeTable.layout sort t ∈ g.states) : localMatch l mode sort g t = true := by
  have found := List.all_eq_true.mp qualified _ seen
  rw [entry_load] at found
  exact found

private theorem hit_load (q : Goal) (s : String) (t : Pattern) : q.hit s (load NativeTable.layout s t) = false := by
  simp [Goal.hit,load]

private theorem hit_returning (q : Goal) (s : String) (t : Pattern) : q.hit s (returning s t) = false := by
  simp [Goal.hit,returning]

private theorem hit_done (q : Goal) (s : String) (t : Pattern) : q.hit s (value NativeTable.layout s t) = q.accepts t := by
  cases q <;> simp [Goal.hit,Goal.accepts,value]

private theorem authored_edges {l : Authored} {mode : String} {s : Pattern} {first more}
    (here : Control.LocalStrategy.inspect l mode s (l.word mode s) = .root first more) (t : Pattern) :
    authoredStep l mode s t ↔ t ∈ ((first::more).map Prod.snd) := by
  constructor
  · rintro ⟨e,es,w,offer,chosen⟩
    obtain ⟨rfl,rfl⟩ := Offer.root.inj (here.symm.trans ((inspect_iff ..).mpr offer))
    exact List.mem_map.mpr ⟨(w,t),chosen,rfl⟩
  · intro found
    obtain ⟨⟨w,u⟩,at_,rfl⟩ := List.mem_map.mp found
    exact ⟨first,more,w,(inspect_iff ..).mp here,at_⟩

/-- The order comes directly from the independent source offers. For a
checked root graph value publication and administrative closure belong to
the current breadth-first frontier. -/
def authoredNext (l : Authored) (mode : String) (s : Pattern) : List Pattern :=
  match Control.LocalStrategy.inspect l mode s (l.word mode s) with
  | .root first rest => (first :: rest).map Prod.snd
  | _ => []

def authoredReport (l : Authored) (mode : String) (s : Pattern) : Option Pattern :=
  match Control.LocalStrategy.inspect l mode s (l.word mode s) with
  | .value => some s
  | _ => none

theorem authoredNext_iff (l : Authored) (mode : String) (s t : Pattern) :
    t ∈ authoredNext l mode s ↔ authoredStep l mode s t := by
  cases h : Control.LocalStrategy.inspect l mode s (l.word mode s) with
  | root first rest => simpa [authoredNext,h] using (authored_edges h t).symm
  | _ => simp [authoredNext,h,authoredStep,← inspect_iff]

theorem authoredReport_iff (l : Authored) (mode : String) (s t : Pattern) :
    authoredReport l mode s = some t ↔ s = t ∧ Offers l mode s (l.word mode s) .value := by
  cases h : Control.LocalStrategy.inspect l mode s (l.word mode s) <;>
    simp [authoredReport,h,← inspect_iff]

private theorem singleton_win (g : Graph) (hit : Pattern → Prop) (s t : Pattern)
    (one : g.next s = {t}) (wins : Inevitable (fun a b => b ∈ g.next a) hit t) :
    Inevitable (fun a b => b ∈ g.next a) hit s := by
  refine .progress ⟨t,by simp [one]⟩ ?_
  intro v member
  obtain rfl : v = t := by simpa [one] using member
  exact wins

private theorem realize {l : Authored} {mode sort g} (qualified : agreesAtLoads l mode sort g = true)
    (closed : ∀ e ∈ g.edges, e.2 ∈ g.states) (goal : Goal) {t : Pattern}
    (win : Inevitable (authoredStep l mode) (authoredGoal l mode goal) t)
    (here : load NativeTable.layout sort t ∈ g.states) :
    Inevitable (fun a b => b ∈ g.next a) (fun s => goal.hit sort s = true) (load NativeTable.layout sort t) := by
  induction win with
  | @hit t hit =>
    have checked := checked_at qualified here
    simp only [localMatch,(inspect_iff ..).mpr hit.1,Bool.and_eq_true,beq_iff_eq] at checked
    exact singleton_win _ _ _ _ checked.1.1 (singleton_win _ _ _ _ checked.1.2 (.hit (by simpa [hit_done] using hit.2)))
  | @progress s room _ ih =>
    obtain ⟨v,e,es,w,offers,which⟩ := room
    have read := (inspect_iff ..).mpr offers
    have checked := checked_at qualified here
    simp only [localMatch,read,beq_iff_eq] at checked
    have same (u : Pattern) : load NativeTable.layout sort u ∈ g.next (load NativeTable.layout sort s) ↔ authoredStep l mode s u := by
      rw [authored_edges read,checked,List.mem_toFinset,List.mem_map,List.mem_map]
      constructor
      · rintro ⟨⟨event,out⟩,chosen,eq⟩
        have outEq : out = u := by simpa [load] using eq
        exact ⟨(event,out),chosen,outEq⟩
      · rintro ⟨pair,chosen,eq⟩
        exact ⟨pair,chosen,congrArg (load NativeTable.layout sort) eq⟩
    refine .progress ⟨_,(same v).mpr ⟨e,es,w,offers,which⟩⟩ ?_
    intro out edge
    rw [checked,List.mem_toFinset] at edge
    obtain ⟨⟨ev,u⟩,_,rfl⟩ := List.mem_map.mp edge
    have physical : load NativeTable.layout sort u ∈ g.next (load NativeTable.layout sort s) := checked.symm ▸ List.mem_toFinset.mpr edge
    exact ih u ((same u).mp physical) (closed _ (Graph.mem_next.mp physical))

private theorem reflect {l : Authored} {mode sort g} (qualified : agreesAtLoads l mode sort g = true)
    (closed : ∀ e ∈ g.edges, e.2 ∈ g.states) (goal : Goal) {s : Pattern}
    (win : Inevitable (fun a b => b ∈ g.next a) (fun s => goal.hit sort s = true) s) :
    ∀ t, s = load NativeTable.layout sort t → s ∈ g.states → Inevitable (authoredStep l mode) (authoredGoal l mode goal) t := by
  induction win with
  | hit h => rintro t rfl _; simp [hit_load] at h
  | @progress s live all_ ih =>
    rintro t rfl seen
    have checked := checked_at qualified seen
    cases decision : Control.LocalStrategy.inspect l mode t (l.word mode t) with
    | stuck =>
      simp only [localMatch,decision,beq_iff_eq] at checked
      simp [checked] at live
    | pending | child => simp [localMatch,decision] at checked
    | value =>
      simp only [localMatch,decision,Bool.and_eq_true,beq_iff_eq] at checked
      have move : returning sort t ∈ g.next (load NativeTable.layout sort t) := by simp [checked.1.1]
      have arrived := Mettapedia.GSLT.InevitableObservation.next (all_ _ move)
        (t := value NativeTable.layout sort t) ⟨by simp [hit_returning],by simp [checked.1.2]⟩
      apply Inevitable.hit
      refine ⟨(inspect_iff ..).mp decision,?_⟩
      cases arrived with
      | hit ok => simpa [hit_done] using ok
      | progress enabled _ => simp [checked.2] at enabled
    | root first more =>
      simp only [localMatch,decision,beq_iff_eq] at checked
      refine .progress ⟨first.2,(authored_edges decision _).mpr (List.mem_map_of_mem List.mem_cons_self)⟩ ?_
      intro u edge
      obtain ⟨pair,found,same⟩ := List.mem_map.mp ((authored_edges decision u).mp edge)
      have backed : load NativeTable.layout sort u ∈ g.next (load NativeTable.layout sort t) := by
        rw [checked,List.mem_toFinset]
        exact List.mem_map.mpr ⟨pair,found,congrArg (load NativeTable.layout sort) same⟩
      exact ih _ backed u rfl (closed _ (Graph.mem_next.mp backed))

theorem Checked.authored_must {p mode sort packet input g} (checked : Checked p mode sort packet input g)
    (agreement : agreesAtLoads p.interface mode sort g = true) (goal : Goal) :
    checked.result goal = .yes ↔ Inevitable (authoredStep p.interface mode) (authoredGoal p.interface mode goal) input := by
  have contains : load NativeTable.layout sort input ∈ g.states := checked.origin ▸ checked.starts
  have closed (e) (m : e ∈ g.edges) := (checked.closed e m).2
  have cutClosed : ∀ x ∈ g.states.toFinset, Control.AuthoredEvaluation.Must.cut g.next (goal.hit sort) x ⊆ g.states.toFinset := by
    intro x _ y move
    have member : y ∈ g.next x := by
      unfold Control.AuthoredEvaluation.Must.cut at move
      split at move
      · simp at move
      · exact move
    exact List.mem_toFinset.mpr (closed _ (Graph.mem_next.mp member))
  rw [Checked.result,Control.AuthoredEvaluation.Must.inspect_exact _ _ _ _ cutClosed]
  change Inevitable _ _ g.start ↔ _
  rw [checked.origin]
  exact ⟨fun win => reflect agreement closed goal win _ rfl contains,
    fun win => realize agreement closed goal win contains⟩

end Mettapedia.GSLT.Compilation.ClosedPremises.Reference
