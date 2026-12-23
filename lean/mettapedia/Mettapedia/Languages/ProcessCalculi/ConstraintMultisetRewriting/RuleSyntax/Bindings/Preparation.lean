module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Locality
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.ValidationPolicies

/-!
# Carry a particular prepared event to a publication cut

The continuation, its replies and the proposed edit are kept. Checking a
claim is a different computation from running a service again. The
condition on the ledger remains explicit. The comparison here fixes the
frame, code and interpretation of local operations. An opening or
generation change requires transport or a fresh activation.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Preparation

open Interface (Frames)
open MeTTaCalculus.OccurrenceCommits
open LocalProgram (execute issued Event)
open Locality (Choice)

universe uO uOp
variable {Obj : Type uO} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {O Q : Type} [DecidableEq O] {Local : Obj → Type → Type → Type uOp}
  (X : Frames Tm Hom) (P : LocalProgram.Policy Tm Q)
  (L : LocalProgram.System Local Tm Hom O Q) (s : Snapshot Tm O Q)
  (saved : Choice X P L s)

def direct : Snapshot Tm O Q := publish X s saved.val.change

theorem uninterrupted :
    (execute X P L).result saved.val saved.property = direct X P L s saved ∧
    (execute X P L).Moves s (direct X P L s saved) :=
  ⟨rfl,saved.val,saved.property,rfl⟩

/- A receiving cut in the same frame can have different facts,
different occupants, and an entirely different labelling. -/
variable (facts : Access.Store (Tm s.frame) Q) (live : Finset O) (labels : O → Tm s.frame)

abbrev now : Snapshot Tm O Q := ⟨s.frame,facts,live,labels⟩

def keeps (f : Event L (now s facts live labels)) : Prop :=
  f.site = saved.val.site ∧ f.input = saved.val.input ∧ f.log = saved.val.log ∧
    f.change = saved.val.change

def validates : Prop :=
  Access.Stable (Access.atCut s) (Access.atCut (now s facts live labels)) saved.val.log ∧
    Permits labels Mode.serializable live saved.val.change.commit ∧
    P saved.val.change.target (saved.val.change.facts X (now s facts live labels))

theorem resources :
    saved.val.change.Legal (now s facts live labels) ↔
      Permits labels Mode.serializable live saved.val.change.commit := by
  have old := saved.property.1
  have test := permits_serializable_iff (label := labels) (store := live)
    (c := saved.val.change.commit) old.2.2.2.apart
  exact ⟨fun h => test.mpr h.2.2.2,fun h => ⟨old.1,old.2.1,old.2.2.1,test.mp h⟩⟩

theorem log_iff :
    issued L (now s facts live labels) saved.val.site saved.val.input saved.val.log saved.val.change ↔
    Access.Stable (Access.atCut s) (Access.atCut (now s facts live labels)) saved.val.log :=
  Access.retained (L.service s.frame) _ _ _ _ _ saved.val.proof

/-- No service appears on the right, and no search for substitute
answers is permitted on the left. -/
theorem publishable :
    (∃ f : Choice X P L (now s facts live labels), keeps X P L s saved facts live labels f.val) ↔
    validates X P L s saved facts live labels := by
  constructor
  · rintro ⟨⟨⟨i,x,xs,p,h⟩,ok,law⟩,hi,hx,hxs,hp⟩
    change i = saved.val.site at hi
    change x = saved.val.input at hx
    change xs = saved.val.log at hxs
    change p = saved.val.change at hp
    subst i x xs p
    exact ⟨(log_iff ..).mp h,(resources ..).mp ok,law⟩
  · rintro ⟨seen,claims,law⟩
    exact ⟨⟨⟨saved.val.site,saved.val.input,saved.val.log,saved.val.change,(log_iff ..).mpr seen⟩,
      (resources ..).mpr claims,law⟩,rfl,rfl,rfl,rfl⟩

def reuse (h : validates X P L s saved facts live labels) : Choice X P L (now s facts live labels) :=
  ⟨⟨saved.val.site,saved.val.input,saved.val.log,saved.val.change,(log_iff ..).mpr h.1⟩,
    (resources ..).mpr h.2.1,h.2.2⟩

theorem survives {V : Type} [Monoid V] (w : LocalProgram.Pricing L V)
    (h : validates X P L s saved facts live labels) :
    let f := reuse X P L s saved facts live labels h
    keeps X P L s saved facts live labels f.val ∧
    LocalProgram.evaluate L (now s facts live labels) w f.val =
      LocalProgram.evaluate L s w saved.val ∧
    (execute X P L).Moves (now s facts live labels)
      (publish X (now s facts live labels) saved.val.change) :=
  ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,(reuse X P L s saved facts live labels h).val,
    (reuse X P L s saved facts live labels h).property,rfl⟩

theorem same_cut :
    validates X P L s saved s.facts s.present s.label :=
  (publishable ..).mp ⟨saved,rfl,rfl,rfl,rfl⟩

/-- If the knowledge has not changed, a proof of the store policy can be
reused too. Other observation and resource checks remain independent. -/
theorem fixed_store :
    validates X P L s saved s.facts live labels ↔
      Access.Stable (Access.atCut s) (Access.atCut (now s s.facts live labels)) saved.val.log ∧
      Permits labels Mode.serializable live saved.val.change.commit :=
  ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,saved.property.2⟩⟩

/-- Two current objects with the same retained history are one event.
The number of *different* viable requests may have changed. -/
theorem unique (f g : Choice X P L (now s facts live labels))
    (hf : keeps X P L s saved facts live labels f.val)
    (hg : keeps X P L s saved facts live labels g.val) : f = g := by
  apply Subtype.ext
  obtain ⟨⟨i,x,xs,p,h⟩,_⟩ := f
  obtain ⟨⟨j,y,ys,q,k⟩,_⟩ := g
  have sites : i = j := hf.1.trans hg.1.symm
  have inputs : x = y := hf.2.1.trans hg.2.1.symm
  have logs : xs = ys := hf.2.2.1.trans hg.2.2.1.symm
  have edits : p = q := hf.2.2.2.trans hg.2.2.2.symm
  subst j y ys q
  rfl


/-- The comparison alone uses finite table operations and equality of
observed terms. No equality on operations, arrows or proof terms is
needed. The implementation of a regional read may use an index. -/
def compare {T : Type} [DecidableEq T] (x y : Access.Readout T O Q)
    [DecidableEq Q] : Access.Probe T O → Bool
  | .slot i => decide (x.slot i = y.slot i)
  | .region r => decide (x.region r = y.region r)
  | .knowledge => decide (x.knowledge = y.knowledge)

theorem compare_iff {T : Type} [DecidableEq T] (x y : Access.Readout T O Q)
    [DecidableEq Q] (p : Access.Probe T O) :
    compare x y p = true ↔ Access.Same x y p := by
  cases p <;> simp [compare,Access.Same]

section Fast

variable [DecidableEq (Tm s.frame)] [DecidableEq Q]

/-- At fixed knowledge this executable checker is complete even if the
original rule used a service with no decision procedure. -/
def check : Bool :=
  let t := now s s.facts live labels
  (Access.reads saved.val.log).all (compare (Access.atCut s) (Access.atCut t)) &&
    decide (Enabled labels live saved.val.change.commit)

theorem check_iff :
    check X P L s saved live labels = true ↔
      ∃ f : Choice X P L (now s s.facts live labels), keeps X P L s saved s.facts live labels f.val := by
  rw [publishable,fixed_store,permits_serializable_iff saved.property.1.2.2.2.apart]
  simp [check,Access.Stable,List.all_eq_true,compare_iff]

theorem check_same : check X P L s saved s.present s.label = true :=
  (check_iff ..).mpr ⟨saved,rfl,rfl,rfl,rfl⟩

end Fast

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Preparation
