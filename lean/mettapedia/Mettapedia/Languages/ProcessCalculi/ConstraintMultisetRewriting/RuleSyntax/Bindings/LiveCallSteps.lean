module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LiveCallMachine

/-!
# Publication of the next task

A call takes its input occurrence, reads its library if needed, and
makes a new task at a fresh address. This is the ordinary ordered
execution with the consistency policy. The written body computes a
small response. Its last instruction constructs a frame-preserving
change, so the surrounding frame may be large.

The publication criterion applies with arbitrary other live data,
including other tasks, code and outer facts.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LiveCalls

open Interface (Frames)
open Worlds.Packages (Term extend)

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {O P Q Y S G : Type}

open LocalProgram (System consistent)
open MeTTaCalculus.OccurrenceCommits (fire)
open Adaptive (Returns thenDo done)

abbrev Edit (Tm : Obj → Type) (Hom : Obj → Obj → Type) (O P Q Y S G : Type) (a : Obj) :=
  Change (Data Tm O P Q Y S) Hom O G a

abbrev Services (Tm : Obj → Type) (O P Q Y S : Type) (a : Obj) :=
  Service O P Q Y S (Data Tm O P Q Y S a)

variable (X : Frames Tm Hom) (inspect : View Q Y S)

def readSlots (j : O) : Option P → List O
  | none => []
  | some _ => [j]

def edit (a : Obj) (arg : Args O P) (r : O × S) : Edit Tm Hom O P Q Y S G a :=
  ⟨a,X.id a,⟨[arg.1],readSlots r.1 arg.2.2,[arg.2.1]⟩,[],[.inr (.task r.1 r.2)],[]⟩

def machine (prior : G) : System (Services Tm O P Q Y S) (Data Tm O P Q Y S) Hom O G where
  Site _ := PUnit.{1}
  Input _ := Args O P
  service _ := service inspect
  code a _ arg := thenDo (Adaptive.compile (body O P Q Y S G _) arg)
    (fun r => done (edit X a arg r))
  prior _ _ := prior

variable [DecidableEq O] (s : World Tm O P Q Y S G) (prior : G)

abbrev anyTask := LocalProgram.execute (extend X (Row O P Q Y S))
  (consistent (extend X _)) (machine (O := O) (P := P) X inspect prior)

abbrev change (arg : Args O P) (r : O × S) : Edit Tm Hom O P Q Y S G s.frame :=
  edit X s.frame arg r

def next (arg : Args O P) (r : O × S) :=
  publish (extend X _) s (change X s arg r)

/-- A loaded task and its computed answer determine the proposal. -/
theorem proposed (args : Args O P) (p : Edit Tm Hom O P Q Y S G s.frame) :
    (∃ h, LocalProgram.issued (machine X inspect prior) s PUnit.unit args h p) ↔
      ∃ (j : O) (z : S), Selected inspect (Access.atCut s).slot args j z ∧
        change X s args (j,z) = p := by
  obtain ⟨i,o,arg⟩ := args
  change Returns (Access.meaning (service inspect) (Access.atCut s))
    (thenDo (Adaptive.compile (body _ _ _ _ _ _ _) (i,o,arg))
      (fun r => done (change X s (i,o,arg) r))) p ↔ _
  rw [Adaptive.returns_then]
  simp only [Adaptive.returns_done, Prod.exists]
  apply exists_congr
  intro j
  apply exists_congr
  intro z
  exact and_congr_left' ((Adaptive.yields ..).symm.trans (eval_iff inspect _ i o arg j z))

theorem live_slot (i : O) (t : Data Tm O P Q Y S s.frame) :
    (Access.atCut s).slot i = some t ↔ i ∈ s.present ∧ s.label i = t := by
  simp [Access.atCut]

theorem fresh_iff {i o j : O} {p : Option P} {z : S}
    (h : Selected inspect (Access.atCut s).slot (i,o,p) j z) :
    (change X s (i,o,p) (j,z)).Legal s ↔ o ∉ s.present := by
  obtain ⟨x,job,advance⟩ := h
  obtain ⟨active,task⟩ := (live_slot ..).mp job
  change i ∈ s.present at active
  change s.label i = _ at task
  rw [Change.legal_iff]
  cases advance with
  | internal =>
    constructor
    · exact fun h => Finset.disjoint_left.mp h.2.2.2.1.fresh
        (show o ∈ _ by simp [change,edit,Selection.commit])
    · intro avail
      refine ⟨List.nodup_singleton _,List.nodup_singleton _,rfl,⟨?_,?_,?_,?_,?_⟩,?_⟩ <;>
        simp [change,edit,readSlots,Selection.commit,active,avail]
  | enter b p _ lib _ =>
    obtain ⟨present,look⟩ := (live_slot ..).mp lib
    have ne : i ≠ j := by
      intro eq
      subst j
      cases task.symm.trans look
    constructor
    · exact fun h => Finset.disjoint_left.mp h.2.2.2.1.fresh
        (show o ∈ _ by simp [change,edit,Selection.commit])
    · intro avail
      refine ⟨List.nodup_singleton _,List.nodup_singleton _,rfl,⟨?_,?_,?_,?_,?_⟩,?_⟩ <;>
        simp [change,edit,readSlots,Selection.commit,active,present,ne,avail]

omit [DecidableEq O] in
theorem facts (args : Args O P) (r : O × S) :
    (change X s args r).facts (extend X _) s = s.facts := by
  simp only [Change.facts,change,edit]
  have h : ∀ t : Data Tm O P Q Y S s.frame,
      (extend X _).act (X.id s.frame) t = t := (extend X _).act_id
  simp [h]
  exact List.append_nil _

theorem step_iff (t : World Tm O P Q Y S G) :
    (anyTask (O := O) (P := P) X inspect prior).Moves s t ↔
    consistent (extend X _) s.frame s.facts ∧
    ∃ (i o j : O) (p : Option P) (z : S), Selected inspect (Access.atCut s).slot (i,o,p) j z ∧
      o ∉ s.present ∧ next X s (i,o,p) (j,z) = t := by
  rw [anyTask,LocalProgram.produces]
  constructor
  · rintro ⟨⟨⟩,⟨i,o,p⟩,h,q,issue,leg,ok,rfl⟩
    obtain ⟨j,z,picked,rfl⟩ := (proposed X inspect s prior _ q).mp ⟨h,issue⟩
    rw [facts] at ok
    exact ⟨ok,i,o,j,p,z,picked,(fresh_iff X inspect s picked).mp leg,rfl⟩
  · rintro ⟨law,i,o,j,p,z,picked,free,rfl⟩
    obtain ⟨h,issue⟩ := (proposed X inspect s prior (i,o,p) _).mpr ⟨j,z,picked,rfl⟩
    exact ⟨PUnit.unit,_,h,_,issue,(fresh_iff X inspect s picked).mpr free,
      by rw [facts]; exact law,rfl⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LiveCalls
