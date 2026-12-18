module

public import Mettapedia.Logic.TierZero.LogicalFramework.ScopedTransformRule
public import Mettapedia.Logic.TierZero.Adequacy.HOLEnc
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativePhysicalBeta
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphNamed
import Mettapedia.Tools.KernelReflexivity

/-!
# The HOL rule table as a scoped Transform instance

The theorem is over the actual nineteen authored rules, not a selection
of examples. Their canonical data and side conditions are unchanged.
Literal-name BETA is a different observation from the alpha-level
inference in this table and has its own live source gate.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOL.ScopedTransformRules

open Mettapedia.Logic.TierZero
open LogicalFramework
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ScopedPremiseContinuation
local notation "SelectedRule" =>
  Mettapedia.Logic.TierZero.LogicalFramework.ScopedTransformRule.Selected

abbrev table := envOf holRules

theorem rule_count : holRules.length = 19 := by decide +kernel

theorem table_determined : EnvDetermined table := by
  apply envOf_determined
  decide +kernel

theorem all_rules_exact (opening : Scope Frame) (library done : List Tm)
    (name : String) (children : List Kid) (out : Tm)
    (proved : ∀ t ∈ done, Derivable (presOf table opening.telescope) library t) :
    ProofReconstruction.replayImplicit (matcherOf table opening.telescope table_determined)
        library done [(name, children)] = some (done ++ [out]) ↔
      Nonempty (SelectedRule table library done opening name children out) :=
  LogicalFramework.ScopedTransformRule.source_step_iff table_determined proved

def frameEq : DecidableEq Frame := fun a b =>
  decidable_of_iff (a.nvars = b.nvars ∧ a.dvs = b.dvs)
    ⟨by rcases a with ⟨n, x⟩; rcases b with ⟨m, y⟩; rintro ⟨rfl, rfl⟩; rfl,
     fun same => ⟨congrArg Frame.nvars same, congrArg Frame.dvs same⟩⟩

local instance : DecidableEq Frame := frameEq

namespace Controls

def frame : Frame := ⟨0, []⟩
def opening : Scope Frame := (Openings.empty : Openings Frame).opened 1 frame
def live : Openings Frame := Openings.empty.enter 1 frame

def nameAtom : Tm := str "x"
def x : Tm := varT "x" boolT
def absX : Tm := bnd boolT (.idx 0)
def premise : Tm := jd "hol.thm" [setT [], eqT boolT x x]
def formation : Tm := jd "hol.tm" [x, boolT]
def library : List Tm := [premise, formation]
def goal : Tm := jd "hol.thm" [setT [], eqT (funT boolT boolT) absX absX]
def groups : List Kid := [.hyp 0, .hyp 1]
def values : List Tm := [setT [], boolT, x, x, nameAtom, boolT, .idx 0, .idx 0]
def choices : List (Kid × Tm) := [(.hyp 0, premise), (.hyp 1, formation)]

theorem instance_checked :
    (presOf table frame).inst "hol:ABS" values = some ([premise, formation], goal) := by
  kernel_reflexivity

def absFiring : SelectedRule table library [] opening "hol:ABS" groups goal where
  arguments := values
  citations := choices
  ordered := rfl
  instance_ := instance_checked
  witnesses := LogicalFramework.ScopedTransformRule.supplied choices (by
    intro child member
    rcases List.mem_cons.mp member with rfl | other
    · exact ⟨rfl, .hyp List.mem_cons_self⟩
    · rcases List.mem_singleton.mp other with rfl
      exact ⟨rfl, .hyp (by simp [library])⟩)

theorem abs_fires_in_the_source :
    ProofReconstruction.replayImplicit (matcherOf table frame table_determined) library [] [("hol:ABS", groups)] =
      some [goal] :=
  (all_rules_exact opening library [] "hol:ABS" groups goal (by simp)).mpr ⟨absFiring⟩

theorem both_children_borrowed_in_source_order :
    absFiring.agenda.requests.map (fun call => call.2.1) = groups :=
  absFiring.child_word

theorem abs_completes_in_live_frame :
    Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ScopedPremiseContinuation.run
      (F := LogicalFramework.ScopedTransformRule.judgments table library [])
      live.read 2 ⟨[], absFiring.agenda⟩ = .finished absFiring.agenda.conclusion := by
  kernel_reflexivity

theorem abs_refuses_variable_in_a_hypothesis :
    (presOf table frame).inst "hol:ABS"
      [setT [x], boolT, x, x, nameAtom, boolT, .idx 0, .idx 0] = none := by
  kernel_reflexivity

section Named
open HOLNativeTermGraph (betaNamed?)

/-- The literal source gate still distinguishes names before taking the
alpha-level view. In particular a candidate equality cannot admit the
wrong named primitive via the general beta rule. -/
theorem literal_beta_distinguishes_names :
    (betaNamed? HOLNativePhysicalBeta.Controls.g 2).isSome = true ∧
      betaNamed? HOLNativePhysicalBeta.Controls.g 4 = none := by
  decide +kernel

end Named
end Controls
end Mettapedia.Logic.TierZero.Adequacy.HOL.ScopedTransformRules
