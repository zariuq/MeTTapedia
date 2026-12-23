module

public import Mettapedia.Languages.Lean.Spec.Versions.FamilyPermissions
public import Mettapedia.Languages.Lean.Spec.Versions.FeatureControls

/-!
# Formation, sort checking and permissions together

The same accessibility declaration and constructors are presented with
two different recursors. The revised recursor is specified by hand.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Controls

open Layout CheckControls Block

def accOld : Request :=
  ⟨accessible,false,none,data accessible false,[recInfo accessible false 0]⟩

def accNew : Request :=
  ⟨accessible,false,some [propOnly],data accessible false,
    [.recInfo `Acc.rec 1 accessibleRec [`Acc] 2 1 1 1 [] false false]⟩

def runLayout (v : Revision) (r : Request) :=
  Layout.verify v .strictNeverZero {} Env.empty [] 60 r

set_option maxHeartbeats 1500000 in
theorem old_layout : runLayout .v436 accOld = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem new_layout : runLayout .v438 accNew = true := by decide +kernel

theorem accVerified : Verified .v438 .strictNeverZero {} Env.empty (fun _ => False) accNew :=
  verify_sound (eqL := []) (fun _ h => nomatch h) new_layout

theorem accStored :
    (accNew.after Env.empty).lookup `Acc.rec =
      some (.recInfo `Acc.rec 1 accessibleRec [`Acc] 2 1 1 1 [] false false) :=
  accVerified.present (List.mem_append_right _ List.mem_cons_self)

theorem cross_profiles :
    runLayout .v438 accOld = false ∧ runLayout .v436 accNew = false ∧
    runLayout .v438 { accNew with recs := accOld.recs } = false ∧
    runLayout .v436 { accOld with recs := accNew.recs } = false ∧
    runLayout .v438 { accNew with explicit := some [{propOnly with large := true}] } = false := by
  decide +kernel

def wrapNew : Request :=
  ⟨wrapDecl,false,some [dataRecord],data wrapDecl false,
    [(Recursors.declared dataRecord).record wrapDecl false 0]⟩

def eqNew : Request :=
  ⟨eqDecl,false,some [⟨false,true,true,false,false⟩],data eqDecl false,
    [recInfo eqDecl false 0]⟩

def natSmall : Request :=
  let f : Features := ⟨false,false,false,false,false⟩
  ⟨natDecl,false,some [f],data natDecl false,[(Recursors.declared f).record natDecl false 0]⟩

set_option maxHeartbeats 1500000 in
theorem layout_checked :
    runLayout .v438 wrapNew = true ∧ runLayout .v438 eqNew = true ∧
    runLayout .v438 natSmall = true := by decide +kernel

theorem eqVerified : Verified .v438 .strictNeverZero {} Env.empty (fun _ => False) eqNew :=
  verify_sound (eqL := []) (fun _ h => nomatch h) layout_checked.2.1

theorem eq_unchanged : eqNew.after Env.empty = eqEnvI := by
  rw [Request.after,eqEnvI]
  apply congrArg (fun cs => List.foldl Env.extend Env.empty cs)
  obtain ⟨a,more,ex,valid,records⟩ := eqVerified.matchesProfile.2
  obtain ⟨rfl,rfl⟩ := List.cons.inj (Option.some.inj ex).symm
  have gen := equality_choices.1
  rw [Recursors.generate_declared eqDecl _ _ _ valid,
    Recursors.generate_legacy _ (by intro h; cases h)] at gen
  rw [Request.records,records]
  exact congrArg (List.append eqNew.base) (Option.some.inj gen)

theorem cannot_repeat : Layout.verify .v438 .strictNeverZero {} (eqNew.after Env.empty)
    [] 60 eqNew = false := by
  rw [eq_unchanged,eqEnvI,Env.foldl_extend_empty]
  decide +kernel


/-- The selected Eq declaration leaves the quotient names free and
provides the single constructor required for its installation. -/
theorem ready (v : Revision) : v.Ready (eqNew.after Env.empty) := by
  rw [eq_unchanged]
  refine ⟨QuotEnv.eqEnvI_quotInit,eqEnvI_installed,(fresh_iff v).mpr ?_⟩
  intro ci m
  have name := List.mem_map_of_mem (f := ConstInfo.name) m
  rw [quotInfos_names] at name
  apply eqEnvI_lookup_quot
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at name
  rcases name with h | h | h | h <;> rw [h] <;> simp [isQuotFamily]

def withQuot (v : Revision) := v.install (eqNew.after Env.empty)

theorem installed (v : Revision) : v.Installed (withQuot v) := (ready v).installed

theorem sound_exact (v w : Revision) :
    w.checkSound (withQuot v) 1 w.soundType = true ↔ w = v := by
  rw [(installed v).checkSound_exact]
  simp
  exact fun h => congrArg soundType h

set_option maxHeartbeats 1500000 in
/-- Type the canonical statement before using it as a policy-approved
axiom. The judgment needs no computation equation. -/
theorem sound_typed (v : Revision) :
    TypedHasType true .strictNeverZero (withQuot v) (fun _ => False) 1 .safe []
      v.soundType (.sort .zero) := by
  apply Check.check_sound (eqL := []) (arithL := []) (fuel := 48)
    (fun _ m => nomatch m) (fun _ m => nomatch m)
  rw [withQuot,install,eq_unchanged,eqEnvI,← Check.extendN_eq]
  cases v <;> decide +kernel


set_option maxHeartbeats 1500000 in
/-- Each endpoint of the computation rule types without the rule. -/
theorem law_types (v : Revision) :
    let has (e : Expr) := TypedHasType true .strictNeverZero (withQuot v)
      (fun _ => False) 2 .safe [] e quotEqn.type
    has quotEqn.lhs ∧ has quotEqn.rhs := by
  constructor
  all_goals
    apply Check.check_sound (eqL := []) (arithL := []) (fuel := 48)
      (fun _ m => nomatch m) (fun _ m => nomatch m)
    rw [withQuot,install,eq_unchanged,eqEnvI,← Check.extendN_eq]
    cases v <;> decide +kernel

set_option maxHeartbeats 1500000 in
/-- After registration the shared computation rule applies also on
the revised signature, without erasing it into the earlier environment. -/
theorem quotient_beta (v : Revision) :
    TypedDefEq true .strictNeverZero (withQuot v) (fun d => d = quotEqn) 2 .safe
      quotCtx quotLiftRedex (.app (.bvar 2) (.bvar 0)) (.bvar 3) := by
  apply Check.check_sound (eqL := [quotEqn]) (arithL := []) (fuel := 48)
    (fun _ m => List.mem_singleton.mp m) (fun _ m => nomatch m)
  rw [withQuot,install,eq_unchanged,eqEnvI,← Check.extendN_eq]
  cases v <;> decide +kernel


set_option maxHeartbeats 1500000 in
/-- The misplaced equality universe fails during synthesis with fuel
to spare, independently of the canonical-name test. -/
theorem wrong_equality (v w : Revision) (ne : w ≠ v) :
    (Check.run true .strictNeverZero (withQuot v) [] [] 1 .safe 48
      (.synth [] w.soundType w.soundType)).isNo = true := by
  rw [withQuot,install,eq_unchanged,eqEnvI,← Check.extendN_eq]
  cases v <;> cases w <;> first | contradiction | decide +kernel


def eqPermissions : Permissions := eqNew.extend (fun _ => none)
def permissions : Permissions := wrapNew.extend eqPermissions

theorem wrapAfterQuot :
    Verified .v438 .strictNeverZero {} (withQuot .v438) (fun d => d = quotEqn) wrapNew := by
  apply verify_sound (eqL := []) (fun _ m => nomatch m) (fuel := 60)
  rw [withQuot,install,eq_unchanged,eqEnvI,← Check.extendN_eq]
  decide +kernel

theorem known :
    Supported (wrapNew.after (withQuot .v438)) permissions :=
  (((Supported.empty Env.empty).extend eqVerified).grow (ready .v438).grows).extend wrapAfterQuot

theorem lookup :
    permissions `Wrap = some dataRecord ∧
    permissions `Eq = some ⟨false,true,true,false,false⟩ ∧
    permissions `Quot = none ∧ permissions `Wrap.mk = none ∧
    permissions `Wrap.rec = none ∧ permissions `Missing = none := by decide +kernel

theorem earlier_permission :
    permissions `Eq = some ⟨false,true,true,false,false⟩ :=
  (((Supported.empty Env.empty).extend eqVerified).grow (ready .v438).grows).keep
    (by decide +kernel) wrapAfterQuot

end Mettapedia.Languages.Lean.Spec.Revision.Controls
