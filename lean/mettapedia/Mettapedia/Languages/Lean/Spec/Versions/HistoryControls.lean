module

public import Mettapedia.Languages.Lean.Spec.Versions.RevisionCheck
public import Mettapedia.Languages.Lean.Spec.Versions.LayoutControls

/-!
# Histories separating elimination and projection policies

The single-field family has three revised declarations. In the first
it requests neither elimination into data nor projections. The second
also asks for projections. The third requests all the features needed
to eliminate into data. The earlier profile infers its own choices.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.HistoryControls

open CheckControls Layout Controls Theory Recursors

def plain : Features := ⟨false,false,false,false,false⟩
def projecting : Features := { plain with projections := true }

def wrap (f : Features) : Request :=
  ⟨wrapDecl,false,some [f],data wrapDecl false,[(declared f).record wrapDecl false 0]⟩

def largeNat : Request :=
  ⟨natDecl,false,some [{plain with large := true}],data natDecl false,
    [Block.recInfo natDecl false 0]⟩

def initial (r : Request) := Core.checkBlock AxiomPolicy.standard Theory.empty [] 60 r

set_option maxHeartbeats 1500000 in
theorem opt_out : initial (wrap plain) = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem opt_in : initial (wrap projecting) = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem full : initial wrapNew = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem natural : initial largeNat = true ∧ initial natSmall = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem equality : initial eqNew = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem accessibility : initial accNew = true ∧ initial accOld = false := by decide +kernel

def admitted (r : Request) := addFamily Theory.empty r

theorem first {r : Request} (yes : initial r = true) :
    History AxiomPolicy.standard (admitted r) :=
  .step .empty (Core.block_sound Theory.init (eqL := []) (fun _ m => nomatch m) yes)

theorem no_field {U : Nat} {s : _root_.Lean.DefinitionSafety} {e y T : Expr} {i : Nat} :
    ¬ Derives (admitted (wrap plain)) U s wCtx (.proj `Wrap i e) y T := by
  apply unavailable_projection (first opt_out).valid.scoped
  · intro A v m
    simp [wCtx] at m
  · decide +kernel

theorem earlier_field :
    Derives (.legacy .semEqZero wrapEnv (fun _ => False))
      1 .safe wCtx (.proj `Wrap 0 (.bvar 0)) (.proj `Wrap 0 (.bvar 0)) (.bvar 1) :=
  Derives.ofEarlier (wrap_proj_typed _)

theorem no_computation {r : Request} (empty : r.computations = []) :
    ¬ ∃ df, (admitted r).equations df := by
  rintro ⟨df,o,m,_⟩
  rcases m with impossible | ⟨_,_,active⟩
  · contradiction
  · have member := Request.member active
    rw [empty] at member
    contradiction

theorem small_stuck :
    History AxiomPolicy.standard (admitted natSmall) ∧
    ¬ ∃ df, (admitted natSmall).equations df :=
  ⟨first natural.2,no_computation (Request.no_small (by rfl) (by rfl))⟩

theorem acc_stuck :
    History AxiomPolicy.standard (admitted accNew) ∧
    ¬ ∃ df, (admitted accNew).equations df :=
  ⟨first accessibility.1,no_computation (Request.no_small (by rfl) (by rfl))⟩

def quot := addQuotient (admitted eqNew)

theorem quotHistory : History AxiomPolicy.standard quot := by
  have previous := first equality
  refine previous.step (Core.quotient_sound previous.valid (ready .v438) (fuel := 60) ?_)
  change Core.targets { admitted eqNew with env := withQuot .v438 } [] 60 quotEqn = true
  rw [withQuot,install,eq_unchanged,eqEnvI,← Check.extendN_eq]
  decide +kernel

theorem quotient_law : quot.equations quotEqn := by
  apply Exists.intro Origin.quotient
  exact ⟨.inr ⟨rfl,List.mem_cons_self⟩,⟨rfl,installed .v438,rfl⟩⟩

set_option maxHeartbeats 1500000 in
theorem quotient_beta :
    Derives quot 2 .safe quotCtx quotLiftRedex (.app (.bvar 2) (.bvar 0)) (.bvar 3) := by
  apply Core.typed (fuel := 48) (eqL := [quotEqn])
  · intro df mem
    rw [List.mem_singleton.mp mem]
    exact quotient_law
  · change Check.check false .semEqZero (withQuot .v438).hideProofs _ _ _ _ _ _ _ _ _ = true
    rw [withQuot,install,eq_unchanged,eqEnvI,← Check.extendN_eq]
    decide +kernel

theorem quotient_axiom :
    History AxiomPolicy.standard (quot.append [.axiomInfo quotSoundName 1 (soundType .v438) false]) := by
  apply quotHistory.step
  refine .single ?_ ?_ (.assumption (u := .zero) ?_ (fun _ => ?_) ?_ ?_)
  · change (withQuot .v438).lookup quotSoundName = none
    rw [withQuot,install,eq_unchanged,eqEnvI,← Check.extendN_eq]
    rfl
  · simp [ConstInfo.name,isQuotFamily,quotSoundName,quotName,quotMkName,quotLiftName,quotIndName]
  · simp [axiomAllowed,AxiomPolicy.standard,isQuotFamily,quotSoundName,quotName,quotMkName,quotLiftName,quotIndName]
  · rw [canonical,ite_eq_left rfl]
    exact ⟨rfl,rfl,installed .v438⟩
  · decide +kernel
  · apply Core.typed (fuel := 48) (eqL := []) (fun _ m => nomatch m)
    change Check.check false .semEqZero (withQuot .v438).hideProofs _ _ _ _ _ _ _ _ _ = true
    rw [withQuot,install,eq_unchanged,eqEnvI,← Check.extendN_eq]
    decide +kernel

theorem initial_laws {r : Request} (yes : initial r = true) :
    ∀ df ∈ r.published (r.extend Theory.empty.index), (admitted r).equations df := by
  intro rule m
  obtain ⟨⟨n,df⟩,active,rfl⟩ := List.mem_map.mp m
  have law : (admitted r).registered (.recursor n) df := .inr ⟨n,rfl,active⟩
  exact ⟨_,law,(first yes).valid.active law⟩

theorem natural_computes :
    Derives (admitted largeNat) 0 .safe [] (recApp (tS tZ)) (tS tZ) tNat := by
  apply Core.typed (fuel := 48) (initial_laws natural.1)
  change Check.check false .semEqZero (largeNat.after Env.empty).hideProofs _ _ _ _ _ _ _ _ _ = true
  rw [Request.after,← Check.extendN_eq]
  decide +kernel

theorem projection_permission :
    (admitted (wrap projecting)).allow Features.projections `Wrap = true ∧
    (admitted (wrap projecting)).allow Features.eta `Wrap = false ∧
    (admitted wrapNew).allow Features.eta `Wrap = true := by decide +kernel

open Lean4Lean

def poly : VLevel := .param 0
def wrapped (n : Nat) := Expr.app (.const `Wrap [poly]) (.bvar n)
def project := Expr.proj `Wrap 0 (.bvar 0)
def ctor := Expr.forallE (.sort poly) (.forallE (.bvar 0) (wrapped 1))

theorem project_typed (f : Features) (allowed : f.projections = true) :
    Derives (admitted (wrap f)) 1 .safe wCtx project project (.bvar 1) := by
  let t := admitted (wrap f)
  have grant : t.allow Features.projections `Wrap = true := by
    change (false || (some f).any Features.projections) = true
    exact allowed
  have info : t.visible.lookup `Wrap = some
      (.inductInfo `Wrap 1 (.forallE (.sort poly) (.sort poly)) 1 0 0 [`Wrap] [`Wrap.mk] false false false) := by
    change ((wrap f).after Env.empty).hideProofs.lookup _ = _
    rw [Request.after,← Check.extendN_eq]
    rfl
  have made : t.visible.lookup `Wrap.mk = some (.ctorInfo `Wrap.mk 1 ctor `Wrap 0 1 1 false) := by
    change ((wrap f).after Env.empty).hideProofs.lookup _ = _
    rw [Request.after,← Check.extendN_eq]
    rfl
  have level : ∀ l ∈ [poly], l.WF 1 := by simp [poly,VLevel.WF]
  have alpha : Derives t 1 .safe wCtx (.bvar 1) (.bvar 1) (.sort poly) :=
    .bvar (.succ .zeroC)
  have family : Derives t 1 .safe wCtx (wrapped 1) (wrapped 1) (.sort poly) := by
    exact .appDF (A := .sort poly) (B := .sort poly)
      (.constDF info (by decide) (by decide) level level rfl (.cons rfl .nil)) alpha
  let inner := Expr.forallE (.bvar 1) (wrapped 2)
  refine .projDF (tn := `Wrap) (ΓT := [.sort poly]) (ΔC := [.sort poly,.bvar 0])
    (lT := poly) (BC := wrapped 1) (ls := [poly]) (params := [.bvar 1]) (indices := [])
    (rTys := [ctor,inner]) (stepDoms := [.sort poly])
    (stepBodies := [.forallE (.bvar 0) (wrapped 1)]) (finalBody := wrapped 2)
    (fieldLvl := poly) grant info made rfl rfl (by decide) rfl rfl rfl rfl level (by decide)
    family (.bvar .zeroC) rfl rfl rfl rfl ?_ ?_ ?_ rfl alpha ?_
  · intro j
    rw [show j = 0 from Fin.ext (by omega)]
    rfl
  · intro j
    rw [show j = 0 from Fin.ext (by omega)]
    rfl
  · intro j m
    omega
  · exact fun _ h => h

theorem permission_difference :
    History AxiomPolicy.standard (admitted (wrap projecting)) ∧
    Derives (admitted (wrap projecting)) 1 .safe wCtx project project (.bvar 1) ∧
    History AxiomPolicy.standard (admitted (wrap plain)) ∧
    ¬ Derives (admitted (wrap plain)) 1 .safe wCtx project project (.bvar 1) :=
  ⟨first opt_in,project_typed _ rfl,first opt_out,no_field⟩

theorem structure_eta :
    Derives (admitted wrapNew) 1 .safe wCtx (.bvar 0)
      ((Expr.const `Wrap.mk [poly]).appN [.bvar 1,project]) (wrapped 1) := by
  let t := admitted wrapNew
  have info : t.visible.lookup `Wrap = some
      (.inductInfo `Wrap 1 (.forallE (.sort poly) (.sort poly)) 1 0 0 [`Wrap] [`Wrap.mk] false false false) := by
    change (wrapNew.after Env.empty).hideProofs.lookup _ = _
    rw [Request.after,← Check.extendN_eq]
    rfl
  have made : t.visible.lookup `Wrap.mk = some (.ctorInfo `Wrap.mk 1 ctor `Wrap 0 1 1 false) := by
    change (wrapNew.after Env.empty).hideProofs.lookup _ = _
    rw [Request.after,← Check.extendN_eq]
    rfl
  have level : ∀ l ∈ [poly], l.WF 1 := by simp [poly,VLevel.WF]
  have alpha : Derives t 1 .safe wCtx (.bvar 1) (.bvar 1) (.sort poly) :=
    .bvar (.succ .zeroC)
  have prefixTy : Derives t 1 .safe wCtx
      (.app (.const `Wrap.mk [poly]) (.bvar 1)) (.app (.const `Wrap.mk [poly]) (.bvar 1))
      (.forallE (.bvar 1) (wrapped 2)) := by
    exact .appDF (A := .sort poly) (B := .forallE (.bvar 0) (wrapped 1))
      (.constDF made (by decide) (by decide) level level rfl (.cons rfl .nil)) alpha
  exact .structEta (tn := `Wrap) (ΓT := [.sort poly]) (ΔC := [.sort poly,.bvar 0])
    (lT := poly) (BC := wrapped 1) (ls := [poly]) (params := [.bvar 1])
    projection_permission.2.2 info made rfl rfl rfl rfl (.bvar .zeroC)
    (.appDF prefixTy (project_typed dataRecord rfl))

end Mettapedia.Languages.Lean.Spec.Revision.HistoryControls
