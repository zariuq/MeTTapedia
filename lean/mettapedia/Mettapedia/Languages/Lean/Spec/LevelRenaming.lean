module

public import Mettapedia.Languages.Lean.Spec.Versions.ContextAction
public import Mettapedia.Languages.Lean.Spec.Versions.MotiveSpecialization

/-!
# Changing universe parameters under the projection guards

Moving a family into the recursor's universe context may add a new
parameter ahead of all the old ones. Such a map has a left inverse.
In particular it preserves the failure of equivalence to zero, even
for the older projection test. General substitution need not have
this property. Only permitted projections through a single constructor
can require the test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.LevelRenaming

open Lean4Lean Expr
open Revision (Theory Derives)
open _root_.Lean (DefinitionSafety)

variable {t : Theory} {U V : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {x y T : Expr} {us : List VLevel}

/-- Restrict the stability question to source levels in scope.
In particular an unused parameter past the last entry of a finite
renaming need not be preserved. -/
def Stable (pg : ProjGuardPolicy) (U : Nat) (us : List VLevel) : Prop :=
  ∀ l : VLevel, l.WF U → projStructNeverProp pg l → projStructNeverProp pg (l.inst us)

theorem split (pg : ProjGuardPolicy) {back : List VLevel}
    (undo : us.map (VLevel.inst back) = VLevel.params U) : Stable pg U us := by
  intro l wf h
  cases pg with
  | strictNeverZero => exact projGuardStable_strict us l h
  | semEqZero =>
    intro vanished
    have same : (l.inst us).inst back ≈ VLevel.zero := VLevel.inst_congr_l vanished
    rw [VLevel.inst_inst,undo,VLevel.inst_id wf] at same
    exact h same

theorem recursor (pg : ProjGuardPolicy) (d : InductDecl) (p : Recursors.Policy) :
    Stable pg d.uvars (p.levels d) :=
  split pg (Revision.MotiveSpecialization.reindex d p .zero)

theorem field {l w : VLevel} (keep : Stable t.guard U us)
    (wf : l.WF U) (allowed : t.fieldGuard l w) : t.fieldGuard (l.inst us) (w.inst us) := by
  unfold Theory.fieldGuard at allowed ⊢
  unfold Theory.guard at keep
  cases e : t.revision with
  | v436 =>
    rw [e] at allowed keep
    rcases allowed with never | proof
    · exact .inl (keep l wf never)
    · exact .inr (VLevel.inst_congr_l proof)
  | v438 =>
    rw [e] at allowed
    exact FieldGuard.Pointwise.inst allowed us

def Permitted (t : Theory) (U : Nat) (us : List VLevel) :=
  ∀ ⦃tn iu ty np ni nn all ctor recFlag reflFlag risk⦄,
    t.visible.lookup tn = some (.inductInfo tn iu ty np ni nn all [ctor] recFlag reflFlag risk) →
    t.allow Features.projections tn = true → Stable t.guard U us

private theorem component (us : List VLevel) (xs : List Expr) (k : Nat) :
    (xs.map (·.instL us)).getD k (.sort .zero) = (xs.getD k (.sort .zero)).instL us :=
  getD_map_fix _ xs _ rfl k

theorem specialize (keep : Permitted t U us) (good : ∀ l ∈ us, l.WF V)
    (h : Derives t U s Γ x y T) :
    Derives t V s (Γ.map (LocalDecl.instL us)) (x.instL us) (y.instL us) (T.instL us) := by
  have scope : ∀ {ls : List VLevel}, ∀ l ∈ ls.map (VLevel.inst us), l.WF V := by
    intro ls l m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    exact VLevel.WF.inst good
  induction h with
  | bvar atVar => exact .bvar (LocalTyLookup.instL us atVar)
  | bvarZeta atLet => exact .bvarZeta (LocalValLookup.instL us atLet)
  | symm _ ih => exact .symm ih
  | trans _ _ left right => exact .trans left right
  | sortDF _ _ same => exact .sortDF (VLevel.WF.inst good) (VLevel.WF.inst good) (VLevel.inst_congr_l same)
  | constDF found safe wf _ _ length equiv =>
    rw [instL_instL]
    exact .constDF found safe wf scope scope (by simpa using length)
      (by simpa using equiv.imp fun _ _ => VLevel.inst_congr_l)
  | appDF _ _ fn arg => rw [instL_inst]; exact .appDF fn arg
  | lamDF _ _ dom body => exact .lamDF dom body
  | forallEDF _ _ dom body => exact .forallEDF dom body
  | defeqDF _ _ conv arg => exact .defeqDF conv arg
  | beta _ _ fn arg => rw [instL_inst,instL_inst]; exact .beta fn arg
  | @eta Γ A B e _ body =>
    have lifted : (e.lift).instL us = (e.instL us).lift := instL_liftN ..
    change Derives _ _ _ _ (.lam _ (.app (e.lift.instL us) (.bvar 0))) _ _
    rw [lifted]
    exact .eta body
  | proofIrrel _ _ _ domain left right => exact .proofIrrel domain left right
  | delta found safe defn wf bound _ length =>
    rw [instL_instL,instL_instL]
    exact .delta found safe defn wf bound scope (by simpa using length)
  | extra law safe left right result _ length =>
    rw [instL_instL,instL_instL,instL_instL]
    exact .extra law safe left right result scope (by simpa using length)
  | letDF _ _ _ type value body => rw [instL_inst]; exact .letDF type value body
  | zeta _ _ value body => rw [instL_inst,instL_inst]; exact .zeta value body
  | natLitDF found _ expanded =>
    rw [instL_natLitToConstructor] at expanded ⊢
    exact .natLitDF found expanded
  | strLitDF rev found _ expanded =>
    rw [instL_strLitToConstructor] at expanded ⊢
    exact .strLitDF rev found expanded
  | @projDF Γ tn _ T _ _ _ _ _ _ _ _ _ _ _ i ls params indices e _ v _
      _ ΔC l w BC tys doms bodies last
      enabled name ctor arity _ len small np ni ls1 ls2 bounds levels _ _
      nt nd nb start steps next _ final _ valid head sortEq subject depends fieldTy =>
    let f := fun x : Expr => x.instL us
    have stable := keep name enabled
    have wf : (l.inst ls).WF U := VLevel.WF.inst bounds
    rw [instL_appN,List.map_append] at subject
    simp only [instL_appN,List.map_append,instL,VLevel.inst_inst] at sortEq
    refine .projDF (ls := ls.map (VLevel.inst us)) (params := params.map f)
      (indices := indices.map f) (vT := w.inst us)
      (rTys := tys.map f) (stepDoms := doms.map f) (stepBodies := bodies.map f)
      (fieldLvl := v.inst us) (finalBody := f last)
      enabled name ctor arity ?_ len small (by simpa using np) (by simpa using ni)
      (by simpa using ls1) (by simpa using ls2) scope levels sortEq subject
      (by simpa using nt) (by simpa using nd) (by simpa using nb) ?_ ?_ ?_ ?_ ?_ fieldTy ?_
    · intro hidden
      have proof := head hidden
      rw [instL_instL,instL_instL] at proof
      exact proof
    · rw [List.getElem?_map,start,Option.map_some]
      exact congrArg some (instL_instL ..)
    · intro j
      dsimp only [f]
      rw [List.getElem?_map,steps j,Option.map_some,instL,component,component]
    · intro j
      dsimp only [f]
      rw [List.getElem?_map,next j,Option.map_some,instL_inst,component,
        ← projArgs_map (fun x => x.instL us) tn params i e (fun _ => rfl),component]
    · intro j before guard uses
      dsimp only [f] at uses ⊢
      rw [component,hasLooseBVar_instL] at uses
      rw [component]
      exact depends j before (fun h => guard (by rw [← VLevel.inst_inst]; exact stable _ wf h)) uses
    · dsimp only [f]
      rw [List.getElem?_map,final,Option.map_some,instL]
    · rw [← VLevel.inst_inst]
      exact field stable wf valid
  | @projBeta Γ tn _ T _ _ _ _ _ _ _ _ _ _ _ _ ls args _ _ _ _ tys doms bodies
      enabled name ctor len levels small size val nt nd nb start steps next _ _ _
      typed project value =>
    let f := fun x : Expr => x.instL us
    simp only [instL,instL_appN] at project ⊢
    refine .projBeta (ls := ls.map (VLevel.inst us)) (args := args.map f)
      (aTys := tys.map f) (aDoms := doms.map f) (aBodies := bodies.map f)
      enabled name ctor len (by simpa using levels) small
      (by simpa using size) ?_ (by simpa using nt) (by simpa using nd) (by simpa using nb)
      ?_ ?_ ?_ ?_ project value
    · rw [List.getElem?_map,val,Option.map_some]
    · rw [List.getElem?_map,start,Option.map_some]
      exact congrArg some (instL_instL ..)
    · intro j
      dsimp only [f]
      rw [List.getElem?_map,steps j,Option.map_some,instL,component,component]
    · intro j
      dsimp only [f]
      rw [List.getElem?_map,next j,Option.map_some,instL_inst,component,component]
    · intro j
      dsimp only [f]
      rw [component,component]
      exact typed j
  | @structEta Γ tn _ _ _ _ _ _ _ _ _ nf _ _ params e _ _
      enabled name ctor len levels size _ _ obj fields =>
    rw [instL_appN] at obj
    simp only [instL_appN,projArgs_map (fun v => v.instL us) tn params nf e (fun _ => rfl)] at fields ⊢
    exact .structEta enabled name ctor len (by simpa using levels) (by simpa using size) obj fields
  | @unique Γ A _ _ rev _ _ _ left right generic =>
    simp only [GenericPair.context,List.map_cons,LocalDecl.instL,Expr.lift,instL_liftN] at generic
    exact .unique rev left right generic


/-- The extra universe of a large eliminator shifts the old parameters
uniformly. Small elimination uses the original parameters. -/
theorem level_scope (d : InductDecl) (p : Recursors.Policy) :
    ∀ u ∈ p.levels d, u.WF (p.arity d) := by
  intro l mem
  unfold Recursors.Policy.levels at mem
  unfold Recursors.Policy.arity
  split at mem
  · rename_i h
    obtain ⟨i,inside,rfl⟩ := List.mem_map.mp mem
    rw [ite_eq_left h]
    exact Nat.succ_lt_succ (List.mem_range.mp inside)
  · rename_i h
    rw [ite_eq_right h]
    obtain ⟨i,inside,rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mp inside

theorem to_recursor {d : InductDecl} (p : Recursors.Policy)
    (h : Derives t d.uvars s Γ x y T) :
    Derives t (p.arity d) s (Γ.map (LocalDecl.instL (p.levels d)))
      (p.liftLevels d x) (p.liftLevels d y) (p.liftLevels d T) :=
  specialize (fun ⦃_ _ _ _ _ _ _ _ _ _ _⦄ _ _ => recursor t.guard d p) (level_scope d p) h

/-- Substitution by zero is a specialization, and it can lose a
permission which every split renaming preserves. -/
theorem collapse : ¬ Stable .semEqZero 1 [.zero] :=
  fun h => h (.param 0) Nat.zero_lt_one MetatheoryControl.param_not_zero (by rfl)

end Mettapedia.Languages.Lean.Spec.LevelRenaming
